"""Real HTTP concurrency with deterministic scoring; no model calls or Rust build."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import sys
import tarfile
import tempfile
import threading
import unittest
from unittest.mock import patch
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parents[1] / 'problems/ecdsa.fail/content/problem/verifiers/benchmark-sh'


def load(name):
    spec = importlib.util.spec_from_file_location('parallel_' + name, ROOT / (name + '.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def candidate(number):
    data = io.BytesIO()
    content = str(number).encode()
    with tarfile.open(fileobj=data, mode='w') as archive:
        info = tarfile.TarInfo('mod.rs')
        info.size = len(content)
        archive.addfile(info, io.BytesIO(content))
    return data.getvalue()


class ParallelHTTPTests(unittest.TestCase):
    def setUp(self):
        self.grade = load('grade')
        self.enterContext(patch.dict(sys.modules, grade=self.grade))
        self.enterContext(patch.dict(os.environ, MAX_PARALLEL_EVALUATIONS='3'))
        self.server_module = load('serve')
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.server_module.USAGE_DIR = self.root / 'usage'
        self.records = []
        self.enterContext(patch.object(self.server_module, '_emit_usage_event',
                                      side_effect=lambda kind, data, identity: self.records.append((identity, data))))
        self.server = self.server_module.ThreadingHTTPServer(('127.0.0.1', 0), self.server_module.Handler)
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)
        self.thread.start()
        self.addCleanup(self.close)
        self.url = 'http://127.0.0.1:' + str(self.server.server_port)

    def close(self):
        self.server.shutdown()
        self.server.server_close()
        self.thread.join()

    def post(self, data):
        request = urllib.request.Request(self.url + '/score', data=data, method='POST')
        try:
            response = urllib.request.urlopen(request, timeout=10)
        except urllib.error.HTTPError as error:
            response = error
        with response:
            return response.status, json.load(response)

    def status(self):
        with urllib.request.urlopen(self.url + '/status', timeout=2) as response:
            return json.load(response)

    @staticmethod
    def result(n):
        return {'status': 'ok', 'score': n, 'avg_toffoli': n, 'peak_qubits': 1}

    def test_three_overlap_fourth_waits_and_out_of_order_results_match_callers(self):
        entered = {n: threading.Event() for n in range(1, 5)}
        release = {n: threading.Event() for n in range(1, 5)}
        identities, paths = set(), set()
        guard = threading.Lock()
        active = peak = 0

        def score(module, *, workdir, identity):
            nonlocal active, peak
            self.assertEqual(module.stat().st_mode & 0o777, 0o700)
            n = int((module / 'mod.rs').read_text())
            with guard:
                identities.add(identity)
                paths.add(workdir)
                active += 1
                peak = max(peak, active)
            entered[n].set()
            if not release[n].wait(5):
                raise RuntimeError('test release timed out')
            with guard:
                active -= 1
            return self.result(n)

        with patch.object(self.grade, 'score_candidate', side_effect=score), ThreadPoolExecutor(4) as pool:
            futures = {n: pool.submit(self.post, candidate(n)) for n in (1, 2, 3)}
            try:
                self.assertTrue(all(entered[n].wait(3) for n in (1, 2, 3)))
                futures[4] = pool.submit(self.post, candidate(4))
                self.assertFalse(entered[4].wait(.15))
                self.assertEqual(self.status()['submissions_used'], 3)  # status never waits on grading
                release[2].set()
                self.assertEqual(futures[2].result(3)[1]['score'], 2)
                self.assertTrue(entered[4].wait(3))
            finally:
                for event in release.values():
                    event.set()
            results = {n: f.result(3) for n, f in futures.items()}
        self.assertEqual(peak, 3)
        self.assertEqual(len(identities), 4)
        self.assertEqual(len(paths), 4)
        self.assertTrue(all(not p.exists() for p in paths))
        self.assertEqual(len({body['evaluation_id'] for _, body in results.values()}), 4)
        for n, (status, body) in results.items():
            self.assertEqual((status, body['score']), (200, n))
            self.assertEqual(body['source_sha256'], hashlib.sha256(candidate(n)).hexdigest())
            saved = json.loads((self.server_module.USAGE_DIR / 'passing-candidates' /
                                (body['candidate_sha256'] + '.json')).read_text())
            self.assertEqual(saved['files'], {'mod.rs': str(n)})
            event = next(data for identity, data in self.records if identity == body['evaluation_id'])
            self.assertEqual((event['score'], event['candidate_sha256']), (n, body['candidate_sha256']))
        self.assertEqual(self.status()['best_score'], 1)

    def test_shared_budget_is_atomic_and_bad_archive_consumes_no_attempt(self):
        self.server_module.MAX_SUBMISSIONS = 2
        self.assertEqual(self.post(b'not a tar')[0], 400)
        self.assertEqual(self.status()['submissions_used'], 0)
        with patch.object(self.grade, 'score_candidate', side_effect=lambda *a, **k: self.result(9)), ThreadPoolExecutor(8) as pool:
            results = list(pool.map(lambda n: self.post(candidate(n)), range(8)))
        self.assertEqual(sum(status == 200 for status, _ in results), 2)
        self.assertEqual(sum(status == 429 for status, _ in results), 6)
        self.assertEqual(self.status()['submissions_used'], 2)

    def test_failed_grading_releases_slot_and_ids_are_never_reused(self):
        self.server_module._slots = threading.BoundedSemaphore(1)
        with patch.object(self.grade, 'score_candidate', side_effect=[RuntimeError('private'), self.result(7)]):
            status, failed = self.post(candidate(1))
            self.assertEqual(status, 500)
            self.assertNotIn('private', json.dumps(failed))
            status, passed = self.post(candidate(7))
        self.assertEqual((status, passed['score']), (200, 7))
        self.assertEqual([r[0] for r in self.records], ['evaluation:1', 'evaluation:2'])
        self.assertEqual(self.status()['submissions_used'], 2)

    def test_resource_guard_requires_capacity_for_all_slots(self):
        with patch.object(Path, 'exists', return_value=True):
            for memory in ('max', '100', str(3 * self.grade.MEMORY_LIMIT)):
                with self.subTest(memory=memory), patch.object(Path, 'read_text', return_value=memory):
                    with self.assertRaises(ValueError):
                        self.server_module.validate_parallel_resources()
            with patch.object(Path, 'read_text', return_value=str(3 * self.grade.MEMORY_LIMIT + 512 * 1024**2)):
                self.server_module.validate_parallel_resources()
        self.server_module.MAX_PARALLEL_EVALUATIONS = 1
        with patch.object(Path, 'read_text', side_effect=AssertionError('single-slot behavior changed')):
            self.server_module.validate_parallel_resources()

    def test_invalid_parallel_configuration_rejected(self):
        for count in ('0', '4', 'bad'):
            with self.subTest(count=count), patch.dict(os.environ, MAX_PARALLEL_EVALUATIONS=count):
                with self.assertRaises(ValueError):
                    load('serve')


@unittest.skipUnless(os.environ.get('OPENRSI_ECDSA_PROCESS_TEST') == '1' and os.geteuid() == 0,
                     'Run in an isolated root Docker container; never on the host.')
class ProcessIsolationTests(unittest.TestCase):
    def setUp(self):
        self.grade = load('grade')
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.root.chmod(0o711)
        self.evaluator = self.root / 'evaluator'
        self.evaluator.mkdir(mode=0o700)
        (self.evaluator / 'src').mkdir()
        self.grade.EVALUATOR_ROOT = self.evaluator
        self.grade.MEMORY_LIMIT = 512 * 1024**2
        self.grade.BUILD_TIMEOUT = self.grade.RUN_TIMEOUT = 5
        self.enterContext(patch.dict(os.environ, PROBE_ROOT=str(self.root)))

    def prepare(self, n):
        parent = self.root / str(n)
        parent.mkdir(mode=0o711)
        candidate = parent / 'candidate'
        candidate.mkdir(mode=0o700)
        (candidate / 'mod.rs').write_text(str(n))
        return candidate, parent / 'build'

    def test_real_compilers_have_separate_users_workspaces_and_descendant_cleanup(self):
        import time
        script = '''python3 - <<'INNER'
from pathlib import Path
import json,os,subprocess,time
n=int(Path('src/point_add/mod.rs').read_text())
root=Path(os.environ['PROBE_ROOT'])
Path('ready').write_text(str(os.getuid()))
while not (root/'go').exists():time.sleep(.01)
for other in (1,2,3):
 if other==n:continue
 try:
  (root/str(other)/'build'/'src/point_add/mod.rs').read_text()
 except PermissionError:pass
 else:raise RuntimeError('cross-request read allowed')
 try:
  (root/str(other)/'build'/'intrusion').write_text('bad')
 except PermissionError:pass
 else:raise RuntimeError('cross-request write allowed')
child=subprocess.Popen(['sleep','60'],start_new_session=True,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
Path('child.pid').write_text(str(child.pid))
Path('score.json').write_text(json.dumps({'score':n,'metrics':{'toffoli':n,'qubits':1}}))
INNER
'''
        (self.evaluator / 'benchmark.sh').write_text(script)
        prepared = {n: self.prepare(n) for n in (1, 2, 3)}
        with ThreadPoolExecutor(3) as pool:
            futures = {n: pool.submit(self.grade.score_candidate, candidate, build,
                                       identity=(20000+n, 20000+n))
                       for n, (candidate, build) in prepared.items()}
            try:
                deadline = time.monotonic() + 5
                while not all((build / 'ready').exists() for _, build in prepared.values()):
                    if time.monotonic() >= deadline:
                        self.fail('Three real benchmark processes did not overlap')
                    time.sleep(.01)
                self.assertEqual({(build / 'ready').read_text() for _, build in prepared.values()},
                                 {'20001', '20002', '20003'})
            finally:
                (self.root / 'go').touch()
            for n, future in futures.items():
                result = future.result(5)
                self.assertEqual((result['status'], result['score']), ('ok', n), result)
        for _, build in prepared.values():
            pid = (build / 'child.pid').read_text()
            status = Path('/proc') / pid / 'status'
            if status.exists():
                self.assertIn('State:\tZ', status.read_text())

    def test_timeout_kills_detached_descendants_and_returns_timeout(self):
        import time
        (self.evaluator / 'benchmark.sh').write_text('''python3 - <<'INNER'
from pathlib import Path
import subprocess,time
child=subprocess.Popen(['sleep','60'],start_new_session=True,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
Path('child.pid').write_text(str(child.pid))
time.sleep(60)
INNER
''')
        candidate, build = self.prepare(4)
        self.grade.BUILD_TIMEOUT = self.grade.RUN_TIMEOUT = .5
        started = time.monotonic()
        result = self.grade.score_candidate(candidate, build, identity=(20004, 20004))
        self.assertEqual(result['status'], 'timeout')
        self.assertLess(time.monotonic() - started, 5)
        pid = (build / 'child.pid').read_text()
        status = Path('/proc') / pid / 'status'
        if status.exists():
            self.assertIn('State:\tZ', status.read_text())


if __name__ == '__main__':
    unittest.main()
