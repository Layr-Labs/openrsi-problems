"""Run only inside the isolated root container launched by verify/problems.py."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

if os.environ.get("OPENRSI_ECDSA_PROCESS_TEST") != "1" or os.geteuid() != 0:
    raise SystemExit("Use the isolated Docker phase of make verify; do not run on the host.")

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tests"))
from test_ecdsa_parallel_evaluation import load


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
