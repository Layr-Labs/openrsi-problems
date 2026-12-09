"""Real HTTP concurrency for stateless ECDSA scoring; no model calls or Rust build."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import sys
import tarfile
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


def candidate(number, *, filename='mod.rs', raw_bytes=None):
    data = io.BytesIO()
    content = str(number).encode('utf-8') if raw_bytes is None else raw_bytes
    with tarfile.open(fileobj=data, mode='w') as archive:
        info = tarfile.TarInfo(filename)
        info.size = len(content)
        archive.addfile(info, io.BytesIO(content))
    return data.getvalue()


def archive_from_files(files):
    data = io.BytesIO()
    with tarfile.open(fileobj=data, mode='w') as archive:
        for name, text in files.items():
            encoded = text.encode('utf-8')
            info = tarfile.TarInfo(name)
            info.size = len(encoded)
            archive.addfile(info, io.BytesIO(encoded))
    return data.getvalue()


def expected_candidate_digest(files):
    digest = hashlib.sha256()
    for name, text in sorted(files.items()):
        digest.update(name.encode('utf-8') + b'\0' + text.encode('utf-8') + b'\0')
    return digest.hexdigest()


class ParallelHTTPTests(unittest.TestCase):
    def setUp(self):
        self.grade = load('grade')
        self.enterContext(patch.dict(sys.modules, grade=self.grade))
        self.enterContext(patch.dict(os.environ, MAX_PARALLEL_EVALUATIONS='3'))
        self.server_module = load('serve')
        self.server = self.server_module.ThreadingHTTPServer(('127.0.0.1', 0), self.server_module.Handler)
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)
        self.thread.start()
        self.addCleanup(self.close)
        self.url = 'http://127.0.0.1:' + str(self.server.server_port)

    def close(self):
        self.server.shutdown()
        self.server.server_close()
        self.thread.join()

    def get(self, path):
        request = urllib.request.Request(self.url + path, method='GET')
        try:
            response = urllib.request.urlopen(request, timeout=2)
        except urllib.error.HTTPError as error:
            response = error
        with response:
            return response.status, json.load(response)

    def post(self, data):
        request = urllib.request.Request(self.url + '/score', data=data, method='POST')
        try:
            response = urllib.request.urlopen(request, timeout=10)
        except urllib.error.HTTPError as error:
            response = error
        with response:
            return response.status, json.load(response)

    @staticmethod
    def result(n):
        return {'status': 'ok', 'score': n, 'avg_toffoli': n, 'peak_qubits': 1}

    def test_stateless_surface_exposes_healthz_only_and_holds_no_usage_state(self):
        self.assertEqual(self.server_module.SIDECAR_CONTRACT, 'stateless-evaluator-v1')
        self.assertEqual(
            self.get('/healthz'),
            (200, {'status': 'ok', 'contract': 'stateless-evaluator-v1'}),
        )
        self.assertEqual(self.get('/status')[0], 404)
        for forbidden in ('USAGE_DIR', 'MAX_SUBMISSIONS', '_emit_usage_event', '_best_score'):
            self.assertFalse(hasattr(self.server_module, forbidden), forbidden)

    def test_multifile_nested_layout_uses_posix_string_ordering(self):
        # Path sorting orders ('arithmetic', 'mul.rs') before ('arithmetic.rs',),
        # whereas canonical POSIX string sorting orders 'arithmetic.rs' ('.' == 46)
        # before 'arithmetic/mul.rs' ('/' == 47).
        files = {
            'arithmetic/mul.rs': 'pub fn mul() {}\n',
            'arithmetic.rs': 'pub mod mul;\n',
            'mod.rs': 'mod arithmetic;\npub fn build() {}\n',
        }
        expected_digest = expected_candidate_digest(files)
        with patch.object(self.grade, 'score_candidate', return_value=self.result(12)):
            status, body = self.post(archive_from_files(files))
        self.assertEqual(status, 200)
        self.assertEqual(body['candidate_sha256'], expected_digest)
        self.assertEqual(
            body['retained_candidate'],
            {
                'schema_version': 1,
                'candidate_sha256': expected_digest,
                'files': files,
            },
        )
        self.assertEqual(
            list(body['retained_candidate']['files'].keys()),
            ['arithmetic.rs', 'arithmetic/mul.rs', 'mod.rs'],
        )

    def test_large_unicode_source_stays_compact_utf8_and_round_trips(self):
        # ~6 MiB of 3-byte UTF-8 comments would expand to ~12-18 MiB if ASCII-escaped.
        comment_line = '// ' + ('数' * 1000) + '\n'
        large_source = (comment_line * 2000) + 'pub fn build() {}\n'
        self.assertLess(len(large_source.encode('utf-8')), 8 * 1024 * 1024)
        files = {'mod.rs': large_source}
        expected_digest = expected_candidate_digest(files)
        with patch.object(self.grade, 'score_candidate', return_value=self.result(5)):
            request = urllib.request.Request(
                self.url + '/score', data=archive_from_files(files), method='POST'
            )
            with urllib.request.urlopen(request, timeout=15) as response:
                raw_response = response.read()
                self.assertEqual(response.status, 200)
        # Compact UTF-8 serialization stays ~6 MiB rather than blowing past 16 MiB.
        self.assertLess(len(raw_response), 8 * 1024 * 1024)
        body = json.loads(raw_response.decode('utf-8'))
        self.assertEqual(body['candidate_sha256'], expected_digest)
        self.assertEqual(body['retained_candidate']['files']['mod.rs'], large_source)

    def test_three_overlap_fourth_waits_and_out_of_order_results_include_retained_candidate(self):
        entered = {n: threading.Event() for n in range(1, 5)}
        release = {n: threading.Event() for n in range(1, 5)}
        identities, paths = set(), set()
        guard = threading.Lock()
        active = peak = 0

        def score(module, *, workdir, identity, cargo_jobs=None):
            nonlocal active, peak
            self.assertEqual(module.stat().st_mode & 0o777, 0o700)
            self.assertIsInstance(cargo_jobs, int)
            self.assertGreaterEqual(cargo_jobs, 1)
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
                self.assertEqual(
                    self.get('/healthz'),
                    (200, {'status': 'ok', 'contract': 'stateless-evaluator-v1'}),
                )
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
        for n, (status, body) in results.items():
            self.assertEqual((status, body['score']), (200, n))
            self.assertEqual(body['metrics'], {'avg_toffoli': n, 'peak_qubits': 1})
            self.assertEqual(body['source_sha256'], hashlib.sha256(candidate(n)).hexdigest())
            expected_files = {'mod.rs': str(n)}
            expected_digest = expected_candidate_digest(expected_files)
            self.assertEqual(body['candidate_sha256'], expected_digest)
            self.assertEqual(
                body['retained_candidate'],
                {
                    'schema_version': 1,
                    'candidate_sha256': expected_digest,
                    'files': expected_files,
                },
            )

    def test_malformed_archive_rejected_before_slot_and_non_rust_screen_rejected(self):
        with patch.object(self.grade, 'score_candidate', side_effect=AssertionError('must not grade')) as mocked:
            self.assertEqual(self.post(b'not a tar')[0], 400)
            status, body = self.post(candidate(1, filename='NOTES.md'))
            self.assertEqual(status, 200)
            self.assertEqual(body['status'], 'screen_rejected')
            self.assertNotIn('retained_candidate', body)
            self.assertEqual(body['screening_findings'], [{'path': 'NOTES.md', 'rule': 'candidate-not-rust', 'line': 1}])
            self.assertIn('Only UTF-8 .rs files', body['detail'])
            self.assertEqual(mocked.call_count, 0)

    def test_failed_grading_releases_slot_and_uids_remain_distinct(self):
        self.server_module._slots = threading.BoundedSemaphore(1)
        seen_uids = []

        def score_side_effect(module, *, workdir, identity, cargo_jobs=None):
            seen_uids.append(identity)
            if len(seen_uids) == 1:
                raise RuntimeError('private')
            return self.result(7)

        with patch.object(self.grade, 'score_candidate', side_effect=score_side_effect):
            status, failed = self.post(candidate(1))
            self.assertEqual(status, 500)
            self.assertNotIn('private', json.dumps(failed))
            status, passed = self.post(candidate(7))
        self.assertEqual((status, passed['score']), (200, 7))
        self.assertEqual(len(set(seen_uids)), 2)

    def test_resource_guard_requires_capacity_for_all_slots(self):
        slot_bytes = self.server_module.SLOT_MEMORY_BYTES
        self.assertEqual(slot_bytes, 2 * 1024**3)
        with patch.object(Path, 'exists', return_value=True):
            for memory in ('max', '100', str(3 * slot_bytes)):
                with self.subTest(memory=memory), patch.object(Path, 'read_text', return_value=memory):
                    with self.assertRaises(ValueError):
                        self.server_module.validate_parallel_resources()
            # 3 slots require 6.5 GiB (fits inside existing 8 GiB evaluator container).
            with patch.object(Path, 'read_text', return_value=str(3 * slot_bytes + 512 * 1024**2)):
                self.server_module.validate_parallel_resources()
            # 8 slots require 16.5 GiB (fits on a 32 GiB VM).
            self.server_module.MAX_PARALLEL_EVALUATIONS = 8
            with patch.object(Path, 'read_text', return_value=str(8 * slot_bytes)):
                with self.assertRaises(ValueError):
                    self.server_module.validate_parallel_resources()
            with patch.object(Path, 'read_text', return_value=str(8 * slot_bytes + 512 * 1024**2)):
                self.server_module.validate_parallel_resources()
        self.server_module.MAX_PARALLEL_EVALUATIONS = 1
        with patch.object(Path, 'read_text', side_effect=AssertionError('single-slot behavior changed')):
            self.server_module.validate_parallel_resources()

    def test_invalid_parallel_configuration_rejected(self):
        for count in ('0', '17', 'bad'):
            with self.subTest(count=count), patch.dict(os.environ, MAX_PARALLEL_EVALUATIONS=count):
                with self.assertRaises(ValueError):
                    load('serve')


if __name__ == '__main__':
    unittest.main()
