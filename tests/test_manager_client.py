import importlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "script"))
client = importlib.import_module("manager_client")


class ManagerClientTests(unittest.TestCase):
    def test_relocation_handoff_retains_project_and_previous_path(self):
        import draft_handoff
        import problem
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            source = root / "beta" / "example"
            source.mkdir(parents=True)
            target = root / "handoff.json"
            old = root / "problems" / "example"
            draft_handoff.save(problem, source, target, "a" * 32, relocate_from=old)
            body = json.loads(target.read_text())
            self.assertEqual(body["project_id"], "a" * 32)
            self.assertEqual(body["path"], str(source.resolve()))
            self.assertEqual(body["relocate_from"], str(old.resolve()))
            with self.assertRaisesRegex(ValueError, "project ID"):
                draft_handoff.save(problem, source, target, relocate_from=old)

    def test_local_access_page_authenticates_api_without_browser_or_printing_token(self):
        token = "test-private-token-0123456789"
        requests = []

        class Opener:
            def open(self, request, timeout):
                requests.append(request)
                if request.full_url.endswith("/"):
                    return io.BytesIO(f'<meta name="dashboard-token" content="{token}">'.encode())
                return io.BytesIO(json.dumps({"project_id": "a" * 32}).encode())

        with patch.object(client.urllib.request, "build_opener", return_value=Opener()):
            result = client.Manager("http://127.0.0.1:8000").register(Path("/a/problem"))
        self.assertEqual(result["project_id"], "a" * 32)
        self.assertEqual(requests[1].get_header("Authorization"), "Bearer " + token)
        self.assertNotIn(token, requests[1].data.decode())

    def test_nonlocal_origins_and_redirects_rejected(self):
        for url in ("https://example.com", "http://127.0.0.1:8000/path", "http://user@127.0.0.1:8000",
                    "http://127.0.0.1:8000#x", "http://localhost:8000"):
            with self.subTest(url=url), self.assertRaises(ValueError):
                client.Manager(url)
        with self.assertRaises(ValueError):
            client.NoRedirect().redirect_request(None, None, 302, None, None, "https://example.com")


if __name__ == "__main__":
    unittest.main()
