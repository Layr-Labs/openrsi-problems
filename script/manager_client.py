"""Loopback manager API, usable by terminal agents without browser access."""
import html.parser
import json
import os
from pathlib import Path
import urllib.request
from urllib.parse import urlsplit


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        raise ValueError("Manager requests must not redirect.")


class TokenPage(html.parser.HTMLParser):
    token = None

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == "meta" and attrs.get("name") == "dashboard-token":
            self.token = attrs.get("content")


class Manager:
    def __init__(self, origin, token_file=None):
        url = urlsplit(origin)
        if (url.scheme != "http" or url.hostname != "127.0.0.1" or not url.port
                or url.username or url.password or url.path not in ("", "/") or url.query or url.fragment):
            raise ValueError("Use the manager's loopback URL: http://127.0.0.1:PORT.")
        self.origin = origin.rstrip("/")
        self.opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        token_file = token_file or os.environ.get("OPENRSI_MANAGER_TOKEN_FILE")
        if token_file:
            self.token = Path(token_file).read_text().strip()
        else:
            # The manager intentionally serves this token to local browser clients.
            # Read the same local entry page in memory; never print or persist the token.
            page = TokenPage()
            page.feed(self.raw("/", limit=4 * 1024**2).decode())
            self.token = page.token
        if not isinstance(self.token, str) or not 16 <= len(self.token) <= 256:
            raise ValueError("Manager access token unavailable. Use --token-file STATE/api-token.")

    def raw(self, path, body=None, limit=4 * 1024**2):
        headers = {}
        if getattr(self, "token", None):
            headers["Authorization"] = "Bearer " + self.token
        data = None
        if body is not None:
            data = json.dumps(body, allow_nan=False).encode()
            headers["Content-Type"] = "application/json"
        request = urllib.request.Request(self.origin + path, data=data, headers=headers)
        try:
            with self.opener.open(request, timeout=20) as response:
                raw = response.read(limit + 1)
        except urllib.error.HTTPError as error:
            try:
                message = json.loads(error.read(8192)).get("error")
            except (ValueError, AttributeError):
                message = None
            raise ValueError(f"Manager HTTP {error.code}: {message or 'request rejected'}") from None
        if len(raw) > limit:
            raise ValueError("Manager response is too large.")
        return raw

    def request(self, path, body=None):
        return json.loads(self.raw(path, body))

    def register(self, folder, project_id=None, relocate_from=None):
        body = {"path": str(folder)}
        if project_id:
            body["project_id"] = project_id
        if relocate_from is not None:
            body["relocate_from"] = str(relocate_from)
        return self.request("/api/problem-projects", body)
