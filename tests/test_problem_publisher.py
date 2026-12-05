"""Exercise the real publisher/signatures/archive reader; Docker export is a fixture."""
import base64
import errno
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import unittest

ROOT=Path(__file__).resolve().parents[1]

@unittest.skipUnless(importlib.util.find_spec('cryptography'),'Install the publisher extra')
class PublisherTests(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(); self.addCleanup(self.temp.cleanup)
        self.root=Path(self.temp.name)
        self.key=self.root/'private/key'; self.source=self.root/'source.json'; self.store=self.root/'store'
        self.run_cli('init','--key',self.key,'--source',self.source,'--url','https://dev.example/problems/catalog.json')
        self.content=self.root/'content'; (self.content/'problem').mkdir(parents=True)
        (self.content/'problem/description.md').write_text('Test problem')
        self.definition=self.root/'definition.json'
        self.definition.write_bytes((ROOT/'problems/ecdsa.fail/definition.json').read_bytes())
        self.record=self.root/'source.json.revisions'
        self.record.write_text(json.dumps({
            'problems_commit':'1'*40, 'evaluator_commit':'2'*40, 'dungeness_commit':'3'*40}))
        self.bin=self.root/'bin'; self.bin.mkdir()
        docker=self.bin/'docker'
        docker.write_text('#!'+sys.executable+'\n'+'import hashlib,io,json,sys,tarfile\nif sys.argv[2]=="inspect":\n print(json.dumps([{"Id":"sha256:"+"a"*64,"Os":"linux","Architecture":"arm64"}]))\nelse:\n config=json.dumps({"os":"linux","architecture":"arm64"}).encode()\n name="blobs/sha256/"+hashlib.sha256(config).hexdigest()\n manifest=json.dumps([{"Config":name,"RepoTags":None,"Layers":[]}]).encode()\n with tarfile.open(fileobj=sys.stdout.buffer,mode="w|") as archive:\n  for filename,raw in [("manifest.json",manifest),(name,config)]:\n   entry=tarfile.TarInfo(filename);entry.size=len(raw);archive.addfile(entry,io.BytesIO(raw))\n')
        docker.chmod(0o755)

    def run_cli(self,*args,success=True,script='script/publish-problem.py'):
        # Its own session: a command that waits on a FIFO is killed here together with the publisher it started.
        process = subprocess.Popen([sys.executable, str(ROOT / script), *map(str, args)], start_new_session=True,
                                   env={**os.environ, 'PATH': str(self.root / 'bin') + os.pathsep + os.environ['PATH']},
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        try:
            stdout, stderr = process.communicate(timeout=60)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.communicate()
            raise
        result = subprocess.CompletedProcess(process.args, process.returncode, stdout, stderr)
        if success: self.assertEqual(result.returncode,0,result.stderr)
        else: self.assertNotEqual(result.returncode,0)
        return result

    def release(self,success=True):
        return self.run_cli('release','--key',self.key,'--source-record',self.record,'--definition',self.definition,
            '--content',self.content,'--store',self.store,'--image','fixture:arm64',success=success)

    def test_signed_release_roundtrip_new_release_and_immutable_identity(self):
        self.release()
        catalog=json.loads((self.store/'catalog.json').read_bytes()); first=catalog['packages'][0]
        manifest=json.loads(base64.b64decode(first['document']))
        self.assertEqual(manifest['evaluator']['research'], ['python3', '/opt/problem/serve.py'])
        config=json.dumps({'os':'linux','architecture':'arm64'}).encode()
        self.assertEqual(manifest['evaluator']['image'],'sha256:'+hashlib.sha256(config).hexdigest())
        archive=self.store/(manifest['archive']['sha256']+'.tar')
        old=archive.read_bytes()
        self.run_cli('verify','--store',self.store,'--source',self.source)
        self.release(success=False)
        self.assertEqual(json.loads((self.store/'catalog.json').read_bytes()),catalog)
        definition=json.loads(self.definition.read_bytes()); definition['release']='next-test'; self.definition.write_text(json.dumps(definition))
        self.release()
        self.assertEqual(archive.read_bytes(),old)
        self.assertEqual(json.loads((self.store/'catalog.json').read_bytes())['packages'][0],first)
        self.run_cli('verify','--store',self.store,'--source',self.source)
        self.assertEqual(self.key.stat().st_mode & 0o777,0o600)
        self.assertNotIn(self.key.read_bytes(),old)

    def test_tampered_archive_and_signature_rejected(self):
        self.release(); catalog=json.loads((self.store/'catalog.json').read_bytes())
        manifest=json.loads(base64.b64decode(catalog['packages'][0]['document']))
        archive=self.store/(manifest['archive']['sha256']+'.tar'); archive.write_bytes(archive.read_bytes()+b'bad')
        self.run_cli('verify','--store',self.store,'--source',self.source,success=False)
        catalog['packages'][0]['signature']='ff'*64; (self.store/'catalog.json').write_text(json.dumps(catalog))
        self.release(success=False)

    def test_private_key_links_and_unsafe_content_rejected(self):
        self.key.chmod(0o644); self.release(success=False); self.key.chmod(0o600)
        (self.content/'problem/unsafe').symlink_to(self.key)
        self.release(success=False)
        self.assertFalse((self.store/'catalog.json').exists())
        (self.content/'problem/unsafe').unlink()
        self.record.write_text('{"token":"not-a-commit"}'); self.release(success=False)

    def test_upstream_files_match_recorded_pin(self):
        root=ROOT/'tools/problem-publisher'; manifest=json.loads((root/'UPSTREAM.json').read_bytes())
        self.assertEqual(manifest['commit'],'8bb96269867588b7ab7c4f7cccf0401b02a99f27')
        for path,digest in manifest['files'].items():
            self.assertEqual(hashlib.sha256((root/path).read_bytes()).hexdigest(),digest)
        for path, upstream in manifest['local_changes'].items():
            self.assertNotEqual(manifest['files'][path], upstream)

    def catalog(self):
        return json.loads((self.store / 'catalog.json').read_bytes())

    def set_release(self, release):
        definition = json.loads(self.definition.read_bytes())
        definition['release'] = release
        self.definition.write_text(json.dumps(definition))

    def test_retired_release_returns_only_with_the_same_bytes(self):
        released = self.release().stdout.splitlines()
        first = self.catalog()
        document = base64.b64decode(first['packages'][0]['document'])
        manifest = json.loads(document)
        identity = {'id': manifest['id'], 'release': manifest['release']}
        archives = [manifest['archive']['sha256'] + '.tar']
        self.assertEqual(json.loads(released[-1])['problem_sha256'], hashlib.sha256(document).hexdigest())
        history = self.store / 'history.json'
        self.assertEqual(json.loads(history.read_bytes()), first)
        retire = ('retire', '--store', self.store, '--source', self.source,
                  '--id', manifest['id'], '--release', manifest['release'])
        self.assertEqual(json.loads(self.run_cli(*retire).stdout),
                         {**identity, 'package_sha256': manifest['archive']['sha256']})
        self.assertEqual(self.catalog(), {'version': 1, 'packages': []})
        self.assertEqual(json.loads(history.read_bytes()), first)
        self.assertIn('Release is not in the catalog.', self.run_cli(*retire, success=False).stderr)
        description = self.content / 'problem/description.md'
        description.write_text('Changed problem')
        refused = self.release(success=False)
        self.assertIn('Release was already published with different contents', refused.stderr)
        self.assertEqual(self.catalog(), {'version': 1, 'packages': []})
        self.assertEqual(sorted(path.name for path in self.store.glob('*.tar')), archives)
        self.assertFalse(any(path.is_dir() for path in self.store.iterdir()))
        description.write_text('Test problem')
        self.release()
        self.assertEqual(self.catalog(), first)
        description.write_text('Changed problem')
        self.set_release('next-test')
        self.release()
        self.assertEqual(self.catalog()['packages'][0], first['packages'][0])
        self.assertEqual(len(self.catalog()['packages']), 2)
        self.run_cli('verify', '--store', self.store, '--source', self.source)

    def test_publisher_holds_the_store_lock_itself(self):
        docker = self.bin / 'docker'
        shebang, body = docker.read_text().split('\n', 1)
        docker.write_text(f'''{shebang}
import fcntl, sys
if sys.argv[2] == "save":
    with open({str(self.store / ".publish.lock")!r}, "a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            pass
        else:
            sys.exit("The store lock was free during the image export.")
{body}''')
        self.release()
        self.set_release('direct-test')
        self.run_cli('release', '--key', self.key, '--definition', self.definition, '--content', self.content,
                     '--store', self.store, '--image', 'fixture:arm64',
                     script='tools/problem-publisher/publisher/publish.py')
        self.assertEqual(len(self.catalog()['packages']), 2)
        free = subprocess.run([str(docker), 'image', 'save', 'fixture:arm64'], capture_output=True, text=True)
        self.assertIn('The store lock was free', free.stderr)

    def test_full_catalog_is_refused(self):
        self.release()
        full = {'version': 1, 'packages': self.catalog()['packages'] * 100}
        (self.store / 'catalog.json').write_text(json.dumps(full))
        self.set_release('next-test')
        self.assertIn('App v1 catalog limit reached', self.release(success=False).stderr)
        self.assertEqual(self.catalog(), full)

    def test_unusable_catalog_is_refused(self):
        self.release()
        catalog, history = self.store / 'catalog.json', self.store / 'history.json'
        good, recorded = catalog.read_bytes(), history.read_bytes()
        elsewhere, missing = self.root / 'elsewhere.json', self.root / 'missing.json'
        elsewhere.write_bytes(good)
        stored = sorted(path.name for path in self.store.iterdir())
        self.set_release('next-test')
        invalid = 'Invalid catalog.json.'
        for name, damage, message in [
            ('link to a valid catalog', lambda: catalog.symlink_to(elsewhere), os.strerror(errno.ELOOP)),
            ('dangling link', lambda: catalog.symlink_to(missing), os.strerror(errno.ELOOP)),
            ('FIFO', lambda: os.mkfifo(catalog), 'Expected a bounded regular file.'),
            ('not an object', lambda: catalog.write_text('[]'), invalid),
            ('extra key', lambda: catalog.write_text(json.dumps({**json.loads(good), 'note': 1})), invalid),
            ('Boolean version', lambda: catalog.write_text(json.dumps({'version': True, 'packages': []})), invalid),
            ('packages not a list', lambda: catalog.write_text(json.dumps({'version': 1, 'packages': {}})), invalid),
        ]:
            with self.subTest(name):
                catalog.unlink()
                damage()
                self.assertIn(message, self.release(success=False).stderr)
                if message != invalid:  # verify shares the bounded read of a regular file, not the strict schema.
                    self.run_cli('verify', '--store', self.store, '--source', self.source, success=False)
                self.assertEqual(elsewhere.read_bytes(), good)
                self.assertFalse(missing.exists())
                self.assertEqual(history.read_bytes(), recorded)
                self.assertEqual(sorted(path.name for path in self.store.iterdir()), stored)
        catalog.unlink()
        catalog.write_bytes(good)
        self.release()
        self.assertEqual(len(self.catalog()['packages']), 2)

    def test_unusable_source_is_refused(self):
        self.release()
        first = self.catalog()
        manifest = json.loads(base64.b64decode(first['packages'][0]['document']))
        good = self.source.read_bytes()
        key = json.loads(good)['public_key']
        elsewhere, missing = self.root / 'elsewhere.json', self.root / 'missing.json'
        elsewhere.write_bytes(good)
        store = ('--store', self.store, '--source', self.source)
        commands = [('retire', *store, '--id', manifest['id'], '--release', manifest['release']), ('verify', *store)]

        def write(value):
            self.source.write_text(json.dumps(value))

        invalid = 'Source configuration has no valid public key.'
        for name, damage, message in [
            ('link to a valid source', lambda: self.source.symlink_to(elsewhere), os.strerror(errno.ELOOP)),
            ('dangling link', lambda: self.source.symlink_to(missing), os.strerror(errno.ELOOP)),
            ('FIFO', lambda: os.mkfifo(self.source), 'Expected a bounded regular file.'),
            ('oversized', lambda: self.source.write_bytes(good + b' ' * 64 * 1024), 'Expected a bounded regular file.'),
            ('not JSON', lambda: self.source.write_bytes(b'{'), 'Invalid JSON document.'),
            ('not an object', lambda: write([key]), invalid),
            ('no key', lambda: write({'url': 'https://dev.example/problems/catalog.json'}), invalid),
            ('key not a string', lambda: write({'public_key': 7}), invalid),
            ('key not hexadecimal', lambda: write({'public_key': 'g' * 64}), invalid),
            ('short key', lambda: write({'public_key': key[:-2]}), invalid),
        ]:
            with self.subTest(name):
                self.source.unlink()
                damage()
                for command in commands:
                    self.assertIn(message, self.run_cli(*command, success=False).stderr)
                self.assertEqual(self.catalog(), first)
                self.assertEqual(elsewhere.read_bytes(), good)
                self.assertFalse(missing.exists())
        self.source.unlink()
        self.source.write_bytes(good)
        for command in reversed(commands):
            self.run_cli(*command)
        self.assertEqual(self.catalog(), {'version': 1, 'packages': []})

    def test_legacy_package_and_research_package_share_catalog(self):
        definition=json.loads(self.definition.read_bytes())
        del definition['evaluator']['research']
        definition['release']='legacy-test'
        self.definition.write_text(json.dumps(definition))
        self.release()
        self.definition.write_bytes((ROOT/'problems/ecdsa.fail/definition.json').read_bytes())
        self.release()
        self.run_cli('verify','--store',self.store,'--source',self.source)
        catalog=json.loads((self.store/'catalog.json').read_bytes())
        self.assertEqual(len(catalog['packages']),2)

    def test_invalid_research_command_is_not_published(self):
        definition=json.loads(self.definition.read_bytes())
        definition['evaluator']['research']=[]
        self.definition.write_text(json.dumps(definition))
        self.release(success=False)
        self.assertFalse((self.store/'catalog.json').exists())
