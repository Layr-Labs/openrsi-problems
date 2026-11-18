"""Exercise the real publisher/signatures/archive reader; Docker export is a fixture."""
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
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

    def run_cli(self,*args,success=True):
        result=subprocess.run([sys.executable,str(ROOT/'script/publish-problem.py'),*map(str,args)],
            env={**os.environ,'PATH':str(self.root/'bin')+os.pathsep+os.environ['PATH']},capture_output=True,text=True)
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
