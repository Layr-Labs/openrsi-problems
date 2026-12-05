#!/usr/bin/env python3
"""Publish Enchantment-compatible releases from operator-reviewed inputs."""
import argparse
import json
from pathlib import Path
import stat
import re
import subprocess
import sys
import tempfile
import shutil
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = ROOT / 'tools/problem-publisher'
sys.path.insert(0, str(UPSTREAM / 'shared'))
from openrsi_contract import canonical, read_regular, strict_json
from problem_package import verify, extract
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat


def public_key(path):
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode) or info.st_mode & 0o077 or info.st_nlink != 1:
        raise ValueError('Signing key must be a private regular file (chmod 600), without links.')
    return Ed25519PrivateKey.from_private_bytes(read_regular(path, 32)).public_key().public_bytes(
        Encoding.Raw, PublicFormat.Raw).hex()


def source_key(path):
    """Return the public key from the source configuration that `init` wrote."""
    source = strict_json(read_regular(path, 64 * 1024))  # Refuses a link or a FIFO instead of following or waiting.
    if (not isinstance(source, dict) or not isinstance(source.get('public_key'), str)
            or not re.fullmatch(r'[0-9a-f]{64}', source['public_key'])):
        raise ValueError('Source configuration has no valid public key.')
    return source['public_key']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    init = sub.add_parser('init')
    for arg in ('key', 'source'): init.add_argument('--' + arg, required=True, type=Path)
    init.add_argument('--url', required=True)
    release = sub.add_parser('release')
    for arg in ('key', 'definition', 'content', 'store', 'source-record'):
        release.add_argument('--' + arg, required=True, type=Path)
    release.add_argument('--image', required=True, help='Already built and tested Linux ARM64 evaluator image')
    prepared = sub.add_parser('release-prepared', help='Sign the exact package that passed problem.py check, without rebuilding.')
    for arg in ('key', 'store', 'delivery', 'problem'):
        prepared.add_argument('--' + arg, required=True, type=Path)
    check = sub.add_parser('verify')
    retired = sub.add_parser('retire', help='Take a release out of the catalog. Its record stays in history.json.')
    for command in (check, retired):
        command.add_argument('--store', required=True, type=Path)
        command.add_argument('--source', required=True, type=Path)
    retired.add_argument('--id', required=True)
    retired.add_argument('--release', required=True)
    args = parser.parse_args()
    if args.command == 'retire':
        from release_history import retire
        print(json.dumps(retire(args.store, source_key(args.source), args.id, args.release)))
        return
    if args.command == 'release-prepared':
        import problem as author
        from problem_delivery import publish
        print(json.dumps(publish(args.delivery, args.problem, args.key, args.store, author)))
        return
    publisher = [sys.executable, str(UPSTREAM / 'publisher/publish.py')]
    if args.command == 'init':
        url = urlsplit(args.url)
        if (url.scheme != 'https' and not (url.scheme == 'http' and url.hostname == '127.0.0.1')
                or url.username or url.password or url.query or url.fragment or not url.hostname
                or not url.path.endswith('/catalog.json')):
            raise ValueError('Supply an HTTPS catalog.json URL.')
        if args.source.exists(): raise ValueError('Source configuration already exists.')
        subprocess.run([*publisher, 'init', '--key', str(args.key), '--source', str(args.source), '--url', args.url], check=True)
        return
    if args.command == 'verify':
        public = source_key(args.source)
        catalog = strict_json(read_regular(args.store / 'catalog.json', 4 * 1024**2))
        if catalog.get('version') != 1 or len(catalog['packages']) > 100: raise ValueError('Invalid catalog.')
        identities = set()
        extracted = set()
        for envelope in catalog['packages']:
            manifest = verify(envelope, public)
            identity = (manifest['id'], manifest['release'])
            if identity in identities: raise ValueError('Duplicate release.')
            identities.add(identity)
            archive = manifest['archive']
            content = (archive['sha256'], archive['bytes'])
            if content not in extracted:
                with tempfile.TemporaryDirectory() as tmp:
                    extract(args.store / (archive['sha256'] + '.tar'), Path(tmp), manifest)
                extracted.add(content)
        print(json.dumps({'verified_packages': len(identities)}))
        return
    public = public_key(args.key)
    record = strict_json(args.source_record.read_bytes())
    if (not isinstance(record, dict) or not 1 <= len(record) <= 32
            or any(not re.fullmatch(r'[a-z][a-z0-9_]{0,63}_commit', k)
                   or not isinstance(v, str) or not re.fullmatch(r'[0-9a-f]{40}', v)
                   for k, v in record.items())):
        raise ValueError('Source revisions must map component_commit names to full Git commit hashes.')
    for path in args.content.rglob('*'):
        mode = path.lstat().st_mode
        if not (stat.S_ISREG(mode) or stat.S_ISDIR(mode)):
            raise ValueError('Publisher content must contain only regular files and directories.')
    with tempfile.TemporaryDirectory() as tmp:
        content = Path(tmp) / 'content'
        shutil.copytree(args.content, content, symlinks=True)
        problem = content / 'problem'
        if problem.is_symlink() or not problem.is_dir():
            raise ValueError('Missing regular problem directory.')
        provenance = problem / 'source-revisions.json'
        if provenance.exists() or provenance.is_symlink():
            raise ValueError('Source revision file is publisher-owned.')
        provenance.write_bytes(canonical(record) + b'\n')
        # The publisher holds the store lock itself. Holding it here as well would block that process forever.
        released = subprocess.run([*publisher, 'release', '--key', str(args.key), '--definition', str(args.definition),
                                   '--content', str(content), '--store', str(args.store), '--image', args.image],
                                  check=True, stdout=subprocess.PIPE, text=True).stdout
    sys.stdout.write(released)
    print(json.dumps({'problem_sha256': json.loads(released)['problem_sha256'], 'publisher_public_key': public}))


if __name__ == '__main__':
    main()
