#!/usr/bin/env python3
"""Restore exact third-party sources/toolchain; never alter checked proof sources.

Downloads immutable archives, verifies the retained SHA-256 before extracting,
then obtains the official content-addressed Mathlib cache. On macOS Elan
installs the platform-specific compiler and its pinned version and commit are checked.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import hashlib, json, os, shutil, subprocess, tarfile, tempfile, urllib.request, platform
from pinned_toolchain import checked_lean_bin

ROOT = Path(__file__).resolve().parents[1]
TOOLCHAINS = ROOT.parent / 'toolchains'
LEAN = TOOLCHAINS / 'lean-4.34.1-linux'
EVIDENCE = ROOT / 'evidence'


def download_checked(url, expected, target):
    h = hashlib.sha256()
    with urllib.request.urlopen(url, timeout=120) as response, target.open('wb') as out:
        while block := response.read(8 * 1024 * 1024):
            h.update(block); out.write(block)
    if h.hexdigest() != expected:
        target.unlink(missing_ok=True)
        raise RuntimeError(f'Archive SHA-256 mismatch: {target.name}')


def restore_toolchain():
    if (LEAN / 'bin/lean').exists():
        actual = subprocess.check_output([str(LEAN/'bin/lean'),'--version'], text=True)
        if '4.34.1' not in actual or '5045d0056413266e57c625dcd7c365b10e377c52' not in actual:
            raise RuntimeError('Existing foundation compiler is not the pinned version')
        return
    TOOLCHAINS.mkdir(parents=True, exist_ok=True)
    r = json.loads((EVIDENCE/'toolchain_receipt.json').read_text())
    with tempfile.TemporaryDirectory(dir=TOOLCHAINS) as tmp:
        archive = Path(tmp) / 'lean-4.34.1-linux.tar.zst'
        download_checked(r['archive_url'], r['archive_sha256'], archive)
        subprocess.run(['tar','--zstd','-xf',str(archive),'-C',str(TOOLCHAINS)],check=True)


def restore_dependency(row):
    destination = ROOT / '.lake/packages' / row['name']
    marker = destination / '.paper2-archive-sha256'
    if marker.exists() and marker.read_text().strip() == row['archive_sha256']:
        return row['name']
    destination.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        archive = Path(tmp) / (row['name']+'.tar.gz')
        download_checked(row['url'], row['archive_sha256'], archive)
        with tarfile.open(archive, 'r:gz') as source:
            for member in source.getmembers():
                parts = member.name.split('/',1)
                if len(parts) != 2 or not parts[1]: continue
                member.name = parts[1]
                source.extract(member, destination, filter='data')
    marker.write_text(row['archive_sha256']+'\n')
    return row['name']


def main():
    if platform.system() == "Darwin":
        subprocess.run(["elan", "toolchain", "install", (ROOT / "lean-toolchain").read_text().strip()], cwd=ROOT, check=True)
    elif platform.system() == "Linux" and platform.machine() in ("x86_64", "AMD64"):
        restore_toolchain()
    else:
        raise RuntimeError("Unsupported platform")
    compiler_bin = checked_lean_bin()
    rows = json.loads((EVIDENCE/'dependency_source_manifest.json').read_text())
    with ThreadPoolExecutor(max_workers=4) as pool:
        for name in pool.map(restore_dependency, rows): print('Verified dependency:',name,flush=True)
    env = os.environ.copy(); env['PATH']=str(compiler_bin)+os.pathsep+env.get('PATH','')
    subprocess.run(['python3','scripts/fetch_cache.py'],cwd=ROOT,env=env,check=True)
    subprocess.run(['lake','build'],cwd=ROOT.parent/'compatibility0934',env=env,check=True)
    print('Pinned dependencies and exact prior-source compatibility build ready.',flush=True)

if __name__ == '__main__': main()
