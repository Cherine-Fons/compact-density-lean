"""Restore the official transitive cache for the companion's direct Mathlib imports."""
import os
from pathlib import Path
import re
import shutil
import subprocess

root = Path(__file__).resolve().parents[1]
packages = root / '.lake/packages'
mathlib = packages / 'mathlib'
env = os.environ.copy()
if not shutil.which('lean', path=env.get('PATH')):
    raise SystemExit('Put the pinned Lean 4.34.1 bin directory on PATH first')
subprocess.run(['lake', 'build', 'cache'], cwd=root, env=env, check=True)
env['LEAN_SRC_PATH'] = subprocess.check_output(
    ['lake', 'env', 'printenv', 'LEAN_SRC_PATH'], cwd=root, env=env, text=True).strip()

# The official utility hashes Mathlib's own manifest. In that directory it writes
# dependency outputs beneath .lake/packages, which must lead to our pinned sources.
nested = mathlib / '.lake/packages'
nested.mkdir(parents=True, exist_ok=True)
for package in packages.iterdir():
    link = nested / package.name
    if package.is_dir() and package != mathlib and not link.exists():
        link.symlink_to(os.path.relpath(package, nested), target_is_directory=True)

imports = set()
for directory in ('Paper2Math', 'OAI'):
    for source in (root / directory).rglob('*.lean'):
        for line in re.findall(r'^(?:(?:public|private) )?import (.+)$', source.read_text(), re.M):
            imports.update(name for name in line.split() if name == 'Mathlib' or name.startswith('Mathlib.'))
if not imports:
    raise RuntimeError('Could not identify direct Mathlib imports in the companion sources')
print(f'Restoring the transitive closure of {len(imports)} Mathlib imports.', flush=True)
subprocess.run([str(mathlib / '.lake/build/bin/cache'), 'get', *sorted(imports)],
               cwd=mathlib, env=env, check=True)

# Older restores may have independent nested directories instead of package links.
for package in nested.iterdir():
    source = package / '.lake/build'
    target = packages / package.name / '.lake/build'
    if source.is_dir() and source.resolve() != target.resolve():
        shutil.copytree(source, target, dirs_exist_ok=True)
for name in sorted(imports):
    artifact = mathlib / '.lake/build/lib/lean' / Path(*name.split('.')).with_suffix('.olean')
    if not artifact.is_file():
        raise RuntimeError(f'Pinned cache is missing {name}')
print('PINNED_MATHLIB_CACHE_READY')
