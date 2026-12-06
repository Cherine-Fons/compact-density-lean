#!/usr/bin/env python3
"""Compile every owned/adapted foundation module, print all types and axioms.

Official pinned Mathlib cache is an external library dependency. All eight
adapted upstream modules and every new project module are rebuilt from source.
"""
from pathlib import Path
import concurrent.futures, hashlib, json, os, re, subprocess, threading, time
from graphlib import TopologicalSorter
from datetime import datetime, timezone
from pinned_toolchain import checked_lean_bin

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'evidence/release14'; OUT.mkdir(parents=True,exist_ok=True)
# A partial or failed rerun must not retain a successful release receipt.
(OUT/'receipt.json').unlink(missing_ok=True)


def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()

def code_only(text):
    result=list(text); i=0; depth=0; line=False; string=False
    while i<len(text):
        ch=text[i]; pair=text[i:i+2]
        if line:
            if ch=='\n': line=False
            else: result[i]=' '
            i+=1
        elif depth:
            if pair=='/-': result[i:i+2]=[' ',' ']; depth+=1; i+=2
            elif pair=='-/': result[i:i+2]=[' ',' ']; depth-=1; i+=2
            else:
                if ch!='\n': result[i]=' '
                i+=1
        elif string:
            if ch=='\\' and i+1<len(text): result[i:i+2]=[' ',' ']; i+=2
            else:
                if ch=='"': string=False
                if ch!='\n': result[i]=' '
                i+=1
        elif pair=='--': result[i:i+2]=[' ',' ']; line=True; i+=2
        elif pair=='/-': result[i:i+2]=[' ',' ']; depth=1; i+=2
        elif ch=='"': result[i]=' '; string=True; i+=1
        else: i+=1
    if depth or string: raise RuntimeError('Unclosed comment/string')
    return ''.join(result)

opening=re.compile(r'^\s*(?:noncomputable\s+)?(namespace|section)\s*([^\s]*)\s*$')
ending=re.compile(r'^\s*end(?:\s+([^\s]+))?\s*$')
declaration=re.compile(r'^\s*(?:@\[[^\n]*?\]\s*)*(?:protected\s+)?(?:theorem|lemma)\s+([^\s:(\[{]+)')
forbidden=re.compile(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b|Lean\.ofReduceBool')
paths=sorted((ROOT/'OAI').rglob('*.lean'))+sorted((ROOT/'Paper2Math').glob('*.lean'))
modules={'.'.join(p.relative_to(ROOT).with_suffix('').parts):p for p in paths}
rows=[]; dependencies={}
for module,path in modules.items():
    text=code_only(path.read_text()); hit=forbidden.search(text)
    if hit: raise RuntimeError(f'Forbidden token in {path}: {hit.group()}')
    stack=[]
    for lineno,line in enumerate(text.splitlines(),1):
        start=opening.match(line); end=ending.match(line); decl=declaration.match(line)
        if start: stack.append((start[1],start[2]))
        elif end:
            if not stack: raise RuntimeError(f'Unmatched end {path}:{lineno}')
            kind,name=stack.pop()
            if end[1] and end[1]!=name: raise RuntimeError(f'Mismatched end {path}:{lineno}')
        elif decl:
            name=decl[1]
            if name.startswith('_root_.'): name=name[7:]
            else: name='.'.join([s for k,s in stack if k=='namespace']+[name])
            rows.append({'name':name,'module':module,'file':str(path.relative_to(ROOT)),'line':lineno})
    if any(k == 'namespace' or name for k,name in stack): raise RuntimeError(f'Unclosed namespace/named section: {path} {stack}')
    imported=[i for i in re.findall(r'^import\s+([^\n]+)',text,re.M) for i in i.split()]
    missing=[i for i in imported if (i.startswith('Paper2Math.') or i.startswith('OAI.')) and i not in modules]
    if missing: raise RuntimeError(f'Missing owned source imported by {module}: {missing}')
    dependencies[module]=[i for i in imported if i in modules]
if len({r['name'] for r in rows})!=len(rows): raise RuntimeError('Duplicate theorem inventory name')
order=[]; seen=set(); visiting=set()
def visit(m):
    if m in seen:return
    if m in visiting:raise RuntimeError('Import cycle')
    visiting.add(m)
    for d in dependencies[m]: visit(d)
    visiting.remove(m);seen.add(m);order.append(m)
for m in modules: visit(m)

compatibility = ROOT.parent / 'compatibility0934'
source_paths = paths + [ROOT / name for name in
    ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'Paper2Math.lean')]
source_paths += sorted((compatibility / 'Paper2').glob('*.lean'))
source_paths += [compatibility / name for name in
    ('Paper2.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain')]
source_paths += [ROOT / 'scripts' / name for name in
    ('verify_foundation.py', 'lean_direct.py', 'bootstrap_pinned.py', 'fetch_cache.py', 'pinned_toolchain.py')]
source_paths += [ROOT / 'evidence' / name for name in
    ('toolchain_receipt.json', 'dependency_source_manifest.json')]

def hashes():
    # Rediscover sources on each pass to detect additions as well as byte changes.
    current = set(source_paths)
    for directory in (ROOT/'OAI', ROOT/'Paper2Math', compatibility/'Paper2'):
        current.update(directory.rglob('*.lean'))
    return {os.path.relpath(path, ROOT): digest(path) for path in sorted(current)}

public = set(re.findall(r'^import\s+(Paper2Math\.[\w.]+)\s*$',
                        (ROOT/'Paper2Math.lean').read_text(), re.M))
exposed = set()
def imported_public(module):
    if module not in exposed:
        exposed.add(module)
        for dependency in dependencies[module]:
            imported_public(dependency)
for module in public:
    imported_public(module)
unexposed = {module for module in modules if module.startswith('Paper2Math.')} - exposed
if unexposed:
    raise RuntimeError(f'Project modules absent from the public import closure: {sorted(unexposed)}')

before = hashes()
started = datetime.now(timezone.utc).isoformat()
commands = []
result_lock = threading.Lock()

def run(label, args, cwd=ROOT, env=None):
    started_command = time.monotonic()
    proc = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    log = OUT / (label + '.log')
    log.write_text(proc.stdout)
    row = {'label': label, 'command': args, 'cwd': os.path.relpath(cwd, ROOT),
           'exit_code': proc.returncode, 'seconds': round(time.monotonic()-started_command, 3),
           'log': str(log.relative_to(ROOT)), 'log_sha256': digest(log)}
    with result_lock:
        commands.append(row)
        if proc.returncode:
            (OUT / 'failed_stage.json').write_text(json.dumps(commands, indent=2) + '\n')
    if proc.returncode:
        raise RuntimeError(f'{label} failed ({proc.returncode}):\n{proc.stdout[-12000:]}')
    return proc.stdout

runner = ['python3', 'scripts/lean_direct.py']
strict = runner + ['-DautoImplicit=false', '-DwarningAsError=true']
toolchain = json.loads((ROOT/'evidence/toolchain_receipt.json').read_text())
compiler = run('lean_version', runner + ['--version']).strip()
if f"version {toolchain['version']}," not in compiler or toolchain['lean_commit'] not in compiler:
    raise RuntimeError(f'Unexpected compiler: {compiler}')
dependencies_pinned = json.loads((ROOT/'evidence/dependency_source_manifest.json').read_text())
for dep in dependencies_pinned:
    marker = ROOT / '.lake/packages' / dep['name'] / '.paper2-archive-sha256'
    if marker.read_text().strip() != dep['archive_sha256']:
        raise RuntimeError(f"Missing archive verification for {dep['name']}")
env = os.environ.copy()
compiler_bin = checked_lean_bin()
env['PATH'] = str(compiler_bin) + os.pathsep + env.get('PATH', '')
run('compatibility_build', ['lake', 'build'], cwd=compatibility, env=env)

def compile_module(module):
    source = modules[module].relative_to(ROOT)
    output = Path('.lake/build/lib/lean') / source.with_suffix('.olean')
    (ROOT/output).parent.mkdir(parents=True, exist_ok=True)
    run(module.replace('.', '_'), strict + ['-o', str(output), str(source)])
    print('Checked:', module, flush=True)

graph = TopologicalSorter(dependencies)
graph.prepare()
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    active = {}
    while graph.is_active():
        for module in sorted(graph.get_ready()):
            active[pool.submit(compile_module, module)] = module
        finished, _ = concurrent.futures.wait(active, return_when=concurrent.futures.FIRST_COMPLETED)
        for future in finished:
            future.result()
            graph.done(active.pop(future))

# Compile the package's public entry point as well as every individual source.
run('public_entry_point', strict + ['-o', '.lake/build/lib/lean/Paper2Math.olean', 'Paper2Math.lean'])
imports = '\n'.join('import ' + module for module in order) + '\n'
for kind, command in [('signatures', '#check '), ('axioms', '#print axioms ')]:
    audit = OUT / ('Foundation' + kind.title() + 'Audit.lean')
    audit.write_text(imports + '\n' + ('set_option pp.universes true\n' if kind == 'signatures' else '') +
                     '\n'.join(command + row['name'] for row in rows) + '\n')
    run(kind, strict + [str(audit.relative_to(ROOT))])
# Check the order-sensitive finite regression declarations from the ordinary
# import entry point. These are kernel proofs, including the noncomputable model.
regression_module = 'Paper2Math.LRTPresentationOrderRegression'
regressions = [row['name'] for row in rows if row['module'] == regression_module]
if not regressions:
    raise RuntimeError(f'No public order-regression theorems in {regression_module}')
regression_audit = OUT / 'OrderRegressionAudit.lean'
regression_audit.write_text('import Paper2Math\n\n' +
                            '\n'.join('#check ' + name for name in regressions) + '\n')
run('order_regressions', strict + [str(regression_audit.relative_to(ROOT))])
allowed={'propext','Classical.choice','Quot.sound'}
log=(OUT/'axioms.log').read_text(); printed_names=[]; observed_axioms=set()
for name,axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.S):
    found={x.strip() for x in axioms.split(',') if x.strip()}
    if not found<=allowed:raise RuntimeError(f'Unexpected axiom: {name} {found-allowed}')
    printed_names.append(name)
    observed_axioms.update(found)
printed_names.extend(re.findall(r"'([^']+)' does not depend on any axioms",log))
if sorted(printed_names) != sorted(row['name'] for row in rows):
    raise RuntimeError('Axiom audit names do not match the theorem inventory')
if hashes()!=before:raise RuntimeError('Sources changed during audit; run again after freezing')
receipt={'release':'0.14.0','compiler':compiler,
         'lean_executable_sha256':digest(compiler_bin/'lean'),
         'dependency_source_archives_sha256':{d['name']:d['archive_sha256'] for d in dependencies_pinned},
         'order_regression_theorems':regressions,'observed_axioms':sorted(observed_axioms),'status':'passed','started_utc':started,'completed_utc':datetime.now(timezone.utc).isoformat(),'source_modules':len(modules),'upstream_modules':sum(m.startswith('OAI.') for m in modules),'project_modules':sum(m.startswith('Paper2Math.') for m in modules),'public_theorems':len(rows),'public_project_theorems':sum(r['module'].startswith('Paper2Math.') for r in rows),'all_commands_exit_zero':True,'sources_unchanged_during_gate':True,'standard_axioms_allowed':sorted(allowed),'source_sha256':before,'commands':commands}
(OUT/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
(OUT/'theorem_inventory.json').write_text(json.dumps(rows,indent=2)+'\n')
failed=OUT/'failed_stage.json'
if failed.exists(): failed.unlink()
print(json.dumps({k:v for k,v in receipt.items() if k not in ['source_sha256','commands']},indent=2))
