#!/usr/bin/env python3
"""Source-only exact pin replay with a verified, self-produced prefix.
No preexisting project artifacts are imported. --resume accepts only
this script's digest-stamped prefix of the exact same package, toolchain
and package paths; any unrecorded partial object is rejected.
--plan performs filesystem validation only, never invokes Lean.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = re.compile(r'(?<![\w.])(?:sorry|admit|native_decide|run_tac|unsafe|axiom|partial)(?![\w.])')
BADOPT = re.compile(r'(?m)^\s*set_option\s+(?:allowSorry|warn\.sorry|debug\.skipKernelTC)\b')
IMPORT = re.compile(r'(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)')
AUDIT = re.compile(r'(?m)^\s*#print\s+axioms\s+(\S+)')


def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def code_only(s):
    """Remove nested Lean block comments, line comments and strings,
    preserving line positions; do not confuse Lean identifier apostrophes
    with quoted strings. Structural guards are supplemental to the
    kernel/direct-axiom audit, not themselves a proof checker."""
    out = []
    i = 0
    n = len(s)
    while i < n:
        if s.startswith('/-', i):
            i += 2
            depth = 1
            out.append(' ')
            while i < n and depth:
                if s.startswith('/-', i):
                    depth += 1
                    i += 2
                elif s.startswith('-/', i):
                    depth -= 1
                    i += 2
                else:
                    if s[i] == '\n':
                        out.append('\n')
                    i += 1
            assert depth == 0, 'unclosed block comment'
        elif s.startswith('--', i):
            j = s.find('\n', i)
            if j < 0:
                break
            i = j
        elif s[i] == '"':
            i += 1
            out.append(' ')
            closed = False
            while i < n:
                if s[i] == '\\':
                    i += 2
                elif s[i] == '"':
                    i += 1
                    closed = True
                    break
                else:
                    if s[i] == '\n':
                        out.append('\n')
                    i += 1
            assert closed, 'unclosed string'
        else:
            out.append(s[i])
            i += 1
    return ''.join(out)


def read_manifest(root):
    seen = {}
    for line in (root/'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ', 1)
        rel = Path(name)
        assert not rel.is_absolute() and '..' not in rel.parts and len(rel.parts), name
        assert name not in seen and re.fullmatch(r'[0-9a-f]{64}', digest), name
        f = root / rel
        assert f.is_file() and not f.is_symlink() and sha(f) == digest, (name, 'hash mismatch')
        seen[name] = digest
    actual = {str(f.relative_to(root)) for f in root.rglob('*') if f.is_file()}
    assert actual == set(seen) | {'SHA256SUMS'}, (actual - set(seen), set(seen) - actual)
    assert not any(f.is_symlink() for f in root.rglob('*'))
    assert not any(Path(f).name.endswith(('.olean','.olean.private','.olean.server','.ilean','.ir','.c.o')) for f in seen)
    return seen


def source_plan(root, records):
    mods = json.loads((root/'verification/MODULES.json').read_text())
    audits = json.loads((root/'verification/AUDITS.json').read_text())
    resolved = json.loads((root/'verification/AUDIT-NAMES.json').read_text())
    assert len(mods) == len(set(mods)) and set(audits) <= set(mods)
    assert set(audits) == set(resolved)
    names = {m: m.replace('.', '/')+'.lean' for m in mods}
    assert {k for k in records if k.endswith('.lean')} == set(names.values())
    done = set()
    expected = {}
    local_edges = {}
    all_decls = set()
    for m in mods:
        src = root/names[m]
        s = code_only(src.read_text())
        assert not FORBIDDEN.search(s) and not BADOPT.search(s), (m, 'forbidden proof construct')
        deps = set()
        for group in IMPORT.findall(s):
            deps.update(group.split())
        local = {d for d in deps if d in names}
        missing = {d for d in deps if d.startswith('Caloric.') and d not in names}
        assert not missing and local <= done, (m, missing, local-done)
        local_edges[m] = local
        checks = AUDIT.findall(s)
        # Every actual command in the immutable source is accounted for.
        # Author kernel printed its precise fully-qualified name; the
        # frozen crosswalk records it in source-command order. A local
        # or partially qualified name must match the exact suffix.
        # Cold Lean must print this identical full name; the crosswalk
        # can never bypass a command or the independent axiom audit.
        if checks:
            assert m in audits, (m, 'unrecorded direct audit')
            full = resolved[m]
            assert len(checks) == len(full) == audits[m], (m,len(checks),len(full),audits[m])
            for raw, actual in zip(checks, full):
                assert actual==raw or actual.endswith('.'+raw), (m,raw,actual)
            expected[m] = full
            all_decls.update(full)
        else:
            assert m not in audits, (m, 'recorded audit absent from source')
        done.add(m)
    return mods, names, audits, expected, all_decls, local_edges


def read_audit(log, expected):
    rows = re.findall(r"^'(.+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log, re.M)
    assert [name for name,_ in rows] == expected, (len(rows),len(expected))
    assert all({t.strip() for t in ax.split(',') if t.strip()} <= ALLOWED for _,ax in rows)


def write_json_atomic(path, value):
    temp = path.with_suffix(path.suffix+'.new')
    temp.write_text(json.dumps(value, sort_keys=True, indent=2)+'\n')
    os.replace(temp, path)


P = argparse.ArgumentParser()
P.add_argument('--root', type=Path, required=True)
P.add_argument('--plan', action='store_true')
P.add_argument('--lean', type=Path)
P.add_argument('--packages', type=Path)
P.add_argument('--out', type=Path)
P.add_argument('--resume', action='store_true')
P.add_argument('--checker-module', default=None, help='complete umbrella including every intended proof')
a = P.parse_args()
root = a.root.resolve()
records = read_manifest(root)
mods, names, audits, expected, all_decls, local_edges = source_plan(root, records)
if a.checker_module:
    assert a.checker_module in mods
    stack = [a.checker_module]
    reachable = set()
    while stack:
        m = stack.pop()
        if m not in reachable:
            reachable.add(m)
            stack.extend(local_edges[m])
    assert reachable == set(mods), ('checker umbrella misses local modules', set(mods)-reachable)
print(f'STATIC PLAN PASS: {len(mods)} local modules; {sum(audits.values())} direct guards; {len(all_decls)} unique; {len(records)} immutable records', flush=True)
if a.plan:
    raise SystemExit(0)
assert a.lean and a.lean.is_absolute() and a.packages and a.packages.is_absolute() and a.out and a.out.is_absolute()
assert 'version 4.36.0' in subprocess.check_output([str(a.lean),'--version'], text=True)
assert not a.out.is_relative_to(root), 'output must be outside immutable source'
assert not a.out.is_symlink()
pins = json.loads((root/'lake-manifest.json').read_text())['packages']
libs = []
for package in pins:
    d = a.packages/package['name']
    assert subprocess.check_output(['git','-C',str(d),'rev-parse','HEAD'],text=True).strip() == package['rev']
    assert not subprocess.check_output(['git','-C',str(d),'status','--porcelain','--untracked-files=no'],text=True).strip()
    lib = d/'.lake/build/lib/lean'
    if lib.exists():
        libs.append(str(lib.resolve()))
    else:
        assert package['name']=='Cli'
env = os.environ.copy()
for v in ('LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH','LEAN4_SYSROOT'):
    env.pop(v, None)
env['LEAN_PATH'] = os.pathsep.join([str(a.out)]+libs)
env['LEAN_NUM_THREADS'] = '1'
prov = {
    'manifest': sha(root/'SHA256SUMS'), 'lean': str(a.lean.resolve()),
    'lean_sha256':sha(a.lean), 'packages':str(a.packages.resolve()),
    'pins':{p['name']:p['rev'] for p in pins}, 'source':str(root),
    'script':sha(Path(__file__).resolve())
}
provenance = a.out/'REPLAY-PROVENANCE.json'
checkpoint = a.out/'REPLAY-PREFIX.json'
if a.resume:
    assert a.out.is_dir() and json.loads(provenance.read_text())==prov
    prefix = json.loads(checkpoint.read_text())
else:
    assert not a.out.exists(), 'cold replay output must be absent'
    a.out.mkdir(parents=True)
    write_json_atomic(provenance,prov)
    prefix = []
    write_json_atomic(checkpoint,prefix)
assert [p['module'] for p in prefix]==mods[:len(prefix)]
all_artifacts = {'REPLAY-PROVENANCE.json','REPLAY-PREFIX.json'}
for p in prefix:
    m = p['module']
    assert p['source']==records[names[m]]
    for rel,digest in p['artifacts'].items():
        assert sha(a.out/rel)==digest, (m,rel)
        all_artifacts.add(rel)
    if m in expected:
        read_audit((a.out/'logs'/(m+'.log')).read_text(), expected[m])
actual = {str(f.relative_to(a.out)) for f in a.out.rglob('*') if f.is_file()}
# An interrupted module may leave partially produced bytes. Never
# silently accept them. To resume, move only these own unrecorded
# artifacts outside the isolated output (recording the operation).
assert actual==all_artifacts, ('unrecorded output: do not reuse', actual-all_artifacts)
for m in mods[len(prefix):]:
    src = root/names[m]
    obj = a.out/(m.replace('.','/')+'.olean')
    assert not obj.exists()
    obj.parent.mkdir(parents=True,exist_ok=True)
    log = a.out/'logs'/(m+'.log')
    log.parent.mkdir(parents=True,exist_ok=True)
    q = subprocess.run([str(a.lean),'-j1','--root='+str(root),'-o',str(obj),str(src)],cwd=a.out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    log.write_text(q.stdout)
    print(m,q.returncode,flush=True)
    assert q.returncode==0 and obj.exists() and "declaration uses `sorry`" not in q.stdout,q.stdout
    if m in expected:
        read_audit(q.stdout,expected[m])
    # Capture exactly the object's companions in this local module's directory.
    assets = [log]+list(obj.parent.glob(obj.stem+'.*'))
    artifacts = {str(f.relative_to(a.out)):sha(f) for f in assets if f.is_file()}
    assert str(obj.relative_to(a.out)) in artifacts
    assert not (set(artifacts)&all_artifacts)
    all_artifacts.update(artifacts)
    prefix.append({'module':m,'source':records[names[m]],'artifacts':artifacts})
    write_json_atomic(checkpoint,prefix)
print(f'SOURCE REPLAY PASS {len(mods)}/{len(mods)}; {sum(audits.values())} direct standard-only guards',flush=True)
if a.checker_module:
    assert a.checker_module in mods
    checker = a.lean.parent/'leanchecker'
    assert checker.is_file()
    # The single umbrella is required to import every actual target closure.
    # --fresh replays both imported and defined constants in an empty kernel.
    q=subprocess.run([str(checker),'--fresh',a.checker_module],env=env,cwd=a.out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (a.out/'FRESH-CHECKER.log').write_text(q.stdout)
    print(q.stdout,flush=True)
    assert q.returncode==0,q.stdout
    print('FRESH KERNEL CHECKER PASS',flush=True)
