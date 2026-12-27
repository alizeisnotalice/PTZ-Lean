#!/usr/bin/env python3
"""Static R157 source-closure and immutable manuscript-lock verifier; no Lean run."""
from pathlib import Path
import hashlib, re, zipfile, json
ROOT=Path(__file__).resolve().parent
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def check_manifest(name):
    paths=set()
    for line in (ROOT/name).read_text().splitlines():
        if not line.strip(): continue
        expected,rel=line.split('  ',1)
        p=ROOT/rel
        assert not Path(rel).is_absolute() and '..' not in Path(rel).parts, rel
        assert rel not in paths and p.is_file() and not p.is_symlink(), rel
        assert digest(p)==expected, (name,rel,'SHA mismatch')
        paths.add(rel)
    return paths
def dependency_order():
    seen=set(); active=set(); order=[]
    files={str(p.relative_to(ROOT)).removesuffix('.lean').replace('/','.')
           for p in (ROOT/'R157').rglob('*.lean')}
    def visit(module):
        if module in seen: return
        assert module in files and module not in active, module
        active.add(module)
        p=ROOT/(module.replace('.','/')+'.lean')
        text=p.read_text()
        for line in text.splitlines():
            m=re.match(r'^\s*(?:(?:public|private)\s+)?import\s+(.+)',line)
            if m:
                for name in m.group(1).split('--',1)[0].split():
                    if name.startswith('R157.'): visit(name)
        active.remove(module); seen.add(module); order.append(module)
    visit('R157.AllPublicV2Audit')
    visit('R157.ActualActiveTranslateBound')
    assert seen==files and len(order)==192,(len(order),files-seen)
    return order
def verify():
    paths=check_manifest('SOURCE-SHA256SUMS')
    assert len(paths)==195 and all(not x.endswith(('.olean','.ilean','.o','.so','.dylib','.bc','.c')) for x in paths)
    assert (ROOT/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.36.0'
    assert next(p for p in json.loads((ROOT/'lake-manifest.json').read_text())['packages'] if p['name']=='mathlib')['rev']=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
    order=dependency_order()
    assert set(n.replace('.','/')+'.lean' for n in order)=={p for p in paths if p.endswith('.lean')}
    for name in order:
        s=(ROOT/(name.replace('.','/')+'.lean')).read_text()
        clean=re.sub(r'/-(?:.|\n)*?-/', '',s,flags=re.S)
        clean=re.sub(r'--[^\n]*','',clean)
        assert not re.search(r'\b(sorry|admit)\b|^\s*(?:private\s+)?axiom\s',clean,re.M),name
    logs=(ROOT/'audit/cold-axioms.log').read_text()
    hits=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",logs)
    assert len(hits)==28 and all(set(x[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'} for x in hits)
    audit_source=(ROOT/'R157/AllPublicV2Audit.lean').read_text()
    assert {a for a,_ in hits}==set(re.findall(r'^#print axioms (R157\.\w+)',audit_source,re.M))
    delta=(ROOT/'audit/active-translate-delta-axioms.log').read_text()
    new_hits=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",delta)
    new_audit=(ROOT/'R157/ActualActiveTranslateBound.lean').read_text()
    assert len(new_hits)==12 and all(set(x[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'} for x in new_hits)
    assert {a for a,_ in new_hits}==set(re.findall(r'^#print axioms (R157\.\w+)',new_audit,re.M))
    print('STATIC PASS:',len(paths),'source and configuration files;',len(order),'recursive source modules;',len(hits)+len(new_hits),'recorded standard-only audits')
    return order
if __name__=='__main__':
    verify()
