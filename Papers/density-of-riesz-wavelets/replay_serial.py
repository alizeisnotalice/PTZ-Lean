#!/usr/bin/env python3
"""Independent, strictly serial source replay against pinned external Mathlib cache.

Only run in a fresh writable extraction and only in an authorized compiler slot.
No project olean from the author is accepted.
"""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, sys
from verify_source import ROOT, verify, digest
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--packages',required=True,type=Path,help='Pinned existing external Lake packages directory')
    ap.add_argument('--resume',action='store_true',help='Continue own recorded fresh replay after a guarded interruption')
    args=ap.parse_args()
    order=verify()
    packages=args.packages.resolve(strict=True)
    manifest=json.loads((ROOT/'lake-manifest.json').read_text())
    for p in manifest['packages']:
        got=subprocess.check_output(['git','-C',str(packages/p['name']),'rev-parse','HEAD'],text=True).strip()
        assert got==p['rev'],(p['name'],got,p['rev'])
    assert not (packages/'R157').exists()
    # Dependency artifacts are allowed; R157 artifacts are built only here.
    lake_dir=ROOT/'.lake'; lake_dir.mkdir(exist_ok=True)
    link=lake_dir/'packages'
    if not link.exists(): link.symlink_to(packages,target_is_directory=True)
    else: assert link.resolve()==packages
    out=lake_dir/'build/lib/lean/R157'
    out.mkdir(parents=True,exist_ok=True)
    logs=ROOT/'fresh-replay-logs'; logs.mkdir(exist_ok=True)
    progress_path=logs/'progress.json'
    when={}
    if args.resume:
        assert progress_path.exists(), 'no previous replay to resume'
        when=json.loads(progress_path.read_text())
        assert list(when)==order[:len(when)], 'prior progress not the exact ordered prefix'
        for name,record in when.items():
            src=ROOT/(name.replace('.','/')+'.lean')
            obj=out/(name.split('.')[-1]+'.olean')
            assert obj.is_file() and digest(src)==record['source_sha256'] and digest(obj)==record['fresh_olean_sha256'],name
        extra=list(out.glob('*.olean'))
        unexplained=[p for p in extra if 'R157.'+p.stem not in when]
        # An interrupted final module may have emitted an object before exit.
        assert not unexplained,('unrecorded olean; remove only the aborted module object first',unexplained)
    else:
        assert not any(out.iterdir()) and not progress_path.exists(), 'fresh replay requires no existing project objects or progress'
    env=os.environ.copy()
    env.pop('LEAN_PATH',None); env.pop('LEAN_SRC_PATH',None)
    env['LEAN_NUM_THREADS']='1'
    # Do not run lake update; the source and nine dependency revisions are pinned.
    lake=['elan','run','leanprover/lean4:v4.36.0','lake']
    version=subprocess.check_output(lake+['env','lean','--version'],cwd=ROOT,env=env,text=True)
    assert 'version 4.36.0' in version,version
    print(version.strip(),flush=True)
    expected_audit={a for a in re.findall(r'^#print axioms (R157\.\w+)',(ROOT/'R157/AllPublicV2Audit.lean').read_text(),re.M)}
    delta_audit={a for a in re.findall(r'^#print axioms (R157\.\w+)',(ROOT/'R157/ActualActiveTranslateBound.lean').read_text(),re.M)}
    for j,name in enumerate(order,1):
        if name in when: continue
        src=ROOT/(name.replace('.','/')+'.lean')
        obj=out/(name.split('.')[-1]+'.olean')
        log=logs/(name.split('.')[-1]+'.log')
        print(f'{j}/{len(order)} {name}',flush=True)
        cmd=lake+['env','lean','-j1','-o',str(obj.relative_to(ROOT)),str(src.relative_to(ROOT))]
        with log.open('w') as f:
            result=subprocess.run(cmd,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT)
        if result.returncode!=0:
            print(log.read_text()[-10000:],file=sys.stderr)
            raise SystemExit(result.returncode)
        data=log.read_text()
        assert not re.search(r'error\s*[:(]|declaration uses .sorry.',data),(name,log)
        assert obj.is_file(),(name,obj)
        if name=='R157.AllPublicV2Audit':
            hits=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",data)
            assert len(hits)==28 and {x[0] for x in hits}==expected_audit
            assert all(set(x[1].split(', '))<={'propext','Classical.choice','Quot.sound'} for x in hits)
        if name=='R157.ActualActiveTranslateBound':
            hits=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",data)
            assert len(hits)==12 and {x[0] for x in hits}==delta_audit
            assert all(set(x[1].split(', '))<={'propext','Classical.choice','Quot.sound'} for x in hits)
        when[name]={'source_sha256':digest(src),'fresh_olean_sha256':digest(obj)}
        temp=progress_path.with_suffix('.tmp')
        temp.write_text(json.dumps(when,indent=2)+'\n')
        temp.replace(progress_path)
    assert len(when)==192
    print('FRESH SERIAL PASS: 192/192 actual modules; 40/40 standard-only axioms.',flush=True)
if __name__=='__main__': main()
