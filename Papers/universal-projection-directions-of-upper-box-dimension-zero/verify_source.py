from pathlib import Path
import argparse,hashlib,json,os,re,shutil,subprocess,time
p=argparse.ArgumentParser();p.add_argument('--mathlib-root',required=True);p.add_argument('--lean',default='lean');p.add_argument('--out',default='fresh-output');p.add_argument('--plan',action='store_true');a=p.parse_args();s=Path(__file__).resolve().parent;out=Path(a.out).resolve();m=Path(a.mathlib_root).resolve();sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
assert 'version 4.20.0' in subprocess.check_output([a.lean,'--version'],text=True)
source={};
for l in (s/'SOURCE-SHA256SUMS').read_text().splitlines():
 h,n=l.split(maxsplit=1);q=s/n;assert q.is_file() and not q.is_symlink() and sha(q)==h;source[n]=h
assert len(source)==346 and set(source)=={str(q.relative_to(s)) for q in s.rglob('*.lean') if '.lake' not in q.parts}
order=(s/'SOURCE-DEPENDENCY-ORDER.txt').read_text().splitlines();assert len(order)==341 and len(set(order))==341
pins=json.loads((s/'verification/PINS.json').read_text());libs=[]
for n,v in pins.items():
 repo=m if n=='mathlib' else m/'.lake/packages'/n;assert subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD'],text=True).strip()==v;subprocess.run(['git','-C',str(repo),'diff','--quiet','HEAD','--'],check=True);lib=repo/'.lake/build/lib/lean'
 if lib.is_dir():libs.append(lib)
 for x in [lib]:pass
seen=set()
for n in order:
 f=s/'R339'/f'{n}.lean';assert f.exists()
 for l in f.read_text().splitlines():
  if l.startswith('import '):
   for x in l.split()[1:]:
    if x.startswith('R339.'):assert x.split('.',1)[1] in seen,(n,x)
 seen.add(n)
print('PASS exact source hashes, 341 local DAG, nine pins, toolchain',flush=True)
if a.plan:raise SystemExit(0)
assert not out.exists(), 'Choose a fresh output directory';out.mkdir(parents=True);(out/'R339').mkdir();logs=out/'logs';logs.mkdir();env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,*libs])),LEAN_NUM_THREADS='1')
for i,n in enumerate(order+['R339','AuditFinal','ExactStatements','AuditLemma31','ExactLemma31'],1):
 rel=Path(n+'.lean') if n in ['R339','AuditFinal','ExactStatements','AuditLemma31','ExactLemma31'] else Path('R339')/(n+'.lean');dst=out/rel.with_suffix('.olean');t=time.monotonic()
 with (logs/(n+'.log')).open('w') as f:subprocess.run([a.lean,'--root=.', '-o',str(dst),str(rel)],cwd=s,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
 assert dst.is_file() and not re.search(r"declaration uses 'sorry'|sorryAx",(logs/(n+'.log')).read_text());print(f'PASS {i}/346 {n} {time.monotonic()-t:.2f}s',flush=True)
all_audit={}
for n,count in [('AuditFinal',62),('AuditLemma31',58)]:
 txt=(logs/(n+'.log')).read_text();exp=set(re.findall(r'^#print axioms (\S+)',(s/(n+'.lean')).read_text(),re.M));actual={x:set(y.strip() for y in z.split(',') if y.strip()) for x,z in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",txt)};actual.update({x:set() for x in re.findall(r"'([^']+)' does not depend on any axioms",txt)});assert len(exp)==count and exp==set(actual);assert all(v<={'propext','Classical.choice','Quot.sound'} for v in actual.values());all_audit.update({k:sorted(v) for k,v in actual.items()})
assert len(all_audit)==120 and all(sha(s/n)==h for n,h in source.items());(out/'RESULT.json').write_text(json.dumps({'status':'PASS_FULL_ORIGINAL_V2','source_modules':341,'direct_axioms':all_audit,'pins':pins},indent=2));print('341 source modules, all 120 direct checks PASS',flush=True)
