from pathlib import Path
import os, sys, json, subprocess, hashlib, re
root, g1, out, mathlib = (Path(os.environ[k]) for k in ['ROOT','G1','OUT','MATH'])
sys.path.insert(0, str(root/'tools'))
import check_frozen_lean_core as ck
def digest(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def check(ok, msg):
    if not ok: raise RuntimeError(msg)
check(sys.argv[1]=='--local-safe' and Path.cwd()==out, 'must run --local-safe in OUT')
check(digest(out/'Frozen.lean')==os.environ['LOCK']==digest(g1/'replay-fdft0rex/Frozen.lean'), 'lock drift')
check(os.environ['LEAN_PATH']==str(g1/'lib2')+':'+str(mathlib),'unexpected path')
def pins():
    up=root/'external/openai-math'
    check(digest(root/'tools/check_frozen_lean_core.py')=='ed644ff7ebbf9c6dc2d4ab093051908e82512357822fb6785654487e2a7d59f7','checker drift')
    def head(p):return subprocess.check_output(['git','-C',p,'rev-parse','HEAD'],text=True).strip()
    commit='a2bbc6fd79ca59f967fa6599169d1e688ca75185'
    check(head(up)==commit,'OpenAI drift')
    rev='d13f23b723b8a846827a245b89c10fc7d3f11612'
    pins=mathlib.joinpath('Mathlib.olean').resolve().parents[2]/'dependency-pins.json'
    ml=next(p for p in json.loads(pins.read_text()) if p['package']=='mathlib')
    check(head(ml['root'])==ml['revision']==rev==next(p['rev'] for p in json.loads((up/'lean/lake-manifest.json').read_text())['packages'] if p['name']=='mathlib'),'Mathlib drift')
    check(digest(mathlib/'Mathlib.olean')=='14aeb8d4c69f45d6d9a29adf04bb5fa23de9a50e1ca7afe3e26316abc69146fe','Mathlib cache drift')
    rows=[s.split('\t') for s in Path('SOURCES.tsv').read_text().splitlines()[1:]]
    ls=subprocess.check_output(['git','-C',up,'ls-tree','-r',commit,'--',*[p for _,_,p in rows]],text=True)
    ids={r.split('\t')[1]:r.split()[2] for r in ls.splitlines()}
    check(len(ids)==len(rows)==244,'source count')
    total=0
    for blob,sha,path in rows:
        rel=Path(path.removeprefix('lean/'))
        name='.'.join(rel.with_suffix('').parts)
        stamp=json.loads((g1/'stamps2'/(name+'.json')).read_text())
        check(blob==ids[path] and digest(up/path)==sha==digest(g1/'src'/rel)==stamp['src'],name)
        check('.olean' in stamp['outputs'],name)
        for ext,h in stamp['outputs'].items():
            check(digest(g1/'lib2'/rel.with_suffix(ext))==h,name+ext)
            total+=1
    print('OpenAI',commit,'source blobs, checkout bytes, compiled source copies, stamps',len(rows),'verified outputs',total)
    print('Mathlib manifest, cache pin, Git',rev,'Mathlib.olean',digest(mathlib/'Mathlib.olean'))
    print('checker',digest(root/'tools/check_frozen_lean_core.py'))
    print('Frozen',digest(out/'Frozen.lean'),'bridge')
if sys.argv[2]=='pins': pins(); sys.exit(0)
os.nice(15)
slot=ck.slot(wait=7200,mode='bridge')
check(re.fullmatch(ck.LEAN,subprocess.check_output(['lean','--version'],text=True).strip()),'toolchain drift')
def lean(args,paths,wd=out,data=None):
    env=dict(os.environ,LEAN_PATH=':'.join(map(str,paths))+':'+os.environ['LEAN_PATH'])
    p=subprocess.run(['lean',*ck.FLAGS,*ck.LOCAL_BRIDGE_FLAGS,'-DmaxHeartbeats=1000000',*args],cwd=wd,env=env,text=True,capture_output=True,input=data)
    return p
if sys.argv[2]=='test':
    ck.code(Path('Proof.lean').read_bytes(),True)
    p=lean(['Proof.lean'],[g1/'replay-fdft0rex'])
    print(p.stdout+p.stderr,end='')
    sys.exit(p.returncode)
if sys.argv[2]=='audit':
    exec(Path('work/audit.py').read_text())
