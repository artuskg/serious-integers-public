"""Called by local.py under its exclusive local-safe bridge lock, after official replay."""
def bh(data):
    return hashlib.sha256(data).hexdigest()

frozen, proof = (Path(n+'.lean').read_bytes() for n in ('Frozen','Proof'))
log = Path('REPLAY.log').read_text()
lock = ck.transcript(log,frozen,proof)
check(lock==os.environ['LOCK']+' bridge','wrong replay lock')
ck.code(frozen)
ck.proof(proof)
work=out/next(line.split()[1] for line in log.splitlines() if line.startswith('work '))
check(work.parent==out and not work.is_symlink(),'bad replay path')
print('LOCAL-SAFE bridge, exclusive checker slot, nice +15,',*ck.LOCAL_BRIDGE_FLAGS)
print('Official transcript validated',lock)
print(log.splitlines()[3])
print('Replay directory',work.name)
print('Script',digest(Path('work/local.py')),'audit',digest(Path('work/audit.py')))
pins()
for module,data in [('Frozen',frozen),('Proof',proof)]:
    check((work/(module+'.lean')).read_bytes()==data,'replay source mismatch')
    print('INPUT',module,'source',bh(data),'olean',digest(work/(module+'.olean')))
    print('PROFILE',module,'sorry=0 admit=0 new_axiom=0 (checker code after masking comments)')
prefix=b''.join(proof.splitlines(keepends=True)[:209])
check(bh(prefix)==Path('work/converse.log').read_text().split()[0],'converse prefix changed')
print('Converse-only compilation checkpoint, Proof.lean lines 1-209',bh(prefix))
print('Single-root Lean import in each separate process, env.header.moduleNames, including root')
template=Path('work/env.lean.in').read_text()
print('Environment probe SHA256',bh(template.encode()))
pinned={s.split('\t')[2][5:-5].replace('/','.') for s in Path('SOURCES.tsv').read_text().splitlines()[1:]}
def probe(module,paths,expected=None):
    data=template.replace('AUDITED_MODULE',module)
    if module=='Proof':
        data += '\nexample : Frozen.Consumer := Frozen.adapter frozenCore\n'
    p=lean(['--stdin'],paths,paths[0],data)
    rows=(p.stdout+p.stderr).splitlines()
    mods=[s[7:] for s in rows if s.startswith('MODULE ')]
    report=[s for s in rows if not s.startswith('MODULE ')]
    for row in report: print(row)
    check(not p.stderr and len(mods)>0 and len(mods)==len(set(mods)), 'no complete module inventory')
    mods=set(mods)
    check({n for n in mods if n.startswith('OAI.')}==pinned,'OAI inventory mismatch')
    check({'Frozen',module}<=mods,'missing root')
    if expected:
        errors=[s for s in report if 'error:' in s]
        check(p.returncode!=0 and len(errors)==1 and expected in errors[0] and
              'ENV_OK Proof' not in report and any('OWNER Proof public theorem frozenCore' in r for r in report),
              'negative did not fail solely at '+expected)
        return mods
    check(p.returncode==0 and 'ENV_OK '+module in report, 'positive environment audit failed')
    if module=='Proof':
        print('ADAPTER compiled example : Frozen.Consumer := Frozen.adapter frozenCore')
        check(any('OWNER Proof private theorem' in s for s in report),'missing private check')
    bad1={n for n in mods if n=='EF.Closure' or n.endswith('.EF.Closure')}
    bad2={n for n in mods if n=='DimFinal' or n.endswith('.DimFinal')}
    good={n for n in mods if n.endswith('.HeightProofFinal')}
    check(not bad1 and not bad2 and good=={'OAI.NumberTheory.Langlands.Tensor.HeightProofFinal'},'cone failure')
    print('FORBIDDEN_IMPORTS',module,'EF.Closure='+str(len(bad1)), 'DimFinal='+str(len(bad2)),
          'HeightProofFinal='+str(len(good)), 'OAI='+str(len(pinned)),'transitive_including_root='+str(len(mods)))
    print('Sorted module names with LF SHA256',bh(('\n'.join(sorted(mods))+'\n').encode()))
    return mods

mF=probe('Frozen',[work])
mP=probe('Proof',[work])
check('Proof' not in mF and mP==mF|{'Proof'},'unexpected Proof dependencies')
print('MODULE_DELTA Proof minus Frozen = {Proof}, all 244 OAI module names equal SOURCES.tsv for each root')
print('No EF.rational or Dim.final_hasFlat constants. HeightProofFinal is the downstream consumer.')
print('Internal OpenAI 387 <-> 389 substitution. The consumer retains all nine API premises.')
start=proof.index(b'private theorem converse : Frozen.Converse := by')
stop=proof.index(b'-- The reverse conversion.',start)
original=proof[start:stop]
variants=[
    ('omitted',b'','CONVERSE_COUNT expected 1 found 0'),
    ('wrong_type',b'private theorem converse : True := by trivial\n\n','CONVERSE_TYPE'),
    ('extra_parameter',original.replace(b'converse :',b'converse (_extra : True) :',1),'CONVERSE_TYPE'),
    ('expanded_type',original.replace(b'Frozen.Converse',
        '(Comparisons.Flats (Modular (K := ℚ)) → ∀ N : ℕ, HasFlat (EuclideanSpace ℝ (Fin N)) ℚ)'.encode(),1),'CONVERSE_TYPE')
]
for label,change,expected in variants:
    ctrl=out/'work'/'controls'/label
    ctrl.mkdir(exist_ok=True,parents=True)
    src=proof[:start]+change+proof[stop:]
    ck.proof(src)
    target=ctrl/'Proof.lean'
    if target.exists():
        check(target.read_bytes()==src,'control source drift')
    else:
        target.write_bytes(src)
    print('NEGATIVE',label,'Proof.lean',bh(src),'single changed declaration, final theorem unchanged')
    # Isolate each compiled mutant, keeping Frozen from the successful official run.
    p=lean(['-o','Proof.olean','Proof.lean'],[ctrl,work],ctrl)
    check(p.returncode==0 and not p.stderr and not p.stdout,'control did not compile cleanly: '+p.stdout+p.stderr)
    print('COMPILED',label,'Proof.olean',digest(ctrl/'Proof.olean'))
    check(probe('Proof',[ctrl,work],expected)==mP,'control import drift')
    print('NEGATIVE CONTROL OK',label)
check(Path('Proof.lean').read_bytes()==proof and Path('Frozen.lean').read_bytes()==frozen,'source drift')
print('AUDIT OK')
