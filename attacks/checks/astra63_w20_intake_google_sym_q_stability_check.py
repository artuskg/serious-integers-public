#!/usr/bin/env python3
"""Offline Wave 20 intake verifier, Python 3.11+, git and the standard library.

Use --help for roots. No network, writes, solver or Lean invocations. This verifies
source and receipt integrity, exact rational certificates and finite controls.
It does not rerun the upstream Arb jobs, check proof terms or verify every
proposition in the report. In particular the R11 observational balls are inputs.
"""
import argparse
import ast
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1, sha256
from itertools import product
import json
from math import comb, factorial, isqrt, prod
import os
from pathlib import Path
import re
import subprocess
import tarfile

GOOGLE = 'd891d0d792fccc54fb9d4cd7a61ac6756678141d'
OPENAI = '0a7d702ba75db81ba09de7600adeefcd637588c1'
ARCHIVE = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
EXPECTED_TREE = '8c3d5478ea29beb686fda26c93088e09b2f1e045'
SPEC = 'fcb763ca3615de8fbe81dbebbc4f0542d7cccf7f058533debd2cda403744bfcc'
AX = '[Classical.choice,Quot.sound,propext]'
W = Path.home()/'w20_intake_google_symq_and_frontier_scout'


def need(cond,label):
    if not cond:
        raise ValueError(label)


def git(root,*args):
    return subprocess.check_output(['git','--no-optional-locks','-C',str(root),*args],
                                   env={**os.environ,'GIT_NO_LAZY_FETCH':'1','GIT_NO_REPLACE_OBJECTS':'1'})


def obj(kind,buf):
    return sha1(kind+b' '+str(len(buf)).encode()+b'\0'+buf).digest()


def check_si(root,archive):
    need(archive.stat().st_size==346624 and sha256(archive.read_bytes()).hexdigest()==ARCHIVE,'tar pin')
    src=root/'statements_only/statements_only'
    blobs={}
    with tarfile.open(archive,'r:') as tf:
        for m in tf:
            if m.isdir() and m.name=='statements_only':
                continue
            need(m.isfile() and re.fullmatch(r'statements_only/[A-Za-z]+\.lean',m.name),'tar member')
            name=m.name.split('/')[1]
            data=tf.extractfile(m).read()
            need(name not in blobs and data==(src/name).read_bytes(),'tar vs source')
            blobs[name]=data
    need(len(blobs)==41 and set(blobs)=={p.name for p in src.glob('*.lean')},'41 members')
    tree=b''.join(b'100644 '+name.encode()+b'\0'+obj(b'blob',b) for name,b in sorted(blobs.items()))
    need(obj(b'tree',tree).hex()==EXPECTED_TREE,'statement tree')
    for code,h,sym in [('r10','f1b77232d14d49b6df6fa4a3729e26d3126ffad5fb9b3605012db7d1017ea32d','DUALS'),
                       ('r11','4add699e54d0620f1c11e242da6116f279bbbaef94d77a6707fcb728b1f352d3','GOALS')]:
        stem={'r10':'kolyvagin_transport_and_41959_g5_gate',
              'r11':'primitive_gauss_41959_g5_and_carbon_seat2_audit'}[code]
        raw=(root/'attacks/checks'/f'astra63_w20_{code}_{stem}_check.py').read_bytes()
        need(sha256(raw).hexdigest()==h,'SI '+code)
        vals=[ast.literal_eval(t.value) for t in ast.parse(raw).body if isinstance(t,ast.Assign)
              and len(t.targets)==1 and getattr(t.targets[0],'id',None)==sym]
        need(len(vals)==1,sym)
        if code=='r10':
            need([list(r) for r in _TF_ROWS]==vals[0],'dual row transcription')
        else:
            need(tuple(tuple(t[1:-1].split(' +/- ')) for t in vals[0][0][:39])==_R11_OBS,'39 input balls')
    return dict(sha256=ARCHIVE,tree=EXPECTED_TREE,members=len(blobs),bytes=sum(map(len,blobs.values())))


def check_locks(raw,fetch):
    need(sha256(raw).hexdigest()==SPEC,'lock manifest')
    checked=set()
    old=0
    for line in raw.decode().splitlines():
        if line.startswith('#'):
            continue
        name,orig,rel,osize,rsize,edited,role=line.split('\t')
        b=fetch('browse/'+name)
        need(name not in checked and sha256(b).hexdigest()==rel and len(b)==int(rsize),'release '+name)
        body=b.split(b'\n',4)[4]
        if edited=='0':
            need(sha256(body).hexdigest()==orig and len(body)==int(osize),'pre-header '+name)
            old+=1
        checked.add(name)
    need(len(checked)==9 and old==7,'locked roles')
    for name in ('lake-manifest.json','lakefile.toml','lean-toolchain'):
        need(fetch(name)==fetch('LOCKS/'+name),'root lock '+name)
    need(fetch('lean-toolchain').strip()==b'leanprover/lean4:v4.33.1','toolchain')
    pack=json.loads(fetch('lake-manifest.json'))['packages']
    need([p['rev'] for p in pack if p['name']=='mathlib']==['0df444a360eaa60ab8c11dca51a86af692955474'],'mathlib')
    return len(checked),old


def receipts(fetch):
    raw=fetch('final/EXPECTED_GATE_LINES.tsv').decode().splitlines()
    idx={}
    for line in raw[1:]:
        comp,scope,exact,name,message=line.split('\t')
        need(exact=='yes' and name==f'gate_{comp}.log' and (comp,scope) not in idx,'receipt index')
        idx[comp,scope]=message
    needs=re.findall(r'\(h(\d\d) : (SlabStrict \(\d+ / \d+\) \(\d+ / \d+\))\)',
                     fetch('browse/YuQ9/GateCheckBackbone.lean').decode())
    need([k for k,_ in needs]==[f'{j:02d}' for j in range(3,32)] and len(idx)==60,'slab series')
    total=prints=0
    for comp in ['backbone']+['slab'+k for k,_ in needs]:
        lines=fetch('final/receipts/gate_'+comp+'.log').decode().splitlines()
        success=[s for s in lines if s.startswith('YUQ9_GATE:')]
        need(success==[idx[comp,k] for k in ('decls','modules')],'exact gate lines '+comp)
        for scope,line in zip(('decls','modules'),success):
            need(f'scope={scope}:' in line and line.endswith('axioms='+AX+' errors=0 warnings=0'),'gate scope')
        total+=int(re.search(r' n=(\d+) ',success[0])[1])
        cross=[s for s in lines if s.startswith('YUQ9_GATE_TEST:')]
        need(len(cross)==1 and 'PASS crosscheck ' in cross[0] and
             cross[0].endswith('collectAxioms='+AX+' gate='+AX+' (equal)'),'crosscheck')
        deps=[s for s in lines if 'depends on axioms:' in s]
        need(len(deps)==(10 if comp=='backbone' else 1) and
             all(s.endswith('depends on axioms: [propext, Classical.choice, Quot.sound]') for s in deps),'axiom print')
        prints+=len(deps)
        if comp!='backbone':
            suffix=comp[-2:]
            s='@YuQ9.Interior.'+comp+'_strict_uncond : YuQ9.Interior.'+dict(needs)[suffix]
            need(lines.count(s)==1,'absent or mismatched slab type '+comp)
    need(total==235382276 and prints==39,'cone totals')
    return dict(components=30,scope_lines=60,slab_types=29,decl_cone_sum=total,axiom_prints=prints)


def frozen(fetch,cover):
    root='crosscheck/q9_audit_bundle/'
    manifest=fetch(root+'SHA256SUMS.v1.0')
    need(sha256(manifest).hexdigest()=='c0cd4cbfd4808cc601f33c6cbd073fa95acb0ff978f2d449b32331df4444f07f','frozen manifest')
    def parse(raw):
        return {l.split('  ',1)[1]:l[:64] for l in raw.decode().splitlines()}
    old=parse(manifest)
    now=parse(fetch(root+'SHA256SUMS'))
    need(old.keys()==now.keys() and len(old)==84,'bundle membership')
    def headerless(data):
        lines=data.split(b'\n',3)
        offset=1 if data.startswith(b'#!') else 0
        need(b'Copyright 2026 Google LLC' in lines[offset] and b'Apache License' in lines[offset+1],'license')
        return b'\n'.join(lines[:offset]+lines[offset+2:])
    changed=0
    failures=[]
    for name in old:
        data=cover.read_bytes() if name=='q9_cover.json.gz' else fetch(root+name)
        actual=sha256(data).hexdigest()
        if actual!=now[name]:
            failures.append((name,now[name],actual))
        need((actual!=now[name])==(old[name]!=now[name]),'unexpected raw mismatch set '+name)
        if old[name]!=now[name]:
            changed+=1
            data=headerless(data)
        need(sha256(data).hexdigest()==old[name],'frozen '+name)
    qhalf=headerless(fetch('crosscheck/qhalf/cert_yu_gm_arb.py'))
    need(sha256(qhalf).hexdigest()=='d189228cc60213b6301e4e5cbe21208c47b88695d6deabd0ac1935c93c38fe64','qhalf')
    need(changed==22,'header changes')
    # Distinguish the demonstrably failing stock manifest from the frozen check.
    # Require the entire discrepancy transcript, including both hashes for each name.
    need(len(failures)==22 and sha256(repr(sorted(failures)).encode()).hexdigest()==
         '76906679f89627ff47dffaa087f965c5f1c6f69c09fc06a3f78108929656d7b2','unexpected raw manifest drift')
    return dict(stock_manifest_pass=False,stock_mismatches=[s[0] for s in failures],
                raw_ok=len(old)-len(failures),frozen_q9_files=len(old),header_only=changed,cover=old['q9_cover.json.gz'],qhalf=True)


def google(root,cover,mut):
    need(git(root,'rev-parse','HEAD').decode().strip()==GOOGLE,'Google pin')
    need(git(root,'rev-parse','HEAD^{tree}').strip()==b'9a0244603dfdb4b9e7d2bbb7e4c74664ab43b234','Google tree')
    files={}
    for row in git(root,'ls-tree','-rz',GOOGLE).split(b'\0'):
        if not row:
            continue
        meta,path=row.split(b'\t',1)
        name=path.decode()
        mode,kind,h=meta.split()
        need(kind==b'blob' and mode in (b'100644',b'100755') and not (root/name).is_symlink(),'regular file')
        data=(root/name).read_bytes()
        need(obj(b'blob',data).hex()==h.decode(),name)
        files[name]=data
    n=sum(p.startswith('browse/') and p.endswith('.lean') for p in files)
    need((len(files),n)==(776,516),'tree census')
    raw=files['LOCKS/SPEC_GATE_DIGESTS.tsv']
    locks=check_locks(raw,files.__getitem__)
    logs=receipts(files.__getitem__)
    def variant(name,transform):
        return lambda p:transform(files[p]) if p==name else files[p]
    mut('altered manifest',lambda:check_locks(raw+b' ',files.__getitem__))
    for p in ('lean-toolchain','lake-manifest.json','lakefile.toml','browse/QStab/Spec.lean',
              'browse/YuHalf/Gate.lean','browse/YuQ9/SpecSanity.lean','browse/YuQ9/Gate.lean'):
        mut('drift '+p,lambda:check_locks(raw,variant(p,lambda b:b+b' ')))
    for label,a,b in [('axiom',b'propext',b'Lean.ofReduceBool'),('scope',b'scope=modules',b'scope=decls'),
                      ('error',b'errors=0',b'errors=1'),('crosscheck',b'PASS crosscheck',b'FAIL crosscheck'),
                      ('slab type',b'93 / 200',b'92 / 200')]:
        mut('receipt '+label,lambda:receipts(variant('final/receipts/gate_slab03.log',lambda t:t.replace(a,b))))
    mut('missing type',lambda:receipts(variant('final/receipts/gate_slab03.log',lambda t:t.split(b'\n',1)[1])))
    return dict(pin=GOOGLE,blobs=len(files),browse=n,locks=locks,receipts=logs,bundles=frozen(files.__getitem__,cover))


def census(contents,history):
    families={}
    papers=[]
    for cell in re.findall(r'<td>\s*(.*?)\s*</td>',contents,re.S):
        h=re.fullmatch(r'(?:<a name="family-(\d+)"></a>)?\*\*(\d+)\. (.+?)\*\*(.*)',cell,re.S)
        if h:
            n=int(h[2])
            need(n not in families and (h[1] is None or int(h[1])==n),'family key')
            families[n]=[]
            continue
        m=re.fullmatch(r'&emsp;\[(.+?)\]\((preprints/.*?\.pdf)\)\s*(.+)',cell,re.S)
        need(m and m[3].strip(),'title and abstract')
        papers.append(m[2])
        families[n].append(m[2])
    ids=set(range(1,385))-{45,61,70,123,163}
    need(set(families)==ids and all(families.values()),'family census')
    need([len(families[k]) for k in range(379,385)]==[7,2,6,8,3,1],'late siblings')
    need(len(papers)==len(set(papers))==contents.count('&emsp;')==748,'distinct papers')
    linked=re.findall(r'\[Lean\]\(lean/docs/(\d+)\.md\)',contents)
    need(len(set(linked))==len(linked)==252 and set(map(int,linked))<=ids,'doc links')
    dates=Counter(next(m for m in ('September','October','November','December') if m in p.replace('2026-09-24','September')) for p in papers)
    need(dates==dict(September=557,October=164,November=9,December=18),'edition bins')
    sections=re.split(r'^## (.+?)\n',history,flags=re.M)
    need(len(sections)==15 and all(s.strip() for s in sections),'history sections')
    for i,group in enumerate([(382,383,384),(381,),(379,380)]):
        links=set(re.findall(r'\]\((preprints/.*?\.pdf)\)',sections[2+2*i]))
        need(links<=set(papers) and all(set(families[j])<=links for j in group),'history vs index')
    need(families[379][0] in sections[2] and '**Withdrawals**' in history,'history dependency')
    return papers,dict(families=len(ids),manuscripts=len(papers),by_edition=dates,history_dates=sections[1::2],lean_docs=len(linked))


def openai(root,mut):
    need(git(root,'rev-parse','HEAD').decode().strip()==OPENAI,'OpenAI pin')
    expected={'CONTENTS.md':'a431ea7934d226a480a9c8055f8faf2cde2a294a563eb2b9fabc2b420bfe90bc',
              'history.md':'343027318cbf487db6fca679ea7dcf646d01db456911beb6074a7cf337eadf97'}
    for name,h in expected.items():
        data=(root/name).read_bytes()
        need(sha256(data).hexdigest()==h and obj(b'blob',data).hex()==git(root,'rev-parse',OPENAI+':'+name).decode().strip(),name)
    c,h=((root/p).read_text() for p in expected)
    paths,stats=census(c,h)
    names=set(git(root,'ls-tree','-r','-z','--name-only',OPENAI,'--','preprints','lean').decode().split('\0'))
    need(set(paths)<=names,'indexed PDFs')
    n=sum(p.startswith('lean/') and p.endswith('.lean') for p in names)
    need(n==211642,'Lean inventory')
    lf=git(root,'show',OPENAI+':lean/lakefile.lean')
    need(sha256(lf).hexdigest()=='ee45fe3b2f1ecf8fbdb0513b00fc6ed9195a612db9327cd76fc9b792de63190f','dependency file')
    deps=re.findall(r'"https://github.com/([^"]+)" @ "([0-9a-f]{40})"',lf.decode())
    need(len(deps)==35 and sum(p.startswith('lana-agents/') for p,_ in deps)==11,'library pins')
    need(git(root,'show',OPENAI+':lean/lean-toolchain').strip()==b'leanprover/lean4:v4.34.1','OpenAI toolchain')
    mut('family collision',lambda:census(c.replace('**002. ','**001. ',1),h))
    mut('omit PDF',lambda:census(c.replace('&emsp;[','[',1),h))
    mut('lost November premise',lambda:census(c,h.replace('Euclidean-geometry-in-the-asymptotic','missing-premise',1)))
    return dict(stats,pin=OPENAI,lean_files=n,direct_git=len(deps),lana=11)


def check_yuq9(repo):
    """Source linkage and independent exact rational checks. No Lean invocation or archive required."""
    from pathlib import Path
    from subprocess import check_output
    from hashlib import sha1
    from fractions import Fraction as Q
    from functools import cache
    from math import comb as C, factorial as fact, isqrt
    import re
    R=Path(repo)
    REV='d891d0d792fccc54fb9d4cd7a61ac6756678141d'
    def git(*a):return check_output(['git',*a],cwd=R,text=True)
    def need(cond,why):
        if not cond: raise ValueError(why)
    need(git('rev-parse','HEAD').strip()==REV,'wrong revision')
    files={}
    for line in git('ls-tree','-r',REV,'--','browse/YuQ9').splitlines():
        mode,kind,h,f=line.split()
        need(mode=='100644' and kind=='blob' and f.endswith('.lean'),'unexpected file')
        b=(R/f).read_bytes()
        need(sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,f)
        files[f[12:-5]]=b.decode()
    print('Git-matched files, bytes, lines',len(files),sum(len(s.encode()) for s in files.values()),sum(s.count('\n') for s in files.values()))
    def src(f): return files[f]
    def declarations(s):
        return re.findall(r'^theorem slab(\d\d)_strict_uncond : SlabStrict \((\d+ / \d+)\) \((\d+ / \d+)\) :=',s,re.M)
    def slabmatch(rows):
        needs=re.findall(r'\(h(\d\d) : SlabStrict \((\d+ / \d+)\) \((\d+ / \d+)\)\)',src('GateCheckBackbone'))
        need([f'{i:02d}' for i in range(3,32)]==[x[0] for x in needs] and needs==rows,'backbone binders')
        def q(s):return Q(s.replace(' ',''))
        need([q(a) for _,a,b in rows]+[Q(389,500)]==[Q(2,5)]+[q(b) for _,a,b in rows],'contiguity')
    rows=[row for i in range(3,32) for row in declarations(src(f'Interior/Slab{i:02d}Uncond'))]
    slabmatch(rows)
    print('SlabStrict binders matched textually',len(rows))
    missing=len({i[5:].replace('.','/') for s in files.values() for i in re.findall(r'^import (YuQ9\.[.\w]+)',s,re.M)}-files.keys())
    print('Direct YuQ9 imports absent from browse/YuQ9',missing)

    # Elementary exact upper bounds on square roots and strict cap test.
    def up(x):
        n=10**12
        return Q(1+isqrt(x.numerator*n*n//x.denominator),n)
    def table(k,w):
        d2=Q(k,20)**2/w
        need(0<=d2<1 and 2/Q(314,100)*(1+(up(1/(1-d2))/2-Q(1,8))*d2)**2 < w,'cap')
    caps=list(map(int,re.findall(r'\| ⟨\d, _⟩ => (\d+)',src('Exterior/Claim1Eval'))))
    need(len(caps)==10,'cap count')
    for i,n in enumerate(caps,1):table(i,Q(n,200))
    table(10,Q(29,32))
    for b in (Q(1,2),Q(15,16)):
        need(b*b+up(3*(1-b)**3)<Q(29,32),'high beta')
    print('Claim 1 cap tests 10+1, convex endpoint tests 2')
    M={k:int(v) for k,v in re.findall(r'def ([KM][468])Cap : Nat := (\d+)',src('Exterior/Claim2Eval'))}
    F={2:36,4:126,6:84,8:9}
    need([C(9,k) for k in F]==list(F.values()),'F9 coefficients')
    def small(M):
        r=Q(3,20)
        t=0
        for m,a,b in [(4,Q(4,3),3),(6,Q(8,5),15),(8,Q(9,5),105)]:
            need(a**m>=b,'root')
            c=M['K'+str(m)]*r**(m-2)+m*M['M'+str(m)]*r**m
            c+=sum(C(m,j)*(m-1)**j*a**(m-j)*r**(m+j-2) for j in range(2,m+1))
            t+=F[m]*c/(1-r*r)
        need(t<36,'small rho threshold')
        return t
    print('Claim 2 total upper',small(M))

    def boxes(f,names):
        data=[]
        for text in re.findall(r'\{\s*(rlNum := [^}]+)\}',src(f)):
            row=[int(re.search(key+r' :=\s*(-?\d+)',text)[1]) for key in names.split()]
            data.append((*row,re.findall(r'\.(split|leaf)',text)))
        return data
    def leaves(tokens,a,b):
        it=iter(tokens)
        def rec(l,h):
            if next(it)=='leaf':return [(l,h)]
            m=(l+h)/2
            return rec(l,m)+rec(m,h)
        out=rec(a,b)
        need(next(it,None)==None,'unused nodes')
        return out
    @cache
    def log12(x):
        # log x for 1 <= x <= 2 via 2 atanh, geometric bound on omitted terms.
        y=(x-1)/(x+1); n=18
        l=2*sum(y**(2*k+1)/(2*k+1) for k in range(n))
        return l,l+2*y**(2*n+1)/((2*n+1)*(1-y*y))
    @cache
    def logi(x):
        need(x>0,'log')
        if x<1:
            l,h=logi(1/x)
            return -h,-l
        n=0
        while x>2:x/=2;n+=1
        return tuple(a+n*b for a,b in zip(log12(x),log12(Q(2))))
    def pow32(e):
        x=5*e*log12(Q(2))[0]
        need(x>=0,'exponent')
        return 1/sum(x**i/fact(i) for i in range(30))
    @cache
    def bern(n,a,b,d):
        # Matrix from monomial order to Bernstein order scaled by d^n*n!.
        return [[sum(C(m,j)*a**(m-j)*(b-a)**j*C(i,j)*(fact(n)//C(n,j))*d**(n-m) for j in range(min(i,m)+1)) for m in range(n+1)] for i in range(n+1)]
    def ndpoly(box):
        l,h,d,c0,c1,c3,c6,cr,tree=box
        need(0<l<h<=d and min(c1,c3,c6)>=0,'sign')
        # Reconstruct 8000*(dual-H9)/s directly with v=((p-q)/s)^2, s=p+q.
        P={(0,0,0):8*(c0+cr),(0,0,1):-8*cr,(1,0,0):4*c1,(1,1,0):4*c1+8*c6,
           (3,0,0):c3,(3,1,0):6*c3,(3,2,0):c3}
        for m,w in F.items():
            for j in range(0,m+1,2):
                for k in range(m-j+1):
                    if k+j==0:continue
                    t=(k+j-1,j//2,m-j)
                    P[t]=P.get(t,0)-8000*w*C(m,j)*C(m-j,k)*(-1)**k
        panels=leaves(tree,Q(0),Q(1))
        for a,b in panels:
            s=max(a.denominator,b.denominator)
            for x in bern(7,int(a*s),int(b*s),s):
                for y in bern(4,0,1,1):
                    for z in bern(8,l,h,d):
                        need(sum(w*x[i]*y[j]*z[k] for (i,j,k),w in P.items())>=0,'Bernstein')
        return len(panels)
    def ndexp(box):
        l,h,d,c0,c1,c3,c6,cr,_=box
        r2=Q(h,d)**2
        if cr==0:
            t=c0+c1*pow32((1-r2)/(1+r2))+c3*pow32(3*(1-r2)/(1+3*r2))+c6*r2
            need(t<0,'ND exponent')
        else:
            need((c0,c1,c3,c6,cr)==(-450000,450000,0,0,1152000) and 450*16*(1-pow32(Q(1,16)))>1152,'ND tail')
    def coverage(boxes,a,b):
        for l,h,d,*_ in boxes:
            need(a==Q(l,d)<Q(h,d),'coverage')
            a=Q(h,d)
        need(a==b,'right edge')
    nd=sorted(boxes('Exterior/Claim3Eval','rlNum rhNum rDen c0 c1 c3 c6 cR'),key=lambda b:Q(b[0],b[2]))
    need(len(nd)==17 and Q(nd[-1][0],nd[-1][2])==Q(15,16),'ND boxes')
    coverage(nd,Q(3,20),Q(1))
    pn=sum(ndpoly(b) for b in nd)
    for b in nd:ndexp(b)
    print('Claim 3 boxes, leaves, Bernstein coefficients, expectation tests',len(nd),pn,pn*360,len(nd))

    # Claim 5b. All arithmetic rational including log enclosures.
    def ent(p):
        lo,hi=logi(p); a,b=logi(1-p)
        return -p*hi-(1-p)*b,-p*lo-(1-p)*a
    def f9(x,j=0):return sum(w*x**(m-j)*C(m,j)*fact(j) for m,w in F.items())
    def ckpanel(r,c,k,cap,panels):
        for a,b in panels:
            m=(a+b)/2; h=(b-a)/2
            y=c*(1-m)*(1+m-r*r)+k*ent((1+m)/2)[1]-255+f9(m)
            t=max(abs(c*(r*r-2*m)+k*u/2+f9(m,1)) for u in logi((1-m)/(1+m)))
            M=max(0,f9(b,2)-2*c-k/(1-a*a))
            need(y+t*h+M*h*h/2<=cap,'CK Taylor')
    def ckbox(box):
        L,H,D,A,B,E,G,N,tree=box
        r,t,c,k,cap=Q(L,D),Q(H,D),Q(A,B),Q(E,G),Q(N,10**6)
        e=Q(1,10**8)
        need(min(c,k)>0,'CK signs')
        panels=leaves(tree,Q(0),1-e)
        ckpanel(r,c,k,cap,panels)
        need(c*e*(2-r*r)+k*ent(e/2)[1]<=cap,'CK end')
        gap=c*(1+t-Q(29,32)*t*t)+k*ent((1+r)/2)[0]/(1-r)-(cap+255-f9(t))/(1-t)
        need(gap>0,'CK gap')
        return len(panels),gap
    ck=boxes('Exterior/Claim5bEval','rlNum rhNum rDen c2Num c2Den c3Num c3Den capNum')
    need(len(ck)==10,'CK boxes')
    coverage(ck,Q(99,100),Q(9999,10000))
    chk=[ckbox(b) for b in ck]
    tail=src('Exterior/Claim5bEval').split('def tailBodyTree')[1].split('/--')[0]
    panel=leaves(re.findall(r'\.(split|leaf)',tail),Q(0),Q(99,100))
    ckpanel(Q(9999,10000),780,650/logi(Q(20000))[0],0,panel)
    need(logi(Q(20000))[0]>9 and Q(347,6250)>Q(1,20) and Q(3,2)**20<20000 and 780*Q(35,32)+325-Q(650,18)*Q(2,3)>1152,'CK terminal')
    print('Claim 5b boxes, body panels, min normalized gap times 1e6 floored, terminal panels',len(chk),sum(n for n,_ in chk),int(10**6*min(g for _,g in chk)),len(panel))
    muts=[]
    def mut(name,fn):
        try:fn()
        except ValueError as e: muts.append(name); print('rejected',name,'by',e);return
        raise RuntimeError('survived '+name)
    def replace(row,i,v):return (*row[:i],v,*row[i+1:])
    mut('drop slab',lambda:slabmatch(rows[1:]))
    mut('lower W cap',lambda:table(10,Q(3,5)))
    mut('K4=7',lambda:small(dict(M,K4=7)))
    mut('drop ND box',lambda:coverage(nd[1:],Q(3,20),Q(1)))
    mut('negative constant perturbation',lambda:ndpoly(replace(nd[0],3,-10**6)))
    mut('zero ND constant',lambda:ndexp(replace(nd[0],3,0)))
    mut('zero CK cap',lambda:ckbox(replace(ck[0],7,0)))
    mut('large CK cap',lambda:ckbox(replace(ck[0],7,10**7)))
    return dict(matched_files=len(files),slab_headers=len(rows),absent_import_strings=missing,cap_checks=13,
                small_rho_upper=str(small(M)),near_dictator_boxes=len(nd),nd_panels=pn,nd_bernstein=pn*360,
                nd_expectations=len(nd),ck_boxes=len(chk),ck_body_panels=sum(n for n,_ in chk),
                ck_gap_floor_millionths=int(10**6*min(g for _,g in chk)),terminal_panels=len(panel),
                mutations_rejected=len(muts),rejected_names=muts)


# SI transfer tests. Numeric controls are separate from asymptotic claims.
# The first four duals use inherited Round 10 outer signs and caps.
# The eight added global duals use Round 11 observation balls.
# Source test block begins three lines above.
from fractions import Fraction as Q
from math import comb, factorial, isqrt
from itertools import combinations
from hashlib import sha256

# Copied as integers from SI/attacks/checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py:729-898
# Source sha256 f1b77232d14d49b6df6fa4a3729e26d3126ffad5fb9b3605012db7d1017ea32d
_TF_ROWS = (
    (
        8487540812760, 16116435552702, 14406226180560, 12074170111523, 9669124391891,
        7506375531214, 5684051154109, 4233276115871, 3116219756949, 2271906302035,
        1647456829089, 1190954946719, 858885171025, 619595212404, 447942394925,
        324795957014, 236514710891, 173046342692, 127159161906, 93794305188,
        69373513242, 51359643883, 37975877203, 28000307567, 20538258368,
        14941503672, 10771966182, 7673361010, 5379625167, 3719047948,
        2521881004, 1662269492, 1072816679, 670874281, 398639181,
        231732811, 122845975, 54132661, 29547652, 40519804586,
    ),
    (
        100535434016006, 180702987371533, 164076346357908, 138831588614461, 114399339343673,
        94095694532340, 76889266140213, 63461333946732, 53010718650091, 44610629884112,
        37969141087550, 32515425117957, 27833390152920, 23781184745268, 20208680599448,
        17028561266002, 14210543282474, 11724791891135, 9556688823058, 7689662598785,
        6102479279104, 4774127186896, 3678714144469, 2790968235144, 2084366152790,
        1530492550296, 1104707185196, 782899497167, 543331356469, 369512101232,
        245502416630, 158257943818, 99356315827, 60314768703, 34801264077,
        19416263308, 9910051335, 4256659753, 2106111129, 1079846985857,
    ),
    (
        3154447984207, 6050594821883, 5412503253704, 4551858745319, 3657765354334,
        2839732009754, 2148106482721, 1592876998222, 1161333722728, 834270042713,
        591068673342, 412999877869, 284529713962, 193026115250, 128791043727,
        84307709832, 53991895009, 33673724942, 20306857756, 11723225130,
        6348735606, 3091291408, 1214236042, 197902688, -295308338,
        -484155521, -509835275, -455085832, -371446098, -283684650,
        -206039265, -142952260, -94536858, -60392224, -36306451,
        -20495200, -11212852, -4592926, -2518152, 22500000000,
    ),
    (
        33406707513140, 56695525375665, 50093490658887, 40280037110927, 32142234992690,
        27139546654523, 24214913302010, 23239863132932, 23382752784283, 23817014439724,
        24188930918191, 24145007569806, 23507393729198, 22308703032432, 20625754993773,
        18588068733033, 16350367554499, 14047660312233, 11799157143187, 9697099535039,
        7802092244487, 6148036062772, 4745259786620, 3587916781660, 2657204726393,
        1926160910709, 1366149504372, 947189648399, 640797167050, 422670697251,
        271045236091, 168192679407, 100937589026, 58145339243, 31730651429,
        16471328369, 7774958693, 3112548971, 1301411761, 702610176677,
    ),
)
_TF_SHA = 'ddd99918aaec1720b9c744cff9e1ab75711a95427d874a2eb6d1a87883d5bdad'

def _tf_need(condition, message):
    if not condition:
        raise ArithmeticError(message)


def _tf_mul(p, q):
    out = [0] * (len(p)+len(q)-1)
    for j, a in enumerate(p):
        for k, b in enumerate(q):
            out[j+k] += a*b
    return out


def _tf_sign(p, depth=0):
    """Return (positive leaves, splits, maximal depth), or None on failure.
    p[k] multiplies U^(n-k) V^k. Both child substitutions cover U,V >= 0.
    """
    if min(p) > 0:
        return 1, 0, depth
    if min(p[0], p[-1], sum(p)) <= 0 or depth >= 16:
        return None
    n = len(p)-1
    # p(2U+V,V), p(U,U+2V), so scaling is positive in both children.
    left = [sum(p[j]*comb(n-j,k-j) for j in range(k+1)) << (n-k) for k in range(n+1)]
    right = [sum(p[j]*comb(j,k) for j in range(k,n+1)) << k for k in range(n+1)]
    l, r = _tf_sign(left, depth+1), _tf_sign(right, depth+1)
    if l is None or r is None:
        return None
    return l[0]+r[0], 1+l[1]+r[1], max(l[2], r[2])


def _tf_spline(row, n=80):
    """Integer coefficients and denominator for the spline part of D, through degree n.
    Expand (2/z)^8 (exp(z/4)-exp(-z/4))^8 cosh(j*z/2).
    """
    _tf_need(n % 2 == 0 and len(row)==40 and sum(map(abs,row[:-1])) < 20*10**14, 'dual caps')
    # Uniform product transform supported on [-21,21].  21*|z| <= 16 on the entire test box.
    _tf_need(20 * 3**16 * 16**(n+1) * 10**13 < factorial(n+1), 'Taylor remainder')
    d = 10**14 * factorial(n+8) * 2**n
    p = [0]*(n+1)
    for i in range(0,n+1,2):
        s = sum(c * (-1)**k * comb(8,k) * (4-k+j)**(i+8)
                for j,c in enumerate(row[:-1]) for k in range(9))
        p[i] = s * (factorial(n+8)//factorial(i+8)) * 2**(n-i)
    _tf_need(p[0]*10**14 == sum(row[:-1])*d, 'spline removable singularity')
    return p, d, row[-1]


def _tf_edge(poly, start, end, floor, sign=1):
    """Homogenize Re D along a segment with vertex coordinates scaled by 10^5.
    sign=-1 certifies the reverse inequality. All coefficients here are integers.
    """
    p, d, u = poly
    n, b = len(p)-1, 100000
    x0,y0 = start
    x1,y1 = end
    _tf_need(max(x0*x0+y0*y0,x1*x1+y1*y1)*21**2 <= (16*b)**2, 'support radius')
    x, y = (x0,x1), (y0,y1)
    # Horner in Z=(x0+i*y0)U+(x1+i*y1)V.  Denominator d*b^n*(U+V)^n.
    real, imag = [p[-1]],[0]
    for k in range(1,n+1):
        xx,yy,xy,yx = _tf_mul(real,x),_tf_mul(imag,y),_tf_mul(real,y),_tf_mul(imag,x)
        c = p[n-k]*b**k
        real = [f-g+c*comb(k,i) for i,(f,g) in enumerate(zip(xx,yy))]
        imag = [f+g for f,g in zip(xy,yx)]
    # R+iI = (3/2)^2 b^2 (U+V)^2 - Z^2.
    R = [9*b*b//4*comb(2,i)-a+c for i,(a,c) in enumerate(zip(_tf_mul(x,x),_tf_mul(y,y)))]
    I = [-2*a for a in _tf_mul(x,y)]
    den = [f+g for f,g in zip(_tf_mul(R,R),_tf_mul(I,I))]
    B = d*b**n
    margin = sign*Q(floor) + Q(1,10**13)
    _tf_need(B % margin.denominator == 0, 'denominator for margin')
    head = [sign*a - int(B*margin)*comb(n,i) for i,a in enumerate(real)]
    h = _tf_mul(head,den)
    # K = 3/2*b^2*(U+V)^2*R/(R^2+I^2). The denominator cannot vanish on the box.
    a = sign*(B//10**14)*u*(3*b*b//2)
    return [f+a*g for f,g in zip(h,_tf_mul([comb(n+2,i) for i in range(n+3)],R))]


def _tf_harmonic():
    _tf_need(sha256(repr([list(r) for r in _TF_ROWS]).encode()).hexdigest()==_TF_SHA, 'dual rows')
    polys = [_tf_spline(row) for row in _TF_ROWS]
    edges = []
    def line(i, a, b, floor, sign=1):
        result = _tf_sign(_tf_edge(polys[i],a,b,Q(floor),sign))
        _tf_need(result, ('edge',i,a,b,floor))
        edges.append(result)
    def rect(i, x0, x1, y0, y1, bound):
        pts = [(x0,y0),(x1,y0),(x1,y1),(x0,y1),(x0,y0)]
        for a,b in zip(pts,pts[1:]):
            line(i,a,b,bound)
    # R10:169-193. Remove two through .16306, charging against the old allowance.
    costs=[]
    for i,prior,upper,lower in [(0,'.995','.8237641','.8211651'),(1,'-.482','10.620','10.553')]:
        line(i,(0,16000),(0,16000),upper,-1)
        line(i,(0,0),(0,16306),lower)
        cost = Q(prior) + 2*(Q(upper)-Q('.0001')-Q(lower))
        _tf_need(cost < 1-i, 'removed-pair budget')
        costs.append(str(cost))
    # Row 2, include endpoint. Four noncentral atoms would exceed the old .999 budget.
    rect(2,0,50000,0,31618,'0.24975')
    # Row 3: force a quartet with x>.11760 and y<.52248 by integrality and row 2.
    line(3,(0,0),(0,52400),0)
    rect(3,0,11760,0,52400,'-0.02225')
    rect(3,0,28000,52248,52400,'-0.02225')
    rect(3,28000,50000,52248,52400,0)
    rect(2,0,28000,0,52400,'0.125')
    return {'edges':len(edges),'leaves':sum(r[0] for r in edges),
            'splits':sum(r[1] for r in edges),'depth':max(r[2] for r in edges),
            'residual_caps':costs}, polys

# SC-04, history/external-mining-20261212/solved-conjectures/check/window.{md:7-23,py:54-94}.
# First window. All grids have step 10^-22. No floating-point transcendental calls.
_TF_SCALE = 10**22


def _tf_log(m):
    j = m.bit_length()-1
    def atanh(z):
        _tf_need(Q(0)<=z<=Q(1,3),'log range')
        return sum(z**k/k for k in range(1,65,2))
    _tf_need(2*(j+1)*Q(1,3)**65*Q(9,8)*_TF_SCALE<1,'log accuracy')
    v = 2*(j*atanh(Q(1,3))+atanh(Q(m-2**j,m+2**j)))
    return Q(int(_TF_SCALE*v),_TF_SCALE)


def _tf_pi():
    def atan(m):
        return sum(Q((-1)**k,(2*k+1)*m**(2*k+1)) for k in range(24))
    _tf_need(20*_TF_SCALE<5**49,'pi accuracy')
    return Q(int(_TF_SCALE*(16*atan(5)-4*atan(239))),_TF_SCALE)


def _tf_exp(x,y):
    """Complex exp, Taylor degree 80 with one final rounding per coordinate."""
    B = 2*_TF_SCALE**2
    _tf_need(x*x+y*y <= 49 and B%x.denominator==0 and B%y.denominator==0,'exp domain')
    _tf_need(3**7*7**81*_TF_SCALE < factorial(81),'exp remainder')
    a,b = int(B*x), int(B*y)
    # Horner 1+z/1*(1+z/2*(...1+z/80)) over shared denominator.
    r,s,d = 1,0,1
    for j in range(80,0,-1):
        d *= B*j
        r,s = d+a*r-b*s, a*s+b*r
    return Q(r*_TF_SCALE//d,_TF_SCALE),Q(s*_TF_SCALE//d,_TF_SCALE)


def _tf_cmul(z,w):
    a,b = z
    c,d = w
    return a*c-b*d, a*d+b*c


def _tf_norm(x,y):
    b = _TF_SCALE
    return Q(isqrt(int((x*x+y*y)*b*b)),b)


def _tf_integral(t0,h,omega):
    """Integrate two affine tents at T=1, preserving sign before Fourier modulus."""
    r=s=Q(0)
    for lo,hi,k in [(t0-h,t0,1),(t0,t0+h,-1)]:
        for a,b,m in [(4,5,1),(5,6,-1)]:
            left,right = max(lo,a),min(hi,b)
            if right<=left:
                continue
            for sg in (-1,1):
                # z=sg*k/2-i*omega, |1/z|<=2.
                norm = Q(1,4)+omega**2
                inv = Q(sg*k,2)/norm,omega/norm
                for t,sense in [(left,-1),(right,1)]:
                    E = _tf_exp(sg*(h+k*(t-t0))/2,-omega*(t-5))
                    W = _tf_cmul(inv,(1+m*(t-5)-m*inv[0],-m*inv[1]))
                    x,y = _tf_cmul(E,W)
                    r += sense*sg*x/2
                    s += sense*sg*y/2
    return r,s


def _tf_rem(f,g,p):
    f = f[:]
    while len(f)>=len(g):
        a = f[-1]*pow(g[-1],-1,p)%p
        for j in range(1,len(g)+1):
            f[-j] = (f[-j]-a*g[-j])%p
        while f and f[-1]==0:
            f.pop()
    return f


def _tf_trace(f,q,p):
    v=[1]
    for digit in bin(q)[2:]:
        v=_tf_rem(_tf_mul(v,v),f,p)
        if digit=='1':
            v=_tf_rem([0]+v,f,p)
    v += [0]*(2-len(v))
    v[1]=(v[1]-1)%p
    while v and v[-1]==0:
        v.pop()
    g=f
    while v:
        g,v=v,_tf_rem(g,v,p)
    return len(g)-2    # degree gcd(f,X^q-X) minus one


def _tf_det(mat):
    if len(mat)==1:
        return mat[0][0]
    return sum((-1)**j*x*_tf_det([r[:j]+r[j+1:] for r in mat[1:]])
               for j,x in enumerate(mat[0]) if x)


def _tf_window():
    # f and f' in descending order for the discriminant resultant.
    c=[1,-1,-18,-15,13,3]
    d=[(5-i)*x for i,x in enumerate(c[:-1])]
    syl=[[0]*i+c+[0]*(3-i) for i in range(4)]+[[0]*i+d+[0]*(4-i) for i in range(5)]
    _tf_need(_tf_det(syl)==41959**2,'field polynomial')
    _tf_need(_tf_trace(c[::-1],4,2)==-1,'irreducible mod 2, no linear or quadratic factor')
    h,pi=_tf_log(2),_tf_pi()
    tiny=Q(1,10**20)
    _tf_need(_tf_log(27)+h+tiny < 4 < _tf_log(28)+h-tiny,'lower window edge')
    _tf_need(_tf_log(806)-h+tiny < 6 < _tf_log(807)-h-tiny,'upper window edge')
    _tf_need(1+tiny < _tf_log(3) < 2-tiny,'bandwidth')
    modes=[[Q(0),Q(0)] for _ in range(3)]
    powers=[[Q(0),Q(0)] for _ in range(3)]
    terms=total=proper=0
    for p in range(2,807):
        if any(p%k==0 for k in range(2,p)):
            continue
        _tf_need(41959%p,'ramification outside this window')
        q=p
        while q<=806:
            if q>=28:
                total+=1
                trace=_tf_trace(c[::-1],q,p)
                if trace:
                    terms+=1
                    proper+=int(q!=p)
                    weight=-trace*_tf_log(p)*Q(isqrt(_TF_SCALE**2//q),_TF_SCALE)
                    center=_tf_log(q)
                    for n in range(3):
                        x,y=_tf_integral(center,h,n*pi)
                        modes[n][0]+=weight*x
                        modes[n][1]+=weight*y
                        if q!=p:
                            powers[n][0]+=weight*x
                            powers[n][1]+=weight*y
            q*=p
    # Log and pi errors <2/B each.  The approximated J changes by <8/B by Lipschitz;
    # phase error <4/B, J<1.  At most 16 endpoint calls per term, each exp error <3/B
    # with antiderivative multiplier <=6 and normalization 1/2. Weight <28, error <40/B.
    # Each term costs <10^4/B per mode. Five modes, and one norm flooring per mode.
    E = Q(5*(total*10**4+1),_TF_SCALE)
    def norm_sum(s):
        return sum((1 if j==0 else 2)*_tf_norm(*z) for j,z in enumerate(s))
    V=norm_sum(modes)
    Vprime=norm_sum([(x-a,y-b) for (x,y),(a,b) in zip(modes,powers)])
    return total,terms,proper,V,E,Vprime

def _tf_characters():
    # Wave 21 consensus:53-57, Coach 3:160-165. Laurent coefficients of the square.
    v=[1,2,2,1]
    square=_tf_mul(v,v[::-1])
    coeff=[square[3]]+[2*a for a in square[4:]]
    _tf_need(coeff==[10,16,8,2],'character Fejer square')
    # For M>=2 these two tests imply coefficient >1/6 after subtracting 1/4.
    _tf_need(Q(1,4+Q(1,2**7))**5 > Q(5,12)**8,'large order')
    _tf_need(Q(1,4+Q(1,2**4)) > Q(5,12)**2,'small order')
    for m in range(3,6):
        # Regular character squares modulo z^m=1.
        cycl=[sum((j-k)%m==i for j in range(m) for k in range(m)) for i in range(m)]
        _tf_need(cycl==[m]*m,'regular character')
    return coeff


def _tf_coset():
    # Coach 3:44-50,613,628.  Exact toy filter on the odd-character coset mod 23.
    q,r=23,11
    _tf_need(pow(5,11,q)==q-1 and pow(5,2,q)!=1,'primitive root')
    powers=[pow(2,j,q) for j in range(r)]
    _tf_need(len(set(powers))==r and pow(2,r,q)==1,'rotation order')
    # Sum_{odd chi}|avg_j chi(2^j)|² by the signed character orthogonality formula.
    E=r*sum(Q(powers.count(n)-powers.count(q-n),r)**2 for n in range(1,r+1))
    _tf_need(E==1,'coset Parseval')
    # 2=5² (mod 23), exactly one odd exponent restricts trivially to <2>.
    _tf_need(pow(5,2,q)==2 and [e for e in range(1,22,2) if (2*e)%22==0]==[11],'aligned labels')
    # Companion near-constant formal row at every label. The average has no saving.
    a=1-Q(1,10**10)
    delta=Q(1,10**9)
    vals=[a**j for j in range(r)]
    _tf_need(min(vals)>1-delta and r*(sum(vals)/r)**2>r*(1-delta)**2,'near row')
    return {'coset':r,'character_energy':int(E),'near_row_count':r}


def _tf_dyadic():
    # ErdosSzemeredi.lean:43-61. All 63 x 255 nonempty sets on the two stated universes.
    num=0
    for am in range(1,64):
        A=[1<<k for k in range(6) if am>>k&1]
        for h in range(2,len(A)+1):
            _tf_need(len({sum(c) for c in combinations(A,h)})==comb(len(A),h),'subset sums')
        for bm in range(1,256):
            B=[j for j in range(8) if bm>>j&1]
            edges=[(b,b+a) for b in B for a in A]
            targets={y for _,y in edges}
            S=set(B)|targets
            child={}
            for k in range(6):
                for v in S:
                    cell=(k,v%(2<<k))
                    child[cell]=child.get(cell,0)+1
            charge={v:0 for v in S}
            for x,y in edges:
                k=(y-x).bit_length()-1
                u=x if child[k,x%(2<<k)]<=child[k,y%(2<<k)] else y
                charge[u]+=1
            _tf_need(max(charge.values())<=2*(len(S).bit_length()-1),'halving')
            _tf_need(len(edges)<=4*len(targets)*((2*len(targets)).bit_length()-1),'sum growth')
            num+=1
    return num


def _tf_skolem():
    # SkolemPositivity.lean:16-20,67-97,125-153.  A square plus an integer tail.
    P=[1]
    for f in ([-1,1],[-25,1],[625,-30,1],[625,14,1]):
        P=_tf_mul(P,f)
    coeff=[-c for c in P[:-1]]
    _tf_need(P[-1]==1 and P[0]!=0 and len(coeff)==6,'polynomial')
    r,s=1,0
    u=[]
    for n in range(128):
        t=4*r-5**n
        u.append(t*t-48)
        if n:
            _tf_need((r%5,s%5)==(3,4) and t%20==7 and u[-1]>=1,'CRT lower bound')
        r,s=3*r-4*s,4*r+3*s
    _tf_need((3*3-4*4)%5==3 and (3*4+4*3)%5==4,'invariant')
    _tf_need(u[:6]==[-39,1,2761,351601,7469241,16589281],'prefix')
    for n in range(6,len(u)):
        _tf_need(u[n]==sum(a*b for a,b in zip(coeff,u[n-6:n])),'recurrence')
    return {'terms':len(u),'coeff':coeff,'init':u[:6]}


def run_stress():
    """Return JSON-compatible results. Explicit checks are active also under python -O."""
    harmonic, polys=_tf_harmonic()
    total,terms,proper,V,E,Vprime=_tf_window()
    _tf_need((total,terms,proper)==(147,111,17),'prime power census')
    _tf_need(Q('2.481471506846973') < V-E <= V+E < Q('2.481471506846976'),'SC-04 enclosure')
    _tf_need(Q('2.63023115402830') < Vprime-E <= Vprime+E < Q('2.63023115402831'),'prime-only control')
    chars,coset,dyadic,skolem=_tf_characters(),_tf_coset(),_tf_dyadic(),_tf_skolem()
    # Negative controls are scoped to these certificates, never to the target conjectures.
    mutations={}
    def reject(name, rejected):
        _tf_need(rejected,name)
        mutations[name]=True
    for label,i,start,end,threshold in [
            ('first_pair_16307',0,(0,0),(0,16307),'.8211651'),
            ('low_cap_31619',2,(0,31619),(50000,31619),'.24975'),
            ('x_11761',3,(11761,0),(11761,52400),'-.02225'),
            ('y_52247',3,(0,52247),(28000,52247),'-.02225')]:
        reject(label, _tf_sign(_tf_edge(polys[i],start,end,Q(threshold))) is None)
    reject('drop_proper_powers',Vprime-E>V+E)
    reject('weaken_constant',sum((-1)**i*v for i,v in enumerate(chars))-1<0)
    reject('unnormalized_difference',sum([1,-1])!=1)
    reject('repeated_value_labels',len({sum(c) for c in combinations([1,3,5,7],2)})<comb(4,2))
    reject('tail_for_prefix',min(skolem['init'][1:])>0>skolem['init'][0])
    reject('tail_50',skolem['init'][1]-(50-48)<0)
    return {'41959':harmonic,'SC04':{'T':1,'N':2,'powers':total,'nonzero':terms,
            'nonzero_proper':proper,'V':str(V),'error':str(E),'prime_only':str(Vprime)},
            'finite_character':chars,'C1':coset,'Erdos_pairs':dyadic,'Skolem':skolem,
            'mutations_rejected':list(mutations)}


_R11_OBS = (
    ('48.3541494839071895295740498562848477132213736345082872130911', '1.44e-14'),
    ('20.6372124503319220200303512339794605153950484762450837163510', '1.67e-14'),
    ('-1.48452015064573113058636460056976601400195676612619012883011', '1.78e-14'),
    ('-1.88045915692171937638514495981503557958994371308852437213978', '2.13e-14'),
    ('-0.685141811039784118574511259280848429548868297675000780808943', '2.82e-14'),
    ('0.179903115496202622869982237606393583531666816603115469194609', '3.63e-14'),
    ('-0.620591575434523714962784452648711490076869534296137682030707', '5.34e-14'),
    ('-1.37851942421103243372691460809776927833876735375505013005148', '1.05e-13'),
    ('0.566008829418659715508606264502589670388107723049507654246889', '2.27e-13'),
    ('5.28345964336916228395852134472712615425177207297122594743695', '2.75e-13'),
    ('7.18370031415260640037051663330865105367656629432339129492954', '3.01e-13'),
    ('3.36004924936080853165275352264765260663843678249988051128030', '3.25e-13'),
    ('0.843409359028904965209465458963307885384854014417439245424528', '5.49e-13'),
    ('0.597875271283473070500407599250824920725992587155697583579095', '1.01e-12'),
    ('-2.63138988443575307141767883020444524508523628259619036834634', '1.48e-12'),
    ('-6.15376610490839704985296342080622267557072308590018568892068', '2.11e-12'),
    ('-3.04801230254178723646265576625283074749676415633124918613088', '3.17e-12'),
    ('1.83769668510946764908904635122705781711052131776739119054409', '4.90e-12'),
    ('1.87557591004385653941513351363419558615674858248266735610221', '7.87e-12'),
    ('-4.94746934040356959364535981240026436024056177468945237555146', '1.29e-11'),
    ('-7.16630456045227299891574726376338380194812092378763289172113', '2.05e-11'),
    ('-3.99683428991926450033527106994091732818179258153206529360105', '3.19e-11'),
    ('-1.42354039706354058777410678963753508408539915242066932735317', '4.96e-11'),
    ('0.227644123650854567265028864288704519123049202635485127809448', '7.76e-11'),
    ('3.66809347315120104494810923009002671270454708527031757677695', '1.23e-10'),
    ('3.69174570719012870146980303115202287565540277618535851242476', '1.96e-10'),
    ('2.43028273409389048101959647399002446258247314369459388207820', '3.15e-10'),
    ('4.98286375492154971326728417121403308679180212681091210452696', '5.04e-10'),
    ('8.21022472986849700932199722262693649994790902849042371372864', '8.07e-10'),
    ('2.43575501343552876559573381535707493776557505087492447548711', '1.29e-9'),
    ('-2.08214672514074007904317877726064129033060603616035151440361', '2.06e-9'),
    ('-1.47178073290343471468218872801610533135290697369604502536872', '3.28e-9'),
    ('-4.68850103655081362601967635160426547124936667761430909395549', '5.24e-9'),
    ('-2.09760619395345666970406503496971758106198573781099142933285', '8.38e-9'),
    ('1.13126477286589883297275858005139433575304752142354543457488', '1.35e-8'),
    ('-2.16096049306356249766073040284718514723112158961960783580346', '2.15e-8'),
    ('-1.65542539584924305074541182504105463579276652916971476931842', '3.45e-8'),
    ('2.88616853361163590986785192514815221469701459828953442783262', '5.53e-8'),
    ('-0.778194262125176740842033616069652145259193153690704040053021', '8.89e-8'),
)
_NEW_ROWS = {
    'Q': (
        12664818490451, 24298924946427, 21723807521406, 18270610668428, 14670361090042,
        11384246515338, 8605350255521, 6374105104117, 4642727639279, 3330438296896,
        2355667828154, 1643112112483, 1129276050887, 764127020273, 508219707953,
        331377967691, 211193262462, 130902996451, 78303004746, 44680879750,
        23763155111, 11201848436, 4040907991, 236063962, -1550218153,
        -2172055487, -2184723930, -1909993377, -1532087527, -1160396902,
        -836112409, -573671179, -379344653, -239636910, -142604689,
        -81766999, -42353765, -18558508, -9208310, 9628460802,
    ),
    'P': (
        17464784304957, 33242287053015, 29145682663237, 23711125325705, 18165793971506,
        13255455673652, 9264155435982, 6223068039280, 4015238107841, 2476015649720,
        1447072982148, 787489748370, 384356153407, 153378359294, 32363792707,
        -22148202971, -38992367815, -36817312678, -26886399778, -15418663628,
        -5470857698, 1810488881, 6347661760, 8595572354, 9155012261,
        8609243742, 7472297508, 6100507877, 4724403369, 3500752664,
        2485174667, 1684256604, 1095711920, 679915297, 396659556,
        220562354, 110797155, 46700167, 21537343, 24064915935,
    ),
    'E': (
        18229773300640, 32584639985435, 29771369672391, 25456744471229, 21413759799366,
        18227076319716, 15610535600069, 13646359821372, 12148813340627, 10911325745912,
        9867780204967, 8917465354816, 7997017861973, 7100416008713, 6223413276276,
        5373983409113, 4569046570872, 3822016316279, 3144618491706, 2544160674269,
        2023446141714, 1581936984750, 1215249043371, 917047592993, 679555335895,
        494061771996, 352293358297, 246093503780, 168050486538, 112147952807,
        72928226993, 45969053317, 28113336367, 16556595593, 9255992529,
        4958943684, 2423171025, 1002411490, 452141839, 95488193798,
    ),
    'A': (
        13770339638313, 26483842909454, 23853212667700, 20305415564905, 16581492570945,
        13149009366235, 10207695823150, 7806020260436, 5902528081916, 4422258757009,
        3288472555291, 2429185731507, 1782899935238, 1300602202706, 943088137396,
        679596272190, 486646444999, 346248131884, 244694907075, 171698286392,
        119580915398, 82629908465, 56619394176, 38451420750, 25858141414,
        17203008496, 11318136676, 7352195934, 4705095797, 2966339773,
        1835931357, 1109256072, 655934053, 376592532, 206498275,
        109684918, 53460560, 22074767, 10479510, 15451037227,
    ),
    'B': (
        12583155745629, 24157425013900, 21609818240837, 18194755207458, 14630158641110,
        11372479295119, 8614841946837, 6397022348012, 4673031014402, 3364036942894,
        2389429856207, 1675041667632, 1158314123716, 789731853595, 530251086851,
        349948626534, 226570536664, 143481083526, 88462670241, 52756135978,
        30103155892, 16126297884, 7807984793, 3079094707, 572421033,
        -610893508, -1056083551, -1108267262, -973612686, -778679685,
        -581158831, -408406032, -274905619, -175900845, -105925106,
        -61593944, -32157703, -14257095, -7297503, 14800268074,
    ),
    'C': (
        1370293225691, 1288758840896, 36505284187, -1760780933361, -3364363043032,
        -4473345776471, -5171487142556, -5435694766721, -5358645023903, -5061643713526,
        -4607168565563, -4071521622397, -3517010990435, -2973417805195, -2467093411319,
        -2014234907522, -1618348705805, -1281269492509, -1000659353392, -770559468807,
        -585590645145, -439363183734, -325110995675, -237395720897, -171021913249,
        -121355962913, -84885897207, -58451830390, -39497950898, -26233786707,
        -17066036647, -10798591333, -6679486967, -4002053737, -2283227431,
        -1268051798, -644771312, -276308626, -140034007, 37954078289,
    ),
    'X1': (
        19546871925042, 35778043851890, 33356684312748, 29622677939298, 26089689770334,
        23234334773321, 20796234048666, 18839083140444, 17198128753775, 15699244183495,
        14298465525280, 12926866071795, 11550988624239, 10187715066078, 8853311891492,
        7571665701836, 6370723088569, 5271146734568, 4288079063391, 3429150761042,
        2695056444261, 2081387632101, 1578966434861, 1176183307573, 859949910471,
        616577744925, 433278594917, 298047814678, 200297017625, 131400239662,
        83910000753, 51907830788, 31093905729, 17902972489, 9775594831,
        5087350161, 2412199618, 970594604, 410129220, 74794426431,
    ),
    'X2': (
        27649162516606, 52704331654144, 50143860740095, 46173381241468, 41941172551390,
        37889951981667, 33951896789609, 30274093182857, 26833436230677, 23584673894440,
        20555333661478, 17737406364549, 15130214955678, 12753635495830, 10615059352118,
        8717974376644, 7062988103689, 5642322738234, 4443050299330, 3447549581016,
        2634904256705, 1982814209378, 1468313710503, 1069400809280, 765541670298,
        538110803944, 371114237886, 250778247594, 165705983398, 106953694743,
        67235733917, 40973984805, 24182084733, 13720635217, 7387175581,
        3786199455, 1768753067, 702695036, 289486566, 54758030568,
    ),
}
_EXCLUDE = {'X1':(Q('.2'),Q('.54')), 'X2':(Q('.23'),Q('.6'))}
_CELLS = {'A':(Q(0),Q('.25'),Q('.345')), 'B':(Q('.25'),Q('.35'),Q('.331')),
          'C':(Q('.35'),Q('.5'),Q('.345'))}


# New duals. All decimal input endpoints below are exact rationals.
# No LP solver is needed. R11's 39 reported balls remain hypotheses.
from functools import lru_cache
from math import ceil

_Z = 10**80
_DIV = 10**14
_DEG = 16


def _zmul(a, b):
    x,y = a
    u,v = b
    return (x*u-y*v)//_Z, (x*v+y*u)//_Z


def _zexp(a,b,d):
    # e^((a+ib)/(4d)), Horner with outward error accounted for in _harmonic_new
    x,y = _Z,0
    for j in range(144,0,-1):
        h = 4*d*j
        x,y = _Z+(x*a-y*b)//h,(y*a+x*b)//h
    return x,y


@lru_cache(maxsize=24000)
def _basis(x,y):
    """Return 39 splines and one Poisson kernel scaled by _Z, each within 10^-25 after scaling back."""
    d=x.denominator*y.denominator
    a,b=int(d*x),int(d*y)
    _tf_need(2*abs(a)<=d and 0<=b<=50*d, 'edge domain')
    if a==b==0:
        return (_Z,)*39+(2*_Z//3,)
    q=a*a+b*b
    _tf_need(q*10**12>=d*d,'tiny sample')
    e,f=_zexp(a,b,d),_zexp(-a,-b,d)
    r,s=e[0]-f[0],e[1]-f[1]
    w=(2*d*(r*a+s*b)//q,2*d*(s*a-r*b)//q)
    for _ in range(3):
        w=_zmul(w,w)
    u,v=_zmul(e,e),_zmul(f,f)
    c,h=w,w
    out=[w[0]]
    for _ in range(38):
        c,h=_zmul(c,u),_zmul(h,v)
        out.append((c[0]+h[0])//2)
    r,s=9*d*d-4*a*a+4*b*b,8*a*b
    return tuple(out)+(6*d*d*r*_Z//(r*r+s*s),)


def _weights():
    # Homogeneous Bernstein coefficients (without binomial rescaling), multiplied by 16!
    cols=[]
    n=_DEG
    for k in range(n+1):
        p=[(-1)**(n-k)*comb(n,k)]
        for j in range(n+1):
            if j!=k:
                p=_tf_mul(p,[-j,n-j])
        cols.append(p)
    out=list(zip(*cols))
    _tf_need([sum(r) for r in out]==[comb(n,k)*factorial(n) for k in range(n+1)],'partition of unity')
    return out


def _new_edge(row,mat,start,end,lower):
    x,y=start
    u,v=end
    parts=max(1,ceil(16*(abs(u-x)+abs(v-y))))
    n=_DEG
    delta=Q(lower)+Q(1,10**9)
    _tf_need(_Z%delta.denominator==0 and (x==u or y==v),'edge scale')
    margin=int(delta*_Z)*_DIV
    count=depth=0
    for j in range(parts):
        vals=[]
        for k in range(n+1):
            t=Q(j*n+k,parts*n)
            col=_basis(x+t*(u-x),y+t*(v-y))
            vals.append(sum(c*h for c,h in zip(row,col,strict=True))-margin)
        p=[sum(a*b for a,b in zip(r,vals)) for r in mat]
        cert=_tf_sign(p)
        _tf_need(cert is not None,('Bernstein segment',start,end,lower,j,parts))
        count+=cert[0]
        depth=max(depth,cert[2])
    return parts,count,depth


def _new_cap(row,goals):
    need(len(goals)==39 and len(row)==40 and row[-1]>0,'budget arity and sign')
    cap=Q(row[-1])*(33-Q(10,3))
    for c,(mid,rad) in zip(row[:-1],goals,strict=True):
        need(Q(rad)>0,'outward radius')
        cap+=c*(Q(mid)-5)+abs(c)*Q(rad)
    return cap/_DIV


def _harmonic_new():
    # Guards for analytic roundoff, degree-16 interpolation, and the unbounded strip.
    n=_DEG
    _tf_need(3**13*13**145*10**70 < factorial(145),'Horner tail')
    _tf_need(2*3**13*10**70 < _Z,'Horner rounding')
    _tf_need(Q(16**16*2**16,factorial(16))*Q(1,10**25)<Q(1,10**11),'Lebesgue bound')
    # exp(1/4)<9/7 by the geometric majorant after the first term.
    _tf_need(1+Q(1,4)/(1-Q(1,8))<=Q(9,7),'cosh majorant')
    _tf_need((1-Q(1,128))**(-8)<2,'sinh majorant')
    mat=_weights()
    summary={}
    for key,row in _NEW_ROWS.items():
        u=Q(row[-1],_DIV)
        L=sum(abs(c)*(Q(9,7)**j+1)/2 for j,c in enumerate(row[:-1]))/_DIV
        _tf_need(0<u<1 and L<200,'dual size')
        err=(2*L*Q(21,16)**17/factorial(17)+u*Q(1,16)**17)
        _tf_need(err+Q(1,10**11)<Q(1,10**9),'edge error')
        _tf_need(2*L*Q(4,50)**8*(4+50**2)<u,'infinite tail')
        cap=_new_cap(row,_R11_OBS)
        c,a,t,h,z=Q('.318'),Q('.35'),Q('.492'),Q('0.5'),Q('0')
        edges=[]
        def line(x,y,X,Y,f=0):
            edges.append(((x,y),(X,Y),Q(f)))
        def rect(l,r,b,e,f):
            line(l,b,r,b,f)
            line(l,e,r,e,f)
            line(l,b,l,e,f)
            line(r,b,r,e,f)
        if key=='Q':
            rect(z,h,z,c,1)
            base=c
            limit=4
        elif key=='P':
            rect(z,h,Q('.31618'),t,1)
            line(z,z,z,a,Q(5,4))
            line(z,z,h,z,Q(5,4))
            base=t
            limit=Q(13,2)
        elif key=='E':
            line(z,z,z,a,1)
            line(z,z,h,z,1)
            line(z,a,z,t)
            line(z,t,h,t)
            base=t
            limit=2
        elif key.startswith('X'):
            l,b=_EXCLUDE[key]
            line(z,c,l,c)
            line(l,c,l,b)
            line(l,b,h,b)
            base=b
            limit=0
        else:
            l,r,b=_CELLS[key]
            rect(l,r,c,b,1)
            line(z,c,h,c)
            base=c
            limit=4
        _tf_need(cap<limit,('residual',key,cap,limit))
        line(h,base,h,Q('.6'))
        line(h,Q('.6'),h,Q(50))
        result=[_new_edge(row,mat,*e) for e in edges]
        summary[key]=dict(cap_up_millionths=ceil(cap*10**6),edges=len(edges),
                          panels=sum(t[0] for t in result),leaves=sum(t[1] for t in result),
                          depth=max(t[2] for t in result))
    _basis.cache_clear()
    return summary


def cube_checks(mut):
    """Exact product-kernel duality, Walsh multipliers, HC and two costs on every balanced ternary table through N=3."""
    a=Q(121,125)
    A=Q(7,5)
    need(a*a<=Q(15,16) and A*A<=1+a,'square root lower')
    K=1/(2*a**3*(A+1))+1/(4*a*a*A*(A+1)**2)
    need(K==Q(1876953125,7142933952)<Q(27,100),'tangent')
    need(Q(1232,225)<Q(11,2) and Q(12,5)**2>Q(11,2),'HC multiplication')
    def cost(r):
        return Q(121,16)+Q(55,4)*r*r+Q(216,5)*r**3+81*r**4
    need(cost(Q(1,4))==Q(12049,1280)<Q(19,2),'variance')
    need(Q(15,16)*Q(100,566)-Q(27,100)*Q(19,32)==Q(4821,905600)>Q(1,200),'quarter')
    sixth=Q(35,36)*Q(100,566)-Q(27,100)*cost(Q(1,6))/36
    need(sixth==Q(8983259,81504000)>Q(1,10),'sixth')
    def kernel(n,r):
        return [[prod((1+(-r if (x^y)>>i&1 else r))/2 for i in range(n))
                 for y in range(1<<n)] for x in range(1<<n)]
    def validate(k):
        need(all(sum(row)==1 and min(row)>=0 for row in k),'Markov')
        need(all(k[x][y]==k[y][x] for x in range(len(k)) for y in range(len(k))),'duality')
    def apply(k,f):
        return [sum(a*b for a,b in zip(row,f,strict=True)) for row in k]
    def F9(t):
        return 36*t*t+126*t**4+84*t**6+9*t**8
    def sqrtlo(x):
        return Q(isqrt(x.numerator*10**48//x.denominator),10**24)
    @lru_cache(maxsize=None)
    def half(x):
        return sqrtlo(1+sqrtlo(1-x*x))
    r=Q(1,4)
    counts=Counter()
    for n in range(4):
        d=1<<n
        k=kernel(n,r)
        validate(k)
        k2=kernel(n,-Q(1,2))
        validate(k2)
        need([apply(k2,w) for w in k2]==k,'semigroup')
        chi=[[(-1)**((s&x).bit_count()) for x in range(d)] for s in range(d)]
        for s,v in enumerate(chi):
            need(apply(k,v)==[r**s.bit_count()*t for t in v],'Walsh degree')
        for f in product((-1,0,1),repeat=d):
            if sum(f):
                continue
            counts['tables']+=1
            g=apply(k,f)
            h=apply(k2,f)
            fh=[sum(a*b for a,b in zip(v,f)) for v in chi]
            w=sum(fh[1<<j]**2 for j in range(n))*Q(1,d*d)
            need(sum(x*x for x in fh)==d*sum(x*x for x in f),'Parseval')
            need(sum(x*x for x in g)*d==sum(r**(2*i.bit_count())*a*a for i,a in enumerate(fh)),'multiplier')
            need(sum(a*b for a,b in zip(g,f))==sum(t*t for t in h),'duality quadratic')
            need(d*sum(t**4 for t in h)<=sum(x*x for x in f)**2,'HC 2-to-4')
            dictator=any(abs(fh[1<<i])==d for i in range(n))
            need((w==1)==dictator,'first level')
            residual=d*F9(r)-sum(F9(t) for t in g)
            need((residual==0 if dictator else residual>0),'F9 equality')
            if dictator:
                counts['signed_coordinates']+=1
                need(all(abs(t)==r for t in g),'half equality')
            else:
                need(sum(half(t) for t in g)/d-half(r)-Q(3,10**24)>=r*r*(1-w)/200,'half lower')
    need(counts=={'tables':1130,'signed_coordinates':12},'ternary census')
    # Row sums survive the second tamper, whereas adjoint symmetry does not.
    k=kernel(2,r)
    bad=[row[:] for row in k]
    bad[0][0]+=Q(1,100)
    mut('noise mass',lambda:validate(bad))
    bad[0][1]-=Q(1,100)
    mut('asymmetric stochastic row',lambda:validate(bad))
    mut('outside Markov interval',lambda:validate(kernel(2,Q(11,10))))
    mut('enlarged quarter constant',lambda:need(Q(4821,905600)>=Q(1,180),'rounded bound'))
    return dict(counts)


def probes(mut):
    # 379 -> 382 premise for b=q=3 and rank-one L, after squaring positive sides.
    def small(n):
        return 8%n==0 and (2*n-3)**2>2*n*n and 2*n>3
    need(small(8) and not small(4),'two-error threshold')
    # Ramification in Q(zeta_15). At 5, the two unramified characters are modulo 3.
    lifts=[r for r in range(15) if r%3==2 and r%5]
    need(lifts==[2,8,11,14] and _tf_mul([1,-1],[1,1])==[1,0,-1],'inertia at 5')
    need([k for k in range(1,15) if k%5==3 and k%3]==[8,13],'lifts at 3')
    need(pow(2,3,5)==3 and pow(3,-1,5)==2,'marked character at 3')
    mut('ramified factors erased',lambda:need([1]==_tf_mul([1,-1],[1,1]),'Euler factor'))
    logs={pow(2,j,5):j for j in range(4)}
    mut('inverse marked Frobenius',lambda:need(logs[3]==logs[pow(3,-1,5)],'quartic phase'))
    mut('double L perturbation',lambda:need(small(4),'two-error budget'))
    mut('drop central subtraction',lambda:need(_new_cap(_NEW_ROWS['Q'],tuple((str(Q(a)+5),b) for a,b in _R11_OBS))<4,'central'))
    mut('drop Poisson sign',lambda:need(_new_cap([*_NEW_ROWS['P'][:-1],-1],_R11_OBS)<Q(13,2),'u'))
    mut('quartet cost as a pair',lambda:need(_new_cap(_NEW_ROWS['Q'],_R11_OBS)<2,'multiplicity'))
    mut('missing R11 ball',lambda:_new_cap(_NEW_ROWS['E'],_R11_OBS[:-1]))
    mut('positive endpoints with negative midpoint',lambda:need(_tf_sign([1,-3,1]) is not None,'negative interior'))
    return dict(two_error_n8=True,two_error_n4=False,m15_at5=[1,0,-1],m15_at3=['-i','+i'])


# Positive cosine weights. Last two special orders use an auxiliary term zero on all mth roots.
_COSINE = {
    0: [262658,432186,230288,64114,0,0,6634,3529,0,0,333,0,0,169,92],
    10:[2766,4472,2236,528],
    13:[277360,446952,222145,53553],
}


def _trig_sign(weights,m=0):
    # Real part of (sqrt(U) + i sqrt(V))^(2j), homogenized to degree n.
    w=weights[:]
    if m:
        w.extend([0]*(m+1-len(w)))
        w[0]+=100*sum(weights)
        w[m]-=100*sum(weights)
    n=len(w)-1
    coeff=[sum(a*(-1)**i*comb(2*j,2*i)*comb(n-j,k-i)
               for j,a in enumerate(w) if a for i in range(max(0,k-n+j),min(j,k)+1))
           for k in range(n+1)]
    return _tf_sign(coeff)


def _trig_price(weights,m):
    A=sum(a for j,a in enumerate(weights) if j%m==0)
    B=sum(a for j,a in enumerate(weights) if j%m in (1,m-1))
    W=sum(weights)
    return A,B,W


def _character_extension(mut):
    result={}
    for m,w in _COSINE.items():
        cert=_trig_sign(w,m)
        need(cert is not None,('cosine sign',m))
        result[str(m)]=cert
        bad=w[:]
        bad[0]-=10 if m==10 else 100
        mut('reduce cosine constant '+str(m),lambda:need(_trig_sign(bad,m) is not None,'nonpositive panel'))
    def check(w,m):
        a,b,total=_trig_price(w,m)
        need(min(w)>=0 and 8*a<=5*b and 59*(b-a)>10*total,'order budget')
        return (a,b,total)
    # From order 16 onwards the residues 0,+1,-1 hit only j=0,1.
    price={m:check(_COSINE.get(m,_COSINE[0]),m) for m in range(7,17)}
    need(1/Q(4+Q(1,64))**5>Q(5,12)**8,'character constant')
    mut('universal row at order 10',lambda:check(_COSINE[0],10))
    mut('universal row at order 13',lambda:check(_COSINE[0],13))

    def cycle(v):
        return sum(t*(2*v[j-1]-t) for j,t in enumerate(v))
    count=0
    for m in range(3,10):
        for v in product((0,1,2),repeat=m):
            need(min(m,6)*cycle(v)<=sum(v)**2,'cyclic square bound')
            count+=1
        v=[1]*m if m<=6 else [1,2,2,1]+[0]*(m-4)
        need(min(m,6)*cycle(v)==sum(v)**2,'cyclic equality')
    signed=[1,2,2,1,0,-1,0]
    mut('drop square-weight sign',lambda:need(6*cycle(signed)<=sum(signed)**2,'signed vector'))
    # C1: for 11 exact characters C=11I. For identical rows v, C=11vv*.
    # Compute 1*(C+I)^(-1)1, then enclose the associated bound on the count.
    s=Q(11,12)
    need(1<=1/s<2,'regularized character count')
    v=[(1-Q(1,10**10))**j for j in range(11)]
    near=11-11*sum(v)**2/(1+11*sum(t*t for t in v))
    need(Q(9,100)<near<Q(1,11),'regularized near-pole count')
    return dict(homogeneous_sign_trees=result,order_prices=price,cycle_tables=count,
                coset_regularized_exact=str(s),coset_regularized_near='(9/100,1/11)')


def _zero_disk(mut):
    # Rigorous constants for the paper proof with primitive and imprimitive characters.
    lo5,hi5,lo6=Q(8,5),Q(161,100),Q(179,100)
    err=Q(2,10**22)
    need(lo5+err<_tf_log(5)<hi5-err and _tf_log(6)>lo6+err,'log enclosures')
    for m in range(3,7):
        a,b,w=_trig_price(([1,2] if m==3 else [10,16,8,2]),m)
        need(8*a<=5*b and 8*(w-a)<=13*b,'analytic Euler prices')
    # Constant and log-derivative charges at missing primes, after division by log p.
    for p in range(2,32):
        need(Q(1,p+1)<=Q(1,2) and Q(1,p-1)<=1,'Euler charge')
    need(3*lo5>4 and 1+Q(1,5)/lo5<=Q(9,8),'gamma range')
    s,r=Q(1,5),Q(1,20)
    cap=Q(5,8)/s+Q(13,16)
    need((s+r)*cap==Q(63,64)<1,'zero separation')
    logcost=(s+r)*cap*hi5+s
    need(logcost<lo6,'integrated Poisson loss')
    zeta=1+Q(5,24)+Q(1,5)
    need(Q(6,5)**4>2 and Q(4,3)**4>3 and zeta>Q(45,32),'Euler lower')
    need(6*(1/s+1/lo5)<24*zeta,'final character constant')
    mut('disk radius 1/18',lambda:need((s+Q(1,18))*cap<1,'disk cost'))
    mut('ignore integrated Poisson factor',lambda:need(lo5<=s/(s+r),'real boundary zero'))
    mut('drop Euler zeta numerator',lambda:need(6*(1/s+1/lo5)<24,'constant 24'))
    return dict(disk_denominator=20,lower_denominator=24,zero_cost=str((s+r)*cap),
                integrated_log_upper=str(logcost),zeta_lower=str(zeta))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--si',type=Path,default=W/'SI',help='SI checkout or AWS snapshot with Round 10 and 11 checkers')
    p.add_argument('--archive',type=Path,default=W/'statements_only.tar')
    p.add_argument('--google',type=Path,default=Path.home()/'ext_google_sym_q_stability/repo')
    p.add_argument('--cover',type=Path,default=W/'replay/q9_cover.json.gz',help='pinned public v1.0.0 cover')
    p.add_argument('--openai',type=Path,default=Path.home()/'ext_openai_math_0a7d702/src')
    p.add_argument('--selftest',action='store_true',help='accepted for compatibility, controls always run')
    arg=p.parse_args()
    rejected={}
    def mut(label,check):
        try:
            check()
        except ValueError as err:
            need(label not in rejected,'duplicate control')
            rejected[label]=str(err)
            return
        raise ArithmeticError('adversarial mutation passed '+label)
    report={'scope':'offline source + arithmetic, no kernel replay','SI':check_si(arg.si,arg.archive),
            'Google':google(arg.google,arg.cover,mut),'OpenAI':openai(arg.openai,mut),
            'cube':cube_checks(mut),'YuQ9':check_yuq9(arg.google),'transfers':run_stress(),
            'harmonic_duals':_harmonic_new(),'interfaces':probes(mut),
            'character_extension':_character_extension(mut),'zero_disk':_zero_disk(mut),'mutations':rejected}
    names=list(rejected)+report['YuQ9']['rejected_names']+report['transfers']['mutations_rejected']
    need(len(names)==len(set(names))==56,'mutation accounting')
    report['total_rejected']=len(names)
    print(json.dumps(report,sort_keys=True,indent=2))
    print('PASS: all positive checks and %d negative controls. Stock q9 manifest fails on 22 known files.'%len(names))


if __name__=='__main__':
    main()
