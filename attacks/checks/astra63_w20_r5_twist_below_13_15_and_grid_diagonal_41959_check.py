#!/usr/bin/env python3
"""Independent finite checks for the sparse information barrier and the signed grid.

Run with the authenticated prime CSV as positional argument, python-flint and gp.
Regenerate deterministic shards in a writable scratch directory; no project imports.
Assertions are part of the test. --selftest also checks adversarial mutations.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
import subprocess
from flint import arb as A, acb as C, ctx

if not __debug__:
    raise SystemExit('run without optimization')
ctx.prec = 176
LEDGER='beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b'
P = 41959
CHECKS=[]
def reject(name,accepted):
    assert not accepted, name
    CHECKS.append(name)

# Same oriented determinant chart as Round 4, returning *ledger* coordinates.
# The extension deliberately overlaps the input and rechecks its convention.
GP=r'''
B=[-1112,3715,4712,-6438,37630;-16659,-454,-42004,9732,-15159;2316,20185,-31548,17031,-37018;995,3581,-292,1610,-3258;-166,-1483,1609,-1112,2146];
h=x^5-x^4-18*x^3-15*x^2+13*x+3; P=41959;
tr(p)={
 my(F=factormod(h,p)[,1],d=poldegree(F[#F]),v,T,u,c,W,b=[2,1,3,4,5],e);
 if(d==2,return(0));
 if(d==1,v=vector(5,i,-polcoef(F[i],0)),u=ffgen(F[#F],'t);v=concat(vector(d,j,u^(p^(j-1))),vector(5-d,i,-polcoef(F[i],0)+0*u)));
 T=matrix(5,5,i,j,v[i]^(j-1));c=matdet(T);
 if(c==-P,T=matrix(5,5,i,j,T[b[i],j])); if(matdet(T)!=P,error("orientation",p));
 for(k=0,119,b=numtoperm(5,k);if(permsign(b)<0,next);
   W=-2*matdet(P*matid(5)+matrix(5,5,i,j,T[b[i],j])*B); if(W!=0,break));
 if(W==0,error("chart",p));e=2*issquare(W)-1;
 if(d==1,return(2*e)); if(d==3,return(-e)); if(d!=5,error("type",p));
 if(c==P,return(-3*e),return(-4*e))
};
forprime(p=lo,hi,print(p,",",tr(p)))
'''
# Class code 3 = phi, 4 = phi' ; -4 has ledger (-1,1).
def shard(bounds):
    lo,hi=bounds
    out=Path('classes_%d_%d.csv'%bounds)
    if not out.exists():
        tmp=out.with_suffix('.part')
        with tmp.open('wb') as handle:
            job=subprocess.run(['gp','-fq','-s','96M'],input=('lo=%d;hi=%d;\n'%bounds+GP).encode(),stdout=handle,stderr=subprocess.PIPE,check=True)
        if job.stderr: raise ValueError(job.stderr[:300])
        tmp.rename(out)
    return out

def collect(workers):
    bounds=[(1990000,2000000)]+[(i+1,i+2000000) for i in range(2000000,86000000,2000000)]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        paths=list(pool.map(shard,bounds))
    digest=sha256()
    for path in paths:digest.update(path.read_bytes())
    print('GP extended class SHA256',digest.hexdigest(),flush=True)
    return paths,digest.hexdigest()
EXT='65089972d4415a0eef5ae7e1d0ecd447caa13758170b3338e50bd6e21c327547'
CUT=86_000_000
CODES=(0,1,-1,2,-2,3,-3,4,-4)
# a = x + y*phi ; the second embedding is x + y*(1-phi).
def xy(c):
    if abs(c)<=2:return c,0
    z=1 if c>0 else -1
    return (0,z) if abs(c)==3 else (z,-z)

def rows(path):
    with path.open('rb') as f:
        for l in f:
            p,z=l.split(b',');yield int(p),int(z)

def source(paths):
    for i,path in enumerate(paths):
        if i==0:
            for l in path.read_bytes().splitlines():
                p,o,w,x,y=map(int,l.split(b','))
                if p==P:
                    assert o==0
                else:
                    code={(0,1):3,(1,-1):4,(0,-1):-3,(-1,1):-4}.get((x,y),x)
                    assert xy(code)==(x,y)
                    assert o=={0:4,1:6,-1:3,2:1,-2:2,3:10,4:10,-3:5,-4:5}[code]
                    assert w==(1 if abs(code)==3 else -1 if abs(code)==4 else 0)
                    yield p,code
        else:yield from rows(path)

def integer(x):
    v=x.floor().unique_fmpz();assert v is not None;return int(v)

def verify_source(path,workers):
    assert sha256(path.read_bytes()).hexdigest()==LEDGER
    extra,digest=collect(workers); assert digest==EXT
    orig=list(source([path]));assert len(orig)==148932
    overlap=list(rows(extra[0]));assert len(overlap)==714 and orig[-714:]==overlap
    paths=[path]+extra[1:]
    mask=bytearray(b'\1')*(CUT+1);mask[:2]=b'\0\0'
    for i in range(2,1+int(CUT**0.5)):
        if mask[i]:mask[i*i::i]=bytes((CUT-i*i)//i+1)
    mask[P]=0
    count=0; last=1; block=defaultdict(list)
    for p,c in source(paths):
        assert p>last and mask[p] and c in CODES
        count+=1;last=p
        if c in (3,-3,4) and p>=4096:block[p.bit_length()-1].append((p,c))
    assert count==mask.count(1)
    print('unramified primes',count,'last',last,'ledger overlap',len(overlap),flush=True)
    marks={};counts=[]
    for k,l in sorted(block.items()):
        x=2**k; r=(-(A(k)**(A(2)/3))).exp(); n=integer(x*r); thin=integer(A(x).sqrt()*r)
        cubes=[p for p,c in l if c==3];assert len(cubes)>=n>=thin
        for i,p in enumerate(cubes[:n]):marks[p]='both' if i<thin else 'cube'
        # Finite balanced prefix: greedily pair consecutive opposite labels.
        pending=None; pairs=[]
        for p,c in l:
            if c==3:continue
            if pending and pending[1]!=c:
                pairs.append((pending[0],p)); pending=None
                if len(pairs)==n:break
            else:pending=p,c
        assert len(pairs)==n,(k,n,len(pairs))
        gap=sum(b-a for a,b in pairs);assert gap<=x
        for u,v in pairs:marks[u]=marks[v]='sign'
        counts.append((k,n,thin,gap))
    print('prefix shells k n thin total-gap',counts,'first thin',min(p for p in marks if marks[p]=='both'),flush=True)
    return paths,marks

# Bernoulli difference at offsets +/-1/4 plus a compact C-infinity tail.
# Tail is bounded after integrating against the Lipschitz taper-times-cosine.
def params(T):
    assert A(T)+A(1)/4+A(2)**-90<A(CUT).log()
    step=A.pi()/(2*T);J=integer(A(T+10).log().log()/step)
    r=(A(1)/4).exp();b=r/(1+r)**2
    return step,J,((A(0),1-2*b),(-A(1)/4,b),(A(1)/4,b))

def add_vector(dst,l,weight,pars,T):
    step,J,atoms=pars
    for shift,prob in atoms:
        r=l+shift; assert r>0
        if r>T:continue
        assert r<T
        a=weight*prob*(1-r/T);dst[0]+=a
        z=(step*r).cos();b=a*z;dst[1]+=b;twice=2*z
        for j in range(2,J+1):a,b=b,twice*b-a;dst[j]+=b

def partial(args):
    T,paths,marks=args; pars=params(T);step,J,_=pars
    acc=defaultdict(lambda:[A(0) for _ in range(J+1)]);ct=Counter();sqct=Counter()
    maxp=integer((A(T)+A(1)/4+A(2)**-90).exp());maxsq=integer(A(maxp).sqrt())
    for p,c in source(paths):
        if p>maxp:break
        mark=marks.get(p,'plain');ct[c,mark]+=1
        if not c:continue
        t=A(p).log();w=(-2*t/T)/A(p).sqrt()
        add_vector(acc['all',c],t,w,pars,T)
        if mark!='plain':
            if mark in ('cube','both'):add_vector(acc['cube',c],t,w,pars,T)
            if mark=='both':add_vector(acc['thin',c],t,w,pars,T)
            if mark=='sign':add_vector(acc['sign',c],t,w,pars,T)
    # A trace-zero prime need not have trace-zero square.
    for p,c in source(paths[:1]):
        if p>maxsq:break
        sqct[c]+=1;t=A(p).log();add_vector(acc['square',c],2*t,-2*t/(p*T),pars,T)
    return {u:[str(z) for z in v] for u,v in acc.items()},ct,sqct

def chars(t):
    return t,t**3-2*t,t**5-4*t**3+3*t,(t**5-5*t**3+5*t)

def traces(code,square=False):
    x,y=xy(code);phi=(1+A(5).sqrt())/2;a=x+y*phi;b=x+y*(1-phi)
    if square:a=a*a-2;b=b*b-2
    v=chars(a); assert (v[-1]-chars(b)[-1]).contains(0)
    return a,b,v[-1]

def fmt(t):return t.str(14,radius=False)
def emit(name,vec):
    assert all(z.rad()<A('1e-16') for z in vec)
    j=min(range(len(vec)),key=lambda i:float(vec[i]))
    assert all(i==j or vec[j]<v for i,v in enumerate(vec))
    print(name,'Y0/T',fmt(vec[0]),'argmin',j,'min',fmt(vec[j]),'vector',' '.join(map(fmt,vec)),flush=True)
    return j,vec[j]

def grid(T,paths,marks,workers,test):
    from concurrent.futures import ProcessPoolExecutor
    from multiprocessing import get_context
    step,J,atoms=params(T);idx=list(range(J+1));N=min(workers,len(paths));zero=[A(0)]*(J+1)
    # Compare the recurrence with direct cosines in the interior and on both edges.
    for val in (A(2).log(),A(T)-A('0.125'),A(T)+A('0.125')):
        chk=zero.copy();add_vector(chk,val,A(1),params(T),T)
        for j,z in enumerate(chk):
            assert (z-sum(prob*(1-(val+h)/T)*((val+h)*step*j).cos() for h,prob in atoms if val+h<T)).contains(0)
    # Chunks are passed the packet first; a packet prefix can be subtracted exactly.
    # Subtract all repeated contributions of the common packet below.
    with ProcessPoolExecutor(max_workers=N,mp_context=get_context('fork')) as pool:
        parts=list(pool.map(partial,[(T,paths[:1]+paths[1+i::N],marks) for i in range(N)]))
    if N>1:parts.append(partial((T,paths[:1],marks)))
    acc=defaultdict(lambda:zero.copy());ct=Counter()
    for h,(result,count,sq) in enumerate(parts):
        k=1 if h<N else 1-N
        for u,v in result.items():
            for j,z in enumerate(v):acc[u][j]+=k*A(z)
        for key,z in count.items():ct[key]+=k*z
    print('T',T,'frequencies',2*J+1,'primes',sum(ct.values()),'square primes',sum(sq.values()),'marks',sorted((key,z) for key,z in ct.items() if key[1]!='plain'),flush=True)
    # Four terms: raw, correction, relabeling difference, and finite prime-square sum.
    # Universal radius also covers subtraction of two relabelings (see report).
    err=A(0,2**-66)
    assert 32*A(86_000_000).sqrt()*A(20)*(1+step*J)*A(2)**-90/T<A(2)**-66
    trans={};counts={};diffs={}
    for row,name,nu in [(0,'a',-1),(1,'b',-1),(2,'virtual',0)]:
        def col(c,sq=False):return traces(c,sq)[row]
        def change(ch,c):
            if ch=='sign':return -c
            if ch in ('cube','thin'):return 4 if c==3 else c
            raise ValueError(ch)
        def vec(kind):
            v=zero.copy()
            for c in CODES:
                t=col(c,kind=='square') if kind in ('all','square') else col(change(kind,c))-col(c)
                for j,b in enumerate(acc[kind,c]):v[j]+=b*t
            return v
        raw=vec('all');squares=vec('square');correct=[]
        for j in idx:
            z=step*T*j/2
            correct.append(-A(nu)/2*((z.sin()/z)**2 if j else 1))
        base=[a+b+err for a,b in zip(raw,correct)];trans[name]=base
        counts[name]=emit(name,base)
        if row<2:emit(name+'-no-square',[a+err for a in raw])
        print(name,'finite square zero',fmt(squares[0]+err),'FS limit term',fmt(correct[0]))
        assert (base[0]-raw[0]+A(nu)/2).contains(0)
        assert all((base[j]-raw[j]).contains(0) for j in range(4,J+1,4))
        for kind in ('cube','thin','sign'):
            v=vec(kind);diffs[name,kind]=v
            if kind=='thin' and T<18 or kind!='sign' and row==2:
                assert all(z.contains(0) for z in v);continue
            assert abs(v[0])>A('1e-10')
            if row<2: assert all(abs(x)<abs(v[0]) for x in v[1:])
            print(name,kind,'origin change',fmt(v[0]+err))
            emit(name+'-'+kind,[a+b+err for a,b in zip(base,v)])
        if test and row<2:
            reject('missing square %s %d'%(name,T),(base[0]-raw[0]).contains(0))
            reject('reverse FS %s %d'%(name,T),(base[0]-raw[0]+A(1)/2).contains(0))
    for kind in ('cube','thin'):
        assert all((u+v).contains(0) for u,v in zip(diffs['a',kind],diffs['b',kind]))
    assert diffs['a','cube'][0]>0 and diffs['a','sign'][0]<0 and diffs['b','sign'][0]>0
    if T==18:
        assert diffs['a','thin'][0]>0
        if test:reject('ignore thin finite signal',diffs['a','thin'][0].contains(0))
    if test:
        reject('cube changes virtual '+str(T),any(not v.contains(0) for v in diffs['virtual','cube']))
        reject('balanced signs leave virtual prefix unchanged '+str(T),diffs['virtual','sign'][0].contains(0))
        reject('finite square already exact '+str(T),(squares[0]+err).contains(0))
    return counts

# The group checks use a literal conjugator count, independent of the table.
I=(1,0,0,1)
def mul(u,v):
    a,b,c,d=u;e,f,g,h=v
    return ((a*e+b*g)%5,(a*f+b*h)%5,(c*e+d*g)%5,(c*f+d*h)%5)
def neg(v):return tuple(-j%5 for j in v)
def inv(v):return (v[3],-v[1]%5,-v[2]%5,v[0])
def group(test):
    G=[(a,b,c,d) for a,b,c,d in product(range(5),repeat=4) if (a*d-b*c)%5==1]
    assert len(G)==120
    powr={};cl={};order={};ids={};central={}
    for g in G:
        a=[I]
        for _ in range(60):a.append(mul(a[-1],g))
        assert a[60]==I;powr[g]=a;order[g]=a.index(I,1)
        cl[g]=frozenset(mul(mul(x,g),inv(x)) for x in G);ids[g]=min(cl[g])
        central[g]=sum(mul(x,g)==mul(g,x) for x in G);assert central[g]*len(cl[g])==120
    def pts(g,h):return sum(mul(g,x)==mul(x,h) for x in G)
    first={};tot=Counter()
    for g,h in product(G,repeat=2):
        first[g,h]=central[g]-pts(g,h); assert first[g,h]==central[g]*(ids[g]!=ids[h]);tot[first[g,h]]+=1
    for g,h in product(G,repeat=2):
        for j in range(1,61):
            w=first[powr[g][j],powr[h][j]]
            assert w>=0 and (first[g,h] or not w)
    # All actual subgroups, not just the classes of cyclic subgroups.
    small=frozenset([I]);found={small};queue=[small]
    while queue:
        H=queue.pop();skip=set(H)
        for g in G:
            if g in skip:continue
            skip.update(mul(u,g) for u in H)
            K=set(H); todo=list(H)
            while todo:
                u=todo.pop();v=mul(u,g)
                if v in K:continue
                for h in H:
                    w=mul(v,h)
                    if w not in K:K.add(w);todo.append(w)
            K=frozenset(K)
            if K not in found:found.add(K);queue.append(K)
    assert len(found)==76 and all(mul(a,b) in H for H in found for a,b in product(H,repeat=2))
    ten=[g for g in G if order[g]==10];assert len(ten)==24
    classes=sorted(set(ids[g] for g in ten));assert len(classes)==2
    codes={1:2,2:-2,3:-1,4:0,6:1};code={}
    for g in G:
        if order[g]==10:code[g]=3+classes.index(ids[g])
        elif order[g]==5:code[g]=-3-classes.index(ids[neg(g)])
        else:code[g]=codes[order[g]]
    # A faithful SU(2) trace satisfies the determinant-one power recurrence.
    tr={g:traces(code[g])[0] for g in G}
    for g in G:
        last,now=A(2),tr[g]
        for i in range(1,61):
            assert (now-tr[powr[g][i]]).contains(0)
            last,now=now,tr[g]*now-last
    sq=[sum(chars(tr[powr[g][2]])[j] for g in G)/120 for j in range(4)]
    assert all((a-b).contains(0) for a,b in zip(sq,[-1,-1,-1,0]))
    for g in ten:
        h=powr[g][3];assert first[g,h]==10 and code[h]!=code[g]
        for j in range(1,11):
            a,b=powr[g][j],powr[h][j]
            assert set(powr[a])==set(powr[b])
            # |Fix(G/H)|=|C(a)| times the intersection size divided by |H|.
            assert all(central[a]*len(cl[a]&H)==central[b]*len(cl[b]&H) for H in found)
            assert all((x-y).contains(0) for x,y in zip(chars(tr[a])[1:],chars(tr[b])[1:]))
    X=next(g for g in G if code[g]==-3);Y=next(g for g in G if code[g]==4)
    assert order[X]==order[neg(Y)]==5 and order[neg(X)]==order[Y]==10
    assert ids[powr[X][2]]==ids[neg(Y)] and ids[powr[neg(X)][2]]!=ids[Y]
    assert first[neg(I),I]==120 and first[X,neg(X)]==first[Y,neg(Y)]==10
    for j in range(1,61):
        def diff(g,k):return chars(tr[powr[neg(g)][j]])[k]-chars(tr[powr[g][j]])[k]
        for k in (1,2,3):assert (diff(X,k)+diff(Y,k)).contains(0)
        if j==1:assert min(diff(X,0),diff(Y,0))>0
    print('SL(2,5): ordered-pair histogram',sorted(tot.items()),'subgroups',len(found),'FS',*[fmt(z) for z in sq])
    if test:
        g=ten[0];h=powr[g][3]
        reject('equate conjugacy with cyclic equality',first[g,h]==0)
        reject('wrong mixed orientation',first[h,h]==first[g,h])
        reject('conjugacy tested only by order',order[g]!=order[h])
        reject('centralizer carried over from first power',central[g]==central[powr[g][5]])
        reject('wrong order-five pair',order[neg(X)]==order[Y]==5)
        reject('wrong square partner',ids[powr[neg(X)][2]]==ids[Y])
        reject('a second unpaired flip',((tr[X]+tr[Y])).contains(0))
        reject('set virtual indicator to minus one',sq[-1].contains(-1))
        reject('treat spin six as orthogonal',sq[2].contains(1))
        reject('zero-trace central flip changes class',any(first[g,neg(g)] for g in G if order[g]==4))


def spectral_controls(test):
    pi=A.pi()
    def sinc2(x):return (x.sin()/x)**2
    for k in range(1,257):
        if k%2:
            assert (sinc2(pi/4)-8/pi**2).contains(0)
            assert sinc2(pi*k).contains(0)
        for m in (1,2,4):
            z=pi*(k%13+1)/(56*m)
            assert sinc2(z)>=A('0.81056')
    # Derivative of the annihilator kills a simple-zero shortcut.
    def dterms(root):
        t=C('0.375','0.25');b=C('-0.375','0.25');A1=(root-b)/(t-b)
        return A1,1/(t-b),A1*A1,2*A1/(t-b)
    p,dp,q,dq=dterms(C('-0.375','0.25'));assert (q-dq/20).contains(0)
    # Pair away from the line. Scaled phase = pi mod 2pi so that the
    # returning copy has positive sign on a remote resonant band.
    def pair(T,b,h,j,extra):
        z=C(b*T,(2*T+1)*pi-j*h+extra*T)
        return 2*((z.exp()+(-z).exp()-2)/(z*z)).real
    b=A(7)/25
    alias=min(pair(48,b,2*pi,j,A(0)) for j in range(-30,31)); assert alias>1
    opposite=min(pair(48,b,pi,j,A(0)) for j in range(-60,61));assert opposite<-1
    print('resonant and ordinary minima for an escaping pair',fmt(alias),fmt(opposite))
    rates=[]
    for T in (40,160,640,1280):
        peak=max(-pair(T,b,pi,j,A('0.37')-(2*T+1)*pi/T) for j in range(-T,T+1))
        rates.append((1+peak).log()/T)
    assert A('0.265')<rates[-1]<b and all(x<y for x,y in zip(rates,rates[1:]))
    print('ordinary synthetic growth rates',*[fmt(x) for x in rates])
    if test:
        reject('omit second annihilator zero',(p-dp/20).contains(0))
        reject('coarse resonance has a negative sample',alias<0)
        reject('replace nearest kernel by one',sinc2(pi/4).contains(1))
        reject('halve the nearest argument',sinc2(pi/8).contains(8/pi**2))
        reject('drop the triangular taper',((pi/2).sin()/(pi/2)-8/pi**2).contains(0))


def transport(test):
    def valid(d,t,e,x):
        return (0<d<F(1,6) and 0<x<1 and t>max(0,10*d-1) and 2*t<=e and
                e<2*x-1 and 4*d+t<1 and 4*x*d+t<2*x-1)
    for i in range(1,301):
        d=F(1,7)-F(1,200*i);t=10*d-1+F(1,200*i);e=1-F(1,100*i);x=1-F(1,500*i)
        assert valid(d,t,e,x)
        assert max(F(1,2)+3*d,6*d)<1
    assert 10*F(2,15)-1==F(1,3) and 10*F(1,7)-1==1-4*F(1,7)
    # Exact weighted autocorrelation bound, including a nonflat complex row.
    for m,S in [(127,[0,1,3,7,15,31]),(60,list(range(0,60,6))),(71,list(range(11)))]:
        b={i:C(i+1,3-i*i) for i in S};R=sum(abs(v)**2 for v in b.values())
        r=Counter();a=defaultdict(C);z=defaultdict(A)
        for i,j in product(S,repeat=2):
            u=(i-j)%m;r[u]+=1;a[u]+=b[i]*b[j].conjugate();z[u]+=abs(b[i]*b[j])**2
        E=sum(n*n for n in r.values());assert E<=len(S)**3
        assert (sum(z.values())-R**2).contains(0)
        assert all(not abs(a[u])**2>r[u]*z[u] for u in r)
        assert sum(abs(v)**(A(4)/3) for v in a.values())**3 < E*R**4
    # Sharp subgroup: an indicator row and a sample conditioned on its complement.
    for s in (3,5,7,11,17,29):
        norm=F(1,s);energy=s**3;fourth=F(1,(s-1)**3)
        assert energy*norm**4==F(1,s) and (s-1)**3*fourth==1
        assert all(F(1,(s-1)**(2*k-1))==(s-1)*F(1,s-1)**(2*k) for k in range(1,10))
    # A character-frequency support can saturate the energy loss exactly.
    from math import gcd
    for m in (12,30,42):
        s=m//2
        expected={h:sum(1 for i in range(0,m,2) if (i-h)%m%2==0) for h in range(m)}
        assert sum(c*c for c in expected.values())==s**3
        for k in range(1,m):
            order=m//gcd(k,m)
            for a in range(1,16):
                assert ((k*a)%m==0)==(a%order==0)
    # Exponent inequalities for the full polynomial large sieve, including powers.
    for u,v in [(F(1,3),F(1,3)),(F(34,100),F(35,100)),(F(9,25),F(2,5))]:
        assert 1+v<=4*u and v<=2*u
        for i in range(401):
            t=F(i,20)
            assert max(1+v+t*(1-2*u),1+t/2,v+t*(1-u))<=max(2,t)
    # Convolution support of two independent biased cells, conditional on a
    # uniform lift; the trivial-power branch of the Schur argument is separate.
    for m,s in ((35,7),(33,11),(26,13)):
        probs=[F(1,(s-1)*(m//s)) if i%s else F(0) for i in range(m)]
        for exp in (1,2,3,5):
            dist=[sum(probs[k] for k in range(m) if (k*exp-j)%m==0) for j in range(m)]
            for h in range(1,m):
                expected=1 if exp*h%m==0 else (-F(1,s-1) if exp*h%(m//s)==0 else 0)
                root=C(0,2*A.pi()/m).exp()
                amp=sum((A(w.numerator)/w.denominator)*root**((k*h)%m) for k,w in enumerate(dist))
                assert (amp*expected.denominator-expected.numerator).contains(0)
    # A finite compatibility model on cyclic groups. All pairs share the value,
    # not the residue. Prime powers are mapped multiplicatively in exponent space.
    rnd=Random(44877);Q=[(47,23),(59,29),(83,41),(107,53),(167,83),(179,89)]
    values={};labels={};target={};shapes=[]
    for i,(q,s) in enumerate(Q):
        assert (q-1)%s==0
        a=[F(1),-F(1)];desired=F(2,7+i);target[q]=desired
        for h in range(-2,4):a.extend([F(2)**h,-F(2)**h])
        bits=int(desired*s*4)
        a += [F(2)**h for h in range(-2,4) if bits & (1<<(h+2))]
        assert len(a)<s;values[q]=a+[F(0)]*(s-len(a))
        assert 0<=desired-sum(a)/s<F(1,4*s)
        shapes.append((q,s,sum(a)/s))
    for i,(p,r) in enumerate(Q):
        for j,(q,s) in enumerate(Q[i+1:],i+1):
            z=rnd.randrange(p-1); val=values[p][z%r]
            if i//2==j//2:val=0;z=values[p].index(val)
            labels[p,q]=z;labels[q,p]=rnd.choice([k for k in range(q-1) if values[q][k%s]==val])
    def evalat(q,s,p):return values[q][labels[q,p]%s]
    assert all(evalat(q,s,p)==evalat(p,r,q) for (q,s),(p,r) in product(Q,repeat=2) if p!=q)
    for q,s in Q:
        cells=values[q];m=q-1;assert cells[0]==1
        # Fourier support on the quotient, by exact cyclotomic reduction.
        assert any(x!=cells[-1] for x in cells[:-1]) and sum(cells)>0
        from sympy import isprime
        assert isprime(s) and isprime(q)
        assert sum((-1)**i*cells[i%s] for i in range(m))==0
        for k in range(m):
            h=(k*s)%m
            assert (not h)==(k%(m//s)==0)
        # Direct frame check on a small squarefree + repeated polynomial via kernel.
        L=18000;vec=[0]*(L+1);vec[1]=1
        for p,_ in Q:
            if p==q:continue
            for n in range(1,L//p+1):
                if vec[n]:vec[n*p]=(vec[n]-1+labels[q,p])%m+1
        assert vec[59**2 if q==47 else 47**2]
        hist=Counter(v-1 for v in vec if v);w=[C(0) for i in range(m)];tot=0
        for u,k in hist.items():w[u]=k;tot+=k
        root=C(0,2*A.pi()/m).exp();LHS=sum(abs(sum(w[j]*root**(j*i) for j in hist))**2 for i in range(1,m))
        assert (LHS-(m*sum(v*v for v in hist.values())-tot*tot)).contains(0)
    for j in range(1,8):
        g=j;u=h=q0=0;v=2*j
        assert u+v+h==q0+2*g and u-g==q0+g-v-h==-j
    if test:
        reject('old Gram with endpoint support',valid(F(2,15),F(1,3),F(1),F(1)))
        reject('claim endpoint of conditional mean',valid(F(1,7),F(3,7),F(9,10),F(999,1000)))
        reject('Gram with no slack',valid(F(27,200),F(36,100),F(98,100),F(99,100)))
        reject('lower V multiplicity by one',u+(v-1)+h==q0+2*g)
        reject('suppress autocorrelation collisions',s**3<=s**2)
        reject('missing diagonal frame correction',LHS.contains(m*sum(v*v for v in hist.values())))
        labels[47,59]=0
        reject('break reciprocity on an ordered pair',evalat(47,23,59)==evalat(59,29,47))
    print('sparse tests, finite symmetric cells and full-sieve exponent envelope PASS')


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('packet',type=Path);ap.add_argument('--workers',type=int,default=4)
    ap.add_argument('--selftest',action='store_true')
    args=ap.parse_args();assert 1<=args.workers<=8
    transport(args.selftest);group(args.selftest);spectral_controls(args.selftest)
    paths,marks=verify_source(args.packet,args.workers)
    expected={10:((3,-488470379),(4,-641535000),(0,-610629177)),
              14:((4,-636576218),(5,-770015168),(0,-928316487)),
              18:((5,-731097347),(7,-726162517),(1,-666927329))}
    for t in expected:
        out=grid(t,paths,marks,args.workers,args.selftest)
        for name,(j,u) in zip(('a','b','virtual'),expected[t]):
            arg,z=out[name];assert j==arg and abs(z-u/A(10)**9)<A('5.1e-10')
    if args.selftest:print('mutants rejected',len(CHECKS),CHECKS)
    print('all finite checks PASS; no certification of asymptotics or of a Galois realization for relabeled data')
if __name__=='__main__':main()
