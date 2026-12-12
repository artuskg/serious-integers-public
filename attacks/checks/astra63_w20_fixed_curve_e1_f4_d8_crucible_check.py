#!/usr/bin/env python3
"""Fixed-curve crucible. Python 3.11+, SymPy. All tests use integer/rational arithmetic.
--selftest: portable finite controls. --full: add original-archive, GP, public H4,
both C++ searches and two analytic builds from the pinned repo source. Supply
--repo ROOT --work DIR for full replay (clang, g++ with OpenMP, PARI/GP).
No network. Reuse jet files only by hash. No proof of a universal statement.
"""
import argparse, hashlib, json, math, re, subprocess, sys, tarfile, types
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from math import gcd, prod, isqrt, factorial
from pathlib import Path
import sympy as sp
if not __debug__: raise RuntimeError('assertions are required')
sha=lambda b:hashlib.sha256(b).hexdigest()

def reject(tag,fn):
    try:fn()
    except (AssertionError,ZeroDivisionError):print('rejected:',tag);return
    raise AssertionError('mutation accepted: '+tag)

def require(v):assert v

def pinned(path,digest):
    raw=path.read_bytes();assert sha(raw)==digest;return raw

def archive(root):
    obj=lambda k,b: hashlib.sha1(k+b' '+str(len(b)).encode()+b'\0'+b).digest()
    path=root/'attacks/wave-15r/statements_only.tar'
    pinned(path,'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8')
    items={}
    with tarfile.open(path,'r:') as a:
        for m in a:
            if m.isdir():continue
            assert m.isfile() and re.fullmatch(r'statements_only/[A-Za-z0-9]+\.lean',m.name)
            b=a.extractfile(m).read();assert (root/'statements_only'/m.name).read_bytes()==b
            assert Path(m.name).name not in items and b'def Statement' in b
            items[Path(m.name).name]=b
    tree=b''.join(b'100644 '+n.encode()+b'\0'+obj(b'blob',b) for n,b in sorted(items.items()))
    assert obj(b'tree',tree).hex()=='8c3d5478ea29beb686fda26c93088e09b2f1e045'
    assert (len(items),sum(map(len,items.values())),sum(b.count(b'\n') for b in items.values()))==(41,314896,7424)
    for name,k,needle in [('AbcInequalityFields',47,'logarithmicRadical'),('AbcInequalityRationals',40,'tower 3'),
                           ('AbcInequalityRelative',27,'discr F'),('BogomolovMiyaokaYau',287,'tau C l'),
                           ('BogomolovMiyaokaYau',283,'finrank F E'),('BogomolovMiyaokaYau',248,'1 / q.1.2')]:
        assert needle in items[name+'.lean'].decode().splitlines()[k-1]
    for name,ref in zip(('LOAD_BEARING_ARGUMENTS','DOUBTS','SUGGESTIONS'),(
        '6154b02388f77b291c0c9dacc585e5142f23da5a76358f98876331ef2d3b7994',
        'e281e52a805275007d669e3a9ecefe28950357684f4e622e541a18178f7b490c',
        'c168296368145bb1f1168f9e5064faee9fe926c516b333d02bc129a7c54e96e1')):
        pinned(root/'history/hindsight-20261212'/(name+'.md'),ref)
    print('original archive: 41/41 byte-equal, tree and handoff pins OK')

def zero(expr):assert sp.cancel(expr)==0

def geometry():
    u,z,q,X,T,S,r,w=sp.symbols('u z q X T S r w');i=sp.I
    F=(1-u)**2-2*z*(1+u*u);zero(sp.discriminant(F,u)-16*z*(1-z))
    Z=(1-u)**2/(2*(1+u*u));zero(1-Z-(1+u)**2/(2*(1+u*u)))
    a=1-q;H=(a*z-1)**3+1-a**3*z*(z-1)*(z-1-q)
    zero(sp.rem(H,q*q+q+1,q));reject('third branch minus sign',lambda:zero(sp.rem(H+2*a**3*z*(z-1)*q,q*q+q+1,q)))
    dup=X*(X**3-8)/(4*(X**3+1));zero(dup+2*X-9*X**4/(4*(X**3+1)))
    assert abs(sp.resultant(X*(X**3-8),X**3+1,X))==9**3
    U=4*S**2/T**4;V=4*S*(1+S**4)/T**6
    def quartic(e):zero(sp.rem(sp.fraction(sp.cancel(e))[0],T**4+S**4-1,T))
    quartic(V**2-U**3-4*U);x=U/(1+i)**2;y=V/(1+i)**3
    quartic(y**2-x**3+x);zero(x-((1-i)*S/T**2)**2)
    reject('wrong untwist',lambda:quartic(y**2-U**3+U))
    assert sp.gcd(4*S**2,1-S**4)==1
    # Covered receiver, including the exceptional fibres r=1,0 and -1.
    h=T**6+4*T**4+6*T**2+4;R=1+T*T
    assert sp.discriminant(h,T)==-65536 and sp.gcd(h,h.diff(T))==1
    zero(h-(T*T+2)*(T**4+2*T*T+2));zero(R*R*T*T*h-(R**6-R**2))
    zero(4*R*T/(2*R*T*w)-2/w)
    assert [h.subs(T,t) for t in (0,i,-i)]==[4,1,1]
    zero(sp.rem(h,T*T+2,T));zero(sp.rem(h,T**4+2*T*T+2,T))
    reject('branch at t=0',lambda:require(h.subs(T,0)==0))
    # A square root of (1-i)S-T^2 on the quartic would be linear by adjunction.
    M=sp.Matrix([[-1,0,0],[0,0,(1-i)/2],[0,(1-i)/2,0]])
    assert M.det()!=0;reject('factor through genus two',lambda:require(M.rank()==1))
    # Elliptic quotients; translation by (1,0) on E1 tested with sign.
    zero(h-((T*T+2)**3-2*(T*T+2)**2+2*(T*T+2)))
    B=2*(r+1)/(r-1);C=4*z/(r-1)**2
    zero((C**2-B**3-4*B).subs(z**2,r**4-1));zero((B+2)/(B-2)-r);zero(4*C/(B-2)**2-z)
    zero((r*r+1)/(r*r-1)-(B*B+4)/(4*B));zero(-2*r*z/(r*r-1)**2+C*(B*B-4)/(8*B*B))
    reject('wrong twist E-double-prime',lambda:zero((C**2-B**3+4*B).subs(z**2,r**4-1)))
    def j(a,b):return Q(256*(a*a-3*b)**3,b*b*(a*a-4*b))
    assert [j(a,b) for a,b in ((-2,2),(0,4),(0,-1),(4,-4))]==[128,1728,1728,10976]
    def a7(a,b):return 7-sum((y*y-x**3-a*x*x-b*x)%7==0 for x in range(7) for y in range(7))
    assert [a7(-2,2),a7(0,-1)]==[-4,0]
    # Both special S1b lifts, using b^4=n^4-1. Compare abscissa and signed z=y/r.
    n,b=sp.symbols('n b');q8=(1+i)/sp.sqrt(2)
    for t,s,rr,zz in ((n,q8*b,sp.sqrt(2)*b/n**2,-i*(2-n**4)/n**4),
                      (1/n,b/n,(1-i)*n*b,-i*(2*n**4-1))):
        for expr in (t**4+s**4-1,(1-i)*s/t**2-rr, -i*(1+s**4)/t**4-zz,
                     zz**2-rr**4+1,zz**2-(rr-1)*h.subs(T**2,rr-1)):
            zero(sp.rem(sp.fraction(sp.cancel(expr))[0],b**4-n**4+1,b))
    print('identities, sextic, nonfactorization rank, both S1b lifts OK')

def conductors():
    inp='A=[[0,4,0,6,4],[0,0,0,4,0],[0,0,0,-1,0],[0,4,0,-4,0]];\n'
    inp+='for(i=1,#A,E=ellinit(A[i]);print([E.j,E.disc,ellglobalred(E)[1],elllocalred(E,2)[1],ellap(E,7)]))\n'
    gp=subprocess.run(['gp','-fq'],input=inp,text=True,capture_output=True,check=True)
    assert not gp.stderr and [json.loads(q) for q in gp.stdout.splitlines()]==[
        [128,-256,128,7,-4],[1728,-4096,32,5,0],[1728,64,32,5,0],[10976,8192,128,7,-4]]
    print('Tate at 2, conductors 128/32/32/128; traces at 7 OK')

def contact():
    for k in range(1,10001):
        e=2//gcd(2,k);h=e*k//2;g=gcd(4,k)
        assert Q(gcd(4,h),e)>=Q(g,2) and e*(2//gcd(2,h))==4//g
        assert Q(e-1,e)+Q(1,e)==1 and Q(k-4+g,4)==k//4-Q(k%4==1,2)
        assert k//2+Q(k%2,2)==Q(k,2) <= k-1+Q(k%2,2)
        assert (3*(-k))%2==k%2 and 2*(k%2)+2*k>=4
        assert 4*k%4==0 and (2*k)%2==0
        # D8, E1, C*: normalized ramification across a quadratic followed by a quadratic.
        assert Q(e-1,e)+Q(h%2,2*e)==1-Q(g,4)
        assert Q(k,4)-(1-Q(g,4))==Q(k-4+g,4)
        assert Q(4-g,4)>=Q(3,4)*(k-2*(k//2))
    for n in range(1,61):
        a=Q(1,2**n);assert min(1-a,1-2*a)>=0
        assert 4*(1-a)-(1-a)-(1-2*a)==2-a
        assert 2+(1-a)+(2-a)<=5 and Q(5,4)+5<7
        assert Q(1,4)*a/2==Q(1,4*2**(n+1))
    for j in range(1,2049):
        eta=Q(j,2048);m=1
        while m<4/eta:m*=2
        assert 4*m<32/eta and 1-Q(1,m)-eta/4>=1/(1+eta)
    for p in (2,3):
        for B in (2,4,8):
            for e in range(1,B+1):
                for e0 in (1,2,4,9,25):
                    j=0;d=e
                    while d%p==0:d//=p;j+=1
                    assert Q(e-1+e*e0*j,e*e0)<=1+max(r for r in range(5) if p**r<=B)
    assert Q(1,3)+Q(1,4)+Q(1,12)==Q(2,3) and Q(1,4)+Q(1,2)+Q(1,8)==Q(7,8)
    reject('min instead of gcd',lambda:require(min(4,3)==gcd(4,3)))
    reject('forget weight at simple hit',lambda:require(Q(1,2)==1))
    reject('even x-pole enough',lambda:require((2//2)%2==0))
    # Fermat: four doubled fibres; C*: two; identity; inseparability control.
    for g,ms in [(3,[2]*4),(2,[2]*2),(1,[1])]:
        assert Q(2*sum(ms),4)==2*g-2+Q(sum(v%2 for v in ms),2)
        # div_(8O)(x^3) = 2 O + 6 (0,0); the moving part has degree 6 deg(P).
        assert (2*sum(ms),6*sum(ms))=={3:(16,48),2:(8,24),1:(2,6)}[g]
    reject('Frobenius on elliptic curve',lambda:require(Q(3,2)<=Q(1,2)))
    # Full jet image: pole orders 0,2,3,...,6 in O(8O), also after tensor products.
    for m in range(17):
        assert min((8-b)*m for b in (0,2,3,4,5,6))==2*m
    for n in (3,5,7,11,13,17):
        for j in range(1,9):
            N=n**j;assert 4*(N**4-1)<N**8 and 4*N**4*(N**4-1)>1
            assert gcd(N,N**4-1)==1
    print('tame, parity, slack, jet and sharp-map controls OK')

def bmy():
    def rho(x):return 3*x if 3*x<=1 else 2-1/(3*x)
    def bill(k):
        e=6//gcd(k,6);j=e*k//6
        W=2*(1-Q(1,e))+rho(Q(1,j))/e;M=rho(Q(3,2*k))
        for f in ([1],[1,1],[2],[1,2],[3],[1]*6,[2,2,2]):
            assert sum(Q(x,e*sum(f))*(2*(e-1)+rho(Q(1,j))) for x in f)==W
            assert sum(Q(x,sum(f))*rho(3*Q(1,2*k)) for x in f)==M
        for orb in ([1,1,1],[1,2],[3]):assert rho(sum(Q(t,2*k) for t in orb))==M
        return W,M
    rows=[bill(k) for k in (1,2,3,4,6,12)]
    print('BMY bills',rows)
    assert rows==[(Q(35,18),Q(16,9)),(Q(17,9),Q(14,9)),(Q(11,6),Q(4,3)),
                  (Q(16,9),Q(10,9)),(Q(5,3),Q(3,4)),(Q(4,3),Q(3,8))]
    for k in range(4,401,4):
        W,M=bill(k);assert W<=Q(16,9) and M<=Q(10,9)
    assert Q(20,3)-sum((rows[3][0],rows[3][1],rows[3][0]))==2
    reject('missing 1/e',lambda:require(2*Q(2,3)+rho(Q(1,2))==rows[3][0]))
    reject('count orbits not nodes',lambda:require(rho(Q(2,8))==rows[3][1]))
    # Outer x=u^2, inner X=v^-2. Compare (du/u)^2 and (dv/v)^2 coefficients.
    u,v,b,t=sp.symbols('u v b t');x=u**2;X=v**-2
    out=sp.cancel(u**2*x.diff(u)**2/(x*x*(x**3-1)))
    inn=sp.cancel(v**2*X*X.diff(v)**2/(1-X**3))
    assert out.subs(u,0)==inn.subs(v,0)==-4
    zero((2*t-b)**2-4*t*(t-b)-b**2)
    for k in (1,2,3,4,6,12):
        assert [k*(sum(y)-sum(x)) for x,y in [((1,0),(2,0,0)),((-3,-2),(-6,-6,-4)),((0,0),(0,0,0))]]==[k,-11*k,0]
    reject('extra node factor',lambda:require((u*out).subs(u,0)==-4))
    reject('wrong determinant sign',lambda:require(1-11==10))
CHAMPS=[(233971687,233755417),(15596479,12526721),(6673577,4006247),(963235925,955904939),
        (30942251,17527193),(257972958,256098797),(275232431,161783183),(31,17),(120,119)]

def score(a,b):
    assert a>b>0 and gcd(a,b)==1
    n=a**4-b**4;nu=(n&-n).bit_length()-1
    parts=[sp.factorint(x//(x&-x)) for x in (a-b,a+b,a*a+b*b)]
    A,B,C=(prod(int(p) for f in parts for p,e in f.items() if e%4==i) for i in (1,2,3))
    U=[prod(int(p)**(e//4) for p,e in f.items()) for f in parts]
    assert n==(1<<nu)*A*B**2*C**3*prod(U)**4
    W=A**3*B**2*C**3
    assert W==prod(int(p)**(4-gcd(4,e)) for f in parts for p,e in f.items())
    assert Q(a**4,W)==Q((1<<nu)*prod(U)**4*a**4,n*A*A)
    return Q(a**4,W),nu,A,B,C,U

def examples(gp=False):
    for a,b in CHAMPS:
        v,*out=score(a,b);assert v>1
        print('record',a,b,*out,'sep',Q(a,a-b),'exp(4 excess)',v,'approx h-W',math.log(v)/4)
    assert score(31,17)[0]==Q(31**4,9261) and score(120,119)[0]==Q(120**4,239**3)
    reject('drop dyadic credit',lambda:require(score(31,17)[0]==Q(31**4,64*9261)))
    reject('forbid U overlap',lambda:require(gcd(3,score(233971687,233755417)[2])==1))
    # Nonempty large samples of the asymptotic construction, without presieving T.
    for X,y,h,g in ((2**34,3**4,7**4,5**4),(2**41,3**8,7**4,5**4)):
        assert y**3<=X<(81*y)**3 and (h//7**4)**6<X<=h**6 and (g//5**4)**6<X<=g**6
        r=next(r for r in range(5*g) if (r*r+y*y)%g==0 and (r*r+y*y)%(5*g))
        x0=next(x for x in range(r,r+5*g*6*h,5*g) if x%h==0 and x%6==1)
        step=30*g*h;start=x0+up(X-x0,step)*step;tot=ok=0
        xs=range(start,2*X,step)
        if X==2**41:
            if not gp:continue
            cmd=f'forstep(x={start},{2*X-1},{step},n=(x^2+{y*y})/{2*g};a=factor(n);print(vector(matsize(a)[1],i,[a[i,1],a[i,2],isprime(a[i,1])])))\n'
            t=subprocess.run(['gp','-fq'],input=cmd,text=True,capture_output=True,check=True)
            assert not t.stderr;res=t.stdout.splitlines();assert len(res)==len(xs)
        for idx,x in enumerate(xs):
            a,b=(x+y)//2,(x-y)//2;n=(x*x+y*y)//(2*g)
            if X==2**41:
                fs=json.loads(res[idx]);assert all(c==1 for p,e,c in fs);f={p:e for p,e,c in fs}
            else:f=sp.factorint(n)
            assert prod(int(p)**e for p,e in f.items())==n
            assert gcd(a,b)==gcd(n,3*5*7)==1 and a*a+b*b==g*n
            T=prod(int(p)**(e//2) for p,e in f.items());rad=n//(T*T);tot+=1
            if T**12<=X:
                ok+=1;assert (2*rad*g)**3*T**6>=X**6
                assert prod(int(p)**(4-gcd(4,e)) for p,e in f.items())>=rad**3
        print('CRT slice',X,'T small/all',ok,tot)
        assert (ok,tot)=={2**34:(373,381),2**41:(47509,48847)}[X]

def dense():
    # Large H4 shapes: nonzero everywhere, explicit right inverse for e_i; no random ranks.
    for M,D,K in ((192,41,28),(1249,41,4),(288,65,72),(2281,65,8),(576,137,96),(6098,137,8),(6382,137,8)):
        def L(i,j):return 1+int(i==j+1) if j<D else 1+((i*i+i*j+j//7)%2)
        assert all(L(i+1,j)-3*L(i,j)<0 for i in range(D-1) for j in range(M))
        # Map a desired L-vector z to u=(z_1-z_0,...,z_{D-1}-z_0,z_0-sum(...)).
        z=[3**i for i in range(D)];u=[v-1 for v in z[1:]];u.append(1-sum(u))
        assert [sum(L(i,j)*x for j,x in enumerate(u)) for i in range(D)]==z
        assert 3**(D-1)>2*M*K and sum(L(D-1,j) for j in range(M))*K<z[-1]
    L=sp.Matrix([[1,1,1,1],[2,1,1,1],[1,2,1,1],[1,1,2,1]])
    A=sp.Matrix.vstack(L[:1,:],L[1:,:]-3*L[:-1,:]);B=L.copy();B.row_swap(0,1)
    J=A.inv()*B;v=sp.Matrix([1,0,0,-1]);assert abs(J.det())==1 and A*J*v==sp.eye(4)[:,0]
    assert min(map(abs,B)) and max(map(abs,J*v))==35 and 3**3>8
    reject('unimodular preserves unit box',lambda:require(max(map(abs,J*v))<=1))
    print('dense countertransform',J.tolist(),'preimage',list(J*v))

def h4(root):
    raw=pinned(root/'attacks/h4_blind/h4_custodian.py','0c7af8397bb94b9122ce6534c4b70ade65e0407e331e10026bd92162222db51f')
    m=types.ModuleType('public_draw');exec(compile(raw,'public_draw','exec'),m.__dict__)
    s=pinned(root/'attacks/h4_blind/H4_FINAL_SCORING_REPORT.md','5411abe1f0cc0ef54138e23bc9daa3b7cb37203cb25d81a8a8142f98af05aed2').decode()
    seed=bytes.fromhex(re.search(r'XOR Seed[^\n]*?`([0-9a-f]{64})`',s)[1]);sel=m.select(m.eligibility()[0],seed,4)
    assert [n for n,_ in sel]==[210,690,330,714]
    rec=m.make_batch(sel,seed)
    for k,n,h in ((m.MASKED,21073842,'cf4f8c8a333edd55bd4a814746643f069c775d18ca907c5bd8dfa6855d70eae1'),
                  (m.OPEN,682,'468bb0713e5345d0981c9798509807f3c50e5c9f14f980db5ce577d0d86a7bda')):
        assert len(rec[k])==n and sha(rec[k])==h
    chains={sha(seed+b'ID:'+f'{n}:{w}:decoy:'.encode())[:32] for n,p in sel for w in range(2)}
    summary=Counter()
    for v in m.decode(rec[m.MASKED]):
        rows=v['C_masked']+[v['a_masked']];d=len(rows);b=sum(any(col) for col in zip(*rows,strict=True));M=v['M']
        assert d<M and b==(d if v['instance_id'] in chains else M)
        summary[M,d,v['K'],b]+=1
    assert sum(summary.values())==24 and sum(t for (m,d,k,b),t in summary.items() if b==d)==8
    print('public H4 diagnostic',sorted(summary.items()))
JETSHA={'f':'bfdb1ec5af50107f216048c55d3ef5b8a94fc092e42adcfb0b431d4f310acea3','B136':'4f84d15d1f8a517fb698091a5512c2d1e9dde15fc55c1ae837ea53799b61bc2c','B536':'bd886c337d337fc61bfe512a117a42dce515eeca3ebe5181287e6c5549622cdd'}
LONGSHA={'f':'780a689f000b4c187691c9c1f5607a7b200896a74f2675b5312d6bc9ceec5e61','B136':'83754e57b0abbc6c1673bb1bc6e9d5b6836b9897368000825cc9eaae8efe4ffb','B536':'d8d91272810ccfd699a66f0cf44795251ce53aaa0cc86eeb605dd2b93e2b396a'}
# Independent complex disks, all coordinates in fixed units 2^-1024.
S=2**1024
def up(x,y):return -(-x//y)
class Disk:
    def __init__(self,x,y=0,e=0):self.x,self.y,self.e=x,y,e
    def bar(self):return Disk(self.x,-self.y,self.e)
    def mag(self):return isqrt(self.x**2+self.y**2)
    def hi(self):return self.mag()+1+self.e
    def lo(self):return max(0,self.mag()-self.e)
    def __add__(self,b):return Disk(self.x+b.x,self.y+b.y,self.e+b.e)
    def __neg__(self):return Disk(-self.x,-self.y,self.e)
    def __sub__(self,b):return self+-b
    def __mul__(self,b):
        return Disk((self.x*b.x-self.y*b.y)//S,(self.y*b.x+self.x*b.y)//S,
                    2+up(self.hi()*b.e+(b.mag()+1)*self.e,S))
    def inv(self):
        h=self.mag();den=self.x**2+self.y**2;assert h>self.e
        return Disk(self.x*S*S//den,-self.y*S*S//den,2+up(self.e*S*S,h*(h-self.e)))
    def __truediv__(self,b):return self*b.inv()
    def __pow__(self,n):
        if not n:return D(1)
        if n<0:return self.inv()**(-n)
        a=self**(n//2);a=a*a;return a*self if n%2 else a
    def wide(self,e):return Disk(self.x,self.y,self.e+e)
    def text(self):return '%.8g %+.8gi  error %.4g'%(self.x/S,self.y/S,self.e/S)

def D(x,y=0):return Disk(int(x*S),int(y*S),2)

def l1(v,num=89,den=100):
    t=0
    for a in reversed(v):t=abs(a)+up(t*num,den)
    return t

def solve(f,g): # fixed-point lower triangular solve with residual < f[0] per row
    v=[];assert f[0]>0
    for k,b in enumerate(g):
        q,r=divmod(b*S-sum(i*j for i,j in zip(f[1:k+1],reversed(v))),f[0]);v.append(q)
        assert 0<=r<f[0]
    return v

def conv(x,y):
    out=[0]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):out[i+j]+=a*b
    return out

def ev(v,u):
    a=b=D(0)
    for x,e in reversed(v):b=a+u*b;a=Disk(x,0,e)+u*a
    return a,b

def zero_circle(f):
    # Cauchy bounds on |z|=20 and 100 (z=s-2). Strip edges at Re=22 and 102.
    assert 8*factorial(12)<10**5*3**11 and 8*factorial(52)<10**45*3**51
    assert 4*32*factorial(12)*factorial(10)**2*factorial(11)**2*536**22 < 10**74*3**56
    # Untrusted hints for a polynomial multiple. No zero table assumed.
    ts=['14.13472514173469379045725198356247027078425711569924317568556746014996342980925676494901039317156',
        '21.02203963877155499262847959389690277733434052490278175462952040358759858606889079971365851418015',
        '25.01085758014568876321379099256282181865954967255799667249654200674509209844164427784023822455806',
        '30.42487612585951321031189753058409132018156002371544018096214603699332938933327792029058429390208',
        '32.93506158773918969066236896407490348881271560351703900928000344078481560863055100593884849613534']
    A=[D(Q(-3,32),Q(t)/16) for t in ts];P=[S];low=S
    for a in A:
        # a is now an exact dyadic hint; each conjugate pair: ((u-Re a)^2+Im(a)^2).
        a.e=0;M=a.mag();dist=max(5*S//4-M-1,M-5*S//4);assert dist>0
        low=low*dist**2//S**2
        P=conv(P,[a.x**2+a.y**2,-2*S*a.x,S**2])
    # P's units are S^11. Approximate P/f, then check *full* polynomial residual.
    assert sum(a.hi()*4<5*S for a in A)==1
    F=[x for x,e in f[:201]];G=solve(F,[v//S**10 for v in P]+[0]*190)
    E=conv(F,G);E=[v*S**9 for v in E]
    for i,p in enumerate(P):E[i]-=p
    nG=l1(G,5,4)
    err=up(l1(E,5,4),S**10)+up(nG*(l1([e for x,e in f[:201]],5,4)+up(S*10**45*5,4*5**201)),S)
    print('circle: |P|>=',low/S,'|G|<=',nG/S,'res<=',err/S,'|f|>=',(low-err)/nG)
    assert (low-err)*10**10>nG
    assert low*10**7>165*S and nG<11522*S and err*10**43<53*S
    # Two roots of fG. Isolate one actual root of f by Taylor at the first hint.
    a=A[0];assert a.hi()*100<89*S and a.lo()*100>88*S
    v,d=ev(f,a);r=up(S,10**78)
    assert len(f)==768 and 10**5*4*89**768*10**105 < 125**768
    assert 4*10**5*768*89**767*10**96<125**767
    vd=v.hi()+up(S,10**105);dd=d.lo()-up(S,10**96)
    assert vd*10**80<S and dd*25>S and (a.hi()+r)*100<89*S
    # On |u-a|=10^-78 compare linear term with v, tail, and second-order remainder:
    # analytic on radius 1/4 around a, maximum 10^5. Use a disk of radius ceil(r*S)/S.
    assert (vd+up(32*10**5*r*r,S))*S<r*dd
    return a.wide(r)

def mixed(w,c0,c1,n,BR):
    # Scaled u=(s-2)/16. Degree-one Lagrange interpolation at reciprocal nodes.
    p=w.inv();q=p.bar();det=p-q;assert det.lo()>0
    u=-(c1-q*c0)/det
    d=D(16)*w**(n+1)*u
    err=up(16*w.hi()**(n+1)*BR*4**n*(q.hi()+4*S//5+1),S**n*5**n*det.lo())
    return d,err

def quotient(f,h,w):
    # Rounded triangular candidates; weighted Neumann certificate for the true data.
    F,ef=map(list,zip(*f)); H,eh=map(list,zip(*h)); n=len(F)-2
    V=solve(F,[S]+[0]*(n+1));c=solve(F,H)
    rounding=l1([up(F[0],S)]*len(F));eta=rounding+up(l1(ef)*l1(V),S);assert 2*eta<S
    rad=up(2*l1(V)*(rounding+l1(eh)+up(l1(ef)*l1(c),S)),S)
    def ck(k):return Disk(c[k],0,up(rad*100**k,89**k))
    return mixed(w,ck(n),ck(n+1),n,10**84)

def signed(paths):
    def load(t,L):
        data=paths(t,L).read_bytes(); assert hashlib.sha256(data).hexdigest()==(LONGSHA if L else JETSHA)[t]
        return json.loads(data)
    F=load('f',True);w=zero_circle(F);small=load('f',False)
    assert all(abs(x-y)<=a+b for (x,a),(y,b) in zip(F,small))
    # |H|<=10^74 on the same disk, |f|>=10^-10 on its boundary.
    for tag in ('B136','B536'):
        H=load(tag,True);old=load(tag,False);assert all(abs(x-y)<=a+b for (x,a),(y,b) in zip(H,old))
        d0,e0=quotient(small,old,w);d,e=quotient(F,H,w)
        hv,hp=ev(H,w);fv,fp=ev(F,w)
        assert 4*10**74*89**768*10**36<125**768 and 4*10**5*768*89**767*10**96<125**767
        direct=D(16)*hv.wide(up(S,10**36))/fp.wide(up(S,10**96))
        print(tag,'at 254',d0.text(),'Cauchy',e0/S,'at 766',d.text(),'Cauchy',e/S,'direct',direct.text())
        assert (direct-d).lo()<=e and (direct-d0).lo()<=e0
        print('bounds', (d.hi()+e)/S, direct.hi()/S)
        assert (d.hi()+e)*10**30<31*S and direct.hi()*10**31<21*S
        if tag=='B136':assert direct.hi()*10**35<37*S and d.e*10**45<221*S
        else:assert d.e*10**35<105*S
        assert e0<261*10**45*S and e*10**32<3029*S
        assert d.mag()+1<=d.e+e and direct.mag()+1<=direct.e and d0.lo()>100*S and d0.hi()<e0
CPP=r'''
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>
#include <omp.h>
using namespace std;
using I=long long; using T=__int128_t;
const I CAP=1000000000, LIM=1LL<<60;
I pow4(I x){return x*x*x*x;}
I mod(T x,I m){I r=x%m;return r<0?r+m:r;}
I inv(I a,I m){I b=m,x=1,y=0;while(b){I q=a/b,r=a%b; a=b;b=r;I z=x-q*y;x=y;y=z;}assert(a==1);return mod(x,m);}
I crt(I a,I m,I b,I n){if(n==1)return a;return a+m*mod(T(b-a)*inv(m%n,n),n);}
struct V{I a,b; T dot(V t)const{return T(a)*t.a+T(b)*t.b;}};
void reduce2(V& x,V& y){for(;;){T h=x.dot(x);if(h>y.dot(y)){swap(x,y);continue;}T k=x.dot(y);if(2*k<=h && 2*k>=-h)return;T q=(k+(k>0?h/2:-h/2))/h;y.a-=q*x.a;y.b-=q*x.b;}}
vector<int> primes,gauss;
void init(){vector<bool> b(1300000,true);for(I i=2;i<(int)b.size();i++)if(b[i]){if(i>2)primes.push_back(i);if(i%4==1)gauss.push_back(i);for(I j=i*i;j<(int)b.size();j+=i)b[j]=false;}}
// Given threshold remaining, debit exp(4W) exactly, dropping full fourth powers.
bool debit(I n,T& budget,const vector<int>& ps){
    n>>=__builtin_ctzll(n);
    for(I p:ps){
        if(n==1)return true;
        if(p*p*p>n){ // single prime, prime square or two distinct primes
            I t=sqrt(n);while(t*t>n)--t;while((t+1)*(t+1)<=n)++t;
            if(t*t==n){budget/=n;return budget>0;}
            if(T(n)*n>budget/n)return false;
            budget/=T(n)*n*n;return true;
        }
        if(n%p==0){int e=0;do{n/=p;e++;}while(n%p==0);
            if(e%4){I d=e%2?p*p*p:p*p;if(budget<d)return false;budget/=d;}}
    }assert(false);return false;
}
struct Job{I l,h,g,r;int j,u,v;};
struct Rec{I a,b,id,i,j;};
struct Stats{I latt=0,vis=0,box=0,prim=0,lin=0,hits=0; vector<Rec> out;};
void search(const Job &z,I id,const vector<pair<int,int>>& pairs,Stats& s){
    I L=pow4(z.l)<<z.j,H=pow4(z.h),G=pow4(z.g),M=L*H*G;
    I r=crt(crt(1%L,L,H-1,H),L*H,z.r,G);
    V x{M,0},y{r,1};reduce2(x,y);s.latt++;s.vis+=pairs.size();
    T det=T(x.a)*y.b-T(y.a)*x.b;assert(det==M||det==-M);assert(mod(x.a-T(r)*x.b,M)==0&&mod(y.a-T(r)*y.b,M)==0);
    for(auto [i,j]:pairs){
        T aa=T(i)*x.a+T(j)*y.a,bb=T(i)*x.b+T(j)*y.b;
        if(aa>CAP||bb>CAP||aa< -CAP||bb< -CAP)continue;
        I a=abs(I(aa)),b=abs(I(bb));if(a<b)swap(a,b);if(!b||a==b)continue;s.box++;
        if(gcd(a,b)!=1)continue;
        s.prim++;
        I left=abs(I(aa-bb)),right=abs(I(aa+bb));assert(!(left%L||right%H||(a*a+b*b)%G));
        T budget=T(a)*a*a*a-1;
        if(!debit(left/L,budget,primes)||!debit(right/H,budget,primes))continue;
        s.lin++;
        if(debit((a*a+b*b)/G,budget,gauss)){s.hits++;s.out.push_back({a,b,id,i,j});}
    }
}
int main(int argc,char **argv){
    init();int R=atoi(argv[1]),start=atoi(argv[2]),end=atoi(argv[3]);vector<pair<int,int>> pairs;
    for(int i=0;i<=R;i++)for(int j=-R;j<=R;j++)if((i>0||j==1)&&gcd(i,j)==1)pairs.emplace_back(i,j);
    vector<Job> jobs;
    for(I u=1;u*u<=32768;u++)for(I v=0;v<u;v++){
        I g=u*u+v*v;if(g>32768||g%2==0||gcd(u,v)!=1)continue;
        I A=pow4(u)+pow4(v)-6*u*u*v*v,B=4*u*v*(u*u-v*v),G=pow4(g);
        I r=g==1?0:mod(T(A)*inv(B,G),G);assert(mod(T(r)*r+1,G)==0);
        for(I l=1;l*g<=32768;l+=2)if(gcd(l,g)==1)
        for(I h=1;l*h*g<=32768;h+=2)if(gcd(l*g,h)==1)
        for(int j=0;j<=30&&pow4(l*h*g)<=(LIM>>j);j++)if(j!=1)
            if(R==14 || (l>1 && h>1 && g>1))for(I slope:{r,G-r}) if(R==96 || slope==r)
            jobs.push_back({l,h,g,slope,j,int(u),int(v)});
    }
    cerr<<jobs.size()<<" jobs, "<<pairs.size()<<" directions"<<endl;
    int Z=omp_get_max_threads();vector<Stats> ss(3*Z);int N=jobs.size();
    #pragma omp parallel for schedule(dynamic,32)
    for(int k=N*start/100;k<N*end/100;k++){
        Job z=jobs[k];int c=(z.g>1)+(z.l>1)+(z.h>1);
        search(z,k,pairs,ss[3*omp_get_thread_num()+max(0,c-1)]);
    }
    for(int c=0;c<3;c++){
        Stats s;vector<Rec> ans;
        for(int i=0;i<Z;i++){auto& q=ss[3*i+c];s.latt+=q.latt;s.vis+=q.vis;s.box+=q.box;s.prim+=q.prim;s.lin+=q.lin;s.hits+=q.hits;ans.insert(ans.end(),q.out.begin(),q.out.end());}
        cerr<<c<<" "<<s.latt<<" "<<s.vis<<" "<<s.box<<" "<<s.prim<<" "<<s.lin<<" "<<s.hits<<endl;
        sort(ans.begin(),ans.end(),[](Rec a,Rec b){return tie(a.a,a.b,a.id,a.i,a.j)<tie(b.a,b.b,b.id,b.i,b.j);});
        for(auto w:ans){auto z=jobs[w.id];cout<<c<<' '<<w.a<<' '<<w.b<<' '<<w.id<<' '<<w.i<<' '<<w.j<<' '<<z.l<<' '<<z.h<<' '<<z.g<<' '<<z.r<<' '<<z.j<<' '<<z.u<<' '<<z.v<<'\n';}
    }
}
'''

def toy():
    # Exact signs and radius tests, w=+/- i, in unscaled coordinates.
    z=sp.Symbol('z');f=1-z
    for h,expected in ((1,(0,1)),(f,(0,0)),(f*f,(1,0))):
        k=next(k for k in range(3) if sp.diff(h,z,k).subs(z,1)!=0)
        assert (int(k>1),int(k<1))==expected
    n=16;w=D(0,1);q=Q(201,100)
    for name,den,num,B,dtrue in [('pair',[1,0,1],[0,2],2,1),('removed',[1,0,1],[1,1,1,1],3,0),
                                  ('outside',[-q,1,-q,1],[1,0,1],100,0)]:
        c=[]
        for k in range(n+2):
            c.append((Q(num[k] if k<len(num) else 0)-sum(den[j]*c[k-j] for j in range(1,min(k+1,len(den)))))/den[0])
        p=w.inv();b=p.bar();d=-(w**(n+1))*(D(c[n+1])-b*D(c[n]))/(p-b)
        er=Q(B,2**n)*Q(3,4)
        assert (d-D(dtrue)).hi()<=er*S
        if name=='pair':
            assert c[n]==0 and d.lo()>er*S
            reject('wrong residue sign',lambda:require((-d-D(1)).hi()<=er*S))
        if name=='outside':assert (d-D(0)).lo()>Q(1,2**(n+4))*S
        print(name,d.text(),'bound',er)
    reject('colliding nodes',lambda:mixed(D(1),D(0),D(0),10,1))

ASHA='0b06f3f574143d1c038ef836d0d0145d18f620ca0e3e534f50975e0718ddfdf0'
def make_array(job):
    root,work,t,long=job
    p=work/('long'+t if long else 'jets')/(t+'.json');pin=(LONGSHA if long else JETSHA)[t]
    if p.exists():pinned(p,pin);return
    raw=pinned(root/'attacks/checks/astra63_w20_spar3_tilted_41959_weil_converse_and_rj_check.py',ASHA)
    src=raw.decode()
    if long:
        old='scale(3,ball(2))*16**255*integ(3,ONE*d/2)/((34*H*PI).exp()-1)'
        new='scale(9,ball(2))*(ONE*16/7)**767*integ(9,ONE*d/2)/((22*H*PI).exp()-1)'
        assert src.count(old)==1;src=src.replace(old,new)
    ns={'__name__':'analytic_ledger'};exec(compile(src,'analytic_ledger','exec'),ns)
    if long:
        ns.update(NMAX=768,H=16);cfg=ns['CONFIG'][t];ns['CONFIG'][t]=(*cfg[:-1],cfg[-1]+25)
    p.parent.mkdir(exist_ok=True);builddir=work/('sieve'+str(int(long))+t);builddir.mkdir(exist_ok=True)
    exe=ns['compile_sieve'](builddir) if t!='f' else None
    data=ns['build'](t,exe);blob=json.dumps([[w.a,w.e] for w in data]).encode()
    assert sha(blob)==pin;p.write_bytes(blob)

def jets(root,work):
    pinned(root/'attacks/checks/astra63_w20_spar3_tilted_41959_weil_converse_and_rj_check.py',ASHA)
    jobs=[(root,work,t,L) for L in (False,True) for t in JETSHA]
    with ProcessPoolExecutor(max_workers=6) as pool:list(pool.map(make_array,jobs))
    signed(lambda t,L:work/('long'+t if L else 'jets')/(t+'.json'))

def lattice(root,work):
    configs=[(14,[689327,176467712,17196317,9863303,7357107,2791],382,
              '49875e4fa5371675512dac3b23b04d31f143f718553284ec990b079b577d36bd'),
             (96,[149264,1675339136,75129726,37042832,36380544,740],57,
              '84679a9cfe15636e13793d71404c33296d5dd2d802d8e2080cc38b3f91649fac')]
    exe=work/'gauss';subprocess.run(['g++','-std=c++17','-O3','-fopenmp','-x','c++','-','-o',str(exe)],input=CPP,text=True,check=True)
    for R,counts,unique,pin in configs:
        rows=[];sums=[0]*6
        for k in range(0,100,10):
            f=work/f'gauss-{R}-{k}.json'
            if not f.exists():
                res=subprocess.run([str(exe),str(R),str(k),str(k+10)],text=True,capture_output=True,check=True)
                f.write_text(json.dumps([res.stdout,res.stderr]))
            out,stats=json.loads(f.read_text());rows+=out.splitlines()
            for line in stats.splitlines()[1:]:
                fields=list(map(int,line.split()));assert len(fields)==7
                sums=[x+y for x,y in zip(sums,fields[1:])]
        print('lattice',R,sums,sha(('\n'.join(sorted(rows))+'\n').encode()))
        assert counts==sums and len(rows)==sums[-1] and sha(('\n'.join(sorted(rows))+'\n').encode())==pin
        scores={}
        for row in rows:
            c,a,b,idx,x,y,l,h,g,r,j,u,v=map(int,row.split())
            assert u*u+v*v==g and (r*r+1)%g**4==0 and max(abs(x),abs(y))<=R
            if R==96:assert min(g,h,l)>1
            assert any((A-B)%(l**4<<j)==(A+B)%h**4==(A-r*B)%g**4==0 for A,B in ((a,b),(a,-b),(b,a),(b,-a)))
            if (a,b) not in scores:scores[a,b]=score(a,b)[0]
        assert min(scores.values())>1 and len(scores)==unique
        assert sorted(scores,key=scores.get,reverse=True)[:3]==(CHAMPS[:3] if R==14 else CHAMPS[4:7])

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for k in ('selftest','full','h4','archive','jets','search','gp'):parser.add_argument('--'+k,action='store_true')
    parser.add_argument('--repo',type=Path,default=Path(__file__).resolve().parents[2]);parser.add_argument('--work',type=Path)
    args=parser.parse_args();root=args.repo.resolve()
    if args.full or args.search or args.jets:
        if args.work is None:parser.error('supply a dedicated --work directory')
        work=args.work.resolve();work.mkdir(exist_ok=True,parents=True)
    geometry();contact();bmy();dense();toy();examples(args.full or args.gp)
    if args.full or args.gp:conductors()
    if args.full or args.archive:archive(root)
    if args.full or args.jets:jets(root,work)
    if args.full or args.search:lattice(root,work)
    if args.full or args.h4:h4(root)
    print('PASS: selected finite controls only')
if __name__=='__main__':main()
