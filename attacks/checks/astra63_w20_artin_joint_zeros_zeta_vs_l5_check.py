"""W20 joint zeros. Run with uv run --offline --with sympy python3 -B ... --selftest.
No floating point enters the certificates. --primes streams the full Frobenius ledger.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from io import BytesIO
from math import comb, factorial, isqrt, prod
from pathlib import Path
from subprocess import check_output
import tarfile
from types import ModuleType
import sympy as sp

if not __debug__:
    raise RuntimeError('assertions required')
ROOT = Path(__file__).resolve().parents[2]
PIN = '9e966fe6d35728efbdbe1f07b2d92709b70ebce7'
TAR = 'attacks/wave-15r/statements_only.tar'
HASH = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
ENGINE = 'attacks/checks/astra_w19_universal_analytic_tensor_stabilization_check.py'

def blob(name):
    return check_output(['git','show',PIN+':'+name],cwd=ROOT)

def custody(data):
    assert len(data)==346624 and sha256(data).hexdigest()==HASH
    with tarfile.open(fileobj=BytesIO(data),mode='r:') as tar:
        files=[i for i in tar if i.isfile()]
        assert len(files)==len({i.name for i in files})==41
        for i in files:
            path='statements_only/'+i.name
            assert tar.extractfile(i).read()==blob(path)==(ROOT/path).read_bytes()

# Complex disks with dyadic centre and absolute Euclidean radius. Centre
# divisions round down in both components; two units pay for both roundings.
BITS=520
U=1<<BITS

def ceildiv(a,b): return -(-a//b)

def ball(x): return C(x*U) if isinstance(x,int) else x

class C:
    __slots__=('a','b','e')
    def __init__(self,a,b=0,e=0): self.a,self.b,self.e=a,b,e
    def conj(self): return C(self.a,-self.b,self.e)
    def wide(self,e): return C(self.a,self.b,self.e+e)
    def norm(self): return isqrt(self.a**2+self.b**2)
    def lo(self): return max(0,self.norm()-self.e)
    def hi(self): return self.norm()+1+self.e
    def __neg__(self): return C(-self.a,-self.b,self.e)
    def __add__(self,o):
        if isinstance(o,int): return C(self.a+o*U,self.b,self.e)
        return C(self.a+o.a,self.b+o.b,self.e+o.e)
    __radd__=__add__
    def __sub__(self,o): return self+(-o)
    def __rsub__(self,o): return -self+o
    def __mul__(self,o):
        if isinstance(o,int):return C(self.a*o,self.b*o,self.e*abs(o))
        a,b,c,d=self.a,self.b,o.a,o.b
        err=3+(((abs(a)+abs(b)+self.e)*o.e+(abs(c)+abs(d))*self.e)>>BITS)
        return C((a*c-b*d)>>BITS,(a*d+b*c)>>BITS,err)
    __rmul__=__mul__
    def inv(self):
        q=self.a**2+self.b**2; n=isqrt(q)
        assert n>self.e
        return C(self.a*U**2//q,-self.b*U**2//q,2+ceildiv(self.e*U**2,n*(n-self.e)))
    def __truediv__(self,o):
        if isinstance(o,int) and o>0:return C(self.a//o,self.b//o,2+ceildiv(self.e,o))
        o=ball(o); n=o.norm(); assert n>o.e
        den=o.a**2+o.b**2
        err=2+ceildiv(U*(self.e*n+self.hi()*o.e),n*(n-o.e))
        return C((self.a*o.a+self.b*o.b)*U//den,(self.b*o.a-self.a*o.b)*U//den,err)
    def __rtruediv__(self,o):return self.inv()*o
    def __pow__(self,k):
        if k<0:return self.inv()**(-k)
        if k==0:return ONE
        if k==1:return self
        y=self**(k//2); y=y*y
        return y*self if k%2 else y
    def exp(self):
        s=max(0,self.hi().bit_length()-BITS+3); x=self/(1<<s)
        assert x.hi()<=U//8
        # Scaling and squaring.
        a=ONE
        for j in range(85,0,-1):a=ONE+a*x/j
        a=a.wide(1)  # 2/(8^86 86!) < 2^-520
        for _ in range(s): a=a*a
        return a
    def log(self):
        assert self.a>self.e
        h=self.a.bit_length()-1-BITS
        w=self*(1<<(-h)) if h<0 else self/(1<<h)
        v=(w-1)/(w+1)
        assert v.hi()*2<=U
        return logodd(v)+LN2*h
    def text(self,places=12):
        def fmt(a):
            n=(abs(a)*10**places+U//2)//U; s=str(n).zfill(places+1)
            return ('-' if a<0 else '')+s[:-places]+'.'+s[-places:]
        return f'{fmt(self.a)} {fmt(self.b)}i (before printing rad < 1e{len(str(self.e*10**160//U))-160})'

ONE=C(U); I=C(0,U); HALF=ONE/2

def rat(s):
    p,q=map(int,sp.Rational(s).as_numer_denom());return ball(p)/q

def logodd(v):
    # log((1+v)/(1-v)); |v| <= 1/2. Tail < 2^-525.
    q=v*v; a=ONE/525
    for j in range(523,0,-2): a=ONE/j+a*q
    return (a*v*2).wide(1)

LN2=logodd(ONE/3)
PI=I*(-1)*(logodd(I/5)*8-logodd(I/239)*2)
LNPI=PI.log(); LN2PI=LN2+LNPI
assert PI.lo()*100000>314159*U and PI.hi()*100000<314160*U

@lru_cache(None)
def lni(n): return ball(n).log()

BER=[rat(sp.bernoulli(2*k))/(2*k*(2*k-1)) for k in range(1,65)]

def loggamma(z):
    # Stirling through B126, Euler-Maclaurin remainder bounded by the
    # B128 term with Re(w) in place of w; w = z + 80.
    w=z+80
    assert w.a-w.e>=80*U and abs(w.b)+w.e<51*U
    q=w.inv(); r=q*q; a=BER[-2]
    for b in reversed(BER[:-2]):a=a*r+b
    assert 2*BER[-1].hi()<80**127*10**30
    v=((w-HALF)*w.log()-w+LN2PI/2+a*q).wide(10**30)
    # Use product for speed. Its principal argument may differ by 2*pi*k.
    p=prod((z+j for j in range(80)),start=ONE)
    # Exponentiate before dividing by this product.
    return v,p

def gamma(z):
    v,p=loggamma(z)
    return v.exp()/p

def gamma5(s,odd):
    g=gamma(s/2)
    return g**(5-odd)*(gamma((s+1)/2)**odd if odd else 1)

GAMMAS=(
'14.13472514173469379045725198356247027078425711569924317568556746014996342980925676494901039317156',
'21.02203963877155499262847959389690277733434052490278175462952040358759858606889079971365851418015',
'25.01085758014568876321379099256282181865954967255799667249654200674509209844164427784023822455806',
'30.42487612585951321031189753058409132018156002371544018096214603699332938933327792029058429390208',
'32.93506158773918969066236896407490348881271560351703900928000344078481560863055100593884849613534')

def zeta(s,N=160,M=64):
    # Euler-Maclaurin incl B_(2M), Re s >= .49. Integral tail using
    # |periodic B_(2M)| <= |B_(2M)|. N^(1-Re s) <= N.
    assert (s.a-s.e)*100>=49*U
    a=sum(((-s*lni(n)).exp() for n in range(1,N)),C(0))
    b=N/(s-1)+HALF; p=s/N
    for k in range(1,M+1):
        term=(BER[k-1]*p)/factorial(2*k-2); b+=term
        if k<M: p=p*(s+2*k-1)*(s+2*k)/(N*N)
    return (a+b*(-s*lni(N)).exp()).wide(ceildiv(term.hi()*(s+2*M-1).hi(),(2*M-1)*U))

def bracket(t):
    # Hardy's real function multiplied by a positive real factor.
    signs=[]; delta=rat('1e-83')
    for a in (t-delta,t+delta):
        s=HALF+I*a
        h=gamma(s/2)*(-s*LNPI/2).exp()*zeta(s)
        assert abs(h.b)<=h.e and abs(h.a)>h.e
        signs.append(h.a>0)
    assert signs[0]!=signs[1]
    return t.wide(delta.hi())

def ordinates():
    assert 2*U<8**86*factorial(86) and 2*U*4<3*527*2**527
    ts=[bracket(rat(t)) for t in GAMMAS]
    # Re zeta > 0 at T=35 across the top. EM with 24 terms and N=40;
    # use disk exponentials on 300 subintervals, no numerical derivatives.
    for j in range(300):
        s=(HALF+ONE*(2*j+1)/400+35*I).wide(ceildiv(U,400))
        w=zeta(s,40,24);assert w.a>w.e
    # Retrieve the CONTINUOUS log Gamma at z=1/4+17.5i. Use recurrence
    # and principal logs of individual right-half-plane factors via half angles.
    z=(HALF+35*I)/2
    g,_=loggamma(z)
    for j in range(80):
        w=z+j
        if w.a<w.b:
            w=w*(-I); g-=I*PI/2
        if w.a>0 and abs(w.b)<=w.a:
            # Choose scale via modulus to keep atanh argument below 1/2.
            h=w.hi().bit_length()-BITS-1
            v=w/(1<<h); r=(v-1)/(v+1)
            if r.hi()>U//2:
                h+=1; v=w/(1<<h);r=(v-1)/(v+1)
            assert r.hi()<=U//2
            g-=logodd(r)+LN2*h
        else:raise AssertionError
    q=ONE+(C(g.b,0,g.e)-LNPI*35/2)/PI
    assert (q-5).hi()<U//2
    print('zeta: five simple zeros, T=35, 1+theta/pi =',q.text(),flush=True)
    return ts

# Ascending coefficients. The two 5-cycle labels fix a global orientation
# separately for each polynomial by choosing the positive square root of disc.
F=(1,-21,36,-15,-1,1)
O=(2,-2,2,0,-1,1)
W=(-4,6,-4,2,0,1)
P=(3,13,-15,-18,-1,1)
A=(0,1,0,0,0)
X=sp.Symbol('x')

def fields(f,root,nreal,ram,witness):
    g=sp.Poly.from_list(list(reversed(f)),X,domain=sp.ZZ)
    assert g.discriminant()==root**2 and g.count_roots(-sp.oo,sp.oo)==nreal
    assert set(sp.factorint(root))==set(ram)
    # Dedekind index test; include exact residue degrees and multiplicities.
    for p,sig in ram.items():
        a,b,c=g.set_modulus(p).factor_list()[1],sp.Poly(1,X,domain=sp.ZZ),sp.Poly(1,X,domain=sp.ZZ)
        assert sorted((h.degree(),e) for h,e in a)==sig
        for h,e in a:
            k=h.set_domain(sp.ZZ);b*=k;c*=k**(e-1)
        u=(g-b*c).exquo_ground(p).set_modulus(p)
        assert u.gcd(b.set_modulus(p)).gcd(c.set_modulus(p)).degree()==0
    assert g.set_modulus(witness[0]).is_irreducible
    assert sorted((h.degree(),e) for h,e in g.set_modulus(witness[1]).factor_list()[1])==[(1,1),(1,1),(3,1)]

def check_fields():
    fields(F,5567,5,{19:[(1,1),(2,2)],293:[(1,1),(1,2),(1,2)]},(2,7))
    fields(O,136,1,{2:[(1,1),(1,4)],17:[(1,3),(2,1)]},(3,11))
    fields(P,41959,5,{41959:[(1,1),(1,1),(1,3)]},(2,3))
    v=sp.Poly(list(reversed(W)),X)
    assert v.discriminant()==1072**2 and v.count_roots(-sp.oo,sp.oo)==1
    assert v.set_modulus(3).is_irreducible
    assert sorted((f.degree(),e) for f,e in v.set_modulus(5).factor_list()[1])==[(1,1),(1,1),(3,1)]
    assert sorted((f.degree(),e) for f,e in v.set_modulus(67).factor_list()[1])==[(1,1),(2,2)]
    assert W[0]%8==4 and W[1]%4==2 and all(w%2==0 for w in W[:5])
    assert W[0]%4==0  # index divisible by 2; slopes -1,-1/4
    v=sp.Poly([1,1,-11,-1,12,4],X)
    assert v.discriminant()==(8*881)**2 and v.count_roots(-sp.oo,sp.oo)==5
    Y=sp.Symbol('y')
    res=sp.resultant(v.as_expr(),Y-(2+X+3*X**2+3*X**3+X**4)/4,X)
    assert sp.Poly(res,Y).domain==sp.ZZ and sp.Poly(res,Y).LC()==1
    assert v.shift(1).all_coeffs()==[1,6,3,-18,-14,6]
    assert sorted((h.degree(),e) for h,e in v.set_modulus(881).factor_list()[1])==[(1,3),(2,1)]
    assert v.set_modulus(5).is_irreducible
    assert sorted((h.degree(),e) for h,e in v.set_modulus(17).factor_list()[1])==[(1,1),(1,1),(3,1)]
    g=X**5-2*X**4+2*X**3-X**2+1
    assert sp.discriminant(g,X)==47**2 and sp.polys.numberfields.galois_group(g,X)[0].order()==10
    print('A5 quintics: sqrt(discriminants) 5567, 536, 136, 1762, 41959; 47 is dihedral of order 10',flush=True)

def mul5(x,y,f,p):
    a,b,c,d,e=x;h,i,j,k,l=y
    t=[a*h,a*i+b*h,a*j+b*i+c*h,a*k+b*j+c*i+d*h,a*l+b*k+c*j+d*i+e*h,
       b*l+c*k+d*j+e*i,c*l+d*k+e*j,d*l+e*k,e*l]
    v,w,z,r,s,_=f
    for u in (8,7,6,5):
        m=t[u]; t[u-1]-=m*s; t[u-2]-=m*r; t[u-3]-=m*z; t[u-4]-=m*w; t[u-5]-=m*v
    return t[0]%p,t[1]%p,t[2]%p,t[3]%p,t[4]%p

def typ(p,f,rt):
    assert rt%p
    y=A
    for bit in bin(p)[3:]:
        y=mul5(y,y,f,p)
        if bit=='1':
            a,b,c,d,e=y;v,w,z,r,s,_=f
            y=(-e*v%p,(a-e*w)%p,(b-e*z)%p,(c-e*r)%p,(d-e*s)%p)
    if y==A:return '1'
    # gcd of X^p-X and f in F_p[X].
    a=[v%p for v in f]; b=list(y); b[1]=(b[1]-1)%p
    while True:
        while b and b[-1]==0:b.pop()
        if not b:break
        inv=pow(b[-1],-1,p)
        while len(a)>=len(b):
            m=inv*a.pop()%p; j=len(a)-len(b)+1
            for i in range(len(b)-1):a[j+i]=(a[j+i]-m*b[i])%p
        a,b=b,a
    if len(a)==2:return '2A'
    if len(a)==3:return '3A'
    assert len(a)==1
    # Only quintic zeta at 41959: fuse 5A/B, including at 2.
    if f==P:return '5'
    # Irreducible. The ordered Frobenius orbit is the five roots.
    basis=[(1,0,0,0,0),y]
    for _ in range(3):basis.append(mul5(basis[-1],y,f,p))
    orbit=[A,y]
    for _ in range(3):
        v=orbit[-1];orbit.append(tuple(sum(x*t for x,t in zip(v,col))%p for col in zip(*basis)))
    det=(1,0,0,0,0)
    for j in range(5):
        for i in range(j):det=mul5(det,tuple(x-y for x,y in zip(orbit[j],orbit[i])),f,p)
    assert det[1:]==(0,0,0,0) and det[0] in (rt%p,-rt%p)
    return 'resolve2' if p==2 else '5A' if det[0]==rt%p else '5B'

# At 2 the Vandermonde sign is invisible mod 2. Resolve via the pentagon
# resolvent of the even quintic. Also check it at small odd irreducible primes.
def pentagon(f):
    import itertools
    roots=sp.Poly.from_list(list(reversed(f)),X).intervals(eps=sp.Rational(1,10**40))
    assert len(roots)==5
    rr=[(rat(a).wide(rat(b-a).hi())) for (a,b),k in roots]
    result=[]
    for parity in [0,1]:
        seen=set();co=[ONE]
        for perm in itertools.permutations(range(5)):
            if sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])%2!=parity:continue
            edges=tuple(sorted(tuple(sorted((perm[i-1],perm[i]))) for i in range(5)))
            if edges in seen:continue
            seen.add(edges);v=sum(rr[i]*rr[j] for i,j in edges)
            co=[a-b*v for a,b in zip([C(0)]+co,co+[C(0)])]
        assert len(seen)==6
        z=[(a.a+U//2)//U for a in co]
        assert all((a-b).lo()==0 and a.e*2<U for a,b in zip(co,z))
        result.append(z)
    return result

def parity2(R):
    vals=[]
    for d in (1,2):
        v=(0,)*5;y=A
        for _ in range(5):
            q=y
            for _ in range(d):q=mul5(q,q,F,2)
            v=tuple((a+b)%2 for a,b in zip(v,mul5(y,q,F,2)))
            y=mul5(y,y,F,2)
        assert not any(v[1:]);vals.append(v[0])
    assert sorted(vals)==[0,1]
    matches=[i for i,r in enumerate(R) if sum(a*vals[0]**j for j,a in enumerate(r))%2==0]
    assert len(matches)==1
    return ('5A','5B')[matches[0]]

def poly(*lengths):
    v=[1]
    for k in lengths:v=[a-b for a,b in zip(v+[0]*k,[0]*k+v)]
    return tuple(v)

Z5={'1':poly(1,1,1,1,1),'2A':poly(1,2,2),'3A':poly(1,1,3),'5A':poly(5),'5B':poly(5),'5':poly(5)}
L5={'1':poly(1,1,1,1,1),'2A':poly(1,2,2),'3A':(1,1,1,-1,-1,-1),'5A':poly(5),'5B':poly(5)}
RAM={P:{41959:(poly(1),poly(1,1,1))},
     W:{2:((1,1,1),poly(1,1)),67:(poly(1,2),poly(1,2))},
     F:{19:(poly(1,2),poly(1,2)),293:(poly(1,1,1),poly(1,1,1))},
     O:{2:((1,1,1),poly(1,1)),17:(poly(1),poly(1,2))}}

def mult(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]+=x*y
    return tuple(v)

def check_local():
    # Sextic's permutation polynomial = (1-x) times the L5 polynomial.
    for k,v in zip(('1','2A','3A','5A','5B'),((1,)*6,(1,1,2,2),(3,3),(1,5),(1,5))):
        assert mult(L5[k],poly(1))==poly(*v)
    for f,p,v in ((F,19,(1,1,2)),(F,293,(1,1,1,1)),(O,2,(3,)),(O,17,(1,1)),(W,2,(3,)),(W,67,(1,1,2)),(P,41959,(1,1))):
        assert mult(RAM[f][p][0],poly(1))==poly(*v)
    assert RAM[P][41959][1]==poly(1,1,1)

def reciprocal(D,p,N):
    v=[1]; k=p
    while k<=N:
        v.append(-sum(x*y for x,y in zip(D[1:],reversed(v))));k*=p
    return v

ROOT_DISC={F:5567,O:136,W:536,P:41959}
POLY_DISC={**ROOT_DISC,W:1072}
L5_ROOT={F:5567,O:2312,W:536}
CUTOFF={F:2200000,W:400000,O:1000000,P:16600000}

def coefficients(f,N,emit=False):
    rt=POLY_DISC[f]
    r2=parity2(pentagon(f)) if f==F else None
    cnt=Counter(); digest=sha256();b=[1]*(N+1);a=None if f==P else b.copy()
    for p in sp.sieve.primerange(2,N+1):
        if p in RAM[f]:
            v,w=RAM[f][p];k='ram'
        else:
            k=typ(p,f,rt)
            if p==2 and f!=P:assert k=='resolve2';k=r2
            v,w=L5[k if k!='5' else '5A'],Z5[k]
        line=f'{rt} {p} {k} {-v[1]} {v} {w}'
        if emit:print(line)
        cnt[k]+=1;digest.update((line+'\n').encode())
        if a is not None:g=reciprocal(v,p,N)
        h=reciprocal(w,p,N)
        for i in range(1,len(h)):
            step=p**i
            for n in range(step,N+1,step):
                if (n//step)%p:
                    if a is not None:a[n]*=g[i]
                    b[n]*=h[i]
    assert sum(cnt.values())==sp.primepi(N)
    print('local',rt,N,dict(sorted(cnt.items())),digest.hexdigest(),flush=True)
    return a,b,digest.hexdigest()

# Trapezoid abscissae w=4+i*j/H. Exact integer block moments avoid
# evaluating millions of transcendental functions individually.
H=11; J=100*H; K=76; DEN=64

def binomgrid(j):
    # (w)_k/k! at w=4+ij/H, rounded down componentwise at scale U.
    r=1; b=0; q=1; out=[]
    for k in range(K):
        out.append((r*U//q,b*U//q))
        a=(4+k)*H; r,b=r*a-b*j,b*a+r*j; q*=H*(k+1)
    return tuple(out)

@lru_cache(None)
def grid():return [binomgrid(j) for j in range(J+1)]

def blockerr():
    # Sum absolute coefficients n^-4 <= zeta(4)^5 <= 32; c^-4
    # costs <= 2 times as much. Ratio of successive binomial bounds <=1/2.
    assert 2*(104+K)<=DEN*(K+1)
    trunc=ceildiv(128*U*comb(103+K,K),DEN**K)
    rnd=K*8*(2**(104+K)+65)+4
    return trunc+rnd

def dirgrid(coeff):
    N=len(coeff)-1; result=[C(0) for _ in range(J+1)];table=grid(); first=1
    while first<=N:
        c=first+first//(DEN-1); end=min(N,c+c//DEN)
        assert max(c-first,end-c)*DEN<=c
        moments=[0]*K
        for n in range(first,end+1):
            x=coeff[n]
            if not x:continue
            d=c-n
            if d==0:moments[0]+=x;continue
            for k in range(K):moments[k]+=x;x*=d
        first=end+1
        if not any(moments):continue
        phase=(-I*lni(c)/H).exp(); power=ONE
        # Unit modulus: reset to the proven linear phase-rounding budget,
        # not the exponentially growing componentwise L1 estimate.
        den=c**4; ms=[]
        for m in moments:ms.append((m<<BITS)//den);den*=c
        if not any(ms[1:]):ms=ms[:1]
        for j in range(J+1):
            a=b=0
            for m,(x,y) in zip(ms,table[j]):a+=m*x;b+=m*y
            result[j]+=power*C(a>>BITS,b>>BITS,blockerr())
            power=power*phase
            power.e=(j+1)*(2*phase.e+3)
            assert power.hi()<=2*U
    assert max(w.e for w in result)*10**74<U
    return result

@lru_cache(None)
def gamgrid(odd):
    return [gamma5(4+I*j/H,odd) for j in range(J+1)]

TILT=ball(3)/2

def data(rt,odd,values,quintic):
    # F0^w*Gamma*(w)*L(w)*P(w)*exp(-ib(w-1/2)); P=w(w-1)
    # for the quintic Dedekind zeta, P=1 otherwise.
    lf=lni(rt)-LNPI*5/2;gs=gamgrid(odd)
    seq=[]
    for j in range(-J,J+1):
        w=4+I*j/H; t=gs[abs(j)]*values[abs(j)]
        if j<0:t=t.conj()
        if quintic:t=t*w*(w-1)
        t=t*(w*lf-I*TILT*(w-HALF)).exp()
        seq.append((w,t))
    return lf,seq


def int_bound(alpha,R):
    # Integral of (R+|y|)^2 exp(-alpha |y|) over the positive half-axis.
    return R**2/alpha+2*R/(alpha**2)+2/(alpha**3)

def gbound(R,odd,angle):
    # Upper bound for all gamma products at real part R (integer).
    # Half-integer values need no asymptotic implementation here.
    def g(n):
        if n%2==0:return ball(factorial(n//2-1))
        return ball(2*factorial(n-1))/(4**(n//2)*factorial(n//2))
    co=(1-angle**2/2+angle**4/24-angle**6/720+angle**8/40320-angle**10/3628800)
    assert co.a>co.e
    return g(R)**(5-odd)*g(R+1)**odd/co**ceildiv(5*R+odd,2)

@lru_cache(None)
def errors(rt,odd,N):
    # Bounds in the unnormalised tilted completion. Both functions and
    # their first derivatives use this common majorant. See report.
    f=(lni(rt)-LNPI*5/2).exp()
    R=56;th=rat('.612');d=5*th/2-TILT
    # N^(9/8) <= 8*N when N<=8^8. Compute the ratio
    # as one integer division at the end, not a tiny rounded power.
    assert N<=8**8
    # Right and reflected left integrals, factor 2/(2*pi); |w-s|>=55.
    tail=(f**R*gbound(R,odd,th)*int_bound(d,R)*8*N*9**5*2)/(PI*55*N**R)
    # Strip on w=4+iy, edges Re w=1,7. Both edges / both integrals;
    # at sigma=1 use (1+log N)^5 <= 18^5. derivative costs <= 4.
    assert lni(N).hi()<17*U and f.lo()>U
    th=rat('.8');d=5*th/2-TILT
    strip=sum(f**r*gbound(r,odd,th)*int_bound(d,r) for r in [1,7])
    alias=strip*18**5*16/(PI*((6*H*PI).exp()-1))
    # Missing samples |y|>100 dominated by monotone integral.
    th=rat('1.45');d=5*th/2-TILT
    trunc=f**4*gbound(4,odd,th)*32*int_bound(d,104)*2/(PI*(100*d).exp())
    assert all(v.hi()*10**d<U for v,d in zip((tail,alias,trunc),(46,51,64)))
    return tail,alias,trunc


def evaluate(seq,lf,odd,t,N,rt,quintic):
    s=HALF+I*t
    # Reflect across 1/2. On the line the opposite integral is conjugate;
    # for a derivative it is minus the conjugate. Derivative here means
    # d/ds of the entire TILTED completion before dividing by the scale.
    a=b=C(0)
    for w,v in seq:
        q=(w-s).inv(); r=v*q; a+=r
        if quintic:b+=r*q
    z=C(a.a,0,a.e)/(H*PI); dz=C(0,b.b,b.e)/(H*PI)
    norm=(s*lf+TILT*t).exp()*gamma5(s,odd)
    if quintic:norm=norm*s*(s-1)
    errs=errors(rt,odd,N);e=sum(r.hi() for r in errs)
    value=z.wide(e)/norm
    if quintic:
        # Divide out the tilted gamma and polynomial factors, with an
        # explicit digamma bound for the derivative of that scale.
        assert t.lo()>14*U and t.hi()<35*U and lf.hi()<8*U
        dz=(dz.wide(e)/norm).wide(500*value.hi())
    return value,dz,tuple(v/norm for v in errs)

def check_derivative(z,dz):
    # Inclusion of zero does not assert equality!
    assert z.lo()==0 and z.hi()*10**15<U and dz.lo()*10>3*U

P_DERIV=[(1841759420417,3898682849168),(89180703980,353664118312),
         (1296035606061,-1009258872932),(1866825211891,344612195754),(5338034331711,8528132421649)]

def check_41959(dz,j):
    a,b=P_DERIV[j]
    assert (dz*10**12-a-I*b).hi()<U

TOTAL={F:117,W:91,O:76,P:138}

def check_count(f,count,brackets):
    assert count==len(brackets)==TOTAL[f]
    assert all(0<=u<v<=35000 for u,v in brackets)
    assert all(v<=a for (_,v),(a,_) in zip(brackets,brackets[1:]))


def numeric(f,N,ts,emit=False):
    a,b,digest=coefficients(f,N,emit); odd=0 if f in (F,P) else 2
    assert digest==DIGEST[f]
    for isz,rt,co in [(False,L5_ROOT.get(f),a),(True,ROOT_DISC[f],b)]:
        if co is None:assert f==P and not isz;continue
        print('grid',rt,'quintic' if isz else 'L5',flush=True)
        vals=dirgrid(co);lf,seq=data(rt,odd,vals,isz)
        if isz:
            k=top_count(seq,lf,odd,rt,N)
            brackets=sign_count(seq,odd,rt,N,k)
            check_count(f,k,brackets)
            for t in ts:
                assert sum(u*U<t.lo()*1000 and t.hi()*1000<v*U for u,v in brackets)==1
        for j,t in enumerate(ts):
            z,dz,err=evaluate(seq,lf,odd,t,N,rt,isz)
            limits=(16,21,35) if f==P else (14,24,34)
            assert z.e*10**14<U and all(e.hi()*10**d<U for e,d in zip(err,limits))
            if isz:
                check_derivative(z,dz)
                if f==P:check_41959(dz,j)
            else:
                check_value(z,f,j)
            print(j+1,z.text(), 'derivative '+dz.text() if isz else '',
                  'errors (1e<)',[len(str(x.hi()*10**160//U))-160 for x in err],flush=True)

# Argument principle for the quintic zeta. Use scaled kernels for sign
# bracketing, and certify the continuous argument on the short top segment.
def principal_right(w):
    assert w.a>w.e
    if w.b>w.a:return principal_right(-I*w)+I*PI/2
    h=w.hi().bit_length()-BITS-1
    for m in (h,h+1,h-1):
        v=w/(1<<m) if m>=0 else w*(1<<(-m))
        r=(v-1)/(v+1)
        if r.hi()<=U//2:return logodd(r)+LN2*m
    raise AssertionError('right half-plane log')

def right_argument(lf,odd,rt):
    s=1+HALF+35*I
    a=principal_right(s)+principal_right(s-1)+s*lf-I*TILT
    for mu,n in [(0,5-odd),(1,odd)]:
        if n:
            z=(s+mu)/2; g,_=loggamma(z)
            a+=n*(g-sum(principal_right(z+j) for j in range(80)))
    # |log zeta_K(1.5+it)| <= log zeta_K(1.5) < log 16, using just
    # the actual Euler factors at 2,3,5,7 and zeta(1.5)<3.
    f,=[g for g in ROOT_DISC if ROOT_DISC[g]==rt]
    b=ball(3**5)
    for p in [2,3,5,7]:
        y=(-lni(p)*3/2).exp()
        if p in RAM[f]:D=RAM[f][p][1]
        else:D=Z5[typ(p,f,POLY_DISC[f]).replace('resolve2','5')]
        b=b*(1-y)**5/sum(c*y**j for j,c in enumerate(D))
    assert b.hi()<16*U
    return C(a.b,0,a.e).wide((4*LN2).hi())


def top_count(seq,lf,odd,rt,N):
    # Uniform absolute error up to sigma=1.5. Same R=56, shorter distance
    # 54; left alias edge Re=7/4, right alias edge Re=7 unchanged.
    tail,alias,trunc=errors(rt,odd,N)
    f=lf.exp();d=HALF
    left=f**2*2**5*2**6*3**5*int_bound(d,2)*16/(PI*((9*H*PI/2).exp()-1))
    e=2*tail.hi()+alias.hi()+trunc.hi()+left.hi()
    assert left.hi()*10**52<U and e*10**45<U
    # series in x=s-(1/2+35i), 0 <= x <= 1, for 2 pi H times completion
    L=165; coef=[C(0) for _ in range(L)]; rem=0
    for w,t in seq:
        q=(w-HALF-35*I).inv(); y=q*t
        for i in range(L):
            coef[i]+=y;y=y*q
        rem+=4*y.hi()  # both geometric tails
    coef=[C(2*y.a,0,2*y.e) if i%2==0 else C(0,2*y.b,2*y.e) for i,y in enumerate(coef)]
    assert rem*10**50<U
    def val(u):
        z=coef[-1]
        for a in reversed(coef[:-1]):z=z*u+a
        return z.wide(rem+8*H*e)
    # Choose a rotation by k*pi/32 on each certified short arc. The whole
    # image must lie in its +/- pi/16 wedge. Lift wedges by overlap.
    rot=[(-I*PI*k/32).exp() for k in range(64)]
    def wedge(z):
        k=max(range(64),key=lambda j:(z*rot[j]).a)
        a=z*rot[k]
        if a.a>a.e and 6*(abs(a.b)+a.e)<a.a-a.e:return k
    z=val(ONE); k=wedge(z); assert k is not None
    q=right_argument(lf,odd,rt)*32/PI
    u=q.a//U
    assert q.e<30*U
    n,=[i for i in range(u-32,u+33) if i%64==k and (q-i).lo()<=2*U]
    def lift(n,mid,rad):
        assert rad>=2
        k=wedge(val(C(mid,0,rad)))
        if k is None:
            d=rad//2
            n=lift(n,mid+d,d);return lift(n,mid-d,d)
        a=(k-n+32)%64-32;assert abs(a)<=4
        return n+a
    n=lift(n,U//2,U//2); cnt=(n+16)//32
    assert abs(32*cnt-n)<=2
    return cnt


def sign_count(seq,odd,rt,N,count):
    # pi H * completion on the line, computed by a real rational kernel.
    err=4*H*sum(y.hi() for y in errors(rt,odd,N))+sum(v.e+2 for _,v in seq)
    def sign(i,S):
        u=7*H*S; v=2*(-J*S-H*i);x=0
        for _,t in seq:
            x+=(2*H*S*(u*t.a+v*t.b))//(u*u+v*v); v+=2*S
        assert abs(x)>err
        return x>0
    brackets=[]; S=100
    last=sign(0,S)
    for i in range(1,35*S+1):
        s=sign(i,S)
        if s!=last:brackets.append((10*i-10,10*i))
        last=s
    print('critical-line signs',len(brackets),'of',count,[u//10 for u,v in brackets],flush=True)
    assert len(brackets)==count
    return brackets

# Labels: x,y,z,w = 3a,3b,4,5; a,b,c,d = 2a,2b,4s,6s.
# Full nontrivial linear characters, including repetitions on an H representative.
A5={ (2,2):'xxyyzzww',(3,3):'xyzww xyzww',(4,2):'xyzw xyzw xyzw',
     (5,5):'xzw xzw yzw yzw',(6,2):'xyz',(10,2):'xy',(12,3):'w w'}
SL={ (2,2):'aabbccccdddddd',(3,3):'abxyzcwwdd abxyzcwwdd',
     (4,2):'xxyyzzww',(4,4):'abccddd abccddd',
     (5,5):'axzcwd axzcwd byzcwd byzcwd',(6,2):'ccdd',
     (6,3):'xyzww xyzww',(6,6):'abcdd abcdd',(8,2):'xyzw xyzw xyzw',
     (10,2):'dd',(10,5):'xzw xzw yzw yzw',(10,10):'acd acd bcd bcd',
     (12,2):'xyz',(12,4):'cd cd',(20,2):'xy',(20,4):'d d',(24,3):'w w'}

def axis_check(cols,spin):
    pure=lambda v,i:v[i] and sum(v)==v[i]
    for j in (1,2):assert not any(pure(v,j) for _,_,_,v in cols)
    goal=8 if spin else 4
    support=Counter((h,o,cyc,v[goal]) for h,o,cyc,v in cols if pure(v,goal))
    assert support==(Counter({(20,4,False,1):2,(10,2,True,2):1}) if spin else Counter({(12,3,False,1):2}))
    names='mabxyzcwd' if spin else 'mxyzw'
    expected={'a':'acd','b':'bcd','c':'cd'} if spin else {}
    for j in range(1,len(names)):
        rows=[v for _,_,_,v in cols if v[j]]
        assert rows and ''.join(c for c,col in zip(names,zip(*rows)) if all(col))==expected.get(names[j],names[j])

def orders(n):
    # Z0 = base zeta, NOT the quintic zeta ZK. P,J,T,H_a,H_b are entire.
    m,x,y,z,t=n
    return m,m+z,x+y,x+y+z,t,x+z+t,y+z+t

def sol(n):
    m,b,p,j,t,ha,hb=orders(n)
    assert min(m,b,p,j,t,ha,hb)>=0
    # Tests in the order: exclude a pole in 3a, 3b, 4, respectively.
    # Derivative facts are used only at a zero of the same function.
    return hb<=1 or j+t==0, ha<=1 or j+t==0, m==0 or p==0 or (t==0 and p==1)

def check_flags(n,claimed):
    assert sol(n)==claimed

def sol_proof(raw):
    # Linear identities on a basis certify all orders, not a bounded search.
    unit=[tuple(int(i==j) for j in range(5)) for i in range(5)]
    m,b,p,j,t,ha,hb=map(tuple,zip(*(orders(e) for e in unit)))
    plus=lambda *rows:tuple(map(sum,zip(*rows)))
    assert set(raw)=={m,b,p,j,t,ha,hb,plus(j,t),plus(j,t,t),plus(j,t,j,t),
                     plus(m,t),plus(b,t),plus(b,t,t),plus(m,p,t),plus(b,j,t),
                     plus(b,j,t,t,t),plus(b,j,j,j,t,t,t,t,t)}
    _,x,y,z,_=unit
    assert plus(x,hb)==plus(y,ha)==plus(j,t)
    assert plus(x,x,hb)==plus(p,ha) and plus(y,y,ha)==plus(p,hb)
    assert plus(m,z)==b and plus(p,z)==j and plus(p,z,z,t,t)==plus(ha,hb)
    def valid(n):return all(sum(a*b for a,b in zip(n,v))>=0 for v in raw)
    # Every depth 1,...,min(m,p,t+floor(p/2)) is attained in the order cone.
    for M in range(7):
        for P0 in range(9):
            for T0 in range(5):
                bound=min(M,P0,T0+P0//2)
                for ell in range(bound+2):
                    n=M,P0//2,(P0+1)//2,-ell,T0
                    assert valid(n)==(ell<=bound)
                    if valid(n):assert sol(n)[2]==(bound==0)
    # Sharp witnesses for BOTH triplet tests and the two quotient branches.
    for n in [(0,-1,1,1,0),(0,-1,1,0,1)]:
        assert valid(n);check_flags(n,(False,True,True))
        check_flags((0,1,-1,*n[3:]),(True,False,True))
    for n in [(1,1,1,-1,0),(1,0,1,-1,1)]:
        assert valid(n) and orders(n)[1]==0 and not sol(n)[2]
    # All three jets can fail with no pole, with a triplet pole or with a 4-pole.
    for n in [(1,1,1,0,1),(1,-1,2,1,2),(1,0,1,-1,3)]:
        assert valid(n);check_flags(n,(False,False,False))
    print('Sol: both H orientations, base-zeta test and exact quotient order envelope verified')

def check_ring(lib,name):
    g=lib.Group(name);r=lib.Ring(g);spin=name=='2A5';labels='mabxyzcwd' if spin else 'mxyzw'
    vec=lambda w:tuple(w.count(a) for a in labels)
    assert r.fusion[1][1]==vec('my' if spin else 'mxw')
    # Free orbits of G on the binary colorings of its left regular set.
    exact={}
    for S in sorted(g.allsubs,key=len,reverse=True):
        exact[S]=(1<<(g.n//len(S)))-sum(a for Hsub,a in exact.items() if S<Hsub)
        assert exact[S]>=0
    free,=[a for S,a in exact.items() if len(S)==1]
    assert sum(exact.values())==2**g.n and free%g.n==0
    assert 0<2**g.n-free<=(g.n-1)*2**(g.n//2)
    print(name,'binary regular module: nonfree',2**g.n-free,'of',2**g.n)
    # Independently retain every eigenline, not just each distinct column.
    cols=[];results=Counter()
    for Hsub,gens in g.subs:
        h=len(Hsub);cyc=any(len(g.powers[i])==h for i in Hsub)
        for ker in g.allsubs:
            if not ker<Hsub or not all(g.conj[x][j] in ker for j in ker for x in gens):continue
            o=h//len(ker)
            u=next((i for i in Hsub if len(g.powers[i])==o*sum(y in ker for y in g.powers[i])),None)
            if u is None:continue
            cs=[[g.mul[x][y] for y in ker] for x in g.powers[u][:o]]
            assert len(set().union(*cs))==h
            p=lib.PRIME
            for e in range(1,o):
                if sp.igcd(e,o)!=1:continue
                weights=[pow(lib.PRIMITIVE,-e*j*((p-1)//o),p) for j in range(o)]
                v=tuple(sum(t*sum(row[g.ci[x]] for x in c) for t,c in zip(weights,cs))*pow(h,-1,p)%p for row in r.ch)
                assert v[0]==0 and lib.dot(r.dims,v)*h==g.n
                cols.append((h,o,cyc,v));results[h,o,v]+=1
    expected=Counter((h,o,vec(w)) for (h,o),ws in (SL if spin else A5).items() for w in ws.split())
    assert results==expected
    assert {v for _,_,_,v in cols}==set(r.columns(safe=True,raw=True))
    axis_check(cols,spin)
    raw=r.columns(raw=True)
    if not spin:sol_proof(raw)
    def feasible(n,blocks,project=True):
        assert all(lib.dot(n,v)>=0 and (not project or lib.dot(n[1:],v[1:])>=0) for v in raw)
        D=[[lib.dot(n,v) for v in row] for row in r.fusion]
        for i,j in blocks:
            assert D[i][i]*D[j][j]>=D[i][j]**2 and D[i][i]>=0 and D[j][j]>=0
            D[i][j]=D[j][i]=0
        assert min(map(min,D))>=0
        return D
    for m in range(1,8):
        for k in range(1,11):
            for squares in (0,1):
                v=max(0,ceildiv(k*k,m)-m+(0 if spin else k)) if squares else 0
                if spin:
                    n=(m,-k,0,0,v,0,k,0,0);pairs=((0,1),(2,5))
                else:
                    n=(m,-k,k,max(0,k-v),v);pairs=((0,1),)
                assert max(lib.dot(n,c) for _,_,_,c in cols)==2*max(k,v)
                if squares:feasible(n,pairs)
                else:assert all(lib.dot(n,c)>=0 for c in raw)
                if not spin and squares and v>k:
                    l=min(v-k,m);n=(m,-k,k+l,-l,v)
                    assert all(lib.dot(n,c)>=0 for c in raw)
                    # Remove the rank-one form (m X_0-k X_x-l X_z)^2/m.
                    q=(m,-k,0,-l,0)
                    assert all(m*lib.dot(n,r.fusion[i][j])>=q[i]*q[j] for i in range(5) for j in range(5))
    if not spin:
        feasible((2,-1,1,1,0),((0,1),))
        feasible((1,-1,1,0,1),((0,1),))  # simple ZK alone is insufficient
        feasible((1,1,1,-1,0),((0,3),(1,2)),False)
    print(name,len(g.allsubs),'subgroups;',len(cols),'linear inductions on reps;',len(set(x[-1] for x in cols)),'columns',flush=True)
    return cols

def groups():
    source=blob(ENGINE)
    assert sha256(source).hexdigest()=='c1b322b0280a5171c142c41fe463367d0da407706479dce8036bfb2041a18980'
    lib=ModuleType('wave19'); lib.__file__=str(ROOT/ENGINE)
    exec(compile(source,ENGINE,'exec'),vars(lib))
    return [check_ring(lib,n) for n in ('A5','2A5')]


DIGEST={P:'1aee54ee8c8b84b82ef98665ef64cf713c2d1e040eccb0089079caf3abd47ffb',
        F:'06ba43eef2a58cc060183ce69a4999e9a78821fe8cf15b0a5d25955edaabb814',
        W:'363b1481ef14a04969365baf84137ad152ab5d9ff62f361cd7599dce95c7f0ba',
        O:'675a41d1a9f0ce715456bd5a00e77bebe1501b8829a93515ef4a6a346380edc8'}
TABLE={F:[(152082864832,-25453259674),(155905641246,779398900767),
          (1631367415789,3760952998564),(2289882820854,900739713174),(1704180633416,-15799994554)],
       W:[(4607682603547,-325590278930),(-1230207361716,3847145163993),(45986726688,-5339189623348),
          (3617540452330,4536895375844),(13583097572415,1438043259272)],
       O:[(412512927717,1281596146872),(3710073882898,-2399061756882),(2205163863879,-990840029313),
          (1701661041265,733303886925),(4217727225605,-5458538800367)]}

def check_value(z,f,j):
    a,b=TABLE[f][j]
    assert (z*10**12-a-I*b).hi()<U
    assert z.lo()*1000>154*U


def mutation_tests(raw,cols):
    def reject(f,*args):
        try:f(*args)
        except AssertionError:return 1
        raise RuntimeError('mutation accepted')
    n=reject(custody,raw[:-1]+bytes([raw[-1]^1]))
    n+=reject(axis_check,cols[0]+[(5,5,True,(0,0,0,0,1))],False)
    n+=reject(axis_check,[c for c in cols[1] if c[:2]!=(10,2)],True)
    n+=reject(fields,F,2083,5,{},(2,7))
    n+=reject(fields,F,5567,1,{},(2,7))
    n+=reject(fields,F,5567,5,{19:[(1,1),(2,2)],293:[(1,1),(1,2),(1,2)]},(2,3))
    n+=reject(bracket,rat(GAMMAS[0])+rat('1e-8'))
    old=L5['3A']; L5['3A']=Z5['3A']
    try:n+=reject(check_local)
    finally:L5['3A']=old
    a,b=TABLE[F][0];value=(a+I*b)/10**12
    n+=reject(check_value,value.wide(U),F,0)
    n+=reject(check_value,value.conj(),F,0)
    n+=reject(check_value,value,F,1)
    # Passing controls, followed by incorrect >0 tests / swapped factors.
    check_flags((1,1,1,-1,0),(True,True,False))
    check_flags((0,1,-1,1,0),(True,False,True))
    n+=reject(check_flags,(1,1,1,-1,0),(True,True,True))   # replace base by quintic
    n+=reject(check_flags,(1,0,1,-1,1),(True,True,True))   # omit T
    n+=reject(check_flags,(0,-1,1,1,0),(True,False,True))  # swap H_a/H_b
    n+=reject(check_flags,(0,-1,1,0,1),(True,True,True))   # replace JT by an OR
    n+=reject(fields,P,41959,5,{41959:[(1,1),(2,2)]},(2,3))
    n+=reject(check_derivative,C(0),ONE.wide(U))
    n+=reject(check_derivative,ONE,ONE)
    a,b=P_DERIV[0];v=(a+I*b)/10**12
    check_41959(v,0);n+=reject(check_41959,v.conj(),0)
    pairs=[(10*j,10*j+10) for j in range(138)]
    check_count(P,138,pairs)
    n+=reject(check_count,P,137,pairs[:-1])
    n+=reject(check_count,P,138,pairs[:-1]+pairs[-2:-1])
    n+=reject(errors,41959,0,2900000)
    n+=reject(check_band,3,4,5)  # overextend the pole-free rectangle
    n+=reject(check_band,2,2,3)  # overextend the nonvanishing rectangle
    assert n==24
    print(n,'mutations rejected')


def main():
    p=argparse.ArgumentParser();p.add_argument('--selftest',action='store_true')
    p.add_argument('--primes',action='store_true',help='also stream the full local factor tables')
    args=p.parse_args()
    raw=(ROOT/TAR).read_bytes();custody(raw);print('TAR 41/41',HASH,PIN)
    cols=groups();check_fields();check_local();side_bands();ts=ordinates()
    if args.selftest:mutation_tests(raw,cols)
    for f,n in CUTOFF.items():numeric(f,n,ts,args.primes)
    print('PASS: 15 L5 values and 20 quintic derivatives exclude zero; 4 quintic counts exhausted')

def check_band(a,delta,mult):
    # a and delta in thousandths. The extra real-axis zero contribution
    # pays for the second endpoint pole, even at t=0.
    assert 0<a<=3 and delta>0
    assert mult*a*a>=(a+delta)**2
    assert 1000*mult*a>(1000+472*a)*(a+delta)

def side_bands():
    # Log discriminants of the degree-60 closures (NOT the quintics).
    assert (40*lni(41959)).hi()<440*U
    for d in [30*lni(5567),90*LN2+30*lni(67),90*LN2+40*lni(17)]:
        assert d.hi()<300*U
    # Re psi(x+iy) <= log 20 + 18^2/(2*17^2) for x<=2, |y|<=35/2.
    assert LNPI.lo()>U and lni(20).hi()<3*U and 18**2<2*17**2
    assert 1003*5<2000*3 and 3*3-5*5 < -3*5  # x - 1/x < -1 at x=3/5
    assert max(440+2+30*(4-1-2),300+2+30*(4+1-2))<=472
    check_band(3,3,5);check_band(2,1,3)
    print('closure multiplicity bounds: <5 within 3/1000, <3 within 1/1000; |t|<=35')

if __name__=='__main__':main()
