"""W20 sparring 4. Standalone: Python 3, SymPy, clang -pthread.
--selftest recomputes the prime table, ideal bounds, walls, and negative controls.
No floating-point arithmetic enters the certificates. Time is for display only.
"""
import argparse, subprocess, tempfile, time
from functools import lru_cache
from hashlib import sha256
from math import factorial, isqrt, prod
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import sympy as sp
from sympy.combinatorics import Permutation
if not __debug__:
    raise RuntimeError('assertions required')
START=time.monotonic()
def note(*a): print(int(time.monotonic()-START),'s:',*a,flush=True)

# Extended precision version of the W20 integer disks. Dyadic units throughout.
BITS=1024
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
        for j in range(166,0,-1):a=ONE+a*x/j
        a=a.wide(1)  # 2/(8^167 167!) < 2^-1024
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
    # log((1+v)/(1-v)); |v| <= 1/2. Tail < 2^-1049.
    q=v*v; a=ONE/1049
    for j in range(1047,0,-2): a=ONE/j+a*q
    return (a*v*2).wide(1)

LN2=logodd(ONE/3)
PI=I*(-1)*(logodd(I/5)*8-logodd(I/239)*2)
LNPI=PI.log(); LN2PI=LN2+LNPI
assert PI.lo()*100000>314159*U and PI.hi()*100000<314160*U

@lru_cache(None)
def lni(n): return ball(n).log()

BER=[rat(sp.bernoulli(2*k))/(2*k*(2*k-1)) for k in range(1,129)]

def loggamma(z):
    # Stirling through B254, Euler-Maclaurin remainder bounded by the
    # B256 term with Re(w) in place of w; w = z + 320.
    w=z+320
    assert w.a-w.e>=320*U and abs(w.b)+w.e<181*U
    q=w.inv(); r=q*q; a=BER[-2]
    for b in reversed(BER[:-2]):a=a*r+b
    assert 2*BER[-1].hi()<320**255
    v=((w-HALF)*w.log()-w+LN2PI/2+a*q).wide(1)
    # Use product for speed. Its principal argument may differ by 2*pi*k.
    p=prod((z+j for j in range(320)),start=ONE)
    # Exponentiate before dividing by this product.
    return v,p

def gamma(z):
    v,p=loggamma(z)
    return v.exp()/p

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
    assert 2*U<8**167*factorial(167) and 2*U*4<3*1051*2**1051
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
    for j in range(320):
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
def pos(x):assert x.a>x.e

def modulus(x):return C(x.norm(),0,1+x.e)

def angle(v):
    # atan v=pi/4+atan((v-1)/(v+1)); all positive inputs here.
    z=(v-1)/(v+1);assert z.hi()*2<U
    return PI/4-I*logodd(I*z)/2

P=41959
Y=20_000_000
V=1<<112
# Keys = quintic fixed letters; 3 flags the unique bad prime.
D5={0:(5,),1:(1,2,2),2:(1,1,3),5:(1,)*5,3:(1,1,1)}
D6={0:(1,5),1:(1,1,2,2),2:(3,3),5:(1,)*6,3:(1,1)}

def fields(fudge=0):
    x=sp.Symbol('x');f=sp.Poly(x**5-x**4-18*x**3-15*x**2+13*x+3+fudge,x)
    assert sp.isprime(P) and f.discriminant()==P*P and f.count_roots(-sp.oo,sp.oo)==5
    def types(p):return sorted((g.degree(),e) for g,e in f.set_modulus(p).factor_list()[1])
    assert types(2)==[(5,1)] and types(3)==[(1,1),(1,1),(3,1)]
    assert types(P)==[(1,1),(1,1),(1,3)]
    assert [P**a for a in (2,4)]==[1760557681,3099563348128097761]
    # Count the order-five subgroups in A5 and their conjugation orbits.
    from itertools import permutations
    def mul(a,b):return tuple(a[i] for i in b)
    def inv(a):return tuple(a.index(i) for i in range(5))
    def fix(a):return sum(i==j for i,j in enumerate(a))
    A=[a for a in permutations(range(5)) if sum(a[i]>a[j] for i in range(5) for j in range(i))%2==0]
    ident=tuple(range(5))
    def cyc(a):
        v=[a]
        while v[-1]!=ident:v.append(mul(v[-1],a))
        return frozenset(v)
    H=list({cyc(a) for a in A if not fix(a)});assert len(H)==6
    for a in A:
        k=fix(a); b=tuple(H.index(frozenset(mul(a,mul(z,inv(a))) for z in h)) for h in H)
        for perm,degs in [(a,D5[k]),(b,D6[k])]:
            assert sorted(len(c) for c in Permutation(perm).full_cyclic_form)==list(degs)
    assert D5[3]==(1,)*len(D5[2]) and D6[3]==(1,)*len(D6[2])
    note('totally real K5,K6, discriminants',P**2,P**4)

C_SRC=r'''
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <assert.h>
#include <string.h>
typedef uint64_t Z;
static const int h[5]={-3,-13,15,18,1};
static void mul(Z *a,const Z *b,Z p){
    Z z[9]={0};
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)z[i+j]+=a[i]*b[j];
    for(int i=8;i>=5;i--){
        Z v=z[i]%p;
        for(int j=0;j<5;j++)z[i-5+j]+=(Z)(20*(int64_t)p + (int64_t)v*h[j]);
    }
    for(int i=0;i<5;i++)a[i]=z[i]%p;
}
static Z inv(Z x,Z p){
    Z a=1;
    for(Z e=p-2;e;e/=2,x=x*x%p)if(e&1)a=a*x%p;
    return a;
}
static int fixed(Z p){
    Z a[6]={0,1},b[6]={0};
    for(int j=62-__builtin_clzll(p);j>=0;j--){
        mul(a,a,p);
        if((p>>j)&1){
            Z v=a[4];
            for(int i=4;i>=0;i--)a[i]=((int64_t)(i?a[i-1]:0)+20*(int64_t)p+(int64_t)v*h[i])%p;
        }
    }
    a[1]=(a[1]+p-1)%p;
    for(int i=0;i<5;i++)b[i]=(20*(int64_t)p-h[i])%p;
    b[5]=1;
    int l=5,r=4;
    while(1){
        while(r>=0 && a[r]==0)r--;
        if(r<0)return l;
        if(!r)return 0;
        Z s=inv(a[r],p);
        for(int i=l;i>=r;i--){
            Z t=(p-b[i])*s%p;
            for(int j=0;j<=r;j++)b[i-r+j]=(b[i-r+j]+t*a[j])%p;
        }
        for(int i=0;i<=r;i++){Z t=a[i];a[i]=b[i];b[i]=t;}
        l=r;r--;
    }
}
#include <pthread.h>
#define LIMIT 20000000
static unsigned char table[LIMIT+1];
static void *run(void *arg){
    int k=*(int*)arg;
    for(int p=2+k*4096;p<=LIMIT;p+=8*4096){
        int stop=p+4096;
        for(int n=p;n<stop&&n<=LIMIT;n++)if(table[n]){
            int f=n==41959?3:fixed(n);
            assert(f==0||f==1||f==2||f==5||n==41959);
            table[n]=1+f;
        }
    }
    return NULL;
}
int main(void){
    memset(table+2,1,LIMIT-1);
    for(int p=2;p*p<=LIMIT;p++)if(table[p])
        for(int n=p*p;n<=LIMIT;n+=p)table[n]=0;
    int k[8];pthread_t t[8];
    for(int i=0;i<8;i++) {k[i]=i;assert(!pthread_create(&t[i],NULL,run,&k[i]));}
    for(int i=0;i<8;i++)assert(!pthread_join(t[i],NULL));
    assert(fwrite(table,1,LIMIT+1,stdout)==LIMIT+1);
    return 0;
}
'''

def prime_table():
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp).resolve()/'frob'
        subprocess.run(['clang','-O3','-pthread','-std=c11','-x','c','-','-o',str(exe)],
                       input=C_SRC.encode(),check=True)
        raw=subprocess.check_output([str(exe)])
    assert len(raw)==Y+1 and raw.count(4)==1 and raw[P]==4
    assert len(raw)-raw.count(0)==int(sp.primepi(Y))
    # Independent small-prime check, including first occurrences of each type.
    x=sp.Symbol('x');h=x**5-x**4-18*x**3-15*x**2+13*x+3
    for p in list(sp.primerange(2,500))+[raw.index(6),Y-1 if sp.isprime(Y-1) else int(sp.prevprime(Y))]:
        h0=sp.Poly(h,x,modulus=p)
        assert raw[p]-1==sp.gcd(h0,powmod_x(h0,p)).degree()
    note('prime counts by quintic fixed letters (0,1,2,bad,5)',[raw.count(k+1) for k in (0,1,2,3,5)],sha256(raw).hexdigest())
    return raw

def powmod_x(h,p):
    x=sp.Poly(h.gens[0],h.gens[0],modulus=p);a=x
    for b in bin(p)[3:]:
        a=(a*a)%h
        if b=='1':a=(a*x)%h
    return a-x

# Directed fixed-point Euler products. At u=9/8, x is rounded DOWN.
# The divisor-to-ideal correction and the absolute-T correction decrease in x.
@lru_cache(None)
def denoms(ds):return tuple((i,ds.count(i)) for i in sorted(set(ds)))

def eu_worker(arg):
    start,raw=arg
    lower=[V,V,V]; slope=[0,0]; corr=[V,V,V]; V8=V**8
    for p,b in enumerate(raw,start):
        if not b:continue
        k=b-1;x=isqrt(isqrt(isqrt(V8//(p**9))))
        for j,ds in enumerate((D5[k],D6[k])):
            d=5+j
            if len(ds)==d:
                lowmul,lowden=p**d,(p-1)**d
            else:
                lowmul=p**sum(ds);lowden=1
                cmul=(V-x)**d;cden=V**(d-sum(ds))
                for a,n in denoms(ds):
                    lowden*=(p**a-1)**n
                    cden*=(V**a-x**a)**n
                corr[j]=ceildiv(corr[j]*cmul,cden)
            lower[j]=lower[j]*lowmul//lowden
            slope[j]+=sum(ceildiv(7*p.bit_length()*a*n*V,10*(p**a-1)) for a,n in denoms(ds))
        if k==2:
            corr[2]=ceildiv(corr[2]*(V*V-x*x),V*V+V*x+x*x)
            lower[2]=lower[2]*(p**2-1)//(p**2+p+1)
        if k==3:
            corr[2]=ceildiv(corr[2]*(V-x)**2,V**2)
            lower[2]=lower[2]*(p-1)**2//(p**2)
    return lower,slope,corr

def euler(raw):
    with ProcessPoolExecutor(8) as pool:
        step=(Y+8)//8
        data=list(pool.map(eu_worker,[(i,raw[i:i+step]) for i in range(0,Y+1,step)]))
    scale=V**(len(data)-1)
    lo=[prod(row[0][j] for row in data)//scale for j in range(3)]
    hi=[ceildiv(prod(row[2][j] for row in data),scale) for j in range(3)]
    slope=[sum(row[1][j] for row in data) for j in range(2)]
    assert 10*LN2.hi()<7*U and all(z<23*V for z in slope)
    note('Euler floor, Euler ceiling factors, derivative majorants; scale 2^112',lo,hi,slope)
    return lo,hi

# Count genuine absolute coefficients at m=p*b with p>250000, b<=250000.
# These are disjoint, not an estimate for all m.
B=250000

def coeffs(d,raw):
    out=[1]*(B+1);out[0]=0
    for p in range(2,B+1):
        if not raw[p]:continue
        k=raw[p]-1; ds=D6[k];a=[1]+[0]*(B.bit_length()-1)
        for h in ds:
            for j in range(h,len(a)):a[j]+=a[j-h]
        if d==5:
            for j in range(len(a)-1,0,-1):a[j]=abs(a[j]-a[j-1])
        m=p;j=1
        while m<=B:
            if a[j]!=1:
                for n in range(m,B+1,m):
                    if (n//m)%p:out[n]*=a[j]
            m*=p;j+=1
    for n in range(1,B+1):out[n]+=out[n-1]
    return out

BIN=500_000_000
FIRST=20
END=120

def submass(args):
    start,raw,pre,w=args
    totals=[0]*(END-FIRST+1)
    for p,k in enumerate(raw,start):
        if k and (v:=w[k-1]):
            for j in range(FIRST,END+1):totals[j-FIRST]+=v*pre[(j*BIN)//p]
    return totals

def masses(d,raw):
    assert END*BIN<B*B
    pre=coeffs(d,raw);w=[abs(D6[i].count(1)-(6-d)) if i in D6 else 0 for i in range(6)]
    step=(Y-B+7)//8
    with ProcessPoolExecutor(8) as pool:
        data=pool.map(submass,[(i,raw[i:i+step],pre,w) for i in range(B+1,Y+1,step)])
        a=list(map(sum,zip(*data)))
    vals=[y-x for x,y in zip(a,a[1:])]
    assert min(vals)>0 and len(vals)==END-FIRST
    note('absolute submasses',d,vals[0],vals[-1],sum(vals),sha256(str(vals).encode()).hexdigest())
    return vals

# Sharp cutoffs for the explicit upper certificate, then for its companion
# lower relaxation. Decimal literals are proposals, never oracle values.
ROWS=( # d, mode, j, upper X, r, sigma, lower X, r
    (5,'K',0,55133346697,'21.9371825967738916','1.04850114720768724',51408579166,'21.1303485423833804'),
    (5,'K',2,67890958818,'24.4328223797300232','1.04801099537096479',63761585139,'23.6648152692040023'),
    (5,'abs',0,53238614952,'21.5319142661277461','1.04858449159383888',48444449989,'20.4570157333368472'),
    (5,'abs',2,65806086537,'24.0493403588272325','1.04808380473667251',60494499619,'23.031666872286251'),
    (6,'K',0,98013397916,'20.8500123472877324','1.08447044899652363',88079452555,'19.8505746350637085'),
    (6,'K',2,122265173590,'22.9944006811147282','1.08285976782869327',110966973118,'22.04067728132759'))

@lru_cache(None)
def setup(t,d):
    a=2*lni(P)-d*LNPI/2
    norm=a/2+d*modulus(gamma((HALF+I*t)/2)).log()
    return a,norm

@lru_cache(None)
def bridge(d):
    u=9*ONE/8; b=(d-4)*lni(P)-d*LNPI/2
    def H(s):return s*b+((s-1)*s).log()+d*gamma(s/2).log()
    return u,H,H(u),d*zeta(u,48,40).log(),b+d*gamma(HALF).log()

def floor3(v):
    pos(v[0]-v[1]);pos(v[2]-v[1])
    upper=max(v[0].a+v[0].e,v[2].a+v[2].e)
    return 2*v[1]-C(upper)

def sharp(t,eul,row,detail=True):
    lo,hi=eul; d,mode,j,X,r,s,X0,r0=row
    a,norm=setup(t,d);c=LN2+j*lni(10)-norm
    u,H,Hu,lz,res=bridge(d)
    z=lz+(ball(hi[d-5])/V).log(); z0=(ball(lo[d-5])/V).log()
    if mode=='abs':
        assert d==5
        z+=(ball(hi[2])/V).log(); z0+=(ball(lo[2])/V).log()
    else:assert mode=='K'
    r=rat(r);s=rat(s);r0=rat(r0);step=rat('2e-8')
    pos(1/(u-1)**2-3*d*ONE/2)  # strict convexity of -H
    pos(s-1-step);pos(u-s-step);pos(r-s);pos(r0-1)
    def F(x):return a*x+d*gamma(x/2).log()+d*x/4*(1+(t/x)**2).log()-d*t/2*angle(t/x)
    # All X-1 tests used below are above exp(23). Real split proof at r=6.
    pos(121*d*ONE*6/8-36-t*t);pos(11*ONE/8-LN2)
    for n,x in ((X,r),(X0,r0)):
        L=lni(n-1);pos(L-23)
        pos(L-ONE/4-a-d*ONE/2-d*ONE/4*(1+(t/6)**2).log())
        v=[(w,F(w)) for w in (x-step,x,x+step)]
        if n==X:
            zz=[(w,z+Hu-H(w)) for w in (s-step,s,s+step)]
            success=(x-s)*lni(n)-v[1][1]-c-zz[1][1]
            fail=c+floor3([y-L*w for w,y in v])+floor3([y+L*w for w,y in zz])
        else:
            success=(x-1)*lni(n)-v[1][1]-c-z0
            fail=c+floor3([y-L*w for w,y in v])+L+z0
        pos(success);pos(fail)
        if detail:note('sharp',d,mode,j,n,'strict margins times 10^14 >',*((w.a-w.e)*10**14//U for w in (success,fail)))
    if detail:note('u majorant, simple-pole coefficient ceiling, sigma majorant, partial at 1 floor',*(w.exp().text(10) for w in (z,z+Hu-res,zz[1][1],z0)))

# Before Rankin: entropy lower bound on the positive envelope with the
# actual |a_n|, using disjoint subsums, optimized over every real angle.
def sup_angle(C0,k):
    x=C0*C0-k*k
    if x.a<0:
        pos(-x);return k*PI/2
    pos(x);w=(x.log()/2).exp();v=w/k
    a=-I*logodd(I*v)/2 if 2*v.hi()<=U else angle(v)
    return w+k*(PI/2-a)

def wall(t,d,m):
    _,norm=setup(t,d);k=d*t/2;tail=C(0);bounds={}
    for j in reversed(range(FIRST,END)):
        v=ONE*({5:70,6:90}[d] if j<31 else {5:36,6:37}[d])/1000;h=2*v
        H=(d-1)*(LN2PI+1+v.log())/2-lni(d)/2+1+h.log()+h/2
        C0=PI*d*(((lni((j+1)*BIN)-2*lni(P))*2+2*(d-1)*v)/d).exp()/(1-2*h/d)
        tail+=m[j-FIRST]*(H+d*LN2-norm-sup_angle(C0,k)).exp()
        bounds[j*BIN]=tail
    for budget in (1,100):
        X=max(x for x in bounds if bounds[x].a-bounds[x].e>U//budget+1)
        note('unmomented wall',d,budget,X,bounds[X].text(9),'at 10B',tail.text(6))
    return bounds

# A reference-throughput sample, not a mathematical runtime lower bound.
SAMPLE=r'''
#define A 50000000000ULL
#define W 16000000
static unsigned char mark[W];
static void *test(void *arg){
    int k=*(int*)arg;
    for(int p=k*4096;p<W;p+=8*4096){
        for(int n=p;n<p+4096&&n<W;n++)if(!mark[n]){
            int f=fixed(A+n);
            assert(f==0||f==1||f==2||f==5);
            mark[n]=(unsigned char)(f+2);
        }
    }
    return NULL;
}
int main(void){
    for(uint64_t p=2;p<=250000;p++)if(getchar()>0)
        for(uint64_t n=(p-A%p)%p;n<W;n+=p)mark[n]=1;
    int k[8];pthread_t t[8];
    for(int i=0;i<8;i++) {k[i]=i;assert(!pthread_create(&t[i],NULL,test,&k[i]));}
    for(int i=0;i<8;i++)assert(!pthread_join(t[i],NULL));
    assert(fwrite(mark,1,W,stdout)==W);
    return 0;
}
'''

def sample(raw):
    source=C_SRC.split('#define LIMIT')[0].replace('typedef uint64_t Z;', 'typedef __uint128_t Z;')+SAMPLE
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp).resolve()/'sample'
        subprocess.run(['clang','-O3','-pthread','-std=c11','-x','c','-','-o',str(exe)],
                       input=source.encode(),check=True)
        then=time.monotonic_ns();m=subprocess.check_output([str(exe)],input=raw[2:B+1]);ms=(time.monotonic_ns()-then)//10**6
    assert len(m)==16000000 and not m.count(0)
    t=len(m)-m.count(1);A=50*10**9
    assert t==sp.primepi(A+len(m)-1)-sp.primepi(A-1)
    note('wide sample',ms,'ms',t,'primes',sha256(m).hexdigest())
    note('prime counts at 23.5B,44B,T-abs and P unit ceilings',
         *[sp.primepi(x) for x in (23500000000,44000000000,ROWS[2][3],ROWS[4][3])])

# Exact finite identities used by the proofs; not a numerical test of
# meromorphic continuation, period vanishing, or the Fredholm alternative.
def locals_check(bad=2,flip=-1):
    x=sp.Symbol('x')
    den=lambda ls:prod(1-x**n for n in ls)
    for k in D6:
        t=sp.cancel((1-x)/den(D6[k]))
        p=den(D6[k]).subs(x,flip*x if k==1 else x)
        expected={0:(1-x)*(1-x**5),1:(1+x)**2*(1-x**2)**2,
                  2:(1-x**3)**2,5:(1-x)**6,3:(1-x)**bad}[k]
        assert sp.expand(p-expected)==0
        if k==2:
            assert sp.cancel(t-(1-x)/(1-x**3)**2)==0
            ab=(1+x)/(1-x**3)**2
        else:ab=t
        ratio={2:(1-x*x)/(1+x+x*x),3:(1-x)**2}.get(k,1)
        assert sp.cancel(ab*den(D5[k])-ratio)==0

def polar_checks(sign=-1,eig=sp.Rational(1,4)):
    N,k,z,w,lam,H=sp.symbols('N k z w lam H')
    W=lambda x:-1/(N*x)
    U0=lambda x:W(k+W(x))
    q=1+N*k;M=W(U0(z)+sign)
    assert sp.cancel(M-k/q+1/(N*q**2*(z-1/q)))==0
    assert sp.cancel(U0(w+1/q)+sign-q**2*w/(1-N*k*q*w))==0
    # Translation-invariant telescoping on the second and third words.
    assert sp.cancel(W(U0(z))-W(z)-k)==0
    x,y=sp.symbols('x y'); f=sp.Function('f')(x,y)
    A=(x*x-y*y)*f.diff(x)+2*x*y*f.diff(y)
    value=A.subs({x:0,y:1},simultaneous=True)
    assert value==(-f.diff(x)).subs({x:0,y:1},simultaneous=True)
    g=A.diff(x).subs({f.diff(x,2):-eig*H-lam*(lam-1)*H,f.diff(y):lam*H}).subs({x:0,y:1})
    assert sp.expand(g-(lam+sp.Rational(1,2))**2*H)==0
    # C10, C6 weights; Dic5 and Dic3 lines split the -1 spaces in half.
    for m,step,want in [(10,1,(1,0,1,1)),(10,3,(0,1,1,1)),(6,1,(1,1,1,2)),
                        (10,5,(0,0,0,1)),(6,3,(0,0,1,1))]:
        weights=((1,-1),(3,-3) if m==10 else (1,-1),(-3,-1,1,3),(-5,-3,-1,1,3,5))
        assert tuple(sum((a-step)%m==0 for a in row) for row in weights)==tuple((2 if step==m//2 else 1)*v for v in want)
    # Neither indicated target zero alone is forced by the raw inequalities.
    for a,b,c,d in [(-1,0,1,0),(-1,-1,0,1)]:
        g=c+d;v=b+g
        assert min(d,g,a+g,v,a+v+d)>=0 and min(d,v)==0 and min(g,v+d)>=-a

def frame_checks(lower='0.35247',wronskian=1):
    c=1-3*(-2*PI*((lni(3)/2).exp()-1)/3).exp()
    pos(c-rat(lower));pos(rat('0.35248')-c)
    y,K,J,Kp,Jp=sp.symbols('y K J Kp Jp',positive=True)
    DtN=sp.Rational(1,2)+y*Kp/K
    source=(J/2+y*Jp-DtN*J)*K
    assert sp.expand(source-wronskian*y*(K*Jp-Kp*J))==0
    note('frame constant',c.text())

DIGEST='26326307ab0df9f13ad3209e98d73b44776de50f3c19a41221125963946de18e'

def verify_digest(value):assert value==DIGEST

def wall_test(d,b):
    rows={5:[(20,'3738.41'),(47,'1.28235'),(65,'0.0106377')],
          6:[(20,'275267.86'),(88,'1.11090'),(115,'0.0101038')]}
    for i,threshold in rows[d]:pos(b[i*BIN]-rat(threshold))

REJECTED=[]
def reject(name,fn,*args):
    try:fn(*args)
    except AssertionError:REJECTED.append(name);return
    raise AssertionError('mutation accepted: '+name)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--selftest',action='store_true',help='also run adversarial controls')
    opt=ap.parse_args()
    fields();locals_check();polar_checks();frame_checks()
    raw=prime_table();verify_digest(sha256(raw).hexdigest())
    eul=euler(raw);t=ordinates()[0]
    for row in ROWS:sharp(t,eul,row)
    for d in (5,6):
        b=wall(t,d,masses(d,raw));wall_test(d,b)
        if opt.selftest:reject(f'no mass d={d}',wall_test,d,{**b,20*BIN:C(0)})
    sample(raw)
    if opt.selftest:
        reject('wrong polynomial',fields,1)
        reject('bad prime exponent',locals_check,1)
        reject('lose alternating coefficients',locals_check,2,1)
        reject('wrong word',polar_checks,1)
        reject('wrong eigenvalue',polar_checks,-1,sp.Rational(1,3))
        reject('overstated frame',frame_checks,'0.35248')
        reject('wrong Wronskian',frame_checks,'0.35247',-1)
        reject('corrupt prime record',verify_digest,sha256(raw[:-1]+b'!').hexdigest())
        reject('false zeta ordinate',bracket,rat('14.14'))
        for i,row in enumerate(ROWS):
            for k,delta in [(3,-1),(3,1),(6,-1),(6,1)]:
                corrupt=list(row);corrupt[k]+=delta
                reject(f'row {i+1} col {k} delta {delta}',sharp,t,eul,corrupt,False)
        assert len(REJECTED)==35
        note('rejected',len(REJECTED),'mutations',REJECTED)
    note('PASS')

if __name__=='__main__':main()
