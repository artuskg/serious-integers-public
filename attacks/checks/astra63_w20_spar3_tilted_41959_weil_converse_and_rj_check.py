"""W20 analytic sparring 3. Standalone; Python 3 + SymPy, clang and PARI/GP.
--selftest runs exact disk checks, independently builds both high-order ledgers
and checks primal/dual witnesses. GP only proposes integer vectors.
--save DIR writes intermediate dyadic jet data for inspection (not trusted inputs).
"""
import argparse
from array import array
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb, factorial, isqrt, prod
from pathlib import Path
import subprocess, tempfile, time, sys, json
from concurrent.futures import ProcessPoolExecutor
import sympy as sp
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

# Dense sieve on the small discriminant controls only.  The math checks do
# not rely on unsigned wraparound, probabilistic factoring or numeric roots.
C_SRC=r'''
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <assert.h>
#include <string.h>
typedef uint64_t Z;
static int h[5];
static void mul(Z *a,const Z *b,Z p){
    Z z[9]={0};
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)z[i+j]+=a[i]*b[j];
    for(int i=8;i>=5;i--){
        Z v=z[i]%p;
        for(int j=0;j<5;j++)z[i-5+j]+=(Z)(8*(int64_t)p + (int64_t)v*h[j]);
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
            for(int i=4;i>=0;i--)a[i]=((int64_t)(i?a[i-1]:0)+8*(int64_t)p+(int64_t)v*h[i])%p;
        }
    }
    a[1]=(a[1]+p-1)%p;
    for(int i=0;i<5;i++)b[i]=(8*(int64_t)p-h[i])%p;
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
static const int den[][7]={
 {1,-6,15,-20,15,-6,1},{1,2,-1,-4,-1,2,1},{1,0,0,-2,0,0,1},{1,-1,0,0,0,-1,1},
 {1,-5,10,-10,5,-1},{1,-1,-2,2,1,-1},{1,-2,1,-1,2,-1},{1,0,0,0,0,-1},
 {1},{1,2,1},{1,-2,1},{1,-1,-1,1}};
int main(int argc,char **argv){
    assert(argc==4);
    int id=atoi(argv[1]),n=atoi(argv[2]),B=atoi(argv[3]);
    assert((id==136||id==536)&&n>0&&n<=150000000&&(B==0||B==1));
    int v[2][5]={{-2,2,-2,0,1},{4,-6,4,-2,0}};
    memcpy(h,v[id==536],sizeof h);
    int32_t *a=calloc(n+1,4);unsigned char *comp=calloc(n+1,1);assert(a&&comp);
    for(int i=1;i<=n;i++)a[i]=1;
    int np=0;
    for(int p=2;p<=n;p++)if(!comp[p]){
        np++;if((Z)p*p<=n)for(int i=p*p;i<=n;i+=p)comp[i]=1;
        int k;
        if(p==2)k=B?10:8;
        else if(p==(id==136?17:67))k=B?11:9;
        else {int r=fixed(p);assert(r==0||r==1||r==2||r==5);k=(r==5?0:r==1?1:r==2?2:3)+4*B;}
        int64_t c[32]={1};
        for(int64_t m=p,j=1;m<=n;m*=p,j++){
            for(int u=1;u<=6&&u<=j;u++)c[j]-=c[j-u]*den[k][u];
            if(c[j]==1)continue;
            for(int i=m;i<=n;i+=m)if(m*p>n||(i/m)%p){
                int64_t v=a[i]*c[j];assert(-2147483647<=v&&v<=2147483647);a[i]=v;
            }
        }
    }
    assert(fwrite(a,4,n+1,stdout)==(size_t)n+1);
    assert(fwrite(&np,4,1,stdout)==1);
    return 0;
}
'''

NMAX=256
H=10
RMAX=16
# degree, odd count, root conductor, inclusive N, half-height, block digits
CONFIG={'f':(1,0,1,2500,340,105), 'B136':(5,2,136,450000,124,135),
        'B536':(5,2,536,1000000,124,135),'P136':(6,4,136**2,9000000,112,165),
        'P536':(6,4,536**2,130000000,112,165)}

DIGEST={'B136':'947c6193d8b15bf22cca556c3f137762e1258bc3df9902721f036d4576402eb3',
        'B536':'8a1754877d96913fa1cb76344cf97f7609fbf2fa4871fc45e961533a067aa93b',
        'P136':'887dfd366f09fb2584ad6e782262e2f287eed95b76eee974af1be8c5dcc2bfd8',
        'P536':'1f7512d15458cf534b3d46905a5e4b914087264baefa970ccea52923681bb663'}

def check_ledger(tag,digest):assert digest==DIGEST[tag]

def sieve(exe,tag):
    N=CONFIG[tag][3]
    if tag=='f':return [0]+[1]*N
    a=array('i');assert a.itemsize==4
    with subprocess.Popen([str(exe),tag[1:],str(N),str(int(tag[0]=='B'))],stdout=subprocess.PIPE) as child:
        a.fromfile(child.stdout,N+2)
        assert not child.stdout.read() and child.wait()==0
    np=a.pop();assert np==sp.primepi(N)
    if sys.byteorder!='little':a.byteswap()
    digest=sha256(a).hexdigest()
    if sys.byteorder!='little':a.byteswap()
    note(tag,'primes',np,'digest',digest,'initial',list(a[1:13]))
    check_ledger(tag,digest)
    return a

DEN=16

def blocks(tag):
    d,o,q,N,Y,dig=CONFIG[tag]
    W=20+Y
    first=1
    while first<=N:
        c=first+first//(DEN-1);last=min(N,c+c//DEN)
        assert DEN*max(c-first,last-c)<=c
        K=1
        if first!=last:
            # sum |a_m| c^(-20) <= 2^20*5^d*c^(-18) (very loose)
            while (2*(W+K)>DEN*(K+1) or
                   2**21*5**d*comb(W-1+K,K)*10**dig>DEN**K*c**18):K+=1
        else:assert c==first
        yield first,last,c,K
        first=last+1

# Exact binomial numerators, rounded at the end. Normalization by DEN^k
# keeps every component < (1-1/DEN)^(-W). Reuse tables within each family.
@lru_cache(1)
def table(Y,K,prec):
    out=[]
    for j in range(H*Y+1):
        a,b,q=1,0,1
        row=[]
        for k in range(K):
            row.append(((a<<prec)//q,(b<<prec)//q))
            t=H*(20+k);a,b=a*t-b*j,b*t+a*j;q*=H*(k+1)*DEN
        out.append(row)
    return out

def dirgrid(tag,coeff):
    d,o,q,N,Y,dig=CONFIG[tag];W=20+Y
    desc=list(blocks(tag)); K0=max(t[-1] for t in desc)
    prec=(10**(dig+20)).bit_length();S=1<<prec
    assert BITS>=prec and K0*((2*DEN**W)//((DEN-1)**W)+2**20*5**d*2+10)*10**dig<S
    tab=table(Y,K0,prec);J=H*Y;out=[C(0) for _ in tab]
    note(tag,len(desc),'blocks; Kmax',K0,'prec',prec)
    for first,last,c,K in desc:
        ms=[0]*K
        for m in range(first,last+1):
            x=coeff[m]
            if not x:continue
            v=c-m
            if not v:ms[0]+=x;continue
            for k in range(K):ms[k]+=x;x*=v
        if not any(ms):continue
        den=c**20
        for k,m in enumerate(ms):
            ms[k]=((m<<prec)<<(4*k))//den;den*=c
        phase=(-I*lni(c)/H).exp();power=ONE
        for j in range(J+1):
            a=b=0
            for m,(x,y) in zip(ms,tab[j]):a+=m*x;b+=m*y
            u=C(((a>>prec)<<(BITS-prec)),((b>>prec)<<(BITS-prec)),4*ceildiv(U,10**dig))
            out[j]+=power*u
            power=power*phase
            power.e=(j+1)*(2*phase.e+3)
            assert power.hi()<=2*U
    assert max(w.e for w in out)*10**(dig-4)<U
    return out

# For any r here use one quarter radian in the omitted Dirichlet integral,
# one in the alias estimate and 7/5 in the missing mesh estimate.
def analytic(tag):
    d,o,q,N,Y,_=CONFIG[tag]
    v=rat('1.4');a=1-v**2/2+v**4/24-v**6/720-ONE/6;assert a.a>a.e
    def scale(r,base):
        return (r*(2*lni(q)-d*LNPI)/2).exp()*gamma(ONE*r/2)**(d-o)*gamma(ONE*(r+1)/2)**o/PI**(o//2)*base**ceildiv(d*r+o,2)
    def integ(b,v):return (b*b/v+2*b/v**2+2/v**3) if d!=6 else v.inv()
    # r=28, sigma=5/4; N^{-107/4} (no floating point roots).
    tail=2*scale(28,ONE*32/31)*5**d*(-107*lni(N)/4).exp()*integ(28,ONE*d/8)/PI
    alias=2*2**d*(scale(3,ball(2))*16**255*integ(3,ONE*d/2)/((34*H*PI).exp()-1)+
                    scale(30,ball(2))*integ(30,ONE*d/2)/((20*H*PI).exp()-1))/PI
    z=7*ONE*d/10
    mesh=2*scale(20,ball(6))*2**d*integ(20+Y,z)*(-z*Y).exp()/PI
    vals=[w.hi() for w in (tail,alias,mesh)]
    note(tag,'tail,alias,mesh powers <10^',*[len(str(i*10**200//U))-200 for i in vals])
    # Full completion's first and second derivatives on the 1/2-line,
    # by the same integral at 3. Never propagate a zero box pointwise
    # through the very large right-contour terms.
    point_shift=4*2**d*scale(3,ball(2))*integ(3,ONE*d/2)/PI
    return sum(vals),ceildiv(point_shift.hi(),10**83)

# scaled Taylor data at R=16; other R's are obtained by exact rescaling.
def build(tag,exe,save=None):
    d,o,q,N,Y,dig=CONFIG[tag]
    err,move=analytic(tag)
    vals=dirgrid(tag,sieve(exe,tag));note(tag,'grid done')
    L=lni(q)-d*LNPI/2
    sums=[C(0) for i in range(NMAX)]
    rho=HALF+I*rat(GAMMAS[0]);point=C(0)
    def weight(w):
        a=(w-rho).inv();b=(w+rho-1).inv()
        return a*a-b*b if d==5 else a+b
    for j,val in enumerate(vals):
        w=20+I*j/H
        g=gamma(w/2)**(d-o)
        if o:g*=gamma((w+1)/2)**o/PI**(o//2)
        value=(w*L).exp()*g*val/(2*PI*H)
        if d!=6:value*=w*(w-1)
        point+=value*weight(w)
        if j:point+=value.conj()*weight(w.conj())
        inv=(w-2).inv();ref=(w+1).inv();u=value*inv;v=value*ref
        inv*=RMAX;ref*=-RMAX
        for k in range(NMAX):
            t=u+v;sums[k]+=C(t.a,0,t.e)*(2 if j else 1)
            u*=inv;v*=ref
    note(tag,'roundoff power',len(str(max(w.e for w in sums)*10**200//U))-200,'constant',sums[0].text())
    data=[w.wide(err) for w in sums]
    p=point.wide(err+move)
    note(tag,'rho1 (derivative for B) lower,upper scaled by 1e35',p.lo()*10**35//U,ceildiv(p.hi()*10**35,U))
    if tag=='f':
        assert p.lo()==0 and (data[0]-PI/3).lo()==0
    else:assert p.lo()*10**35>U and 100*p.e<p.lo()
    assert max(w.e for w in data)*10**{'f':80,'B136':65,'B536':60,'P136':41,'P536':39}[tag]<U
    if save:
        save.mkdir(parents=True,exist_ok=True)
        (save/(tag+'.json')).write_text(json.dumps([[x.a,x.e] for x in data]))
    return data

def compile_sieve(folder):
    exe=Path(folder).resolve()/'frob'
    subprocess.run(['clang','-O3','-std=c11','-x','c','-','-o',str(exe)],input=C_SRC,text=True,check=True)
    return exe

# All solver vectors are untrusted integer witnesses at scale U.  We only
# accept if convolution residual and dual test prove the printed enclosure.
def conv(v,w):
    return [sum(x*y for x,y in zip(v,w[i::-1])) for i in range(len(w))]

def norm(v):return isqrt(sum(x*x for x in v))

def dot(v,w):return sum(x*y for x,y in zip(v,w,strict=True))

def scale_data(v,n):
    R=isqrt(n-1)+1
    return [C((w.a*R**j)>>(4*j),0,1+ceildiv(w.e*R**j,1<<(4*j))) for j,w in enumerate(v[:n])]

def row(v):return [w.a for w in v],sum(w.e for w in v)

def inverse(f):
    a,err=row(f);c=[U*U//a[0]]
    for j in range(1,len(a)):
        c.append(-dot(a[1:j+1],c[::-1])//a[0])
    r=conv(a,c);r[0]-=U**2
    size=sum(map(abs,c));res=sum(map(abs,r))+size*err
    assert res*10**45<U**2
    bound=ceildiv(size*U,U**2-res)
    return bound,C(norm(c),0,1+ceildiv(bound*res,U))

def propose(A,G,b):
    # GP dense Gram solve is a convenience, not a certified decision.
    code=f'''default(realprecision,530);
N={len(A)};u=2^{BITS};
a={A}*(1./u);
g={G}*(1./u);
b={b}~*(1./u);
m=matrix(N,N);
for(i=1,N,for(j=1,i,m[i,j]=a[i]*a[j]+g[i]*g[j]+if(j>1,m[i-1,j-1],0);m[j,i]=m[i,j]))
y=matsolve(m,b);
print(round(u*vector(N,i,sum(j=i,N,y[j]*a[j-i+1]))))
print(round(u*vector(N,i,sum(j=i,N,y[j]*g[j-i+1]))))
print(round(u*y~))
'''
    p=subprocess.run(['gp','-fq','-s','512M'],input=code,text=True,capture_output=True,check=True)
    if p.stderr:raise ArithmeticError(p.stderr[:800])
    return [json.loads(line) for line in p.stdout.splitlines()]

def certify(f,g,b,Cbound,sol):
    A,ea=row(f);G,eg=row(g);t,et=row(b);n=len(A)
    a,h,y=sol
    assert all(len(v)==n and all(type(x)==int for x in v) for v in sol)
    yp=norm(y)+1
    res=[x+v-w*U for x,v,w in zip(conv(A,a),conv(G,h),t,strict=True)]
    r=norm(res)+1+ea*(norm(a)+1)+eg*(norm(h)+1)+et*U
    hi=norm(a+h)+1+ceildiv(r*Cbound,U)
    num=abs(dot(t,y))-et*yp
    den=norm(conv(A,y[::-1])+conv(G,y[::-1]))+1+(ea+eg)*yp
    assert num>0
    lo=U*num//den
    assert 0<lo<=hi and (hi-lo)*10**6<lo
    return C((hi+lo)//2,0,ceildiv(hi-lo,2))

WINDOW=(196,197,225,226,256)
def logpair(value):
    x=value.log()
    return (10**7*(x.a-x.e)//U,ceildiv(10**7*(x.a+x.e),U))

def measure(n,tag,fdata,gdata):
    f=scale_data(fdata,n);g=scale_data(gdata,n)
    cb,first=inverse(f)
    if tag[0]=='P':
        A=f;b=[ONE]+[C(0)]*(n-1)
    else:
        A=conv(f,f);b=f;cb=cb**2
    sol=propose(row(A)[0],row(g)[0],row(b)[0])
    result=certify(A,g,b,cb,sol)
    if n==256:
        a,h,y=sol
        reject('zero dual '+tag,certify,A,g,b,cb,[a,h,[0]*n])
        reject('wrong primal '+tag,certify,A,g,b,cb,[[a[0]+U]+a[1:],h,y])
    note(tag,n,'log first, log beta (1e-7)',logpair(first),logpair(result),'inverse bound',cb)
    return logpair(first),logpair(result)

# Round-3 analytic tests. Natural log disks for the continuous moment envelope.
P0=41959
TILT_ROWS=( # degree, budget exponent, inclusive X, proposals (r,sigma)
    (5,0,82066022260,'26.842360946536882','1.179491479603619'),
    (5,2,97447537812,'29.150246992960822','1.178385348362592'),
    (5,12,195150501947,'39.940052988011879','1.174050086348986'),
    (6,0,156387932106,'25.516875713006675','1.206762822243228'),
    (6,2,187626542019,'27.485241761712108','1.205464117799832'),
    (6,12,397006377959,'36.681483045652740','1.200287721083994'))

def pos(x):assert x.a>x.e

def modulus(x):return C(x.norm(),0,1+x.e)

def angle(v):
    # atan v=pi/4+atan((v-1)/(v+1)); all positive inputs here.
    z=(v-1)/(v+1);assert z.hi()*2<U
    return PI/4-I*logodd(I*z)/2

def tilt(t,d,j,X,r0,s0,detail=True):
    L=2*lni(P0)-d*LNPI/2
    s=HALF+I*t
    norm=L/2+d*modulus(gamma(s/2)).log()
    A=LN2+j*lni(10)-norm
    r0=rat(r0);s0=rat(s0)
    def gain(r):return d*r/4*(1+(t/r)**2).log()-d*t/2*angle(t/r)
    def F(r):return r*L+d*gamma(r/2).log()+gain(r)
    @lru_cache(None)
    def Z(offset):return d*zeta(s0+offset*step,32,32).log()
    step=rat('2e-8')
    pos(s0-1);pos(r0-s0)
    pos((r0-s0)*lni(X)-A-F(r0)-Z(0))
    # At X-1 bound the INFIMUM over independent real r,sigma, including
    # r<=sigma as a relaxation. Points on both sides enclose each minimum.
    l=lni(X-1)
    def lower(v):
        pos(v[0]-v[1]);pos(v[2]-v[1])
        return 2*v[1]-max([v[0],v[2]],key=lambda y:y.a+y.e)
    rr=[r0+i*step for i in (-1,0,1)]
    low=A+lower([F(r)-l*r for r in rr])+lower([Z(i)+l*(s0+i*step) for i in (-1,0,1)])
    pos(low)
    # F'(6)<log(X-1)-2 log 2 even with psi(3) replaced by 1.
    pos(l-2*LN2-L-d*ONE/2-d*ONE/4*(1+(t/6)**2).log())
    pos(121*d*ONE*6/8-36-t*t)
    if detail:note('tilt',d,j,X,'b and log gain',*(y.text(8) for y in (d*angle(t/r0)/2,gain(r0))),'gap*10^14 >',(low.a-low.e)*10**14//U)

def divisor_wall(t,d):
    X,h,K,theta=(25000000000,8,100,'0.7987381') if d==5 else (40000000000,7,50,'0.8251239')
    h=ONE*h/100;u=103*ONE/100
    cnt=(3*X//100)*sum(ONE/k for k in range(1,K+1))**(d-1)-K**(d-1)
    s=HALF+I*t;lnS=lni(P0)-d*LNPI/4+d*modulus(gamma(s/2)).log()
    D=(d-1)*(-2*h).exp()+(2*(d-1)*h).exp()
    C0=PI*((lni(X)+2*u.log()-2*lni(P0))*2/d).exp()*D
    a=rat(theta);v=(I*a).exp();sn=C(v.b,0,v.e);cs=C(v.a,0,v.e)
    upper=C0*cs+d*t*a/2+PI*modulus(d*t/2-C0*sn)
    margin=d*LN2+(d-1)*(2*h).log()+u.log().log()+cnt.log()-lnS-upper
    pos(margin);note('positive envelope through',X,'d',d,'log lower',margin.text(8))

# Progression Euler-Maclaurin, including the nonprincipal mod-5 twists.
DS=(1,-3,13,-39)
def progression(s,d,a,n=36,m=32):
    u = a+n*d
    v = sum(((-s*lni(a+d*j)).exp() for j in range(n)),C(0))
    b = u/(s-1)/d+HALF
    f = s*d/u
    for j in range(1,m+1):
        term = BER[j-1]*f/factorial(2*j-2)
        b += term
        if j<m:
            f = f*(s+2*j-1)*(s+2*j)*(d*d)/(u*u)
    assert s.a>s.e
    # EM tail in a fixed residue progression; u^(-sigma) <= 1.
    return (v+b*(-s*lni(u)).exp()).wide(ceildiv(term.hi()*(s+2*m-1).hi(),(2*m-1)*U))


def eta(a,j):
    if j==0:
        return ONE
    if a%5==0:
        return C(0)
    return I**((j*(1,2,4,3).index(a%5))%4)


def twist_L(s,D,j):
    d = abs(D)*(5 if j else 1)
    w = C(0)
    for a in range(1,d+1):
        if sp.igcd(a,d)==1:
            w += int(sp.kronecker_symbol(D,a))*eta(a,j)*progression(s,d,a)
    return w



def chi8zero(t):
    delta=rat('1e-35')
    for u,sgn in [(t-delta,1),(t+delta,-1)]:
        s=HALF+I*u
        w=(s*(lni(8)-LNPI)/2).exp()*gamma(s/2)*twist_L(s,8,0)
        assert abs(w.b)<=w.e and sgn*w.a>w.e
    return t.wide(delta.hi())

def residue(D,t):
    s=HALF+I*t;root=39*D
    sigma=-int(sp.kronecker_symbol(D,5))
    assert sp.kronecker_symbol(-3,13)==sp.kronecker_symbol(13,3)==1
    assert sigma==(-1 if D==1 else 1)
    assert prod(abs(D*a) for a in DS[1:])==D*root**2
    for j in (1,2,3):assert twist_L(s,D,j).lo()*100>U
    h=rat('1e-12')
    # Central difference; both denominators bounded by 512 on radius 1/8.
    dp=((twist_L(s+h,D,0)-twist_L(s-h,D,0))/(2*h)).wide(ceildiv(U,10**18))
    n=prod(twist_L(s,D*a,0) for a in DS[1:]);assert n.lo() and dp.lo()
    R=(s*lni(root)-(s+1)*LNPI).exp()*gamma((s+1)/2)**2*n/dp
    k=(10*sigma-(s*lni(5)).exp()-((1-s)*lni(5)).exp())/4
    assert min(R.lo(),(R*k).lo(),(R*(k-1)).lo())*10**10>U
    for name,v in [('Dprime',dp),('R',R),('k',k),('kR',k*R),('difference',(k-1)*R)]:
        assert v.e*10**10<U
        note('polar',D,name, v.text(10))
    return R,k

EXPECTED={'f':(51780909,152553047,167553613,310324682,345807724),
 'B136':(51729020,126879005,141809959,246844449,282100616),
 'B536':(51671744,115189115,129378179,220859608,254582514),
 'P136':(51538319,104098961,115289917,191252106,218421432),
 'P536':(51403543,97700701,106340703,172014143,193965552)}

def fields():
    x=sp.Symbol('x')
    for poly,D,roots,p5,p3,r,sig in [
       (x**5-x**4+2*x**2-2*x+2,136,1,3,11,17,[(1,3),(2,1)]),
       (x**5+2*x**3-4*x**2+6*x-4,1072,1,3,5,67,[(1,1),(2,2)]),
       (x**5-x**4-18*x**3-15*x**2+13*x+3,P0,5,2,3,P0,[(1,1),(1,1),(1,3)])]:
        f=sp.Poly(poly,x)
        assert f.discriminant()==D*D and f.count_roots(-sp.oo,sp.oo)==roots
        def types(p):return sorted((g.degree(),e) for g,e in f.set_modulus(p).factor_list()[1])
        assert types(p5)==[(5,1)] and types(p3)==[(1,1),(1,1),(3,1)] and types(r)==sig
        if D!=P0:assert types(2)==([(1,1),(1,4)] if D==136 else [(1,5)])
    assert [P0**a for a in (2,4)]==[1760557681,3099563348128097761]

def scalar_tests(line_coefficient=-1):
    for a,b in product((1,-1),repeat=2):
        c=a+b+a*b+line_coefficient
        assert c==2*(1 if a==b==1 else -1)
        v=[1,c]
        for j in range(2,6):v.append(c*v[-1]-v[-2])
        assert (v[3],v[4],v[5])==(2*c,5,3*c)
    x,y=sp.symbols('x y');v=[1,x+y]
    for j in range(2,6):v.append((x+y)*v[-1]-x*y*v[-2])
    assert sp.expand(v[4]-((x+y)**4-3*x*y*(x+y)**2+x*x*y*y))==0
    for m in (3,4):assert m*m-3*m+1>=1
    # m=2: X=2+chi, chi(g^2)=chi(g)^2-2 by the cyclic eigenvalues.
    assert sp.cancel((x*x/(y*y)+y*y/(x*x))-(x/y+y/x)**2+2)==0

def toy_tests():
    z=sp.Symbol('z');f=1-z
    for H0,answer in ((1,(False,True)),(f,(False,False)),(f*f,(True,False))):
        # Target f in (f^2,H0) versus target H0 in (f).
        assert (sp.rem(f,sp.gcd(f*f,H0),z)!=0,sp.rem(H0,f,z)!=0)==answer
    assert all(isqrt(n-1)+1==R for n,R in zip(WINDOW,(14,15,15,16,16),strict=True))

def check_log(L,expected):assert L==(expected,expected+1)

REJECT=[]
def reject(label,fn,*args):
    try:fn(*args)
    except AssertionError:REJECT.append(label);return
    raise ArithmeticError('accepted mutation '+label)

def elementary():
    fields();scalar_tests();toy_tests()
    t=ordinates()[0]
    pos(t*t+9*ONE/4-196);pos(225-9*ONE/4-t*t)
    for v in TILT_ROWS:tilt(t,*v)
    for d in (5,6):divisor_wall(t,d)
    t8=chi8zero(rat('4.8999739970070365010383048991965160161023988'))
    for D,u in [(1,t),(8,t8)]:
        R,k=residue(D,u)
        pos(modulus((k-1)*R)-rat('1e-9'))
        reject('discard principal '+str(D),pos,modulus((k-k)*R)-rat('1e-9'))
    reject('displaced bracket',chi8zero,t8+ONE/1000)
    reject('not a doublet',scalar_tests,0)
    reject('ledger replacement',check_ledger,'B136',DIGEST['P136'])
    for v in (TILT_ROWS[0],TILT_ROWS[3]):
        d,j,x,r,s=v
        for shift in [-1,1]:reject('tilt neighbor '+str((d,shift)),tilt,t,d,j,x+shift,r,s,False)
    reject('singular inverse',inverse,[ONE.wide(2*U)])
    reject('wrong R=15 log',check_log,(51780909,51780910),EXPECTED['f'][1])
    note('analytic checks and first controls passed')

def selftest(args):
    assert 1<=args.jobs<=5
    with tempfile.TemporaryDirectory(dir='.',prefix='spar3-') as folder:
        exe=compile_sieve(folder)
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            runs={tag:pool.submit(build,tag,exe,args.save) for tag in ('f','P536','B136','B536','P136')}
            elementary()
            f=runs['f'].result()
            for tag in ('B136','B536','P136','P536'):
                g=runs[tag].result()
                for i,n in enumerate(WINDOW):
                    first,both=measure(n,tag,f,g)
                    check_log(first,EXPECTED['f'][i]);check_log(both,EXPECTED[tag][i])
    assert len(REJECT)==19
    note('PASS',len(REJECT),'rejected mutations',REJECT)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--selftest',action='store_true',required=True)
    ap.add_argument('--jobs',type=int,default=5)
    ap.add_argument('--save',type=Path)
    selftest(ap.parse_args())
