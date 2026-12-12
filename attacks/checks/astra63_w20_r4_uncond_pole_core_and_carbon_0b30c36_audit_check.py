#!/usr/bin/env python3

"""Wave 20 R4: entire companion moments, modular quotients and audit.

Run with --selftest in a dedicated directory. Python 3.12, NumPy, SciPy,

SymPy, PARI/GP with elldata, g++ with OpenMP. Use trusted caches only.

The numerical engines for the six and the oriented GP field are adapted

from R3. No downloaded inputs required. Floating screens are diagnostic;

LP guesses are replaced by exact integer or disk inequalities.

"""

import math

import itertools

import argparse

from fractions import Fraction as Q

from functools import cache

from hashlib import sha256

from math import gcd, isqrt, lcm, prod

import json

import os

from pathlib import Path

import subprocess

from time import monotonic



for var in ('OMP_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'OPENBLAS_NUM_THREADS'):

    os.environ[var] = '1'

import numpy as np



if not __debug__:

    raise RuntimeError('Assertions required')

START = monotonic()





def log(*args):

    print(f'{monotonic()-START:7.2f}', *args, flush=True)





def factors(n):

    p = 2

    while p*p <= n:

        if n % p == 0:

            yield p

            while n % p == 0:

                n //= p

        p += 1

    if n > 1:

        yield n





@cache

def sieve(M):

    a = list(range(M+1))

    for p in range(2, isqrt(M)+1):

        if a[p] == p:

            for j in range(p*p, M+1, p):

                if a[j] == j:

                    a[j] = p

    return a, [p for p in range(2,M+1) if a[p] == p]





def arr(x):

    return np.array(x,dtype=np.int64)





def mx(a):

    return max(abs(int(a.min())),abs(int(a.max())))





BINARY=[[-1112,3715,4712,-6438,37630],[-16659,-454,-42004,9732,-15159],

        [2316,20185,-31548,17031,-37018],[995,3581,-292,1610,-3258],[-166,-1483,1609,-1112,2146]]

P=41959

def prime_block(lo,hi):

    # Independent determinant test: for g=NB/P, det(I+g)=2 beta/P^2;

    # -2 det(P I+NB) = (-P beta)*(2P)^2. Always use a nonvanishing chart.

    start='B=['+';'.join(','.join(map(str,row)) for row in BINARY)+'];\n'

    code=r'''

h=x^5-x^4-18*x^3-15*x^2+13*x+3; P=41959;

traces(p)={

 my(F=factormod(h,p)[,1],d=poldegree(F[#F]),v,T,u,c,W,b=[2,1,3,4,5],e);

 if(d==2,return([p,0,0,0]));

 if(d==1,v=vector(5,i,-polcoef(F[i],0)),u=ffgen(F[#F],'t);v=concat(vector(d,j,u^(p^(j-1))),vector(5-d,i,-polcoef(F[i],0)+0*u)));

 T=matrix(5,5,i,j,v[i]^(j-1)); c=matdet(T); if(c==-P,T=matrix(5,5,i,j,T[b[i],j]));

 if(matdet(T)!=P,error("orientation ",p));

 for(k=0,119,b=numtoperm(5,k);if(permsign(b)<0,next);

   W=-2*matdet(P*matid(5)+matrix(5,5,i,j,T[b[i],j])*B); if(W!=0,break));

 if(W==0,error("no chart ",p));e=2*issquare(W)-1;

 if(d==1,return([p,2*e,0,2*e])); if(d==3,return([p,-e,0,-e]));

 if(d!=5,error("type"));if(c==P,return([p,-e,e,2*e]),return([p,0,-e,2*e]))

};

forprime(p=lo,hi,if(p!=P,print(traces(p))))

'''

    out=subprocess.run(['gp','-fq','-s','100M'],input=start+f'lo={lo};hi={hi};\n'+code+'\n',text=True,capture_output=True,check=True)

    if out.stderr: raise ArithmeticError(out.stderr[:400])

    A=arr([json.loads(s) for s in out.stdout.splitlines()]);assert A.shape[1]==4

    name=f'chars{lo}-{hi}.npy';np.save(name,A);log(name,len(A))

    return A





def binary(n=400000):

    assert n%400000==0

    rows=[arr([[2,0,1,-2],[P,0,0,0]])]

    for a in range(0,n,400000):

        lo=max(3,a+1);hi=a+400000; path=Path(f'chars{lo}-{hi}.npy')

        rows.append(np.load(path) if path.exists() else prime_block(lo,hi))

    tr=np.vstack(rows);tr=tr[tr[:,0].argsort()];assert np.array_equal(tr[:,0],sieve(n)[1])

    def mul(a,b):

        x,y=a;u,v=b;return (x*u+y*v,x*v+y*u+y*v)

    # Coefficients of the good spin-four reciprocal polynomial from traces.

    A=np.zeros((4,n+1),dtype=np.int64); A[:,1]=[1,0,1,1]

    for p,x,y,z in tr.tolist():

        t=x,y; f,g=mul(t,t);a,b=mul((f-2,g),t);c,d=mul((f-3,g), (f,g));c+=2

        assert b==d==0

        rec=[1,-a,c,-a,1] if p!=P else [1,2,1]

        s4=[1]; u,v=(1,0),t; w,r=1,z;h=p

        while h<=n:

            j=len(s4);s4.append(-sum(e*s4[j-i] for i,e in enumerate(rec) if 0<i<=j))

            A[:,h]=*v,r,s4[-1]

            if p!=P:

                l,m=mul(v,t);u,v=v,(l-u[0],m-u[1]);w,r=r,r*z-w

            h*=p

    # Complete prime powers before multiplying the coprime remaining factors.

    spf=sieve(n)[0]

    for j in range(2,n+1):

        p=spf[j];u=j

        while u%p==0:u//=p

        if u==1:continue

        i=j//u; x,y,z,s=A[:,i]; a,b,c,d=A[:,u];A[:,j]=x*a+y*b,x*b+y*a+y*b,z*c,s*d

    a,b,z,_=A[:,1:400001]

    assert (a @ a+b @ b,2*(a @ b)+b @ b)==(401143,195406)

    dig=sha256(A[:,:400001].astype('<i8').tobytes()).hexdigest()

    assert dig=='7c660194282859638db759f9fb7cbbe60f14133194ddf8073a8b5f30ed98835f'

    log('coeffs',n,mx(A),dig)

    return A



FAST6=r'''

#include <algorithm>

#include <array>

#include <cstdio>

#include <cstdlib>

#include <vector>

#include <cassert>

#include <cstdint>

#include <numeric>

#include <omp.h>

using namespace std;

using u=uint64_t;using z=__uint128_t;using i=__int128_t;

const long P=41959;

const int B[5][5]={{-1112,3715,4712,-6438,37630},{-16659,-454,-42004,9732,-15159},{2316,20185,-31548,17031,-37018},{995,3581,-292,1610,-3258},{-166,-1483,1609,-1112,2146}};

thread_local u p,inv,R;

inline u red(z t){u v=(t+(z)(u(t)*inv)*p)>>64;return v>=p?v-p:v;}

inline u mul(u x,u y){return red((z)x*y);}

inline u add(u a,u b){return a+b>=p?a+b-p:a+b;}

inline u sub(u a,u b){return a<b?p+a-b:a-b;}

u power(u x,u k){u y=R;for(;k;k>>=1,x=mul(x,x))if(k&1)y=mul(y,x);return y;}

struct V{u a[5];u& operator[](int j){return a[j];}};

inline V reduce(i *t){

 for(int k=8;k>=5;k--){t[k-1]+=t[k];t[k-2]+=18*t[k];t[k-3]+=15*t[k];t[k-4]-=13*t[k];t[k-5]-=3*t[k];}

 V r;for(int j=0;j<5;j++)r[j]=red(t[j]+((z)p<<56));return r;

}

inline V product(V x,V y){i t[9]={};for(int j=0;j<5;j++)for(int k=0;k<5;k++)t[j+k]+=(z)x[j]*y[k];return reduce(t);}

inline V square(V x){i t[9]={};for(int j=0;j<5;j++){for(int k=0;k<j;k++)t[j+k]+=(z)(2*x[j])*x[k];t[2*j]+=(z)x[j]*x[j];}return reduce(t);}

inline V byx(V y){V t;u a=y[4];t[0]=sub(0,add(a,add(a,a)));t[1]=sub(y[0],13*a%p);t[2]=add(y[1],15*a%p);t[3]=add(y[2],18*a%p);t[4]=add(y[3],a);return t;}

inline V lin(V y,V *X){V r;for(int j=0;j<5;j++){z v=0;for(int k=0;k<5;k++)v+=(z)y[k]*X[k][j];r[j]=red(v);}return r;}

inline V minusv(V x,V y){for(int j=0;j<5;j++)x[j]=sub(x[j],y[j]);return x;}

inline V plusv(V x,V y){for(int j=0;j<5;j++)x[j]=add(x[j],y[j]);return x;}

int leg(u t){if(!t)return 0;return power(t,(p-1)/2)==R?1:-1;}

// Factoring the very rare completely split case by Euler characters.

using Poly=vector<u>;

void trim(Poly& x){while(x.size()&&!x.back())x.pop_back();}

Poly rem(Poly x,Poly y){u w=power(y.back(),p-2);while(x.size()>=y.size()){u v=mul(x.back(),w);for(size_t i=0;i<y.size();i++)x[i+x.size()-y.size()]=sub(x[i+x.size()-y.size()],mul(v,y[i]));trim(x);}return x;}

Poly mgcd(Poly x,Poly y){while(y.size()){Poly z=rem(x,y);x=y;y=z;}return x;}

void split(Poly h,vector<u>& ans){

 if(h.size()==2){ans.push_back(sub(0,mul(h[0],power(h[1],p-2))));return;}

 for(u a=0;;a=add(a,R)){

  V t={R},v={a,R};for(u k=(p-1)/2;k;k>>=1,v=square(v))if(k&1)t=product(t,v);

  Poly f(t.a,t.a+5);f[0]=sub(f[0],R);trim(f);Poly g=mgcd(h,f);if(g.size()==1||g.size()==h.size())continue;

  Poly q(h.size()-g.size()+1);u c=power(g.back(),p-2);while(h.size()>=g.size()){u w=mul(h.back(),c);q[h.size()-g.size()]=w;for(size_t j=0;j<g.size();j++)h[j+h.size()-g.size()]=sub(h[j+h.size()-g.size()],mul(g[j],w));trim(h);}assert(h.empty());split(g,ans);split(q,ans);return;

 }

}

inline bool same(V v,V w){return equal(v.a,v.a+5,w.a);}

int trace(u l){

 p=l; inv=1;for(int k=0;k<6;k++)inv*=2-p*inv;inv=-inv;R=(z(1)<<64)%p;

 V one={R},x={0,R},y=x;

 for(int k=62-__builtin_clzll(p);k>=0;k--){y=square(y);if((p>>k)&1)y=byx(y);}

 V T[5][5],a[5];a[0]=x; a[1]=y; bool splitcase=same(x,y);

 if(!splitcase){V *W=T[1];W[0]=one;W[1]=y;W[2]=square(y);W[3]=product(W[2],y);W[4]=square(W[2]);a[2]=lin(y,W);if(same(a[2],x))return 0;a[3]=lin(a[2],W);if(same(a[3],x))return 0;a[4]=lin(a[3],W);}

 else{Poly h;for(long c:{3,13,-15,-18,-1,1})h.push_back((p+long(c*long(R)%long(p)))%p);vector<u> roots;split(h,roots);assert(roots.size()==5);for(int j=0;j<5;j++)a[j]=V{roots[j]};}

 u Pm=(P*R)%p;V det=one;

 for(int j=0;j<5;j++)for(int k=0;k<j;k++)det=product(det,minusv(a[j],a[k]));

 if(det[0]!=Pm){assert(det[0]==p-Pm);swap(a[0],a[1]);}

 for(int j=0;j<5;j++){

  V t[5]={one,a[j]};t[2]=square(a[j]);t[3]=product(a[j],t[2]);t[4]=square(t[2]);

  for(int k=0;k<5;k++)for(int m=0;m<5;m++){long w=0;for(int n=0;n<5;n++)w+=(long)t[n][m]*B[n][k];T[j][k][m]=(p+w%long(p))%p;}

 }

 int b[5]={0,1,2,3,4};do{

  int count=0;for(int j=0;j<5;j++)for(int k=0;k<j;k++)count+=b[j]<b[k];if(count%2)continue;

  V sum={Pm},beta={mul(Pm,Pm)};

  for(int j=0;j<5;j++){V v=T[b[j]][j];beta=plusv(beta,product(v,sum));sum=plusv(sum,v);for(int k=0;k<j;k++)beta=minusv(beta,product(T[b[j]][k],T[b[k]][j]));}

  if(same(beta,V{}))continue;

  u norm=beta[0];if(!splitcase){V base[5]={one,y};base[2]=square(y);base[3]=product(y,base[2]);base[4]=square(base[2]);V u=beta;for(int j=1;j<5;j++)u=product(lin(u,base),beta);assert(same(u,V{u[0]}));norm=u[0];}

  assert(norm);return (splitcase?6:1)*leg(mul(p-Pm,norm));

 }while(next_permutation(b,b+5));abort();

}

int main(int argc,char** argv){

 long start=atol(argv[1]),end=atol(argv[2]);assert(end<=32000000000L&&end>start);int step=4000000;

 vector<long> ps;for(long a=2;a*a<=end;a++){bool good=true;for(long q:ps){if(q*q>a)break;if(!(a%q)){good=false;break;}}if(good)ps.push_back(a);}

 #pragma omp parallel for schedule(dynamic) num_threads(4)

 for(long l=start;l<end;l+=step){long r=min(end,l+step);vector<int8_t> A(r-l,127);for(long q:ps)for(long j=max(q*q,(l+q-1)/q*q);j<r;j+=q)A[j-l]=0;

 for(long j=max(l,3L);j<r;j++)if(A[j-l])A[j-l]=j==P?0:trace(j);

 if(!l)A[0]=A[1]=0,A[2]=-1;

 char name[100];sprintf(name,"t%ld.bin",l);FILE*f=fopen(name,"wb");for(long k=0;k<step/2;k++)A[k]=A[2*k+1];fwrite(A.data(),1,A.size()/2,f);fclose(f);}

}

'''

MOM6=r'''

#include <cstdio>

#include <cstdint>

#include <cstdlib>

#include <algorithm>

#include <vector>

#include <cstring>

#include <cassert>

#include <omp.h>

using namespace std;

using I=__int128_t;using U=__uint128_t;

constexpr long cap=12000000000L,step=4000000;

constexpr int block=64,W=16,D=64*36;

struct M {I a[W];long mass;};

using ll=long long;

int main(int argc,char**argv){

 const long start=atol(argv[1]),end=atol(argv[2]);assert(start>=0&&start<end&&end<=cap&&start%step==0&&end%step==0);

 int p;vector<pair<long,vector<int>>> ps;

 while(scanf("%d",&p)==1){vector<int> v{1};for(long t=p;t<=cap;t*=p){int x;assert(scanf("%d",&x)==1);v.push_back(x);if(t>cap/p)break;}ps.push_back({p,v});}

 assert(ps.size()>10000);vector<int8_t> traces((end+1)/2);

 for(long i=0;i<end;i+=step){char path[64];sprintf(path,"t%ld.bin",i);FILE*f=fopen(path,"rb");assert(f&&fread(&traces[i/2],1,step/2,f)==step/2);fclose(f);}

 M S[4][D]={};

 #pragma omp parallel for schedule(dynamic) num_threads(4)

 for(long i=start;i<end;i+=step){

  long s=max(i,1L),e=i+step;vector<long> res(step);vector<int> c(step,1);for(long t=s;t<e;t++)res[t-i]=t;

  for(const auto &a:ps){long p=a.first;if(p*p>=e)break;

   for(long j=((s+p-1)/p)*p;j<e;j+=p){long k=j-i;if(!c[k])continue;long y=res[k]/p;int r=1;while(y%p==0){r++;y/=p;}res[k]=y;

    long z=(long)c[k]*a.second[r];assert(abs(z)<10000000);c[k]=z;}

  }

  M *A=S[omp_get_thread_num()];

  for(long j=s;j<e;j++)if(c[j-i]){

   ll a=c[j-i];long y=res[j-i];if(y>1){assert(y%2||y==2);a*=y==2?-1:(y==41959?-2:traces[y/2]);}if(!a)continue;

   assert(abs(a)<10000000);

   int z=max(0,63-__builtin_clzll(j)-6),l=(j>>z)+64*z;long b=j-((j>>z)<<z);M &m=A[l];m.mass+=abs(a);

   U t=U(1)<<70;for(int k=0;k<W;k++){m.a[k]+=a*(I)t;t=(t*b)>>z;}

  }

 }

 for(int j=1;j<D;j++){

  long a=0;for(auto &m:S)a+=m[j].mass;if(!a)continue;int z=max(0,j/64-1);long h=long(j-64*z)<<z;printf("%ld %ld %ld",h,1L<<z,a);

  for(int k=0;k<W;k++){I v=0;for(auto &m:S)v+=m[j].a[k];printf(" %ld %lu",(long)(v>>64),(unsigned long)v);}puts("");}

}

'''



from math import factorial

from functools import lru_cache

import sympy as sp

# Extended precision version of the W20 integer disks. Dyadic units throughout.

BITS=192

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

        for j in range(48,0,-1):a=ONE+a*x/j

        a=a.wide(1)  # 2/(8^49 49!) < 2^-192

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

    # log((1+v)/(1-v)); |v| <= 1/2. Tail < 2^-209.

    q=v*v; a=ONE/209

    for j in range(207,0,-2): a=ONE/j+a*q

    return (a*v*2).wide(1)



LN2=logodd(ONE/3)

PI=I*(-1)*(logodd(I/5)*8-logodd(I/239)*2)

LNPI=PI.log(); LN2PI=LN2+LNPI

assert PI.lo()*100000>314159*U and PI.hi()*100000<314160*U



@lru_cache(None)

def lni(n): return ball(n).log()



BER=[rat(sp.bernoulli(2*k))/(2*k*(2*k-1)) for k in range(1,33)]



def loggamma(z):

    # Stirling through B62, Euler-Maclaurin remainder bounded by the

    # B64 term with Re(w) in place of w; w = z + 80.

    w=z+80

    assert w.a-w.e>=80*U and abs(w.b)+w.e<34*U

    q=w.inv(); r=q*q; a=BER[-2]

    for b in reversed(BER[:-2]):a=a*r+b

    assert 2*BER[-1].hi()<80**63

    v=((w-HALF)*w.log()-w+LN2PI/2+a*q).wide(1)

    # Use product for speed. Its principal argument may differ by 2*pi*k.

    p=prod((z+j for j in range(80)),start=ONE)

    # Exponentiate before dividing by this product.

    return v,p



def gamma(z):

    v,p=loggamma(z)

    return v.exp()/p





CAP=12_000_000_000

MDIG=('322b0d2c8adb05b6d6172398ab740db64467c602847a97dc1e3e254d5ac858dd',

      'd9a8b257489144be3ad40dcaae25b6a92d8adb5087f42b41282a11d62cf20da0',

      '09509e9172c75234001598f9e8cde2fa7b6a648aa6632adc704712bbdcacdb88')



def local6(A):

    a,b,z,s=A; rows=[]

    for p in sieve(isqrt(CAP))[1]:

        t=int(z[p]+s[p]);u=int(z[p]);

        if p==P:fac=[1,2,1]

        elif t==0 and u==0:fac=[1,0,3,0,3,0,1]

        elif t==0:fac=[1,0,0,2*u,0,0,1]

        elif abs(t)==1:fac=[1,-t,0,0,0,-t,1]

        else:assert abs(t)==6;fac=[math.comb(6,j)*(-t//6)**j for j in range(7)]

        r=p;v=[1]

        while r<=CAP:

            v.append(-sum(x*v[-j] for j,x in enumerate(fac) if j and j<=len(v)));r*=p

        rows.append([p]+v[1:])

    return rows





def ensure_mom(A):

    def compile_cpp(s):

        name='c'+sha256(s.encode()).hexdigest()[:14]

        if not Path(name).exists():subprocess.run(['g++','-O3','-march=native','-std=c++17','-fopenmp','-x','c++','-','-o',name],input=s,text=True,check=True)

        return './'+name

    ss=compile_cpp(FAST6);mm6=compile_cpp(MOM6);rows=local6(A)

    text=''.join(' '.join(map(str,r))+'\n' for r in rows)

    for j,dig in enumerate(MDIG,1):

        p=Path(f'm{4*j}.txt');step=4000000

        if not p.exists() or sha256(p.read_bytes()).hexdigest()!=dig:

            for h in range(2*j-2,2*j):

                lo=h*2000000000;hi=lo+2000000000

                if not all(Path(f't{k}.bin').is_file() and Path(f't{k}.bin').stat().st_size==step//2 for k in range(lo,hi,step)):

                    log('sieving',lo,hi);subprocess.run([ss,str(lo),str(hi)],check=True)

            with p.open('w') as f:subprocess.run([mm6,str((j-1)*4000000000),str(j*4000000000)],input=text,text=True,stdout=f,check=True)

        assert sha256(p.read_bytes()).hexdigest()==dig

    if Path('t0.bin').exists():

        i=arr([q for q in sieve(4000000)[1] if q not in (2,P)])

        assert np.array_equal(np.fromfile('t0.bin',dtype=np.int8)[i//2],A[2,i]+A[3,i])

    return [Path(f'm{m}.txt') for m in (4,8,12)]





def bins6(files):

    for path,dig in zip(files,MDIG,strict=True):

        assert sha256(path.read_bytes()).hexdigest()==dig

        for s in path.read_text().splitlines():

            n,L,m,*c=map(int,s.split()); assert len(c)==32

            yield n,L,m,[(a<<64)+b for a,b in zip(c[::2],c[1::2])]





def dir_grid(bins,step=32,length=16,precision=70):

    # Complex arithmetic in units of 2^-192. Bound the error of each bin

    # separately, before propagating the phase by unit-modulus products.

    size=24*step+1;acc=[[[0,0] for _ in range(length)] for _ in range(size)]

    err=[0]*length;base=0

    for n,L,m,v in bins:

        assert L*64<=n or L==1

        logn=lni(n);g=(-I*logn/step).exp();r=isqrt(U**2//n**3)

        base+=(r+1)*m

        # Phase radius, using the exact modulus 1, stays below 2^-135.

        e=0;w=[]

        for k,c in enumerate(v):

            assert abs(c)<=m<<precision

            w.append((r*c*L**k)//((1<<precision)*n**k))

            err[k]+=2+m+ceildiv((r+1)*m*k*L**k,(1<<precision)*n**k)+ceildiv(abs(w[-1]),1<<135)

        x,y=U,0

        for b in acc:

            for a,c in zip(b,w):a[0]+=x*c;a[1]+=y*c

            x,y=(x*g.a-y*g.b)>>BITS,(y*g.a+x*g.b)>>BITS

            e+=2+2*g.e

        assert e<1<<(BITS-135)

    for j,b in enumerate(acc):

        t=I*j/step;s=1+HALF+t;d=C(0);a=ONE

        for k,(x,y) in enumerate(b):

            d+=a*C(x>>BITS,y>>BITS,err[k]+2)

            a=a*(-s-k)/(k+1)

        # Taylor integral remainder for a nonnegative real bin offset.

        d=d.wide(ceildiv(base*a.hi(),U*64**length));yield t,d





def truncation(A,d,files):

    assert d==6

    # Upper bound for the absolute sum at sigma=1.1. Correct first local

    # coefficients on top of zeta^6 using only integer arithmetic.

    prec=10**20;mass=11**d*prec

    if d==6:

        def xfloor(n):return int(sp.integer_nthroot(prec**10//n**11,10)[0])

        assert sum(xfloor(n)+1 for n in range(1,1025))+5*prec<106*prec//10

        mass=ceildiv(106**6*prec,10**6)

        for p,*v in local6(A):

            x=int(sp.integer_nthroot(prec**10//p**11,10)[0]);assert x**10*p**11<=prec**10<(x+1)**10*p**11

            t=0

            for j,a in enumerate(v,1):

                diff=math.comb(5+j,5)-abs(a);assert diff>=0

                t+=diff*x**j*(prec-x-1)**6//prec**(j+5)

            mass=ceildiv(mass*(prec-t),prec)

        mass-=sum(m*xfloor(n+L-1) for n,L,m,v in bins6(files))

        assert 0<mass<9*prec

    # Scale all absolute errors in the normalized completion on |z|<=14/25.

    N=CAP if d==6 else 4000000;R=P**(d//2-1);b=11 if d==6 else 59

    r=ball(b)+HALF;u=b+2

    g=gamma(ball(u)/2)*(-LNPI*u/2).exp()

    tail=4*mass/((r-rat('.56'))*prec)*g**(d-2)*factorial(u-1)/(2*PI)**u/((r-rat('.6'))*lni(N)-lni(R)*r).exp()

    if d==6:

        # Improved L^6 moment by monotonicity of |Gamma_R(13+it)|.

        g2=2*factorial(u-1)/(2*PI)**u;tot=C(0)

        for j in range(321):

            t=ball(j)/20;v=(PI*t/2).exp()

            f=2*prod(((2*k+1)**2+t*t)/4 for k in range(6))/(PI**12*(v+1/v))

            if j<320:tot+=f**3/(20*PI)

            else:tot+=f**2*g2

        tail=tail*tot/(g**4*g2)

    shift=40*7**d*(4*lni(R)/3-PI*64/3).exp()

    trim=20*3**d*2**d*R*ball(-15*d).exp()

    poly=10*3**d*R*rat('.56')**120

    log('uniform',d,'mass',mass/prec,'tail,shift,trim,poly',*[w.hi()/U for w in (tail,shift,trim,poly)])

    err=sum(x.hi() for x in (tail,shift,trim,poly));assert err*(10**15 if d==4 else 35000000)<U

    return err





def polyval(c,z):

    v=C(0)

    for t in reversed(c):v=v*z+t

    return v





VY=(27981644,40669760,51884976,87935736)



def vproof(A,files):

    # Logs and moments are accumulated on a vertical line; local disks then

    # avoid repeatedly paying for cancellation of the right-edge integral.

    E=truncation(A,6,files); delta=ceildiv(U,100_000_000)

    tab=[]

    for j,(t,D) in enumerate(dir_grid(bins6(files))):

        w=1+t;g=(1+HALF+w)/2

        a=D*gamma(g)**6*(2*lni(P)*w-6*LNPI*g).exp()/(PI*64)

        tab.append((w,a))

        if j:tab.append((w.conj(),a.conj()))

    V=[]

    for m in range(14):

        z=I*(31*m)/100; r=[C(0) for _ in range(120)]

        for w,a in tab:

            u=(w-z).inv();a=a*u

            # -1/(w+z) on pairing the nodes by conjugation:

            # imaginary parts double at even k; real parts at odd k.

            for k in range(120):

                r[k]+=C(2*a.a,0,2*a.e) if k%2 else C(0,2*a.b,2*a.e)

                a=a*u

        rad=sum(Q(x.e,U)*Q(14,25)**k for k,x in enumerate(r))

        log('V disk',m,'arith err',float(rad))

        assert rad+Q(E,U)<Q(delta,U)

        V.append([C(x.a,x.b if m else 0) for x in r])

    vind(V,delta);vwide(V,delta)



def vind(V,delta):

    root=[]

    for y in VY:

        m=(y+15500000)//31000000;z=I*(y-m*31000000)/100000000

        a,b=[polyval(V[m],z+I*j/1_000_000) for j in (-1,1)]

        assert a.b*b.b<0 and min(abs(a.b)-a.e,abs(b.b)-b.e)>delta

        root.append(I*y/100000000)

    # Piecewise disk homotopy to the polygon: each segment stays strictly

    # inside a disk about the first endpoint approximation avoiding zero.

    def pt(x,y):

        m=(y+155)//310;z=(ball(x)+I*(y-310*m))/1000

        return polyval(V[m],z),m,z

    path=[(500,y) for y in range(931)]+[(x,930) for x in range(499,-1,-1)]

    p,m,z=pt(*path[0]);assert p.a>delta and not p.b

    turns=0;minslack=1e30

    for x,y in path[1:]:

        q,n,w=pt(x,y);s=ball(1)/1000;t=C(z.hi())+s;assert t.hi()*100<56*U

        d=polyval([k*C(a.hi()) for k,a in enumerate(V[m]) if k],t)

        err=p.e+2*delta+q.e+(d*s).hi();minslack=min(minslack,(p.norm()-err)/U)

        assert p.norm()>err,(x,y,p.text(),err/U)

        if p.a<0 and q.a<0:

            turns+=int(p.b>=0>q.b)-int(q.b>=0>p.b)

        elif (p.b>=0)!=(q.b>=0):

            # Resolve near-axis crossings by the rational intersection.

            cross=p.a*q.b-p.b*q.a;assert cross

            if cross*(q.b-p.b)<0:turns+=1 if q.b<0 else -1

        p,m,z=q,n,w

    assert p.a==0 and p.b>delta and turns==2

    log('U6 rectangle height .93: 9 zeros, minimum contour slack',minslack)

    return root



FP=r'''



#include <algorithm>

#include <array>

#include <cstdio>

#include <cstdlib>

#include <vector>

#include <cassert>

#include <cstdint>

#include <numeric>

#include <omp.h>

using namespace std;

using u=uint64_t;using z=__uint128_t;using i=__int128_t;

const long P=41959;

const int B[5][5]={{-1112,3715,4712,-6438,37630},{-16659,-454,-42004,9732,-15159},{2316,20185,-31548,17031,-37018},{995,3581,-292,1610,-3258},{-166,-1483,1609,-1112,2146}};

thread_local u p,inv,R;

inline u red(z t){u v=(t+(z)(u(t)*inv)*p)>>64;return v>=p?v-p:v;}

inline u mul(u x,u y){return red((z)x*y);}

inline u add(u a,u b){return a+b>=p?a+b-p:a+b;}

inline u sub(u a,u b){return a<b?p+a-b:a-b;}

u power(u x,u k){u y=R;for(;k;k>>=1,x=mul(x,x))if(k&1)y=mul(y,x);return y;}

struct V{u a[5];u& operator[](int j){return a[j];}};

inline V reduce(i *t){

 for(int k=8;k>=5;k--){t[k-1]+=t[k];t[k-2]+=18*t[k];t[k-3]+=15*t[k];t[k-4]-=13*t[k];t[k-5]-=3*t[k];}

 V r;for(int j=0;j<5;j++)r[j]=red(t[j]+((z)p<<56));return r;

}

inline V product(V x,V y){i t[9]={};for(int j=0;j<5;j++)for(int k=0;k<5;k++)t[j+k]+=(z)x[j]*y[k];return reduce(t);}

inline V square(V x){i t[9]={};for(int j=0;j<5;j++){for(int k=0;k<j;k++)t[j+k]+=(z)(2*x[j])*x[k];t[2*j]+=(z)x[j]*x[j];}return reduce(t);}

inline V byx(V y){V t;u a=y[4];t[0]=sub(0,add(a,add(a,a)));t[1]=sub(y[0],13*a%p);t[2]=add(y[1],15*a%p);t[3]=add(y[2],18*a%p);t[4]=add(y[3],a);return t;}

inline V lin(V y,V *X){V r;for(int j=0;j<5;j++){z v=0;for(int k=0;k<5;k++)v+=(z)y[k]*X[k][j];r[j]=red(v);}return r;}

inline V minusv(V x,V y){for(int j=0;j<5;j++)x[j]=sub(x[j],y[j]);return x;}

inline V plusv(V x,V y){for(int j=0;j<5;j++)x[j]=add(x[j],y[j]);return x;}

int leg(u t){if(!t)return 0;return power(t,(p-1)/2)==R?1:-1;}

// Factoring the very rare completely split case by Euler characters.

using Poly=vector<u>;

void trim(Poly& x){while(x.size()&&!x.back())x.pop_back();}

Poly rem(Poly x,Poly y){u w=power(y.back(),p-2);while(x.size()>=y.size()){u v=mul(x.back(),w);for(size_t i=0;i<y.size();i++)x[i+x.size()-y.size()]=sub(x[i+x.size()-y.size()],mul(v,y[i]));trim(x);}return x;}

Poly mgcd(Poly x,Poly y){while(y.size()){Poly z=rem(x,y);x=y;y=z;}return x;}

void split(Poly h,vector<u>& ans){

 if(h.size()==2){ans.push_back(sub(0,mul(h[0],power(h[1],p-2))));return;}

 for(u a=0;;a=add(a,R)){

  V t={R},v={a,R};for(u k=(p-1)/2;k;k>>=1,v=square(v))if(k&1)t=product(t,v);

  Poly f(t.a,t.a+5);f[0]=sub(f[0],R);trim(f);Poly g=mgcd(h,f);if(g.size()==1||g.size()==h.size())continue;

  Poly q(h.size()-g.size()+1);u c=power(g.back(),p-2);while(h.size()>=g.size()){u w=mul(h.back(),c);q[h.size()-g.size()]=w;for(size_t j=0;j<g.size();j++)h[j+h.size()-g.size()]=sub(h[j+h.size()-g.size()],mul(g[j],w));trim(h);}assert(h.empty());split(g,ans);split(q,ans);return;

 }

}

inline bool same(V v,V w){return equal(v.a,v.a+5,w.a);}

int trace(u l){

 p=l; inv=1;for(int k=0;k<6;k++)inv*=2-p*inv;inv=-inv;R=(z(1)<<64)%p;

 V one={R},x={0,R},y=x;

 for(int k=62-__builtin_clzll(p);k>=0;k--){y=square(y);if((p>>k)&1)y=byx(y);}

 V T[5][5],a[5];a[0]=x; a[1]=y; bool splitcase=same(x,y);

 if(!splitcase){V *W=T[1];W[0]=one;W[1]=y;W[2]=square(y);W[3]=product(W[2],y);W[4]=square(W[2]);a[2]=lin(y,W);if(same(a[2],x))return 0;a[3]=lin(a[2],W);if(!same(a[3],x))return 0;

 V v=minusv(y,x);Poly h;for(long c:{3,13,-15,-18,-1,1})h.push_back((p+long(c*long(R)%long(p)))%p);

 Poly t(v.a,v.a+5);trim(t);Poly q=mgcd(h,t);assert(q.size()==3);vector<u> roots;split(q,roots);assert(roots.size()==2);

 for(int j=0;j<2;j++)a[j+3]=V{roots[j]};

 }

 else{Poly h;for(long c:{3,13,-15,-18,-1,1})h.push_back((p+long(c*long(R)%long(p)))%p);vector<u> roots;split(h,roots);assert(roots.size()==5);for(int j=0;j<5;j++)a[j]=V{roots[j]};}

 u Pm=(P*R)%p;V det=one;

 for(int j=0;j<5;j++)for(int k=0;k<j;k++)det=product(det,minusv(a[j],a[k]));

 if(splitcase){if(det[0]!=Pm){assert(det[0]==p-Pm);swap(a[0],a[1]);}}

 else{V sq=square(det);if(!same(product(det,V{Pm}),sq)){assert(same(product(det,V{p-Pm}),sq));swap(a[3],a[4]);}assert(!same(det,V{}));}



 for(int j=0;j<5;j++){

  V t[5]={one,a[j]};t[2]=square(a[j]);t[3]=product(a[j],t[2]);t[4]=square(t[2]);

  for(int k=0;k<5;k++)for(int m=0;m<5;m++){long w=0;for(int n=0;n<5;n++)w+=(long)t[n][m]*B[n][k];T[j][k][m]=(p+w%long(p))%p;}

 }

 int b[5]={0,1,2,3,4};do{

  int count=0;for(int j=0;j<5;j++)for(int k=0;k<j;k++)count+=b[j]<b[k];if(count%2)continue;

  V sum={Pm},beta={mul(Pm,Pm)};

  for(int j=0;j<5;j++){V v=T[b[j]][j];beta=plusv(beta,product(v,sum));sum=plusv(sum,v);for(int k=0;k<j;k++)beta=minusv(beta,product(T[b[j]][k],T[b[k]][j]));}

  if(!splitcase)beta=product(beta,square(det));if(same(beta,V{}))continue;

  u norm=beta[0];if(!splitcase){V base[5]={one,y};base[2]=square(y);base[3]=product(y,base[2]);base[4]=square(base[2]);V u=beta;for(int j=1;j<3;j++)u=product(lin(u,base),beta);

   V sq=square(det);int id=0;while(!sq[id])id++;norm=mul(u[id],power(sq[id],p-2));assert(same(u,product(sq,V{norm})));}

  assert(norm);return (splitcase?10:1)*leg(mul(p-Pm,norm));

 }while(next_permutation(b,b+5));abort();

}

int main(int argc,char** argv){

 long start=atol(argv[1]),end=atol(argv[2]);assert(end<=32000000000L&&end>start);int step=4000000;

 vector<long> ps;for(long a=2;a*a<=end;a++){bool good=true;for(long q:ps){if(q*q>a)break;if(!(a%q)){good=false;break;}}if(good)ps.push_back(a);}

 #pragma omp parallel for schedule(dynamic) num_threads(3)

 for(long l=start;l<end;l+=step){long r=min(end,l+step);vector<int8_t> A(r-l,127);for(long q:ps)for(long j=max(q*q,(l+q-1)/q*q);j<r;j+=q)A[j-l]=0;

 for(long j=max(l,3L);j<r;j++)if(A[j-l])A[j-l]=j==P?0:trace(j);

 if(!l)A[0]=A[1]=0,A[2]=0;

 char name[100];sprintf(name,"fp%ld.bin",l);FILE*f=fopen(name,"wb");for(long k=0;k<step/2;k++)A[k]=A[2*k+1];fwrite(A.data(),1,A.size()/2,f);fclose(f);}

}

'''

SUM=r'''

#include <cstdio>

#include <cmath>

#include <cstdint>

#include <cstdlib>

#include <cassert>

using i=__int128_t;

const i B=i(1)<<60; const long step=4000000;

i mom[42][8],cnt[42]; long num;

void put(i x){if(x<0){putchar('-');x=-x;}if(x>9)put(x/10);putchar('0'+x%10);}

int main(int argc,char**argv){

 i L=atol(argv[1]);static int8_t data[step/2];

 for(long a=0;a<1320000000;a+=step){

  char name[56];sprintf(name,"fp%ld.bin",a);auto f=fopen(name,"rb");assert(f&&fread(data,1,step/2,f)==step/2);fclose(f);

  for(long j=0;j<step/2;j++)if(int v=data[j]){

   long p=a+2*j+1;assert(p>=3&&p!=41959&&(abs(v)==1||abs(v)==10));int k=63-__builtin_clzll(p);long d=1L<<k;

   i w=B*(p-d)/(p+d),r=w*w>>60,h=w,s=k*L;

   for(int m=1;m<=63;m+=2){s+=2*(h/m);h=h*r>>60;}

   int l=2*s>>60;i x=2*s-l*B;assert(x>512&&x<B-512);if(l>=42)continue;

   i a1=(long)(sqrtl((long double)(B*B)/p));while(a1*a1*p>B*B)a1--;while((a1+1)*(a1+1)*p<=B*B)a1++;

   assert(a1*a1*p<=B*B&&(a1+1)*(a1+1)*p>B*B&&s<22*B);i z=a1*s>>60;assert(z<B);

   for(int m=0;m<=7;m++){mom[l][m]+=v*z;z=z*x>>60;}

   cnt[l]+=abs(v);num++;

  }

 }

 printf("%ld\n",num);for(int j=0;j<42;j++){put(cnt[j]);for(auto t:mom[j]){putchar(' ');put(t);}puts("");}

}

'''



ROWS=[[4373844749357, 8613998952665, 8935977948817, 9130535243702, 9329673932929, 9363055224022, 9320434947336, 9180546439866, 8990408025544, 8737560977579, 8426023061966, 8035353073544, 7562012783895, 6999457107233, 6359916646351, 5659373301571, 4926220296104, 4188471871412, 3476282574946, 2813787805218, 2220170567188, 1706398345384, 1276800972956, 929305569059, 657377202845, 451415206432, 300512294208, 193582251644, 120420021713, 72113745178, 41441239783, 22729073072, 11836742503, 5790539769, 2636070153, 1088937550, 400523677, 119011719, 28102907],

      [-22195901961162, -44201205587132, -42930709373996, -41149006127115, -38788488040069, -36082295570176, -33046621677482, -29807223437665, -26424934693587, -23012261053383, -19656850597284, -16459337710618, -13494225302850, -10826372881678, -8491229805299, -6506423648780, -4865214374380, -3547012892558, -2517462207004, -1736844986450, -1162062159343, -751995302495, -468717408978, -279898543072, -158728916687, -84354514436, -40939093656, -17196640398, -5246645147, 0, 1790284225, 1956599341, 1549002281, 1024324898, 603752420, 308531444, 143478138, 50675687, 17318832],

      [25594834005971, 50480747727101, 49204281860042, 46687509616118, 43186865671865, 38714035618351, 33673100116059, 28366641396364, 23169851160363, 18330865356649, 14050476192762, 10416359979885, 7460057094160, 5143587353322, 3400630966041, 2138744401546, 1264207868422, 685321839775, 323233355783, 111691949613, 0, -49905234105, -64170114816, -60352184390, -48993214700, -36190131681, -24792951474, -15909288044, -9570588396, -5394853295, -2819675583, -1353460571, -574814165, -207133179, -50200854, 0, 11631299, 6908336, 3979437],

      [1313412181752968, 2612344419552072, 2557779727565466, 2470197386033474, 2349743159618156, 2202275679586278, 2033539053361772, 1850028035682274, 1658489195419954, 1464932845533548, 1274896594195407, 1092979495585246, 922840416543594, 767175438947207, 627694481780648, 505253280157288, 399915365247332, 311092939639885, 237696620499878, 178270020296895, 131143079253053, 94552835335219, 66752200853276, 46097446346638, 31101939363658, 20473850052984, 13128434225199, 8184083214160, 4948573502527, 2893848089411, 1630756380828, 881595618924, 454301358286, 221481537552, 100864355877, 42134071946, 15779744515, 4843214925, 1244647962],

      [-1011452304925195, -2005213040961571, -1961108648809316, -1889488038054283, -1796081606560057, -1683529221872912, -1555918854607661, -1417065806191924, -1271134149191350, -1122510408721647, -975367977924992, -833611332453178, -700505518731397, -578601953443792, -469618793321233, -374440197768378, -293205100321430, -225410611496782, -170075002278684, -125890715106688, -91373630406952, -64994571598779, -45275260329758, -30861188089450, -20563954339900, -13378640502136, -8486076781503, -5238522150734, -3140249733874, -1823117350574, -1021405183891, -549905172425, -282736844605, -137770976318, -62905652489, -26372670653, -9982625425, -3086565439, -821055638],

      [28259956069924, 56816358237718, 55180997056204, 52659515783861, 48371772393937, 43015097467527, 36730080215357, 30185737096419, 23722632138225, 17752254150346, 12476235061407, 8041915545964, 4480325035930, 1760713106058, -198635011845, -1507328800587, -2284073304051, -2650245309388, -2714592729328, -2574628596094, -2308451126204, -1979538794685, -1633095117272, -1301341695895, -1003409106081, -749534171163, -542375529330, -380007716524, -257487192367, -168372031229, -106023915351, -63967063773, -36889350129, -20086982778, -10321202195, -4824860112, -2088723115, -713687153, -235223088],

      [307816496426454, 650637407981092, 654027455065992, 650872464500760, 636531399447806, 605951357625687, 563318398748387, 514036238417919, 461175666890716, 406848803482940, 354332851510123, 304896539833624, 259333832277202, 218359264942157, 182037951700050, 150229945283567, 122690116501230, 99155516386592, 79230869493426, 62537716388808, 48736967803020, 37467885563747, 28378615267037, 21155387499746, 15511432541295, 11166972574878, 7882630005696, 5448736375841, 3681271618320, 2424150850039, 1551534113255, 963668600459, 576214278062, 330108123846, 180722538405, 92374550194, 42734862768, 17682617714, 6458904583],

      [-30931049364080, -61218301863720, -58696921989014, -55120004480563, -50636972257348, -45640241485622, -40242911099955, -34646315290281, -28993873786572, -23482811856773, -18288490192602, -13583368077118, -9490242647964, -6089451632400, -3399586557398, -1393665556381, 0, 876148930208, 1344302222215, 1511626197120, 1476336631698, 1319835693911, 1105412801915, 877563607108, 664730596771, 482127174025, 335451231336, 223962356235, 143418992425, 87911670350, 51460352008, 28625375867, 15058139100, 7412538379, 3381769126, 1394079911, 508539658, 149093354, 33824681],

      [-138167312262544, -271365685983376, -256878783782359, -235872205202888, -210832138148302, -183994136691810, -156796963443987, -130364122888397, -105487501549708, -82807115136276, -62761580800169, -45626373830010, -31484032405735, -20258082303247, -11724548471077, -5561458892688, -1382571968914, 1214856401232, 2620635703760, 3182378645070, 3192576929398, 2880723937496, 2415975393324, 1912922976724, 1441949049764, 1039410611728, 718121581498, 475818366597, 302208623526, 183647043226, 106481202427, 58629263854, 30475857498, 14804765103, 6639908669, 2683264444, 949273675, 268732776, 55070555],

      [-14740690782195, -28475951125898, -24948633658416, -20483645953960, -15790248999245, -11652619207976, -8238448032270, -5630522151465, -3703751134964, -2349235589178, -1421415248164, -814341203771, -429085849677, -198419205682, -67175808185, 0, 29776468078, 38085020210, 35948033586, 29300909407, 21814626041, 15019721554, 9653344629, 5731997020, 3098871280, 1438926346, 490013439, 0, -205705826, -254990466, -230434863, -177026928, -123567274, -77950482, -45962114, -23895952, -11690683, -4299245, -1697399],

      [1869941583641936, 3714972961421214, 3629939316433254, 3492375937912977, 3304415241715200, 3075042792127026, 2814090039347340, 2532659936205715, 2242012063997368, 1952264390358394, 1672309906740600, 1409198839743840, 1168120007432278, 952412319601358, 763678550861572, 602080351370523, 466588683916874, 355301616092907, 265744630748065, 195127073225238, 140573751932434, 99295057902773, 68712395944736, 46539641468215, 30818253686290, 19926161651172, 12560320097113, 7703894213642, 4587645845392, 2644906698561, 1471075533563, 785934144299, 400815542404, 193702396553, 87628105407, 36443542989, 13653198072, 4197676710, 1107811823],

      [-32000700571584, -48094338111815, -34573577780709, -13857118613969, 6979772489697, 26378686217800, 45961539373549, 65336487223998, 84594346146590, 103259981544008, 119945520272252, 133458322417508, 142748744391783, 147035959968414, 146152359278623, 140433417725190, 130613888104211, 117745274501654, 102987958383986, 87468378891638, 72183818455851, 57906339917711, 45159546886598, 34237832350895, 25226893782705, 18052251204867, 12535490391214, 8435792737353, 5491484074894, 3450843771087, 2086769526072, 1209136728773, 668188111596, 349338804782, 170726427330, 77040190363, 30996157289, 10466988554, 2984190810],

      [31721354179861, 62870951918951, 61530175151423, 58216718208239, 52775211446144, 45353921978473, 36781107247177, 27928190004810, 19648224542683, 12513628196682, 6851989191438, 2720105592412, 0, -1552603631942, -2223461056033, -2298926844545, -2023320569791, -1587833934974, -1123053029083, -708275728087, -380238293610, -147377778910, 0, 79568598367, 111263259421, 112806769543, 98323900804, 77567973618, 56657017326, 38681385048, 24808980205, 14935247044, 8429305504, 4420331593, 2139670629, 931124214, 359464722, 110729277, 27262174]]

SCALE=10**14

ATOMS=[[(500, 260), (500, 335), (500, 450), (500, 600), (500, 795), (500, 980), (500, 1175), (500, 1325), (500, 1410), (500, 1540), (500, 1695), (500, 1900), (500, 2120), (500, 2350), (500, 2560), (500, 2655), (500, 2805), (500, 2980), (500, 3070), (500, 3240), (500, 3400), (500, 3640), (500, 3735), (500, 3955), (500, 4200), (500, 4325), (500, 4530), (500, 4615), (500, 4820), (500, 4915), (500, 5060), (500, 5195), (500, 5405), (500, 5480), (500, 5740), (500, 5860), (500, 6035), (500, 6175), (155, 0)], [(500, 925), (500, 930), (500, 1190), (500, 1205), (500, 1480), (500, 1490), (500, 1505), (500, 1790), (500, 1815), (500, 2095), (500, 2115), (500, 2385), (500, 2405), (500, 2705), (500, 2730), (500, 3015), (500, 3060), (500, 3320), (500, 3345), (500, 3645), (500, 3680), (500, 3960), (500, 3980), (500, 4265), (500, 4280), (500, 4590), (500, 4600), (500, 4910), (500, 4930), (500, 5210), (500, 5240), (500, 5555), (500, 5580), (500, 5875), (500, 5895), (500, 6245), (0, 665), (460, 665), (470, 665)]]





def vwide(V,delta):

    # Direct winding of the full right-hand zero-exclusion rectangle.

    for x0,T in ((60,4000),):

        def pt(x,y):

            m=(y+155)//310;z=(ball(x)+I*(y-310*m))/1000

            return polyval(V[m],z),m,z

        path=([(x0,y) for y in range(T+1)]+[(x,T) for x in range(x0+1,501)]

              +[(500,y) for y in range(T-1,-1,-1)]+[(x,0) for x in range(499,x0-1,-1)])

        p,m,z=pt(*path[0]);assert p.a>delta and not p.b

        turns=0;minslack=10**30

        for x,y in path[1:]:

            q,n,w=pt(x,y);s=ONE/1000;t=C(z.hi())+s;assert t.hi()*100<56*U

            d=C(polyval([k*a for k,a in enumerate(V[m]) if k],z).hi())+s*polyval([k*(k-1)*C(a.hi()) for k,a in enumerate(V[m]) if k>1],t)/2

            err=p.e+2*delta+q.e+(d*s).hi();minslack=min(minslack,(p.norm()-err)/U)

            assert p.norm()>err,(x,y,p.text(),err/U)

            if (p.b>=0)!=(q.b>=0):

                cross=p.a*q.b-p.b*q.a;assert cross

                if cross*(q.b-p.b)<0:turns+=1 if q.b<0 else -1

            p,m,z=q,n,w

        assert p.a>delta and not p.b and turns==0

        log('V zero-free above real offset, through height, slack',x0/1000,T/1000,minslack)



STEP=4000000

MAXP=1320000000

SUMDIG='aad78c63bd2404b647ba891bf9f954253256385b1bc055dd39dff32207c8ac2e'



def digest_check(data,d):

    assert sha256(data).hexdigest()==d





def native(code):

    name='cpp'+sha256(code.encode()).hexdigest()[:16]

    if not Path(name).is_file():

        subprocess.run(['g++','-O3','-std=c++17','-fopenmp','-march=native',

                        '-x','c++','-','-o',name],input=code,text=True,check=True)

    return './'+name





def moments10():

    path=Path('moments10.txt')

    if not path.exists():

        for start in range(0,MAXP,120000000):

            end=start+120000000

            if not all(Path(f'fp{i}.bin').is_file() and Path(f'fp{i}.bin').stat().st_size==STEP//2

                       for i in range(start,end,STEP)):

                subprocess.run([native(FP),str(start),str(end)],check=True)

        s=LN2.a>>132

        assert (s<<132)<LN2.a-LN2.e<LN2.a+LN2.e<((s+1)<<132)

        data=subprocess.check_output([native(SUM),str(s)])

        digest_check(data,SUMDIG);path.write_bytes(data)

    data=path.read_bytes();digest_check(data,SUMDIG)

    n,*lines=data.splitlines();assert int(n)==23143860 and len(lines)==42

    out=[]

    for line in lines:

        count,*v=map(int,line.split());assert len(v)==8

        out.append([C(h<<132,0,(4400*count)<<132) for h in v])

    return out





def spline_piece(i,j):

    # Interval i/2 <= t < (i+1)/2, variable 2t-i. Denominator 7!.

    a=[0]*8

    for r in (-j,j):

        for k in range(9):

            h=i+4+r-k

            if h<0:continue

            for l in range(8):

                a[l]+=(-1)**k*math.comb(8,k)*math.comb(7,l)*h**(7-l)

    return a





def extras(A):

    # v=theta trace; b_6+b_4=theta+2 b_4. Use the actual invariant

    # spaces at P, not symmetric powers of an empty inertia space.

    for p in sieve(P)[1]:

        t=int(A[2,p]);v=int(A[3,p]);q=p;j=1

        while q<=MAXP:

            if p==P:f=4*(-1)**j

            elif not t:f=10*(-1)**(j//2) if j%2==0 else 0

            elif abs(t)==1:f=(-t)**j*(10 if j%3==0 else 1)

            elif abs(t+v)==6:f=10*(t//2)**j

            else:f=10*(t//2)**j if not j%5 else 0

            if f and (j>1 or p==P):yield p,q,f

            q*=p;j+=1





def weights(A):

    assert ball(21).exp().hi()<MAXP*U

    tab=[[(j,a) for j in range(39) if any(a:=spline_piece(i,j))] for i in range(42)]

    M=moments10();prime=[C(0) for _ in range(39)]

    for i,row in enumerate(M):

        for j,a in tab[i]:prime[j]+=sum(h*c for h,c in zip(row,a))

    n=0

    for p,q,b in extras(A):

        t=2*lni(q);i=t.a//U

        assert t.e<t.a%U<U-t.e

        if i>=42:continue

        n+=1;y=lni(p)*C(isqrt(U**2//q),0,1)*b

        for j,a in tab[i]:prime[j]+=y*polyval([ball(k) for k in a],t-i)

    assert n==2484

    assert all(A[2,q]+2*A[3,q]==0 for q in (2,5))

    if Path('fp0.bin').exists():

        i=arr([q for q in sieve(4000000)[1] if q not in (2,P)])

        assert np.array_equal(np.fromfile('fp0.bin',dtype=np.int8)[i//2],A[2,i]+2*A[3,i])

    # Archimedean terms per basis vector. Composite Simpson on [0,32].

    K=512;N=16384

    gamma0=(C(sum(U//j for j in range(1,N+1)),0,N)-lni(N)-ONE/(2*N)).wide(ceildiv(U,N*N))

    A0=3*lni(P)+5*(PI/2-3*LN2-gamma0-LNPI)

    w0=[spline_piece(0,j)[0] for j in range(39)];tot=[C(0) for _ in range(39)]

    for k in range(1,32*K+1):

        t=ball(k)/K;e=((-t*3/2).exp()/(1-(-2*t).exp()))*(1 if k==32*K else 4 if k%2 else 2)

        for j in range(4):tot[j]+=e*w0[j]

        i=2*k//K

        if i<42:

            for j,a in tab[i]:tot[j]-=e*polyval([ball(c) for c in a],t*2-i)

    d4=sum(math.comb(4,j)*Q(2*4**(j+1),j+1)*2*factorial(4-j) for j in range(5))

    assert d4<=40000

    err=ceildiv(32*40000*U,180*K**4)+ceildiv(U,10**16)

    out=[2*((A0*w0[j]-prime[j])/5040+10*(tot[j]/(3*K*5040)).wide(err)) for j in range(39)]

    assert max(x.e for x in out)*100000<U

    log('degree ten: nonzero prime / supplementary terms, max basis error',23143860,n,max(x.e for x in out)/U)

    return out





def basis(z):

    if not z.a and not z.b and not z.e:return [ONE]*39

    w=(z/4).exp();v=w.inv();a=(w-v)*2/z;g=(w*w+v*v)/2

    p=[a**8,a**8*g]

    for _ in range(2,39):p.append(2*g*p[-1]-p[-2])

    return [C(u.a,0,u.e) for u in p]





def poisson(z):

    w=6/(9-4*z*z);return C(w.a,0,w.e)





def cones(weights):

    # Exact positive feasibility for the *relaxed* moment cone. Conjugation

    # and parity permit total (not necessarily integral) orbit weights.

    for atoms,m,pat in zip(ATOMS,(3,1),((),(2,2,1))):

        Z=[(ball(x)+I*y)/1000 for x,y in atoms]

        M=list(zip(*(basis(z) for z in Z),strict=True))

        right=[x-m for x in weights];budget=ball(2*m)/3

        for a,y in zip(pat,VY):

            z=I*y/100000000

            right=[(x-2*a*t).wide(ceildiv(42*a*U,10**6)) for x,t in zip(right,basis(z))]

            budget+=2*a*poisson(z).wide(ceildiv(U,10**6))

        den=1<<42

        B=np.linalg.inv(np.array([[x.a/U for x in row] for row in M]))

        B=[[round(float(x)*den) for x in row] for row in B]

        def dot(a,v):return sum(c*h for c,h in zip(a,v))/den

        x=[dot(row,right) for row in B]

        e=max(sum((dot(row,col)-int(i==j)).hi() for j,col in enumerate(zip(*M))) for i,row in enumerate(B))

        assert e<U

        extra=ceildiv(e*max(a.hi() for a in x),U-e)

        floor=min(a.a-a.e-extra for a in x);assert floor>0

        cost=[poisson(z) for z in Z]

        direct=[dot(col,cost) for col in zip(*B)]

        budget+=sum(a*b for a,b in zip(direct,right)).wide(extra*len(x))

        assert budget.hi()<22*U

        log('cone: center, min mass, K upper',m,floor/U,budget.hi()/U)



SPECIAL=[[-114931980515959, -215643973106557, -213418086611219, -207724363971069, -202082434944801, -194511441878479, -183885886811317, -173218235530059, -163597197116686, -154792538400755, -146167861764138, -137072141457242, -127854452758879, -119270251500357, -111608462199683, -104637773903939, -97863159305297, -90952084876349, -83921384097963, -76933322327629, -70076033373556, -63291799624862, -56469363383217, -49602789685298, -42828801054729, -36342005493140, -30287348324449, -24706270960709, -19579556492011, -14910436544944, -10768568028456, -7273536886955, -4529527004319, -2559977981836, -1288597340358, -563313899206, -205106242319, -57660186508, -10548183651],

        [-55675476442614, -106775504092947, -107254334212585, -102981693719542, -100128455980616, -97551021313605, -94275128146918, -90835415657521, -87126964733531, -83045191527669, -79018053937103, -75243204428480, -71335057748858, -67301040574536, -63314251020404, -59282589497905, -55329412553388, -51631165769757, -48054289817547, -44460165007158, -40866498417222, -37274682081795, -33721986472818, -30351316164870, -27214354194056, -24182193331013, -21136012306431, -18118325520132, -15289435091113, -12795681795291, -10640841778587, -8668153475231, -6706911238895, -4740433275488, -2933217491149, -1512166085375, -606994607952, -169505275941, -25327576861],

        [5106601547316, 12086034618434, 12245764509846, 14454992062355, 16188933545980, 17809728315463, 19417994653447, 20972666350040, 21972137779102, 22686494001979, 22953573005728, 22642603618661, 21995073054693, 21081214990801, 19987605853687, 18984145260246, 18183334261533, 17504267421746, 16917589824129, 16396884401934, 15924520456132, 15541300114785, 15227826015952, 14866641505654, 14351060290244, 13620240803133, 12639719097970, 11413221597801, 9989443177115, 8460501745650, 6939557875666, 5504571033691, 4170135101884, 2933965075994, 1836424149637, 964924348202, 393387482613, 109923077144, 16006038524],

        [-29516436031927, -59127911651617, -58133307930268, -56847074473726, -54966876161780, -52805167428473, -50317833192604, -47672301190334, -44892130687197, -42068140537090, -39228383402045, -36419346340985, -33642991734723, -30908681749013, -28210899321268, -25548418867451, -22919579275419, -20335457083370, -17811631673233, -15369690793410, -13031534415749, -10822937861415, -8775157566256, -6921232566681, -5286689403851, -3888880442201, -2735941119296, -1822226633849, -1128864347836, -631158504893, -300385235147, -102070958457, 0, 37548043146, 37481605397, 22841851402, 9344233395, 2403479699, 302326396]]

ROWS.extend(SPECIAL)



# Test rows available at each of the three cutoffs. Their caps are certified

# on the entire relevant harmonic boundaries, not by optimization output.

USED={67:(6,9),89:(1,5,6,8,9),93:(0,1,2,3,4,5,7,8,9,10,11,12)}





def apply(v,row):

    return C(sum(c*a.a for c,a in zip(row,v,strict=True)),0,

             sum(abs(c)*a.e for c,a in zip(row,v,strict=True)))/SCALE





def outer():

    for ix,row in enumerate(ROWS):

        w=sum(abs(c)*((ball(j)/4).exp()+(-ball(j)/4).exp()) for j,c in enumerate(row))/(2*SCALE)

        assert w.hi()<2400*U and sum(map(abs,row))<370*SCALE

        if ix in USED[89]:assert w.hi() < 800*U

    def segment(start,step,N,n,ids,B4):

        yy=[[] for _ in ids]

        for i in range(-1,n+2):

            z=start+step*i/N;b=basis(z);p=poisson(z)/100

            for r,j in zip(yy,ids):

                u=apply(b,ROWS[j])-p;r.append((u.a,u.e))

        slack=100*U

        for r in yy:

            def d(i):

                (a,b),(c,e),(f,g)=r[i-1:i+2]

                return abs(a-2*c+f)+b+2*e+g

            for i in range(1,n+1):

                s=192*N**4*max(sum(r[i]),sum(r[i+1]))+24*N**4*max(d(i),d(i+1))+5*U*B4

                assert s<0,(i,s/U/(192*N**4));slack=min(slack,(-s)//(192*N**4))

        log('boundary: size, minimum slack',n,slack/U)

    for t,ids in USED.items():

        segment(I*t/100,ONE,1200,600,ids,510000000)

    for t,v in ((67,89),(89,93),(93,1200)):

        ids=tuple(sorted(set(i for h in USED if h<=t for i in USED[h])))

        # A test used on the first segment is needed on all subsequent vertical segments.

        segment(HALF+I*t/100,I,1200,(v-t)*12,ids,510000000)

    segment(HALF+12*I,I,400,(65-12)*400,tuple(range(len(ROWS))),330000)

    assert 4800*4**8*100*(1+65**2)<65**8



    for idx,x,t,h in ((13,8,200,0),(14,6,400,0),(15,6,400,22),(16,6,400,0)):

        ids=(idx,)

        segment(ball(x)/100+I*h/100,I,1200,(t-h)*12,ids,510000000)

        segment(ball(x)/100+I*t/100,ONE,1200,(50-x)*12,ids,510000000)

        segment(HALF+I*t/100,I,1200,(1200-t)*12,ids,510000000)

        if h:segment(I*h/100,ONE,1200,x*12,ids,510000000)

        else:segment(ball(x)/100,ONE,1200,(50-x)*12,ids,510000000)





def escape(w,sign=1):

    # Under the no-escape hypothesis exclude ANY real pair (even central

    # excess) or a small imaginary pair by charging its multiplicity two.

    for ix,n,h in [(13,2,1),(14,2,8),(15,0,0),(16,4,19)]:

        row=[sign*c for c in ROWS[ix]];v=apply(w,row)-ball(sum(row))/SCALE

        if n==2:

            paths=[(C(0),ONE,500),(C(0),I,h*10)]

        elif n==4:

            # Harmonic maximum principle on the centrally symmetric box.

            paths=[(ball(6)/100,I,h*10),(I*h/100,ONE,60)]

        else:paths=[]

        cap=0 if not n else -10**6*U

        for a,d,l in paths:

            for k in range(l+1):

                z=a+d*k/1000 if k else a

                r=apply(basis(z),row);cap=max(cap,r.a+r.e)

        cap+=ceildiv(2700*441*U,8*10**6) if n else 0

        margin=v.a-v.e-n*cap-ceildiv(33*U,100)

        assert margin>0,(ix,margin/U)

        log('escape row, slack',ix,margin/U)



def exclude(weights,lower=135,upper=142,rows=ROWS):

    w=[apply(weights,row) for row in rows];v=[basis(I*y/10**8) for y in VY]

    p=[[apply(t,row).wide(ceildiv(21*sum(map(abs,row))*U,10**6*SCALE))

        for row in rows] for t in v]

    def available(t):

        for pat in itertools.product(range(3),repeat=3 if t==67 else 4):

            out=[]

            for i in USED[t]:

                dx=w[i]-ball(sum(rows[i]))/SCALE-sum(2*a*r[i] for a,r in zip(pat,p))

                out.append(dx.a-dx.e-ceildiv(33*U,100))

            yield tuple(out)

    def screen(t,kind,n,penalty,scope=None):

        worst=100*U

        for q in available(t):

            margin=max(b-n*h for b,h in zip(q,penalty) if not scope or h<0)

            assert margin>0,(kind,t,q);worst=min(worst,margin)

        return worst

    log('no extras: slack',screen(67,'none',0,[0]*2)/U)

    # All extra real zeros, including central excess, come in pairs.

    cap=[-10**12*U for _ in USED[89]]

    for k in range(501):

        b=basis(ball(k)/1000 if k else C(0))

        for i,j in enumerate(USED[89]):

            a=apply(b,rows[j]);cap[i]=max(cap[i],a.a+a.e)

    cap=[a+ceildiv(2200*441*U,8*10**6) for a in cap]

    log('real: one / at least two pairs',screen(89,'one',2,cap)/U,screen(89,'many',4,cap,True)/U)

    # If the TOTAL pole order in the window is at most 2, the only

    # remaining option is one simple imaginary pair; test its whole range.

    candidates=list(available(93));slack=10*U

    for left,right in ((0,lower),(upper,930),(lower,upper)):

        if (left,right)==(lower,upper):

            candidates=[q for q,pat in zip(candidates,itertools.product(range(3),repeat=4),strict=True)

                        if pat[:3]!=(1,1,1)]

        last=None

        for k in range(left,right+1):

            b=basis(I*k/1000 if k else C(0));a=[apply(b,rows[j]) for j in USED[93]]

            if last is not None:

                upper_h=[max(x.a+x.e,y.a+y.e)+ceildiv(370*441*U,8*10**6) for x,y in zip(a,last)]

                for q in candidates:

                    margin=max(t-2*h for t,h in zip(q,upper_h));assert margin>0,(k,margin/U)

                    slack=min(slack,margin)

            last=a

    log('one imaginary pair excluded cases: slack',slack/U)





def quartets(weights):

    ids=USED[93];y=[basis(I*t/10**8) for t in VY];patterns=list(itertools.product(range(3),repeat=4))

    bound=[]

    for pat in patterns:

        cols=[]

        for j in ids:

            r=ROWS[j];w=apply(weights,r)-ball(sum(r))/SCALE

            for a,t in zip(pat,y):w-=2*a*apply(t,r)

            cols.append(w.a-w.e-ceildiv((33*10**4*SCALE+16*21*sum(map(abs,r)))*U,10**6*SCALE))

        bound.append(cols)

    S=1<<16

    @cache

    def vertex(x,y):

        b=basis((ball(x)+I*y)/(100*S) if x or y else C(0))

        z=[apply(b,ROWS[j]) for j in ids];return [4*(a.a+a.e) for a in z]

    @cache

    def deriv(x):

        # Round the real coordinate upwards to the next 1/64.

        t=(x*64+100*S-1)//(100*S)

        w=(ball(t)/128).exp();v=w.inv();powers=[((w**j+v**j)*(j+4)**2).hi() for j in range(39)]

        return [ceildiv(11*sum(abs(c)*h for c,h in zip(ROWS[j],powers)),20*SCALE) for j in ids]

    def visit(a,b,c,d,left,depth):

        pts=[vertex(u,v) for u in (a,b) for v in (c,d)]

        cap=[max(q)+ceildiv(g*((b-a)**2+(d-c)**2),8*10**4*S**2) for q,g in zip(zip(*pts),deriv(b))]

        need=[]

        for k in left:

            if any(v>h for v,h in zip(bound[k],cap)):continue

            p=patterns[k][:3]

            if p==(0,0,2) and a*10>50*S and b*10<170*S and c*10>180*S and d*10<205*S:continue

            if p==(0,1,1) and b*10<70*S and c*10>210*S and d*10<220*S:continue

            need.append(k)

        if not need:return 1

        assert depth<16,(a/S,b/S,c/S,d/S,patterns[need[0]])

        u=(a+b)//2;v=(c+d)//2

        return 1+sum(visit(e,f,g,h,need,depth+1) for e,f in ((a,u),(u,b)) for g,h in ((c,v),(v,d)))

    count=visit(0,50*S,0,93*S,list(range(81)),0);log('quartet rectangles / vertices',count,vertex.cache_info().currsize)





def residue(cap=1929,height=56):

    # kappa = F'/F(1.5) controls both test tails and relaxed cones.

    H=2048

    dz=sum(lni(i)/(i*i) for i in range(1,H+1))+(lni(H)+1)/H

    ze=sum(ONE/(i*i) for i in range(1,H+1))

    assert (dz/ze).hi()*100<58*U

    g=sum((ONE/i for i in range(1,H+1)),C(0))-lni(H)

    dig=2-2*LN2-g

    assert dig.a>dig.e and (dig+ONE/H).hi()*100<13*U

    assert (3*lni(P)-5*LNPI+5*rat('.13')+rat('5.8')).hi()<33*U

    v=3*lni(P)-5*LNPI-rat('5.8')+10*(LN2/4+lni(5)/25)

    assert v.a-v.e>22*U

    def atan(x):

        if x>1:return PI/2-atan(1/x)

        s=sum((rat(Q((-1)**k,2*k+1)*x**(2*k+1)) for k in range(80)),C(0))

        return s.wide(ceildiv(U*x.numerator**161,161*x.denominator**161))

    # Horizontal right edge .71, comparison line .66, buffer 2.5.

    assert height==56 and 71**2>=2*50**2

    assert 1308**2+2925**2<3210**2

    assert (3*lni(P)+5*(rat('32.1').log()+rat('.077')-LNPI)).hi()<44*U

    assert 20*rat('7.25').log().hi()<40*U

    near=atan(Q(250,116))+atan(Q(1850,116));side=atan(Q(50,116))+atan(Q(1850,116))

    assert near.lo()*85>PI.hi()*71 and side.lo()*170>PI.hi()*71

    D=Q(116,100);d=Q(121,100)

    assert d*d*(1+D**2/4)/(2*D)<Q(85,100)

    assert (24*PI-85*ball(21*44+40)/1600).lo()>24*U

    cost=(atan(Q(250,116))+atan(Q(11450,116)))

    assert cost.lo()*100>269*U and (117*44+40)*100<269*cap

    # Gamma rotation by pi/2-2/t. On [40,56] use t^.21 <= 56^.21.

    assert 2-Q(8,6*40**2)>Q(199,100) and (1+Q(100,21))**2<34

    u=(2+rat('.21')*lni(56)-rat('2.21')*(LNPI+rat('1.99').log())).exp()

    assert u.hi()*5<2*U

    right=(lni(P)*121/100).exp()*34

    assert (right*56**2*ball(-24).exp()*rat('1.42')/PI).hi()<U

    assert (right*40**3*ball(-60).exp()).hi()*10**12<U

    log('residue: height <',height,'and modulus > 78 /',cap)





def gp_output(src):

    r=subprocess.run(['gp','-fq','-s','2G'],input=src,text=True,capture_output=True,check=True)

    if r.stderr:raise ArithmeticError(r.stderr[:500])

    return [json.loads(s) for s in r.stdout.splitlines()]





def periods():

    # Fixed-point Farey period engine from the earlier SF check; coefficients

    # here supplied independently by GP ellan, no external target-degree input.

    def model(row):

        _, n, a, b, _ = row





        abc = a * b * (a + b)

        assert (

            0 < a < b and gcd(a, b) == 1 and abc % 32 == 0 and prod(sp.factorint(abc)) == n

        )

        roots = [a, b, -a - b]

        B = next(t for t in roots if not t % 2)

        A = next(t for t in roots if t % 2)

        if A % 4 == 1:

            A, B = -A, -B

        assert A % 4 == 3 and B % 32 == 0 and abs(A * B * (A + B)) == abc

        assert gcd(A * A + A * B + B * B, n) == 1

        return A, B





    @cache

    def params(n):



        primes = tuple(sp.factorint(n))

        assert prod(primes) == n and 2 in primes and any(p % 4 == 3 for p in primes)

        index = prod(p + 1 for p in primes)

        assert index % 12 == 0

        D = 1 + index // 12 - 2 ** (len(primes) - 1)

        b = index // 6

        m = max(2 * b, 4 * D)

        k = (isqrt(m - 1) + 2) // 2

        wide = 1 + int(sp.integer_nthroot(n**4 - 1, 3)[0])

        assert (

            4 * (k - 1) ** 2 < m <= 4 * k * k

            and (wide - 1) ** 3 < n**4 <= wide**3

            and wide >= max(m, 10 * n)

        )

        return primes, index, D, b, m, k, wide





    BITS = 190

    ONE = 1 << BITS

    H = 5040  # kills differential denominators; see report. Not a Manin constant.





    def pi_floor():

        def arctan(d):

            x = sum(Q((-1) ** k, (2 * k + 1) * d ** (2 * k + 1)) for k in range(56))

            return x, x + Q(1, 113 * d**113)



        x, y = arctan(5)

        v, w = arctan(239)

        lo = int(ONE * (16 * x - 4 * w))

        assert lo == int(ONE * (16 * y - 4 * v))

        return lo





    PI = pi_floor()





    def cmul(x, y):

        a, b = x

        c, d = y

        return ((a * c - b * d) >> BITS, (a * d + b * c) >> BITS)





    @cache

    def exp_step(h, imag):

        t = 2 * PI // h

        x = (0, t) if imag else (-t, 0)

        term = (ONE, 0)

        r, i = term

        for k in range(1, 109):

            u, v = cmul(term, x)

            term = u // k, v // k

            r += term[0]

            i += term[1]

        return r, i





    @cache

    def unit_roots(n):

        assert n in (2534,53130)

        step = exp_step(n, True)

        roots = [(ONE, 0)]

        for _ in range(1, n):

            roots.append(cmul(roots[-1], step))

        return roots





    def dft(a, roots, factors):

        """Mixed radix positive-exponent DFT, fixed-point integer arithmetic."""

        if len(a) == 1:

            return a

        r = factors[0]

        h = len(a)

        m = h // r

        stride = len(roots) // h

        sub = [dft(a[i::r], roots, factors[1:]) for i in range(r)]

        out = sub[0] * r

        for i in range(1, r):

            part = sub[i]

            for k in range(h):

                x, y = out[k]

                u, v = cmul(part[k % m], roots[(i * k % h) * stride])

                out[k] = x + u, y + v

        return out





    def primitive_values(n, a):

        primes, index, *_ = params(n)

        roots = unit_roots(n)

        vals = {}

        for h in sp.divisors(n):  # cusp widths at n, never new levels

            ps = [p for p in primes if h % p == 0]

            w = prod(-a[p] for p in ps)

            assert abs(w) == 1 and prod(ps) == h

            step = exp_step(h, False)[0]

            radial = ONE

            bins = [0] * h

            for i in range(1, 10 * h + 1):

                radial = radial * step >> BITS

                bins[i % h] += w * a[i] * radial // i

            vals[n // h] = dft([(b, 0) for b in bins], roots, ps)

        assert sum(map(len, vals.values())) == index

        return vals





    def scales(A, B):

        # Fixed-point intervals for H/(real or imaginary primitive period of the minimal model).

        l, m, r = sorted((0, A, -B))

        assert 1 <= r - l < 10**8

        out = []

        for t in (r - m, m - l):

            lo = isqrt(t * ONE**2)

            hi = isqrt((r - l) * ONE**2) + 1

            x, y = lo, hi - 1

            X, Y = lo + 1, hi

            for _ in range(20):

                x, y = isqrt(x * y), (x + y) // 2

                X, Y = isqrt(X * Y) + 1, (X + Y + 1) // 2

            low = H * x * ONE // (2 * (PI + 1))

            high = 1 + H * Y * ONE // (2 * PI)

            assert 0 < low <= high <= 10**7 * ONE and high - low < 10**10

            out.append(low)

        return out





    def wedge(x, y):

        return x[0] * y[1] - x[1] * y[0]





    def lattice_index(points):

        # Combine rows to (d,b) with d the gcd of x-coordinates. Then all

        # other x-coordinates can be cleared, and the remaining y gcd suffices.

        u, v = 0, 0

        for x, y in points:

            if (not u and not x) or (u and x % u == 0):

                continue

            s, t, g = map(int, sp.gcdex(u, x))

            assert s * u + t * x == g and g > 0

            u, v = g, s * v + t * y

        assert u > 0

        index = 0

        for x, y in points:

            assert x % u == 0

            index = gcd(index, u * y - v * x)

        assert index > 0

        return index





    def period_degree(row, a):

        """Recover the period lattice and its oriented cup product. No degree input in calculation."""

        A, B = model(row)

        n = row[1]

        vals = primitive_values(n, a)

        sx, sy = scales(A, B)



        def label(c, d):

            s = gcd(c, n)

            h = n // s

            return s, d * pow(c, -1, h) % h



        def integral(key, opp):

            x, y = vals[key[0]][key[1]]

            u, v = vals[opp[0]][opp[1]]

            return x - u, y - v



        # Each edge is g(infinity) -> g(0). Use the star from the cusp s=1.

        tree = {s: integral((1, s % n), label(s, -1)) if s != 1 else (0, 0) for s in vals}

        edges = {}

        for s in vals:

            h = n // s

            inv = pow(h, -1, s)

            for j in range(h):

                c = s

                d = (s * j + h * inv) % n

                key = (s, j)

                assert label(c, d) == key

                opp = label(d, -c)

                nxt = label(-d, c + d)

                x, y = integral(key, opp)

                u, v = tree[s]

                t, w = tree[opp[0]]

                # Round closed periods only. Absolute error < 10^-10 (report).

                rx, ry = (x + u - t) * sx, (y + v - w) * sy

                x = (rx + ONE**2 // 2) // ONE**2

                y = (ry + ONE**2 // 2) // ONE**2

                assert max(abs(rx - x * ONE**2), abs(ry - y * ONE**2)) * 10**10 < ONE**2

                edges[key] = (opp, nxt, (x, y))

        total = 0

        for key, (opp, nxt, P) in edges.items():

            back, _, T = edges[opp]

            _, third, R = edges[nxt]

            _, first, S = edges[third]

            assert back == key and first == key and len({key, nxt, third}) == 3

            assert T == (-P[0], -P[1]) and (P[0] + R[0] + S[0], P[1] + R[1] + S[1]) == (

                0,

                0,

            )

            total += wedge(P, R)

        idx = lattice_index([P for _, _, P in edges.values()])

        assert abs(total) % (6 * idx) == 0

        return abs(total) // (6 * idx), idx, abs(total) // 6







    for row,ratio in [((3,2534,7,32761,49500),2),((21,53130,121,48234375,1579253760),2),((22,53130,15625,48384,3833856),4)]:

        A,B=model(row);n=row[1];co=[1,(B-A-1)//4,0,-A*B//16,0]

        src=f'E=ellinit({co});print(ellglobalred(E)[1]);print(ellan(E,{10*n}));\n'

        c,data=gp_output(src);assert c==n and len(data)==10*n

        deg,idx,area=period_degree(row,[0]+data);assert deg==row[-1] and idx==ratio*H**2

        x,y=scales(A,B)

        lo=Q(idx*ONE**4,4*(PI+1)**2*(x+10**10)*(y+10**10))

        hi=Q(idx*ONE**4,4*PI**2*x*y);assert lo<hi and lo*10**15//1==hi*10**15//1 and hi-lo<Q(1,10**30)

        log('Frey: id, optimal degree, area ratio, floor(1e15*delta)',row[0],deg,ratio,lo*10**15//1)





ENGINE=r'''

cf(a,m,d,f,C,q)={my(p=gcd(a,d),w=f*(a/p)/gcd(f,a/p)^2);if(m%w==0,(-1)^omega(p)*w*C[p*m/w+1,q])};

hsq(X)={my(d=denominator(X),A=d*X,C=matdet(A*A~),D=matdet(mathnf(A))); if(C%D^2,error("height"));C/D^2};

rt(x,k)={my(r=round(10000*x^(1/(2*k))));if(!((2*r-1)^(2*k)<=20000^(2*k)*x&&20000^(2*k)*x<(2*r+1)^(2*k)),error("root"));r};

heights(Y)={

 my(g=matsize(Y)[1],m=matsize(Y)[2],r=m-g,K=matkerint(Y),A=K~*K,H=hsq(Y),G=qfgaussred(A),D=vector(r,i,G[i,i]),E=vecsort(D,,4),ii=Vec(matindexrank(Y)[2]),R=List(),low=1,up=1);

 my(F=G-matdiagonal(D)+matid(r));if(F~*matdiagonal(D)*F!=A,error("GS"));

 if(matdet(A)!=H||Y*K||matsize(K)[2]!=r||prod(i=1,r,D[i])!=H,error("saturation"));

 ii=concat(ii,setminus([1..m],Set(ii)));

 for(k=1,r,low*=D[r+1-k];up*=E[k];if(low>up||up>E[1]^k,error("exterior"));

  if(k==1||k==(r+3)\4||k==(r+1)\2||k==(3*r+3)\4||k==r,

   my(D1=hsq(vecextract(Y,ii[1..m-k])));if(H/D1>up,error("coordinate"));

   listput(R,[k,rt(H/D1,k),rt(low,k),rt(up,k),H,D1,numerator(low),denominator(low),numerator(up),denominator(up)])));

 return(Vec(R));

};

comparison(N,X,A)={

 my(all=ellsearch(N),seen=List(),g=matsize(X)[1],B=matsize(X)[2],M=mfinit([N,2],0),d=mfdim(M),hx=mathnf(X),ha=mathnf(A),out=List());

 for(i=1,#all,

  my(E=ellinit(all[i][2]),a=ellan(E,B),v,J,Y,H,L,q,rx,ra,R,S);

  if(setsearch(Set(Vec(seen)),a),next);listput(seen,a);

  v=matinverseimage(X~,a~);if(#v!=g||X~*v!=a~,error("target"));J=matid(d);

  forprime(p=2,100,if(N%p,J=J*matker((mfheckemat(M,p)~-ellap(E,p))*J));if(matsize(J)[2]==1,break));

  if(matsize(J)[2]!=1,error("simple"));Y=vectorv(g,j,if(j>g-d,J[j-g+d,1]));Y/=v~*Y;

  rx=denominator(hx^-1*Y);ra=denominator(ha^-1*Y);

  [R,S]=msfromell(E);L=mslattice(R,Mat([S[1],S[2]]));H=mspetersson(R,L);q=abs(H[1,2]);

  if(q!=rx||q!=ra||H!=-H~,error("degree"));listput(out,q));

 return(vecsort(Vec(out)));

};

checklevel(N,job)={

 my(P=Vec(factor(N)[,1]),l=#P,divs=divisors(N),T=#divs,B=prod(i=1,l,P[i]+1)\6,b=B\T,X=List(),A=List(),idx,g);

 for(i=1,T,my(d=divs[i],mf=mfinit([d,2],0),r=mfdim(mf),t=divisors(N/d),C);

  if(!r,next);C=mfcoefs(mf,max(B,b*d));

  for(j=1,#t,my(f=t[j]);for(q=1,r,

    listput(X,vector(B,n,if(n%f==0,f*C[n/f+1,q])));

    listput(A,vector(b*T,n,cf(divs[(n-1)%T+1],(n-1)\T+1,d,f,C,q)));

  )));

 g=#X;X=matrix(g,B,i,j,X[i][j]);A=matrix(g,b*T,i,j,A[i][j]);

 if(matrank(X)!=g||matrank(A)!=g||g!=mfdim([N,2],1),error("rank"));

 idx=mathnf(A)^-1*mathnf(X);if(denominator(idx)!=1,error("index"));idx=abs(matdet(idx));

 if(job==1,print([N,g,B,T,idx,comparison(N,X,A)]),print([N,g,B,T,idx,heights(X),heights(A)]));

};

for(i=1,29,checklevel([11,14,15,17,19,21,26,30,33,34,35,37,38,39,42,43,46,51,53,55,57,58,66,70,78,102,105,110,114][i],1))

for(i=1,7,checklevel([37,66,70,110,210,330,690][i],2))

'''

EXPECTED=[(37, 1, [[[1, 18028, 19272, 19272], [2, 14428, 18988, 18988], [3, 15334, 18415, 18415], [4, 17239, 17239, 17239]], [[1, 15275, 15275, 15811], [2, 15383, 15383, 15651], [3, 14510, 15525, 15525], [4, 15167, 15167, 15167]]]),

          (66, 72, [[[1, 16502, 22564, 22564], [4, 15490, 20075, 21821], [8, 16986, 19573, 21032], [12, 17955, 19771, 20454], [15, 20113, 20113, 20113]], [[1, 13760, 14973, 20000], [4, 14043, 17197, 19217], [8, 16406, 16406, 18086], [12, 15802, 16265, 17311], [15, 16790, 16790, 16790]]]),

          (70, 40, [[[1, 18763, 19415, 22783], [4, 15327, 19652, 22036], [8, 15591, 19830, 21384], [12, 17612, 20164, 20848], [15, 20492, 20492, 20492]], [[1, 12746, 15218, 20000], [4, 13341, 15056, 18612], [8, 14438, 15566, 17692], [12, 15973, 15973, 17022], [15, 16548, 16548, 16548]]]),

          (110, 1600, [[[1, 21261, 21261, 26863], [6, 16808, 22136, 26355], [11, 17880, 22013, 25197], [16, 18277, 22978, 24322], [21, 23548, 23548, 23548]], [[1, 16112, 27386, 27386], [5, 17672, 20472, 21669], [9, 18998, 19963, 20761], [13, 18644, 19497, 20125], [17, 19577, 19577, 19577]]]),

          (210, 345664972800000, [[[1, 17809, 22595, 43434], [14, 17630, 21175, 37776], [28, 19591, 21365, 32921], [42, 20619, 23764, 28868], [55, 26534, 26534, 26534]], [[1, 14389, 14389, 29778], [14, 15602, 15602, 26742], [28, 16107, 16540, 23277], [42, 17315, 17787, 21207], [55, 19609, 19609, 19609]]]),

          (330, 625816214470656000000000, [[[1, 19693, 22977, 65820], [20, 17378, 20608, 56365], [40, 19077, 21222, 41923], [60, 21263, 24336, 33795], [79, 29868, 29868, 29868]], [[1, 14153, 14153, 37417], [20, 15343, 15382, 29448], [40, 16866, 17215, 26498], [60, 18691, 19346, 23699], [79, 21328, 21328, 21328]]]),

          (690, 36312386146769197335148756992000000000000000000000, [[[1, 21274, 21274, 173562], [38, 18314, 20067, 115558], [76, 20222, 21401, 63268], [114, 22314, 25306, 45109], [151, 36858, 36858, 36858]], [[1, 16061, 16864, 48170], [38, 17559, 17588, 39969], [76, 18459, 18464, 32565], [114, 20426, 21399, 27451], [151, 24536, 24536, 24536]]])]





def root_check(q,n,k):

    assert (2*n-1)**(2*k)<=20000**(2*k)*q<(2*n+1)**(2*k)





def modular():

    results=gp_output(ENGINE);assert len(results)==36

    digest_check(str(results[:29]).encode(),'c22a175d1f8b085b3a4032e55beabb7a1161b7119f188652295590ee925d64b7')

    assert sum(len(t[-1]) for t in results[:29])==43

    log('all-cusps, infinity and modular-symbol cups: 43/43')

    for r,(N,index,summary) in zip(results[29:],EXPECTED,strict=True):

        assert r[0]==N and r[4]==index

        for data,signature in zip(r[5:],summary,strict=True):

            assert [row[:4] for row in data]==signature

            for k,x,b,c,h,w,ln,ld,un,ud in data:

                root_check(Q(h,w),x,k);root_check(Q(ln,ld),b,k);root_check(Q(un,ud),c,k)

                assert Q(ln,ld)<=Q(un,ud) and Q(h,w)<=Q(un,ud)

        log('core level, lattice index, rounded ladder',N,index,summary)





def algebra(coeff=201728,adams=5):

    x=sp.Symbol('x');q=x*(x*x-1)*(x*x-4);pairs=[]

    for t in range(-5,6):

        for p in range(-8,9):

            d=t*t-4*p

            if d<=0 or isqrt(d)**2==d or 32-t*t-d<0 or (32-t*t-d)**2<4*t*t*d:continue

            pairs.append((t,p));q*=x*x-t*x+p

    assert len(pairs)==20

    a=[1,x]

    for _ in range(2,46):a.append(sp.expand(x*a[-1]-2*a[-2]))

    q=sp.expand(q);u=[]

    for j in range(45,-1,-1):

        b=q.coeff(x,j);q=sp.expand(q-b*a[j]);u.append(b)

        assert j%2 or not b

    assert q==0 and u[0]==1 and u[-2]==coeff

    log('quadratic trace polynomial: factors, degree, a2 coefficient, rank cap',len(pairs),45,u[-2],4*2**90)

    t=sp.Symbol('t');psi=[2,t];sym=[1,t]

    for j in range(2,32):

        psi.append(sp.expand(t*psi[-1]-psi[-2]));sym.append(sp.expand(t*sym[-1]-sym[-2]))

        if sp.isprime(j):assert all(k%j==0 for k in sp.Poly(t**j-psi[-1],t).all_coeffs())

    assert sp.expand(psi[5]-sym[5]+sym[3])==0

    assert sp.expand(t**5-psi[5]-adams*(sym[1]+sym[3]))==0

    ph=(1+sp.sqrt(5))/2

    for k in (3,5):

        assert sp.simplify(sum(sym[k].subs(t,v) for v in (-ph,1-ph)))==0

    for i in range(1,6):

        for j in range(1,6):

            def k(r):return [0]+[Q(math.comb(r-1,l-1)*(-1)**l,factorial(l)) for l in range(1,r+1)]

            assert sum(b*c*factorial(h+l-1) for h,b in enumerate(k(i)) for l,c in enumerate(k(j)) if h and l)==Q(int(i==j),i)





def archive(cubic=24,dip=393,index=2):

    x,y,t=sp.symbols('x y t');i=sp.I;u=t*t-1;v=2*t;w=i*(t*t+1)

    f=[u+v+w,-u+v-w,-u-v+w,u-v-w]

    def check(rows,n,c):

        z=[sp.expand(a**n*b) for a,b in zip(rows,c,strict=True)]

        assert sum(z)==0 and all(a+b!=0 for a,b in itertools.combinations(z,2));return z

    Z=check(f,5,[1]*4);assert sp.expand(sum(a**3 for a in f)-cubic*u*v*w)==0

    mat=sp.Matrix(3,3,lambda j,k:sp.diff(Z[k],t,j))

    wr=sp.cancel(mat.det()/prod(f)**3);assert wr in (2400*i,-2400*i)

    log('Q5 displayed order Wronskian quotient',wr)

    check([x,y,2*x+y,-3*x-2*y],1,[1]*4);check([x+y,x-y,x,y],2,[1,1,-2,-2])

    for n,a,b,d,F in ((3,t*t+21,(t*t-21)/2,4,2*t),(4,i*(t*t+6),t*t-6,1,2*t)):

        check([F+a,F-a,d*F+b,d*F-b],n,[1,1,-1,-1])

    # Degree 7 additive identity; coefficients of t and of 1 modulo 7.

    for r in [(1,1,0,-2),(0,1,1,-2)]:assert sum(r)%7==0

    assert all((a+c)%7 or (b+d)%7 for (a,b),(c,d) in itertools.combinations([(1,0),(1,1),(0,1),(-2,-2)],2))

    zz=[1]

    for _ in range(63):

        a=zz[-1]*2;zz.append(a^67 if a>=64 else a)

    assert zz[-1]==1 and len(set(zz[:-1]))==63

    f=(0,1,2,4);g=(0,2,6,33)

    T=[[zz[k%63] for k in (9*a,8*a+b,a+8*b,9*b)] for a,b in zip(f,g)]

    assert all(not(a^b^c^d) for a,b,c,d in zip(*T)) and len(set(map(tuple,T)))==4

    assert (8**3+1)*9-3*9**2==4374

    a=[-15625,13750,-5775,1460,-231,22];r,s=1,0;seq=[]

    assert sp.expand((t-5)**2*(t*t-6*t+25)**2)==t**6-sum(b*t**i for i,b in enumerate(a))

    for k in range(394):

        seq.append((100*k+20)*(5**k-r)-50*s);r,s=3*r-4*s,4*r+3*s

    assert seq[:6]==[0,40,5840,75240,500640,1904040]

    assert all(sum(b*c for b,c in zip(a,seq[k:k+6]))==seq[k+6] for k in range(388))

    assert min(seq[:dip])==0 and seq[dip]<0 and 2*PI.hi()<7*U

    # atan(4/3) = pi/4+atan(1/7); certify a convergent by Legendre.

    ang=PI/4+sum(((-1)**k*ONE)/((2*k+1)*7**(2*k+1)) for k in range(25))

    z=ang.wide(ceildiv(U,7**51))/(PI*2)*393-58

    assert z.a>z.e and z.hi()*786<U

    assert all(sp.Poly(h,t,modulus=2).is_irreducible for h in (t,t+1,t**2+t+1,t**3+t+1,t**3+t**2+1))

    assert 4**30>=2048*3**30 and 4**25<2048*3**25

    # Squarefree layer A and longer exponent box C. No huge binomials needed.

    for p in (2,3,5,19):

        n=1024;b=1

        while p**(b+1)<=n:b+=1

        d=(n+1)*b//2;h=1

        while p**h<d+1:h+=1

        count=sum(int(sp.mobius(d//j))*p**j for j in sp.divisors(d))//d

        m=ceildiv(2*count*h,d)

        assert 2*d*count>=p**d and m<=count and m*d>=count*h

        assert 2*count<=(d+1)*m and LN2.a-LN2.e>U//2

        assert (count//m)**(n+1)>p**(d+1)*2**(n+1)

    # Lie algebra identities, parity/index and norm exceptions.

    M=[sp.Matrix(z) for z in ([[0,1],[-1,0]],[[1,0],[0,-1]],[[0,1],[1,0]])]

    row=lambda x:sp.Matrix([(x[0,1]-x[1,0])/2,x[0,0],(x[0,1]+x[1,0])/2])

    ad=[sp.Matrix.hstack(*(row(a*b-b*a) for b in M)) for a in M]

    G=sp.Matrix(3,3,lambda k,h:sp.trace(ad[k]*ad[h]));assert G==sp.diag(-8,8,8)

    assert abs(sp.Matrix([[1,0,1],[0,1,0],[-1,0,1]]).det())==index

    for A,B,D in ((1,0,1),(1,1,1),(1,0,163),(2,1,3)):

        v=[A+D,D-A,B];d=4*A*D-B**2;assert v[0]**2-v[1]**2-v[2]**2==d

        J=sum((a*b for a,b in zip(v,ad)),sp.zeros(3))/(2*sp.sqrt(d));S=-G*(sp.eye(3)+2*J**2)

        assert J**3==-J and S==S.T and all(S[:k,:k].det()>0 for k in (1,2,3))

    assert gcd(2,0,0)==2

    log('archive controls: Q1-Q5, F7/F64, Skolem, smooth products and CM passed')





def screen(A):

    from scipy.special import kv

    N=300000;a,b,th,_=A[:,:N+1];ph=(1+math.sqrt(5))/2

    r=a+b*ph;s=a+b*(1-ph);p=sieve(N)[1]

    def picks(u,v):return [q for q in p if 8192<=q<16384 and (a[q],b[q])==(u,v)][:8]

    X,Y=picks(0,-1),picks(1,-1);assert len(X)==len(Y)==8

    sign=np.ones(N+1,dtype=np.int64)

    for q in X+Y:sign[q::q]*=-1

    assert all(q*q>N for q in X+Y) and np.array_equal((a*sign)**2,a*a)

    assert np.array_equal(2*(a*sign)*(b*sign)+(b*sign)**2,2*a*b+b**2)

    n=np.arange(1,N+1);rows=np.stack([r,s,th,r*sign])[:,1:]

    log('finite prefix flips',X,Y)

    for deg in (0,15,30):

        y=np.exp(1j*np.pi*deg/180)/P;z=4*y**1.5*(rows@(n*kv(0,2*np.pi*y*n)))

        log('diagnostic 2ReT, ImT',deg,z.real*2,z.imag)

        assert np.max(abs(z[:2].real))<1e-11 and abs(z[2].real)>.15 and abs(z[-1].real)>1e-5

    return X+Y





def fricke_value(A,changed):

    # Integer directed enclosure: endpoints in units 2^-256, including every

    # exponential, reciprocal and Horner step. No binary/decimal float estimates.

    BITS=256

    UNIT=1<<BITS





    class Ball:

        def __init__(self,l,h=None):

            self.l=l; self.h=l if h is None else h

            assert type(self.l) is int and type(self.h) is int and self.l<=self.h



        @staticmethod

        def of(x):

            if isinstance(x,Ball): return x

            t=Q(x)*UNIT

            return Ball(t.numerator//t.denominator,-(-t.numerator//t.denominator))



        def __neg__(self): return Ball(-self.h,-self.l)

        def __add__(self,x):

            x=Ball.of(x); return Ball(self.l+x.l,self.h+x.h)

        __radd__=__add__

        def __sub__(self,x): return self+(-x)

        def __rsub__(self,x): return -self+x

        def __mul__(self,x):

            x=Ball.of(x)

            a=(self.l*x.l,self.l*x.h,self.h*x.l,self.h*x.h)

            return Ball(min(a)>>BITS,-(-max(a)>>BITS))

        __rmul__=__mul__

        def inv(self):

            assert self.l>0

            return Ball(UNIT**2//self.h,-(-UNIT**2//self.l))

        def __truediv__(self,x): return self*Ball.of(x).inv()

        def __pow__(self,n):

            if n==0: return Ball(UNIT)

            t=self**(n//2)

            return t*t*self if n%2 else t*t

        def contained(self,l,h): return Q(l)*UNIT<=self.l<=self.h<=Q(h)*UNIT

        def widen(self,r): return Ball(self.l-r.h,self.h+r.h)

        def decimal(self,d):

            def fmt(v):

                t=str(abs(v)).zfill(d+1)

                return ('-' if v<0 else '')+t[:-d]+'.'+t[-d:]

            return fmt(self.l*10**d//UNIT),fmt(-(-self.h*10**d//UNIT))





    def exp(a):

        a=Ball.of(a); assert a.contained(0,256)

        t=a/256; term=y=Ball(UNIT)

        for j in range(1,61):

            term=term*t/j; y+=term

        return Ball(y.l,y.h+Ball.of(Q(2,factorial(61))).h)**256





    def root(n):

        a=isqrt(n*UNIT**2)

        return Ball(a,a+1)





    def pi_interval():

        def atan(k):

            t=sum(Q((-1)**j,k**(2*j+1)*(2*j+1)) for j in range(64))

            return Ball(Ball.of(t).l,Ball.of(t+Q(1,129*k**129)).h)

        return 16*atan(5)-4*atan(239)





    def horner(row,N,q):

        l=h=0; lo,hi=q.l,q.h

        for i in range(N-1,-1,-1):

            t=row[i]; l+=t; h+=t

            l=(l*(hi if l<0 else lo))>>BITS

            h=-((-h*(lo if h<0 else hi))>>BITS)

        return Ball(l,h)





    def fricke(A):

        pi=pi_interval(); y=Ball.of(Q(1,P)); phi=(1+root(5))/2

        assert pi.contained('3.14159','3.14160')

        J=174; step=Q(1,12)

        rows=[[n*int(x)*UNIT for n,x in enumerate(row[1:],1)] for row in A[:3]]

        rows.extend([[c*sign[n] for n,c in enumerate(row,1)] for row in rows[:2]])

        sums=[Ball(0)]*5; count=0

        for j in range(J+1):

            a=exp(step*j); b=pi*y*(a+a.inv()); q=exp(b).inv()

            N=min(LIMIT,(120*UNIT)//b.l)

            assert N==LIMIT or (N+1)*b.l>120*UNIT

            for i,row in enumerate(rows):

                value=horner(row,N,q)

                sums[i]+=value if j else value/2

            count+=N

        factor=4*y*root(P).inv()*step

        # Bounds apply to each whole character, not the Z[phi] coordinates.

        t=exp(2*pi*y).inv()

        tail=4*y*t**(LIMIT+1)*((LIMIT+1)*(1-t).inv()+t/(1-t)**2)

        r=exp(pi*y).inv()

        trap=12*y*r/(1-r)**2/(exp(24*pi)-1)

        u=pi*y*exp((J+1)*step); R=exp(u).inv()

        grid=factor*2*R*(1+R)/(1-R)**3/(1-exp(u*step).inv())

        drop=factor*(J+1)*2*LIMIT**3*exp(120).inv()

        error=tail+trap+grid+drop

        assert tail.contained(0,'2.509479362321e-21') and error.contained(0,'2.51e-21')

        print('directed fixed-point terms per channel',count,'error x 10^21', (error*10**21).decimal(15))

        results=[(factor*z).widen(error) for z in [sums[0]+phi*sums[1],sums[0]+(1-phi)*sums[1],sums[2]]]

        for v in results[:2]:

            assert v.contained('-2.536e-21','2.536e-21') and v.l<0<v.h

        t=results[2]; S=2*root(P)*t

        assert t.contained('0.1921294476304863850766','0.1921294476304863850818')

        assert S.contained('78.7111929132040383906483','78.7111929132040383927261')

        signed=(2*factor*(sums[3]+phi*sums[4])).widen(2*error)

        assert signed.contained('.131477','.131478')

        print('signed 2T(1/P)',signed.decimal(17))

        print('T',t.decimal(25),'S',S.decimal(25))

        return S





    LIMIT=400000

    sign=[1]*(LIMIT+1)

    for p in changed:

        assert p*p>LIMIT

        for n in range(p,LIMIT+1,p):sign[n]*=-1

    return fricke(A)





def negative_controls(w,files):

    controls=[

        ('ten moment corruption',lambda:digest_check(Path('moments10.txt').read_bytes()+b'x',SUMDIG)),

        ('six moment corruption',lambda:digest_check(files[0].read_bytes()+b'!',MDIG[0])),

        ('reversed escape inequality',lambda:escape(w,sign=-1)),

        ('remove test rows',lambda:exclude(w,rows=[[0]*39 for _ in ROWS])),

        ('raise lower cut',lambda:exclude(w,lower=139)),

        ('lower upper cut',lambda:exclude(w,upper=138)),

        ('zero count',lambda:residue(cap=1900)),

        ('quadratic recurrence',lambda:algebra(coeff=201727)),

        ('Adams identity',lambda:algebra(adams=-5)),

        ('cubic sum',lambda:archive(cubic=0)),

        ('Skolem dip',lambda:archive(dip=392)),

        ('Lie index',lambda:archive(index=1)),

        ('quotient rounding',lambda:root_check(Q(13,4),18027,1)),

    ]

    for name,run in controls:

        try:run()

        except AssertionError:log('rejected',name)

        else:raise AssertionError('mutation accepted: '+name)

    log('rejected controls',len(controls))





if __name__=='__main__':

    cli=argparse.ArgumentParser(description=__doc__)

    cli.add_argument('--selftest',action='store_true',help='also require rejection of corrupt certificates')

    args=cli.parse_args()

    algebra();archive();residue()

    A=binary(4000000);w=weights(A);cones(w);exclude(w);quartets(w);escape(w)

    files=ensure_mom(A)

    if args.selftest:negative_controls(w,files)

    vproof(A,files);outer()

    changed=screen(A);fricke_value(A[:,:400001],changed)

    periods();modular();log('PASS R4')
