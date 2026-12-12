#!/usr/bin/env python3
"""Wave 20 R4. Certified spin derivative, transport and spectral controls.

See the companion report for proofs, data pins and replay options. Build in a
fresh private working directory. Large stages checkpoint integer shards only.
"""
from pathlib import Path
from hashlib import sha256
from math import comb, isqrt, factorial
from array import array
import argparse, subprocess, sys, json

P=41959
M=2_000_000
ST=4_000_000
STOP=12_000_000_000

# Scalar determinant chart from the R2 spin-six engine. Montgomery reduction
# and all modular products have been re-budgeted for p < 80 billion.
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
#include <string>
#include <chrono>
int main(int argc,char**argv){
 const long lo=atol(argv[1]),hi=atol(argv[2]),step=4000000;
 assert(lo>=0&&hi<=80000000000L&&hi>lo&&!(lo%step)&&!(hi%step));
 vector<int> ps;for(long a=2;a*a<=hi;a++){bool good=true;for(long q:ps){if(q*q>a)break;if(!(a%q)){good=false;break;}}if(good)ps.push_back(a);}
 const auto start=chrono::steady_clock::now();
 #pragma omp parallel for schedule(dynamic)
 for(long l=lo;l<hi;l+=step){
   string path="p"+to_string(l)+".bin",temp=path+".part";
   if(FILE*f=fopen(path.c_str(),"rb")){fclose(f);continue;}
   vector<int8_t> A(step/2,1);for(long q:ps)if(q>2){long a=max(q*q,((l+q-1)/q)*q);if(!(a&1))a+=q;
     for(long j=a;j<l+step;j+=2*q)A[(j-l)/2]=0;}
   vector<int8_t> B;
   for(long k=0;k<step/2;k++)if(A[k]){long j=l+2*k+1;B.push_back(j==P||j==1?0:trace(j));}
   FILE*f=fopen(temp.c_str(),"wb");assert(f);assert(fwrite(B.data(),1,B.size(),f)==B.size());assert(!fclose(f));assert(!rename(temp.c_str(),path.c_str()));
   if(!(l%200000000)){fprintf(stderr,"%ld %.1f\n",l,chrono::duration<double>(chrono::steady_clock::now()-start).count());}
 }
}
'''


def compile_stage(src):
    name='engine'+sha256(src.encode()).hexdigest()[:16]
    if not Path(name).is_file():
        subprocess.run(['g++','-O3','-march=native','-fopenmp','-std=c++17','-x','c++','-','-o',name],input=src,text=True,check=True)
    return './'+name


def generate(lo,hi):
    subprocess.run([compile_stage(FAST6),str(lo),str(hi)],check=True)

CAP=48_000_000_000
CHUNK=4_000_000_000
W=30
FRAC=100
PRIME='beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b'
COEFF='efe3235f1a0564f94728769bdf61da8c2047c7819ef37767a3fb0260be3fdfe7'

MOM=r'''
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <cassert>
#include <string>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <omp.h>
using namespace std;
using I=__int128_t;using U=__uint128_t;
constexpr long N=48000000000L,step=4000000L,D=512*29,K=30;
constexpr long root=219089L;
static_assert(root*root<N&&(root+1)*(root+1)>=N);
struct bin{long mass;I t[K];};
vector<pair<int,vector<int>>> parts;
vector<pair<int,int>> cof;
long lo,hi;
inline void add(bin *m,long n,long v){
 int z=max(0,63-__builtin_clzll(n)-9);long b=(n>>z)<<z;
 int k=(n>>z)+z*512; long h=n-b;
 assert(n>0&&n<N&&k<D&&z<=26&&labs(v)<100000000);
 bin &a=m[k];a.mass+=labs(v);assert(a.mass<(1L<<26));
 U t=U(1)<<100;for(int j=0;j<K;j++){a.t[j]+=v*I(t);t=(t*h)>>z;}
}
void smooth(bin *m,long n,long v,int first){
 if(n>=lo&&n<hi)add(m,n,v);
 long limit=(hi-1)/n;
 for(int j=first;j<(int)parts.size();j++){
  long p=parts[j].first;if(p>limit)break;
  const auto &a=parts[j].second; long t=p;
  for(int k=1;t<=limit;k++){
   assert(k<(int)a.size());if(a[k])smooth(m,n*t,v*a[k],j+1);
   if(t>limit/p)break;t*=p;
  }
 }
}
int main(int argc,char**argv){
 lo=atol(argv[1]);hi=atol(argv[2]);long pmin=atol(argv[3]),pmax=atol(argv[4]);
 string old=argv[5];int threads=omp_get_max_threads();
 assert(lo>=0&&lo<hi&&hi<=N&&pmin>=0&&pmax<=hi&&pmin%step==0&&pmax%step==0);
 vector<int> c(root+1);c[1]=1;int p;
 while(scanf("%d",&p)==1){assert(p<=root);vector<int> vals{1};
  for(long t=p;t<N;){int u;assert(scanf("%d",&u)==1);vals.push_back(u);
   if(t<=root)for(long k=1;k*t<=root;k++)if(k%p)c[k*t]=c[k]*u;
   if(t>(N-1)/p)break;t*=p;
  }
  parts.emplace_back(p,vals);
 }
 for(int i=1;i<=root;i++)if(c[i])cof.emplace_back(i,c[i]);
 assert(parts.size()>17500&&cof.size()>30000);
 vector<bin> bins(D*threads);
 if(!pmin){fprintf(stderr,"smooth %ld %ld\n",lo,hi);smooth(bins.data(),1,1,0);}
 long cnt=0,nonzero=0;
 #pragma omp parallel for schedule(dynamic) reduction(+:cnt,nonzero)
 for(long l=pmin;l<pmax;l+=step){
   bool dense=(l<12000000000L&&old!="-");
   string path=(dense?old+"/t":"p")+to_string(l)+".bin";
   vector<int8_t> A(step/2,1),T(step/2);FILE*f=fopen(path.c_str(),"rb");assert(f);
   long sz=fread(T.data(),1,T.size(),f);assert(fgetc(f)==EOF);fclose(f);
   for(auto &v:parts){long q=v.first;if(q==2)continue;if(q*q>=l+step)break;
    long a=max(q*q,(l+q-1)/q*q);if(!(a&1))a+=q;
    for(long x=a;x<l+step;x+=2*q)A[(x-l)/2]=0;}
   bin *m=bins.data()+D*omp_get_thread_num();long idx=0;
   for(long k=0;k<step/2;k++)if(A[k]){
     long x=l+2*k+1;assert(idx<sz);int tr=T[dense?k:idx];idx++;
     if(x==1)continue;cnt++;
     if(x<=root){assert((x==41959?0:c[x])==tr);continue;}
     if(!tr)continue;assert(abs(tr)==1||abs(tr)==6);nonzero++;
     for(auto [n,a]:cof){long h=x*n;if(h>=hi)break;if(h>=lo)add(m,h,tr*a);}
   }
   assert(sz==(dense?step/2:idx));
 }
 fprintf(stderr,"primes %ld large nonzero %ld\n",cnt,nonzero);
 for(int j=1;j<D;j++){
   long mass=0;for(int k=0;k<threads;k++)mass+=bins[k*D+j].mass;if(!mass)continue;
   assert(mass<(1L<<26));int z=max(0,j/512-1);long b=long(j-z*512)<<z;
   printf("%ld %ld %ld",b,1L<<z,mass);
   for(int i=0;i<K;i++){I v=0;for(int k=0;k<threads;k++)v+=bins[k*D+j].t[i];printf(" %ld %lu",long(v>>64),(unsigned long)v);}
   puts("");
 }
}
'''


def read_packet(path):
    raw=(path/'prime_traces.csv').read_bytes()
    buf=[(path/f'a{i}.i32').read_bytes() for i in (0,1)]
    assert sha256(raw).hexdigest()==PRIME and sha256(b''.join(buf)).hexdigest()==COEFF
    a,b=(array('i',z) for z in buf); assert sys.byteorder=='little' and len(a)==len(b)==M+1
    rows=[tuple(map(int,row.split(b','))) for row in raw.splitlines()]
    assert len(rows)==148933 and all((a[p],b[p])==(x,y) for p,_,_,x,y in rows)
    return a,b,rows


def local(p,order):
    if p==P:return [1,2,1]
    if order in (1,2):return [comb(6,j)*(-1 if order==1 else 1)**j for j in range(7)]
    if order==4:return [1,0,3,0,3,0,1]
    if order in (3,6):return [1,0,0,(-2 if order==3 else 2),0,0,1]
    assert order in (5,10)
    t=1 if order==5 else -1
    return [1,-t,0,0,0,-t,1]


def pp_table(rows):
    out=[]
    for p,order,*_ in rows:
        if p*p>=CAP:break
        pol=local(p,order); v=[1];x=p
        while x<CAP:
            v.append(-sum(a*v[-k] for k,a in enumerate(pol) if k and k<=len(v)))
            x*=p
        out.append(' '.join(map(str,[p]+v[1:]))+'\n')
    return ''.join(out)


def shards(packet,source,first,last):
    rows=read_packet(packet)[2]; inp=pp_table(rows); exe=compile_stage(MOM)
    for j in range(first,last):
        if not j:args=[1,STOP,0,STOP]
        elif j==1:args=[STOP,CAP,0,STOP]
        else:args=[STOP,CAP,STOP+(j-2)*CHUNK,STOP+(j-1)*CHUNK]
        f=Path(f'mom{j}.txt');tmp=f.with_suffix('.partial')
        if not f.exists():
            print('start',j,args,flush=True)
            with tmp.open('w') as fp:
                subprocess.run([exe,*map(str,args),str(source)],input=inp,text=True,check=True,stdout=fp)
            tmp.replace(f)
        print(j,sha256(f.read_bytes()).hexdigest(),flush=True)

from flint import arb as A, acb as C, arb_mat as AM, acb_mat as CM, acb_poly, ctx

# Least squares on a curved contour proposes a dyadic even multiplier. No
# assertion about optimality, nor any dependence on solve accuracy in the proof.
PMAX=36_000_000_000
ANCHOR=40_000_000_000
SCALE=40
DEG=144
Y=140
GRID=10
SIG=4


def propose():
    ctx.prec=1152
    pi=A.pi();a=A(3)/5; r=A(SCALE); h=7*r/8; eta=(A(P**2)/ANCHOR).log()
    mat=[]
    for j in range(1200):
        if j<350:
            t=(A(j)+A(1)/2)*pi/700; x=a+r*t.cos(); y=h*t.sin()
            ds=pi/700*((r*t.sin())**2+(h*t.cos())**2).sqrt()
        else:x=a;y=h+(A(j-350)+A(1)/2)/4;ds=A(1)/4
        w=C(x,y); v=((w+A(3)/2)/2).gamma()
        g=abs(v)**6*(x*eta-3*(x+A(3)/2)*pi.log()).exp()/abs(w)**2
        row=[C(g*ds.sqrt()*(1+(y/r)**2).sqrt())]; v=(w/r)**2
        for _ in range(DEG):row.append(row[-1]*v)
        mat.extend([[x.real.mid() for x in row],[x.imag.mid() for x in row]])
    T=AM(mat); S=T.transpose()*T; L=DEG+1
    U=AM([[S[i,j].mid() for j in range(L)] for i in range(L)])
    b=U.solve(AM([[int(k==0)] for k in range(L)]),algorithm='approx')
    out=[int(((b[k,0]/b[0,0]).mid()*(1<<700)).floor().unique_fmpz()) for k in range(L)]
    assert out[0]==1<<700 and out[-1]!=0
    Path('poly40.json').write_text(json.dumps(out))
    return out


def polynomial():
    v=json.loads(Path('poly40.json').read_text()) if Path('poly40.json').exists() else propose()
    assert len(v)==DEG+1 and v[0]==1<<700 and all(type(x)==int for x in v)
    return [A(t)/(1<<700) for t in v]


def tailpoly(a, roots, x, y, h):
    # Disk of radius h about x+iy. Bound every factor independently.
    v=C(x,y)/SCALE
    rad=h*(2*abs(v)+h/SCALE)/SCALE
    z=v*v; val=abs(a[-1])
    for u in roots:val*=abs(z-u)+rad
    return val


def rot(a,t,y):
    # positive-times integral after an explicit fixed rotation; no 1/w^2 here
    pi=A.pi();th=A(7)/5; t=A(t); y=A(y);u=(t+A(3)/2)/2
    g=(u.gamma()/(pi*th.cos())**u)**6
    v=abs(a[-1]);Z=(t*t+y*y)/SCALE**2
    for b in a[-2::-1]:v=v*Z+abs(b)
    assert 3*th>2*DEG/y
    return g*v*(-3*th*y).exp()/(3*th-2*DEG/y)


def contour(a):
    ctx.prec=800
    roots=acb_poly(a).roots(tol=1e-25,maxprec=2048)
    assert len(roots)==DEG
    ctx.prec=192;roots=[z+0 for z in roots]
    pi=A.pi();r=A(SCALE);h=7*r/8; eta=(A(P**2)/ANCHOR).log(); sigma=A(3)/5
    def line(x,y,d):
        w=C(x,y); b=(w+A(3)/2)/2; g=b.gamma()
        # trigamma <= 1/u^2+1/u for Re >= u, by the positive series
        u=(x+A(3)/2-d)/2; assert u>0
        dg=d/2*(abs(b.digamma())+d/2*(1/u+1/u**2))
        # Costs are relative to ANCHOR^(3/5) (P^2/ANCHOR)^x.
        ordinary=9*(A(ANCHOR)/CAP)**(x-d-sigma)
        primes=(6*A(PMAX)**(-A(1)/10)*(A(ANCHOR)/PMAX)**(x+d-sigma)
                *(A(1)/4/(x-d-A(1)/2)+A(1)/10**6))
        return ((ordinary+primes)*abs(g)**6*((eta-3*pi.log())*x-9*pi.log()/2+abs(eta-3*pi.log())*d+6*dg).exp()
                *tailpoly(a,roots,x,y,d)/(abs(w)-d)**2)
    z=0
    panels=1400
    for j in range(panels):
        t=(A(j)+A(1)/2)*pi/(2*panels); d=r*pi/(4*panels)
        z+=2*d*line(sigma+r*t.cos(),h*t.sin(),d)
    terms=[z]
    def straight(x,y):
        s=A(0);x=A(x);y=A(y);L=int(((Y-y)*20).ceil().unique_fmpz())+1; d=(Y-y)/(2*L)
        for j in range(L):s+=2*d*line(x,y+(2*j+1)*d,d)
        return s+10*rot(a,x,Y)*(eta*x).exp()/Y**2
    terms.append(straight(sigma,h))
    err=sum(terms)*2/pi*A(ANCHOR)**sigma
    print('ellipse / vertical, derivative tail',*(v.str(12) for v in terms+[err]),flush=True)
    return err


def alias(a,x):
    t=A(x); u=(t+A(3)/2)/2; pi=A.pi(); th=A(7)/5
    g=(u.gamma()/(pi*th.cos())**u)**6
    # Integrate an absolute polynomial against the rotated exponential.
    b=A(0);p=[1];v=[1]
    for k in range(1,DEG+1):
        p.append(p[-1]*(t/SCALE)**2)
        v.append(v[-1]*(2*k)*(2*k-1)/(3*th*SCALE)**2)
    for k,c in enumerate(a):
        b+=abs(c)*sum(comb(k,l)*p[k-l]*v[l] for l in range(k+1))
    return (2/pi*11**6*(A(P**2)**t)*g*b/(3*th*t*t)/((2*pi*GRID*abs(SIG-t)).exp()-1))


def kernel(a,grid=GRID):
    ctx.prec=448; pi=A.pi();c=A(SIG); v=A(P**2).log()-3*pi.log()
    aw=[A(0)]*(W+1); out=[]; f=acb_poly(a)
    for j in range(Y*grid+1):
        w=C(c,A(j)/grid);s=w+A(1)/2
        val=((s+1)/2).gamma()**6 * (v*w-A(9)/2*pi.log()).exp() * f((w/SCALE)**2)
        z=val*(1 if j==0 else 2)/(pi*grid*w*w)
        step=[z]
        for k in range(W):step.append(-step[-1]*(s+k)/(k+1))
        for k in range(W+1):aw[k]+=abs(step[k])
        out.append(step[:W])
    return out,aw


def coeff_major(rows):
    ctx.prec=112;s=A(11)/10; cost=s.zeta()**6
    for p,t,*_ in rows:
        d=local(p,t); v=[1]; x=A(p)**(-s); u=x; k=1; w=1
        while p**k<=M:
            v.append(-sum(r*v[-j] for j,r in enumerate(d) if j and j<=k))
            w-=u*(1-x)**6*(comb(k+5,5)-abs(v[k]));k+=1;u*=x
        cost*=w
    print('absolute coefficient budget',cost.str(12));assert cost<9
    assert sum(1 for k in range(210) if k%2 and k%3 and k%5 and k%7)==48
    assert 210*10**6<PMAX<CAP and 2*PMAX>CAP


def cells(j):
    for line in Path(f'mom{j}.txt').read_text().splitlines():
        b,h,m,*c=map(int,line.split()); assert len(c)==2*W
        assert 1<=m<2**26 and h==1<<max(0,b.bit_length()-10) and not b%h
        v=[(x<<64)+y for x,y in zip(c[::2],c[1::2])]
        assert all(abs(t)<=m<<FRAC for t in v) and not v[0]%(1<<FRAC)
        yield b,h,m,v


def merged(ids):
    out={}
    for j in ids:
        for b,h,m,v in cells(j):
            if h==1:q=b;l=0
            else:q=b-b%(4*h);l=(b-q)//h
            if q not in out:out[q]=[h,0,[0]*W]
            row=out[q]; assert row[0]==h;row[1]+=m
            for k in range(W):
                row[2][k]+=v[k] if not l else sum(comb(k,i)*l**(k-i)*v[i] for i in range(k+1))
    return out


def multipliers(a):
    nodes,aw=kernel(a)
    ctx.prec=320
    H=AM([[z.real for z in v] for v in nodes]+[[-z.imag for z in v] for v in nodes])
    # Retain interval weights for all coarse dyadic cells including singleton 1.
    for z in range(27):
        cells0=range(1,1024) if not z else range(512,1024,4)
        rows=[]; idx=[]
        for i in cells0:
            b=i<<z
            if b>=CAP:break
            step=C(0,-A(b).log()/GRID).exp();ph=C(1); row=[]
            for k in range(len(nodes)):
                if not k%24:ph=C(0,-A(b).log()*k/GRID).exp()
                row.append(ph);ph*=step
            idx.append(b);rows.append([v.real for v in row]+[v.imag for v in row])
            if len(rows)==64 or i==cells0[-1] or (i+4)<<z>=CAP:
                w=AM(rows)*H
                for j,c in enumerate(idx):
                    value=A(c)**(-SIG-A(1)/2)/(1<<FRAC); v=[]
                    for k in range(W if z else 1):
                        v.append(w[j,k]*value); value*=A(1<<z)/c
                    yield c,v
                rows=[];idx=[]
    yield 0,aw


def make_weights():
    ctx.prec=800;a=polynomial()
    with Path('weights.partial').open('w') as f:
        for b,v in multipliers(a):
            f.write(str(b)+' '+' '.join(x.str(90).replace(' ','') for x in v)+'\n')
    Path('weights.partial').replace('weights.txt')


def value(ids):
    ctx.prec=352
    data=merged(ids); vals=A(0); aw=[]; seen=set()
    with Path('weights.txt').open() as f:
        for line in f:
            s,*c=line.split();b=int(s)
            if not b:aw=list(map(A,c));continue
            if b not in data:continue
            assert b not in seen;seen.add(b)
            h,m,v=data[b]; assert len(c)==(W if h>1 else 1)
            vals+=sum(A(x)*y for x,y in zip(c,v))
    assert len(aw)==W+1 and seen==data.keys(); tail=rnd=A(0)
    for b,(h,m,v) in data.items():
        if h==1:continue
        z=h.bit_length()-1;w=A(4*h)/b;fac=m*A(b)**(-SIG-A(1)/2)
        tail+=fac*aw[-1]*w**W
        rnd+=fac*sum(k*aw[k]*w**k for k in range(FRAC//z+1,W))/(1<<FRAC)
    print('moment value, Taylor remainder, rounding cost',vals.str(51),tail.str(9),rnd.str(9),flush=True)
    assert tail+rnd+vals.rad()<A('1e-36')
    return vals+A(0,tail+rnd)

from flint import arb_series as AS


def polyprod(x,y):
    z=[0]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):z[i+j]+=a*b
    return z


def deficits(rows):
    out=[]
    for p,o,_,x,y in rows:
        h=local(p,o)
        if p!=P:
            tr=2*x+y;nm=x*x+x*y-y*y
            h=polyprod(h,[1,-tr,2+nm,-tr,1])
        v=[1];a=[];t=p
        while t<=M:
            j=len(v);v.append(-sum(r*v[-k] for k,r in enumerate(h) if k and k<=j))
            a.append(comb(j+9,9)-abs(v[-1]));t*=p
        assert min(a)>=0
        if any(a):out.append((p,a))
    return out


def f10(r):
    h=A(3)/2; u=r+h; lp=A.pi().log(); g0=(h/2).lgamma()-h*lp/2
    return ((A(4)).log()+4*r*A(P).log()+6*((u/2).lgamma()-u*lp/2)
            +4*u.lgamma()-(2*u).lgamma()-2*u*lp-2*r.log()-10*g0)


def g10(s,defs):
    total=10*s.zeta().log()
    for p,v in defs:
        x=(-s*A(p).log()).exp(); t=v[-1]
        for d in v[-2::-1]:t=d+t*x
        total+=(1-(1-x)**10*x*t).log()
    return total


# Full degree-ten envelope with all local power deficits through M.
HORIZONS=((20,11152662484489833911,'7.920586516693969123256298709','1.098083081101838360208907850'),
          (1,7262592017823215356,'7.253778513090085438097994530','1.098707945993148242616323402'))


def horizons(rows):
    d=deficits(rows);ctx.prec=208; h=A('1e-17')
    for b,n,rs,ss in HORIZONS:
        r=A(rs);s=A(ss);x=A(n-1).log(); y=A(n).log()
        assert r+A(1)/2>s>1
        f=[f10(r+h*k)-(r+h*k+A(1)/2)*x for k in (-1,0,1)]
        g=[g10(s+h*k,d)+(s+h*k)*x for k in (-1,0,1)]
        for u in (f,g):assert min(u[0],u[2])>u[1]
        hi=f[1]+g[1]+A(b).log()-(r+A(1)/2-s)*(y-x)
        lo=2*f[1]-max(f)+2*g[1]-max(g)+A(b).log()
        assert hi<0<lo
        print('spin target 1/'+str(b),'first omitted',n,'log upper/lower',hi.str(16),lo.str(16),flush=True)


# Exact prime signs and orientation using the R2 determinant chart in GP.
BINARY=[[-1112,3715,4712,-6438,37630],[-16659,-454,-42004,9732,-15159],
        [2316,20185,-31548,17031,-37018],[995,3581,-292,1610,-3258],[-166,-1483,1609,-1112,2146]]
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
    return [json.loads(s) for s in out.stdout.splitlines()]


def extension(data):
    from sympy import primerange
    out=Path('ext40.json')
    if not out.exists():
        tr=prime_block(M-10000,2*M)
        out.write_text(json.dumps(tr,separators=(',',':')))
    assert sha256(out.read_bytes()).hexdigest()=='c9f469d8f689ce41a11e43004f90939cdc14c16931f321a0cb10ab0d9ecf6f89'
    tr=json.loads(out.read_text());assert [t[0] for t in tr]==list(primerange(M-10000,2*M))
    overlap=[(x,y,data[0][p],data[1][p]) for p,x,y,_ in tr if p<=M]
    print('orientation',len(overlap),overlap[:6],sum((x,y)==(u,v) for x,y,u,v in overlap),sum((x+y,-y)==(u,v) for x,y,u,v in overlap))
    return tr

PINS={'patch2.json':'28ad5797b8d847b90b8cfc9b4e0b2660914314f57036ee1dd502617f6622731e',
      'cusp2.json':'42a373b9966851ef4a91ea4a23a7a5b21a55f2477309983002900de5140e29a9',
      'mirror1.json':'e5a7002ead15c6f192da08b1ce088d5c7d9ece1af9f3a91ee78b5273a7288b03'}


def character():
    v=[None]*P;u=1;w=C(-1,A(3).sqrt())/2
    for j in range(P-1):v[u]=(1,w,w.conjugate())[j%3];u=6*u%P
    assert None not in v[1:] and u==1
    return list(map(C,v[1:]))


def filt(path):
    ctx.prec=576;ctx.cap=65
    def read(n):
        raw=(path/n).read_bytes();assert sha256(raw).hexdigest()==PINS[n];return json.loads(raw)
    def pair(b):return [C(A(x),A(y)) for x,y in zip(*b[-2:])]
    ch=character();e=C(0,2*A.pi()/P).exp()
    rt=sum(z.conjugate()*e**j for j,z in enumerate(ch,1))/A(P).sqrt()
    assert abs(rt).contains(1) and rt.rad()<A('1e-100')
    J=read('patch2.json');_,B=read('cusp2.json');D={tuple(k):v for k,v in B};R=dict(read('mirror1.json'))
    for k in (3,4):
        z=AS([0,1]);w=k*z/(1-z);gamma=((3+w)/2).gamma()**2
        b=pair(D['bulk',k]);t=pair(D['window',k]);r=pair(R[k]); j=[gamma*AS(list(map(A,row)))(w) for row in J]
        patch=[C(j[0][i],j[1][i])-b[i] for i in range(1,65)]
        split=[t[i]+rt*r[i].conjugate() for i in range(1,65)]
        dot=lambda a,b:sum(min(8,64-i)*x.conjugate()*y for i,(x,y) in enumerate(zip(a,b)))
        norm=lambda v:dot(v,v).real.sqrt()
        mu=dot(patch,split)/dot(patch,patch)
        u=[g-mu*p for g,p in zip(split,patch)]
        assert dot(patch,u).contains(0) and (dot(u,split)-dot(u,u)).contains(0)
        print('shape filter',k,'split,patch,gap,relative gap',*(x.str(23) for x in (norm(split),norm(patch),norm(u),norm(u)/norm(split))))
        assert norm(u)>(A(98) if k==4 else A(9)/10)
        if k==4:assert norm(u)/norm(split)>A('0.99999999990')


def signed_window(data):
    ctx.prec=144;tr=extension(data);phi=(1+A(5).sqrt())/2
    assert len([p for p,*_ in tr if p<=M])==714
    assert all((x+y,-y)==(data[0][p],data[1][p]) for p,x,y,_ in tr if p<=M)
    ch=[None]+character(); X=A(80000).log();delta=A(0,A('1e-8'));h=(-delta).exp()/80000
    pi=A.pi(); total=C(0); table=[1]
    for k in range(12):table.append(-table[-1]*A(2*k+1)**2/(8*(k+1)))
    for p,x,y,_ in tr:
        if p<=M or not (x or y):continue
        u=2*p*h;v=0
        for c in table[-2::-1]:v=v/u+c
        b=(pi/(2*u)).sqrt()*(50-u).exp()*(v+A(0,abs(table[-1])/u**12))
        total+=ch[p%P]*(x+y-y*phi)*b*p/M
    # Unknown n >= 2M. K_0(z) <= exp(-z)*sqrt(pi/(2z)).
    def tail(t):
        q=(-2*t).exp();L=2*M
        return (2*(pi/(4*L*t)).sqrt()*(50-2*L*t).exp()/M
                *(L**2/(1-q)+2*L*q/(1-q)**2+q*(1+q)/(1-q)**3))
    y=2*(A(P).sqrt()/pi).log()-(X+delta); hm=(-y).exp()
    back=(-3*(X+delta-(A(P).sqrt()/pi).log())).exp()*(hm/h)**3
    err=tail(h)+back*(2*(pi/(4*M*hm)).sqrt()*((50-2*M*hm).exp()/M)
          *(M**2/(1-(-2*hm).exp())+2*M*(-2*hm).exp()/(1-(-2*hm).exp())**2
            +(-2*hm).exp()*(1+(-2*hm).exp())/(1-(-2*hm).exp())**3))
    Z=(total+C(A(0,err),A(0,err)))*(h*80000)**3
    print('frontier prime count',sum(p>M for p,*_ in tr),'error',err.str(8),'window Z',Z.str(12))
    print('unscaled window integral',(-4*(X+delta)*Z*(A(-50).exp()*4*M/80000**3)*2/A(10)**8).str(9))
    assert err<A('1.6e-11') and abs(Z.real+A('4.063'))<A('.0003') and abs(Z.imag-A('7.565'))<A('.0003')
    return Z

SHARD_PINS=[
'9efb7c8d52e9b8ddbefc7167edec365d6ab2aae47bb0943d6a6e47b882f89376',
'301d075d6fd244990c06ff01374b24b90f8d6efb6e4e086565c431de2b9559d0',
'59f6605af2631305276821bc534072852a0876e67263ed36092f0fa6e06e4631',
'9905780333d6a0921832296f1224e94c68e7399e6e77a0aac703f7d5a37e48d4',
'5f11b15aefaf692360cbfa1cbf2ae3788eee64e21d64dd03917637122f2bfa7e',
'18e3c291a10ac7420cba115af3a1921b85bacd342a4fd192344c96c0ecff86f9',
'a6aa14cc0fb89bc65b4c288aaac162bb749fc0ebd417a7989d60ed723572617c',
'b4045b2819a6916df139b89fc2374889f6274ec04805911c2a562d68fad95766',
]


def derivative(rows):
    coeff_major(rows);ctx.prec=800;a=polynomial()
    tail=contour(a);ctx.prec=224
    ali=alias(a,A(3)/5)+alias(a,12)
    trim=2/A.pi()*rot(a,SIG,Y)*A(P**2)**SIG/Y**2*11**6
    assert tail<A('1.21e-32') and ali<A('1e-73') and trim<A('1e-49')
    print('alias, trim',ali.str(8),trim.str(8))
    u=value(range(8))+A(0,tail+ali+trim)
    g0=(A(3)/4).gamma()/A.pi()**(A(3)/4)
    v=u/g0**6
    print('U6 prime',u.str(36),'raw V prime',v.str(36),flush=True)
    assert abs(u-A('0.3832040485567332168730436604390'))<A('2e-32')
    assert abs(v-A('19.538973459961549112432770143289'))<A('9e-31')
    return u,v

# Optional independent consistency check against R2. Those bins have a
# different width and scale and are not used to approximate the derivative.
OLD=('322b0d2c8adb05b6d6172398ab740db64467c602847a97dc1e3e254d5ac858dd',
     'd9a8b257489144be3ad40dcaae25b6a92d8adb5087f42b41282a11d62cf20da0',
     '09509e9172c75234001598f9e8cde2fa7b6a648aa6632adc704712bbdcacdb88')


def coarse_check(path):
    from collections import defaultdict
    sums=defaultdict(lambda:[0]*17)
    for i,pin in enumerate(OLD,1):
        f=path/f'm{4*i}.txt';assert sha256(f.read_bytes()).hexdigest()==pin
        for s in f.read_text().splitlines():
            b,h,m,*v=map(int,s.split());row=sums[b,h];row[0]+=m
            for l,t in enumerate(zip(v[::2],v[1::2]),1):row[l]+=((t[0]<<64)+t[1])<<30
    acc=defaultdict(lambda:[0]*17)
    for b,h,m,v in cells(0):
        w=1<<max(0,b.bit_length()-7);a=b-b%w;off=(b-a)//h;d=w//h
        row=acc[a,w];row[0]+=m
        for k in range(16):
            num=sum(comb(k,i)*off**(k-i)*v[i] for i in range(k+1))
            row[k+1]+=num*(8//d)**k
    assert sums.keys()==acc.keys()
    for t,y in sums.items():
        z=acc[t];assert z[0]==y[0]
        for k in range(16):
            assert abs(z[k+1]-y[k+1]*8**k)<=((0 if k<=1 else k)*z[0]*(1+(1<<30)))*8**k
    print('R2 rebin all masses and 16 moments',len(sums))


NEG=[]


def reject(name,ok):
    if ok:raise AssertionError('undetected mutant: '+name)
    NEG.append(name)


def transport(test):
    from fractions import Fraction as F
    # theta, x and both sides of the Gram and mean inequalities
    def valid(d,t,x):
        return (0<d and 0<t<1 and 10*d<1+t and 0<x<1 and
                1+3*t<2*x and 4*d<1-t and 4*x*d<2*x-1-t)
    for j in range(1,250):
        d=F(2,15)-F(1,10*j);t=F(1,3)-F(1,5*j);x=1-F(1,10*j)
        assert valid(d,t,x)
    assert (1+F(1,3))/10==F(2,15)
    # Exact finite group Fourier controls (powers of a primitive root).
    from sympy import primitive_root, factorint
    ctx.prec=192;moments=[]
    for q in (17,29,43,73,97):
        g=int(primitive_root(q));m=q-1;units=[pow(g,i,q) for i in range(m)]
        root=C(0,2*A.pi()/m).exp();chi=[root**j for j in range(m)]
        b=[C(0)]*m
        for i in (0,1,2,5):b[i]=C(1+i,2-i)
        # Signed, non-real row. Test the actual off-diagonal Gram convolution.
        avg=[0,1,3,6,10,11,14];r=[sum(chi[(i*t)%m] for t in avg)/len(avg) for i in range(m)]
        norm=sum(abs(z)**2 for z in b)
        ac=[sum(b[i]*b[(i-k)%m].conjugate() for i in range(m)) for k in range(m)]
        obs=sum(abs(sum(b[i]*chi[(i*t)%m] for i in range(m)))**2 for t in avg)/len(avg)
        assert (sum(a*z for a,z in zip(ac,r))-obs).contains(0)
        assert abs(obs-norm)**4<4**3*norm**4*sum(abs(z)**4 for z in r[1:])
        # Central signed non-Galois model with genuine local traces.
        tr=A(1);sq=A(q).sqrt();off=(sq*tr-4)/(q-3)
        a=[1,1]+[off]*(q-3)+[1]; e=C(0,2*A.pi()/q).exp();pows=[e**j for j in range(q)]
        w=[sum(a[j]*pows[(j*i)%q] for j in range(q)) for i in range(q)]
        assert (w[0]-sq*tr+1).contains(0)
        z=[sum(w[h]*pows[-(j*h%q)] for h in range(q))/q for j in range(q)]
        assert all((x-y).contains(0) for x,y in zip(a,z))
        principal=(sq*tr-2)/(q-1)
        assert (sum(z[1:])/(q-1)-principal).contains(0)
        co=[sum(chi[k*t%m]*w[j] for t,j in enumerate(units))/q for k in range(1,m)]
        assert all(c.contains(0) if k%2 else abs(c)>0 for k,c in enumerate(co,1))
        assert sum(abs(c)**2 for c in co)>Fbound(q,principal)
        moments.append((q,obs,norm,ac,r,principal,z[1]))
    # CRT corrections: keep all products with <= 2 distinct prime factors.
    for n in range(100,240):
        if len(factorint(n))>2:continue
        h=2*3*5;v=7*11*13;k=(-n*pow(h,-1,v))%v or v;new=n+k*h
        assert new>n and not new%v and not (new-n)%h and len(factorint(new))>2
    # Exact lower-jet extraction even with competing poles and excess order.
    import sympy as sp
    h,y=sp.symbols('h y');r0=sp.Rational(1,2)
    s=2-12*y/(5+3*y); t=1-y
    f=3/(s-r0)**3+2/(s-r0)**2-7/(s-r0)+1/(1-2*y)**2
    E=sp.expand((1-2*y)**2); ix=sp.series(1/E.subs(y,1-h),h,0,3).removeO()
    H=E*ix.subs(h,t);assert sp.rem(H-1,t**3,y)==0
    num=sp.cancel(H*f*t**3);assert sp.denom(num).is_number
    b=[0]+[sp.expand(num.subs(y,1-h)).coeff(h,3-i) for i in range(1,4)]
    raw=sp.expand(sum(b[j]*(sp.Rational(15,16)/h+sp.Rational(3,8))**j for j in range(1,4)))
    assert [raw.coeff(h,-j) for j in (1,2,3)]==[-7,2,3]
    # Synthetic pointed main polynomial against exact deflated Taylor samples.
    Pn=sp.series(sp.cancel(H*f),y,0,21).removeO()
    for n in range(10,21):assert Pn.coeff(y,n)==sum(b[j]*comb(n+j-1,j-1) for j in range(1,4))
    if test:
        reject('closed exponent endpoint',valid(F(2,15),F(1,3),F(1)))
        reject('forget the three sparse powers',valid(F(13,100),F(32,100),F(97,100)))
        reject('too many twist zeros',valid(F(13,100),F(29,100),F(99,100)))
        reject('one-sided scale with no mean saving',valid(F(4,25),F(1,4),F(9,10)))
        q,obs,norm,ac,r,principal,c=moments[-1]
        reject('unconjugated correlation',(sum(x*v.conjugate() for x,v in zip(ac,r))-obs).contains(0))
        reject('drop off-diagonal Gram',(obs-norm).contains(0))
        reject('principal alone',(principal-c).contains(0))
        reject('incorrect determinant term',(principal-(A(q).sqrt()-1)/(q-1)).contains(0))
        reject('unit perturbation of correction',all((new+1-n)%p==0 for p in (2,3,5)))
        reject('no pointed deflation',sp.denom(sp.cancel(f*t**3)).is_number)
        reject('drop nonlinear substitution',b[1]*sp.Rational(15,16)==-7)
        reject('lose log jet',sp.expand((1-2*h+2*h**2)*(h**-2+3*h**-1)).coeff(h,-1)==3)
    print('two-prime inequalities, Gram convolution, signed local model, Hermite jets PASS')


def Fbound(q,p):return (q-1)**2*abs(1-p)**2/(q*(q-2))


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('packet',type=Path)
    ap.add_argument('r3',type=Path,help='directory of the three pinned signed-jet receipts')
    ap.add_argument('--dense',type=Path,help='use old prime shards below 12 billion, check old moments')
    ap.add_argument('--selftest',action='store_true')
    ap.add_argument('--part',choices=['all','transport','degree6','degree10','spectral'],default='all')
    opt=ap.parse_args(); test=opt.selftest
    if not __debug__:raise RuntimeError('assertions are required')
    data=read_packet(opt.packet); active=lambda n:opt.part in ('all',n)
    if active('transport'):transport(test)
    if active('degree6'):
        # Exact restart: only accept the eight byte-pinned integer tables.
        if not all(Path(f'mom{j}.txt').exists() for j in range(8)):
            generate(STOP if opt.dense else 0,PMAX)
            shards(opt.packet,opt.dense or '-',0,8)
        for j,pin in enumerate(SHARD_PINS):assert sha256(Path(f'mom{j}.txt').read_bytes()).hexdigest()==pin
        if opt.dense:coarse_check(opt.dense)
        make_weights();u,v=derivative(data[2])
        if test:
            reject('swap basis packet',sha256((opt.packet/'a1.i32').read_bytes()+(opt.packet/'a0.i32').read_bytes()).hexdigest()==COEFF)
            reject('wrong prime-order sign',local(3,3)==local(3,6))
            reject('delete bad Euler polynomial',local(P,0)==[1])
            old=Path('mom0.txt').read_bytes();assert old.count(b'\n2147483648 ')==1
            reject('old signed labels',sha256(old.replace(b'\n2147483648 ',b'\n-2147483648 ')).hexdigest()==SHARD_PINS[0])
            reject('drop prime band 20 to 24 billion',value([0,1,2,3,5,6,7]).overlaps(u))
            reject('gamma normalization',(u-v).contains(0))
            reject('forget the odd mate',abs(u/2-A('0.38320405'))<A('1e-7'))
            reject('early gamma cutoff',rot(polynomial(),SIG,110)*A(P**2)**SIG/110**2*11**6<A('1e-40'))
    if active('degree10'):
        horizons(data[2])
        if test:
            reject('short spin-ten budget on proposed line',f10(A(8))+A(20).log()<(A(8)-A('.6'))*A(M).log())
            reject('ramified spin ten trace zero',dict(deficits([next(row for row in data[2] if row[0]==P)]))[P][0]==10)
    if active('spectral'):
        filt(opt.r3);z=signed_window(data)
        if test:
            reject('matched beyond prefix',z.contains(0))
            reject('conjugate cubic twist',z.imag<0)
            reject('signed patch receipt swap',PINS['patch2.json']==sha256((opt.r3/'mirror1.json').read_bytes()).hexdigest())
            reject('wrong orientation',all((x,y)==(data[0][p],data[1][p]) for p,x,y,_ in json.loads(Path('ext40.json').read_text()) if p<=M))
    print('PASS',opt.part,'mutations rejected',len(NEG),NEG)


if __name__=='__main__':main()
