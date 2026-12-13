#!/usr/bin/env python3
"""Ordinary-six multiplicities and the primitive folding tradeoff.
Use python-flint, numpy, scipy and g++ in a fresh checkpoint directory.
See the report for the analytic proofs, model scope and replay options.
"""
import argparse
import json
import subprocess
from hashlib import sha256
from pathlib import Path
from fractions import Fraction as F
from math import comb, factorial, prod, gcd
from itertools import product, permutations
import concurrent.futures as fut
import numpy as np
from scipy.linalg import toeplitz, eigh
from flint import arb as A, arb_series, acb as C, ctx, fmpz, fmpz_poly
if not __debug__:
    raise SystemExit("Enable assertions")
ctx.prec = 160
P = 41959
DX = 4
DELTA = A(1) / DX
Q = 1 << 60
K = 21
E = [int((A(j)/64).exp().floor().unique_fmpz()) for j in range(1601)]

def bins(path, L):
    r = [[0]*48 for _ in range(int(64*L))]
    hi=1
    parts=sorted((tuple(map(int,p.name[4:].split('_'))),p) for p in path.glob('part*'))
    for (lo,end),p in parts:
        if lo>=E[int(L*64)]:
            continue
        assert lo==hi and end<=E[int(L*64)]
        for line in p.read_text().splitlines():
            k,*v=map(int,line.split())
            assert 0<=k<64*L and len(v)==48 and not v[0]
            for j,x in enumerate(v):
                r[k][j]+=x
        hi=end
    assert hi==E[int(64*L)]
    return r

def binned(r, t, cubic=True, dx=DX, col=0, raw=False, offset=0):
    # Each ray interval starts at a multiple j/dx. Use powers of the
    # local log variable to avoid cancellations of large translated moments.
    H=64//dx
    n=len(r)//H
    assert H*dx==64 and H*n==len(r)
    out=[[C(0) for i in range(4 if cubic else 2)] for j in range(n)]
    dmax=len(out[0])
    s=C(A('-.5')+offset,t)
    bound=max(2,int((abs(s)+1).upper().ceil().unique_fmpz()))
    assert 2<=bound<=130
    tail=2*A(comb(bound+K-1,K))/128**K
    for i,row in enumerate(r):
        count=sum(row[:6])
        if not count:
            continue
        v=row[6+col*K:6+(col+1)*K]
        low=E[i]+1
        high=E[i+1]
        assert low<=high and (high-low)*128 <=high+low
        c=A(low+high)/2
        lc=c.log()
        u=i//H
        x=lc-A(u)/dx
        assert 0<x<1
        b=[C(1),C(x),C(x*x),C(x*x*x),C(x**4)]
        y=[C(0)]*5
        for j,datum in enumerate(v):
            # |v/Q - true moment| per prime power <= (12*j+1)/Q
            g=A(datum,count*(12*j+1))/Q
            for l in range(dmax+1):
                y[l]+=b[l]*g
            d=(j+1)*128
            for l in range(dmax,-1,-1):
                b[l]=((s-j)*b[l]+l*b[l-1])/d
        factor=(lc*s).exp()
        for l in range(dmax):
            er=tail*count*6*3*(factorial(l+1)+A(factorial(l)*u)/dx)*abs(factor)
            w=factor*(y[l+1]+A(u)/dx*y[l])
            if raw:
                w=factor*y[l]
            out[u][l]+=w+C(A(0,er),A(0,er))
    return out

def matrices(r, i, cubic=True, dx=DX, col=0, shift=0, override=None):
    # columns of the value and the two joint derivative forms
    t=C.zeta_zero(i).imag if i else A(0)
    if override is None:
        d,cond=(6,4) if col==0 else (5,4)
        rows=binned(r,t,cubic,dx,col)
    else:
        rows,d,cond=override
    n=len(rows)
    z=C(A('.5')+shift,-t)
    base=cond*A(P).log()+d*((z/2).digamma().real-A.pi().log())
    f=[]
    for k in range(n+1):
        if k==0:
            f.append([C(0)]+[(-1)**(m+1)*(z/2).polygamma(m)/(2**(m+1)*factorial(m)) for m in range(1,4)])
        else:
            v=A(k)/dx
            vals=[C(0)]*4
            for j in range(1+160*dx//(2*k)):
                a=z+2*j
                b=(-a*v).exp()/a
                for m in range(1,4):
                    b/=a
                    vals[m]+=b
            assert dx<=16
            f.append([x+C(A(0,'1e-60'),A(0,'1e-60')) for x in vals])
    def form(deg,order,lag):
        # W is (-i)^order times the derivative of a centered cardinal spline.
        power=deg-order
        amp=C(0,-1)**order * dx**(deg+1)
        terms=[(lag+j-(deg+1)//2,amp*((-1)**j*comb(deg+1,j))) for j in range(deg+2)]
        W0=sum(b*A(-k)**power for k,b in terms if k<=0)/factorial(power)
        def side(sign):
            ray=[(k*sign,b if sign==1 else b*(-1)**(power+1)) for k,b in terms]
            g=0
            for k,b in ray:
                if k<=0:
                    for m in range(1,power+1):
                        g+=b*f[0][m]*A(-k)**(power-m)/(dx**(power-m)*factorial(power-m))
                else:
                    g+=b*f[k][power]
            a=max(0,min(k for k,b in ray))
            stop=max(k for k,b in ray)
            for u in range(a,stop):
                for k,b in ray:
                    if k<=u:
                        for m in range(power+1):
                            g0=b*rows[u][m]*A(u-k)**(power-m)/(dx**(power-m)*factorial(power-m)*factorial(m))
                            yield g0
            yield g*d
        # v -> -v changes each truncated-power jump by (-1)^(power+1).
        # Conjugate the archimedean and prime weights, not the spline multiplier.
        return base*(W0/dx**power)-sum(side(1))-(-1)**order*sum(side(-1)).conjugate()
    out=[]
    for deg,order in ([(1,0),(3,0),(3,1),(3,2)] if cubic else [(1,0)]):
        a=[form(deg,order,j) for j in range(n-(deg-1)//2)]
        assert a[0].imag.contains(0)
        a[0]=C(a[0].real)
        out.append(a)
    if cubic:
        x,y,b,c=out
        for j,v in enumerate(c):
            assert v.overlaps((2*x[j]-x[j+1]-(x[j-1] if j else x[1].conjugate()))*dx**2)
    return out

def asnp(cols):
    return [toeplitz(np.array([complex(a) for a in v])) for v in cols]


def rounded(y):
    y=y/np.max(abs(y))*10**9
    return [C(int(round(w.real)),int(round(w.imag))) for w in y]

def toeval(col, w):
    # integer complex coordinates, floating-point proposals never certify
    n=len(w)
    g=sum(abs(z)**2 for z in w)*col[0].real
    for j in range(1,n):
        g+=2*(col[j]*sum(w[k+j].conjugate()*w[k] for k in range(n-j))).real
    return g

def amplitude(v,x,d=DX,order=1):
    a=x/(2*d)
    z=C(0,-x/d).exp()
    val=0
    for b in v[::-1]:
        val=z*val+b.conjugate()
    return abs(val)*(a.sinc()**order)

def cap(col):
    v=rounded(np.linalg.solve(asnp([col])[0],np.ones(len(col))))
    return toeval(col,v) / abs(sum(v))**2

def atom(t,n,degree=1,d=DX):
    return np.exp(-1j*t/d*(np.arange(n)-(n-1)/2))*np.sinc(t/(2*np.pi*d))**degree

def support_test(cols,subtract,range0,dx=DX):
    # strictly negative integral on the hypothetical residual
    a,b=[A(u)/1000 for u in range0]
    g,w,l,h=cols
    joint=[z-(a+b)*y+a*b*x for x,y,z in zip(w,l,h,strict=True)]
    H=asnp([joint])[0]-float(a*b)*subtract
    v=rounded(eigh(H,subset_by_index=[0,0])[1][:,0])
    neg=(toeval(joint,v)-a*b*subtract*abs(sum(v))**2)/sum(abs(u)**2 for u in v)
    assert neg<0,neg
    cells,u=exclude(g,subtract,range0,dx)
    print('integer gap',range0,neg.str(10),cells,u.str(10),flush=True)
    return neg,cells,u

def exclude(g,subtract,range0,dx=DX):
    a,b=[A(x)/1000 for x in range0]
    M=asnp([g])[0]-subtract
    U=np.linalg.inv(M)
    def cover(a,b,depth):
        assert depth<17
        t=(a+b)/2
        z=atom(float(t),len(g),1,dx)
        v=rounded(U@z)
        total=toeval(g,v)-subtract*abs(sum(v))**2
        # Integral of each box over its physical cell. Maximal frequency is n/(2d).
        l1=sum(abs(vv) for vv in v)
        lower=amplitude(v,t,dx)-(b-a)*len(g)*l1/(4*dx)
        if lower>0 and total<lower**2:
            return 1, total/lower**2
        n1,x1=cover(a,t,depth+1)
        n2,x2=cover(t,b,depth+1)
        return n1+n2, x1.max(x2)
    return cover(a,b,0)

ORDINARY = r'''#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <cassert>
#include <vector>
#include <numeric>
using namespace std;
using u=uint64_t;using z=__uint128_t;using i=__int128_t;
const long P=41959;
thread_local u p,inv,R;
inline u red(z t){u v=(t+(z)(u(t)*inv)*p)>>64;return v>=p?v-p:v;}
inline u add(u a,u b){return a+b>=p?a+b-p:a+b;}
inline u sub(u a,u b){return a<b?p+a-b:a-b;}
struct V{u a[5];u& operator[](int j){return a[j];}};
inline V reduce(i *t){
 for(int k=8;k>=5;k--){t[k-1]+=t[k];t[k-2]+=18*t[k];t[k-3]+=15*t[k];t[k-4]-=13*t[k];t[k-5]-=3*t[k];}
 V r;for(int j=0;j<5;j++)r[j]=red(t[j]+((i)p<<56));return r;
}
inline V square(V x){i t[9]={};for(int j=0;j<5;j++){for(int k=0;k<j;k++)t[j+k]+=(z)(2*x[j])*x[k];t[2*j]+=(z)x[j]*x[j];}return reduce(t);}
inline V byx(V y){V t;u a=y[4];t[0]=sub(0,add(a,add(a,a)));t[1]=sub(y[0],13*a%p);t[2]=add(y[1],15*a%p);t[3]=add(y[2],18*a%p);t[4]=add(y[3],a);return t;}
inline V lin(V y,V *X){V r;for(int j=0;j<5;j++){z v=0;for(int k=0;k<5;k++)v+=(z)y[k]*X[k][j];r[j]=red(v);}return r;}
inline bool same(V v,V w){return equal(v.a,v.a+5,w.a);}
int kind(u l){
 if(l==2)return 5;
 if(l==P)return 4;
 p=l; inv=1;for(int k=0;k<6;k++)inv*=2-p*inv;inv=-inv;R=(z(1)<<64)%p;
 V one={R},x={0,R},y=x;
 for(int k=62-__builtin_clzll(p);k>=0;k--){y=square(y);if((p>>k)&1)y=byx(y);}
 if(same(x,y))return 1;
 V W[5];W[0]=one;W[1]=y;W[2]=square(y);W[4]=square(W[2]);
 i t[9]={};for(int j=0;j<5;j++)for(int k=0;k<5;k++)t[j+k]+=(z)W[2][j]*y[k];
 W[3]=reduce(t);
 V y2=lin(y,W);if(same(y2,x))return 2;
 return same(lin(y2,W),x)?3:5;
}
const long Q=1L<<60;
const int H=64,K=21,M=H*28;
long edge[M+1],mid[M],wt[M][6];
i mom[M][K], aux[M][K];
long top;
void put(i x){if(x<0){putchar('-');x=-x;}if(x>9)put(x/10);putchar('0'+x%10);}
void include(long v,int o,int k){
 int j=upper_bound(edge,edge+top+1,v-1)-edge-1;
 assert(j>=0&&j<top&&v>edge[j]&&v<=edge[j+1]);
 int c[]={0,6,-2,0,2,1},d[]={0,5,1,-1,1,0};
 int r=o==4?4:o/gcd(o,k);int b=c[r],e=d[r];
 wt[j][r]++;
 long s=mid[j],a=(i(2*v-s)*128*Q)/s;
 assert(-Q<=a&&a<=Q);
 long w=Q;
 for(int t=0;t<K;t++){mom[j][t]+=i(b)*w/k;aux[j][t]+=i(e)*w/k;w=(i(a)*w)/Q;}
}
int main(int argc,char**argv){
 assert(argc==4);
 long left=atol(argv[1]),right=atol(argv[2]); assert(right<=(1L<<36)&&right>left&&left>=1);
 FILE *f=fopen(argv[3],"r");assert(f);while(top<=M&&fscanf(f,"%ld",edge+top)==1)top++;
 --top;assert(top>0&&edge[top]>=right);
 for(int j=0;j<top;j++)mid[j]=(edge[j]+1+edge[j+1]);
 vector<long>pr;
 for(long v=2;v*v<=right;v++){bool good=true;for(long a:pr){if(a*a>v)break;if(v%a==0){good=false;break;}}if(good)pr.push_back(v);}
 for(long v:pr){int o=kind(v);long d=v;int k=1;while(d<=right/v){d*=v;++k;if(d>left)include(d,o,k);}}
 long st=1<<20;
 for(long l=left+1;l<=right;l+=st){
  long r=min(l+st,right+1);vector<int8_t>A(r-l,1);for(long v:pr)for(long d=max(v*v,(l+v-1)/v*v);d<r;d+=v)A[d-l]=0;
  for(long d=l;d<r;d++)if(A[d-l])include(d,kind(d),1);
 }
 for(int j=0;j<top;j++){
  if(accumulate(wt[j],wt[j]+6,0L)==0)continue;
  printf("%d",j);for(auto v:wt[j])printf(" %ld",v);
  for(auto v:mom[j]){putchar(' ');put(v);} for(auto v:aux[j]){putchar(' ');put(v);}puts("");
 }
}

'''
ORIENTED = r'''#include <cassert>
#include <cstdio>
#include <cstdint>
#include <algorithm>
using namespace std;
using i=__int128_t;
const long Q=1L<<60;
constexpr int K=21;
void put(i x){if(x<0){putchar('-');x=-x;}if(x>9)put(x/10);putchar('0'+x%10);}
long edge[1153],cnt[1152];
i obs[1152][4][K];
int main(int argc,char **argv){
 auto f=fopen(argv[1],"r");
 for(long &w:edge)assert(fscanf(f,"%ld",&w)==1);
 long p,c;int count=0;
 while(fread(&p,sizeof(long),1,stdin)){
  assert(fread(&c,sizeof(long),1,stdin)==1);
  if(p>edge[1152])break;
  count++;
  long s=(c>0)-(c<0),t=abs(c);
  long a=t<3?c:(t==4?s:0),b=t<3?0:(t==3?s:-s);
  long x=2,y=0,X=a,Y=b;
  long n=p;
  for(int k=1;n<=edge[1152];k++,n*=p){
   long v=2*X+Y;
   long G=abs(v)==4?v/4*10:(abs(v)==2?-v/2:0);
   long H=abs(v)==4?v/4*6:(abs(v)==1?-v:0);
   if(p==41959)G=(k%2?-4:4),H=G/2;
   long m[]={G,H,(p==41959?0:X),(p==41959?0:Y)};
   int j=upper_bound(edge,edge+1153,n-1)-edge-1;
   long mid=edge[j]+1+edge[j+1],w=Q;
   long r=i(2*n-mid)*128*Q/mid;
   assert(-Q<=r&&r<=Q);
   cnt[j]++;
   for(int l=0;l<K;l++){
    for(int d=0;d<4;d++)obs[j][d][l]+=i(w)*m[d]/k;
    w=i(w)*r/Q;
   }
   long U=a*X+b*Y-x,V=b*X+(a+b)*Y-y;
   x=X;y=Y;X=U;Y=V;
  }
 }
 assert(count==3877186);
 for(int j=0;j<1152;j++){
  printf("%ld",cnt[j]);
  for(auto &vv:obs[j])for(auto t:vv){putchar(' ');put(t);}
  puts("");
 }
}

'''
BASE = 'beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b'
EXT = '65089972d4415a0eef5ae7e1d0ecd447caa13758170b3338e50bd6e21c327547'
PACKED = '67518ebff1384089e4e9a2d9d3d99a8470cf72e77cdb3f29617091842a53e15f'
SPIN_HASH = '6632504534399db032a71f772af73ed9bbda49e23c870074781a7946525042ef'
H24 = '050eaf71f5d7881794bbdc59602fdba07c2a67dc383474b6abe7a832ac81c998'
H25 = 'a0a37f20ff736001b71cf01752c482d1a07b8da9f60a0f52d1bd62a74b36a62b'
H50 = '0844d12c26780af3ef14ad917374f4b97a4bad4a1c885fb13c7caddad1f26728'

def traces(args):
    if args.ledger:
        pc=np.load(args.ledger,allow_pickle=False)
    else:
        assert args.base and args.shards, 'give --ledger or both --base and --shards'
        assert sha256(args.base.read_bytes()).hexdigest()==BASE
        p,o,t,x,y=np.loadtxt(args.base,delimiter=',',dtype='i8').T
        c=np.where(y==0,x,np.where(x==0,y*3,-y*4))
        assert p[o==0].tolist()==[P] and c[p==2].tolist()==[4]
        assert np.array_equal(t,(abs(c)==3).astype(int)-(abs(c)==4))
        pieces=[np.c_[p,c]]
        dig=sha256()
        for lo,hi in [(1990000,2000000)]+[(i+1,i+2000000) for i in range(2000000,86000000,2000000)]:
            path=args.shards/f'classes_{lo}_{hi}.csv'
            dig.update(path.read_bytes())
            tab=np.loadtxt(path,delimiter=',',dtype='i8')
            if lo<2000000:
                assert np.array_equal(pieces[0][-714:],tab)
            else:
                pieces.append(tab)
        assert dig.hexdigest()==EXT
        pc=np.vstack(pieces)
    assert pc.shape==(4998470,2) and pc.dtype==np.dtype('<i8')
    b=pc.tobytes()
    assert sha256(b).hexdigest()==PACKED
    return b

def stage(args):
    root=args.checkpoint.resolve()
    root.mkdir(parents=True,exist_ok=args.resume)
    def frozen(name,data):
        p=root/name
        if p.exists():
            assert args.resume and p.read_bytes()==data, name
        else:
            with p.open('xb') as f:
                f.write(data)
    frozen('edges',(''.join(str(x)+'\n' for x in E)).encode())
    def compile_one(name,src):
        frozen(name+'.cpp',src.encode())
        exe=root/(name+'-replay')
        if not exe.exists():
            subprocess.run(['g++','-pipe','-std=c++17','-O3','-march=native',name+'.cpp','-o',str(exe)],cwd=root,check=True)
        return str(exe)
    frozen('euler.cpp',ORDINARY.encode())
    spin=compile_one('oriented',ORIENTED)
    data=subprocess.check_output([spin,'edges'],cwd=root,input=traces(args))
    assert sha256(data).hexdigest()==SPIN_HASH
    frozen('oriented.out',data)
    points=[1,E[18*64]]
    for j in list(range(19*64,23*64+1,64))+list(range(23*64+16,24*64+1,16))+list(range(24*64+8,24*64+33,8)):
        points.extend(range(points[-1]+200000000,E[j],200000000))
        points.append(E[j])
    todo=[]
    for lo,hi in zip(points,points[1:]):
        path=root/f'part{lo}_{hi}'
        if not path.exists():
            todo.append((lo,hi,path))
    if todo:
        exe=compile_one('euler',ORDINARY)
        def work(triple):
            lo,hi,path=triple
            blob=subprocess.check_output([exe,str(lo),str(hi),'edges'],cwd=root)
            assert blob
            frozen(path.name,blob)
            print('checkpoint',lo,hi,sha256(blob).hexdigest(),flush=True)
        with fut.ThreadPoolExecutor(2) as pool:
            list(pool.map(work,todo))
    r=bins(root,24.5)
    for n,f in [(1536,H24),(1552,H25),(1568,H50)]:
        dig=sha256(json.dumps(r[:n]).encode()).hexdigest()
        print('ledger',n,dig,sum(sum(x[:6]) for x in r[:n]),flush=True)
        assert dig==f
    return r,data

def local_tests():
    f=fmpz_poly([3,13,-15,-18,-1,1])
    assert f.resultant(f.derivative())==P*P
    # No linear or quadratic factor at 2. Check bounds before signed reduction.
    assert all((f(x)%2) for x in (0,1))
    assert any(x%2 for x in (f%fmpz_poly([1,1,1])).coeffs())
    assert E[1568]<2**36
    assert max(sum(abs(v) for v in (fmpz_poly([0]*k+[1])%f).coeffs()) for k in range(9))==3020
    assert 25*3020*2**36<2**53
    for o,w in [(1,[1,-6,15,-20,15,-6,1]),(2,[1,2,-1,-4,-1,2,1]),(3,[1,0,0,-2,0,0,1]),(5,[1,-1,0,0,0,-1,1]),(4,[1,-2,1])]:
        t=[0]
        for k in range(1,9):
            j=4 if o==4 else o//gcd(o,k)
            t.append([0,6,-2,0,2,1][j])
            u=sum(w[a]*t[k-a] for a in range(min(k,len(w))))+(k*w[k] if k<len(w) else 0)
            assert u==0
            perturbed=t.copy()
            perturbed[k]+=(-1)**k
            bad=sum(w[a]*perturbed[k-a] for a in range(min(k,len(w))))+(k*w[k] if k<len(w) else 0)
            reject(f'wrong Frobenius power {o} {k}',bad==0)


NEG=[]
def reject(name,passed):
    if ARGS.selftest:
        assert not passed, name
        assert name not in NEG
        NEG.append(name)

def compose(a,b):
    return tuple(a[j] for j in b)

def inv(a):
    return tuple(a.index(j) for j in range(5))

def element(word):
    return tuple(int(j)-1 for j in str(word))

def fourpoint():
    group={p for p in permutations(range(5)) if sum(p[j]>p[k] for j in range(5) for k in range(j+1,5))%2==0}
    rep=list(map(element,[12345,21435,23145,23451,34512]))
    sets=[{compose(inv(g),compose(h,g)) for g in group} for h in rep]
    assert list(map(len,sets))==[1,15,20,12,12] and set.union(*sets)==group
    rows=[]
    for block,expected in [([12345,13254,24531,25413],[37,35,0,-36,-36]),([12345,12453,23514,24531],[37,0,35,-36,-36])]:
        l=list(map(element,block))
        assert set(l)<=group
        def test(a,b):
            v=[0]*5
            for i,j in product(range(4),repeat=2):
                h=compose(inv(l[i]),l[j])
                v[next(k for k,S in enumerate(sets) if h in S)]+=a[i]*a[j]+b[i]*b[j]
            return [F(x,8) for x in v]
        w=[7,5,-7,-5,5,7,-7,-5]
        assert test(w[:4],w[4:])==expected
        for j in range(8):
            z=w.copy()
            z[j]*=-1
            reject(f'weight {block[1]} {j}',test(z[:4],z[4:])==expected)
        # Use the pair sum on the order-five classes.
        d,b,c,a,ap=expected
        assert a==ap
        rows.append((d+b+c+2*a,3*d-b+a,3*d-b+a,4*d+c-2*a,5*d+b-c))
    assert rows==[(0,40,40,220,220),(0,75,75,255,150)]
    assert [3*t+4*u for t,u in zip(*rows)]==[420*v for v in (0,1,1,4,3)]
    def compute(m,x,y,z,w):
        p=x+y
        if min(m,m+z,p,p+z,w,x+z+w,y+z+w)<0:
            return
        a,b=(sum(u*v for u,v in zip(t,[m,x,y,z,w])) for t in rows)
        R=p+4*z+3*w
        assert 3*a+4*b==420*R
        if m==1 and p<=1:
            assert R>=0
        return a,b,R
    assert compute(3,2,2,-2,1)==(-60,-60,-1)
    assert compute(1,1,1,-1,0)==(-140,-105,-2)
    assert compute(1,1,0,-1,1)==(40,-30,0)
    print('four-point forms',rows,'cone tests',sum(compute(*v) is not None for v in product(range(4),range(-4,5),range(-4,5),range(-4,5),range(5))))

def folding():
    # Triangular product and first nonzero p-adic term.
    for p in (17,28168922897):
        assert fmpz(p).is_prime()
        ds=[i for i in range(1,1156) if 1155%i==0]
        for c in range(1,61):
            for e in ds:
                v=c
                t=0
                while v%p==0:
                    v//=p
                    t+=1
                assert 2*e+t<min(4621,2*(e+1))
        for m in [2,4]:
            assert sum(comb(m,j)**2 for j in range(m+1))**15==({2:6,4:70}[m])**15
    # An exact primitive two-coordinate quadrature on Z/5^6.
    D=3
    p=5
    q=p**6
    U=(26,126)
    lattice=list(product(range(-D,D+1),repeat=2))
    def avg(a,b):
        u=pow(U[0],a,q)*pow(U[1],b,q)%q
        return F(1) if u==1 else F(-1,p-1) if u%(q//p)==1 else F(0)
    for a,b in lattice:
        assert avg(a,b)==((a,b)==(0,0))
    mu=F(D-1,D)
    def weighted(a,b):
        return sum(F((D-abs(i))*(D-abs(j)),D**2)*avg(a+i,b+j) for i,j in product(range(1-D,D),repeat=2))
    assert weighted(0,0)==1 and weighted(1,0)==mu and weighted(1,-1)==mu**2
    def gram(v,w,c=mu):
        return sum((-c)**(sum(v)+sum(w)-a-b-i-j)*weighted(a-i,b-j)
                   for a,b,i,j in product(*(range(t+1) for t in v+w)))
    box=list(product(range(2),repeat=2))
    for v,w in product(box,repeat=2):
        assert gram(v,w)==(v==w)*(1-mu**2)**sum(v)
    assert sum((1-mu)**(2*sum(v))/gram(v,v) for v in box)==(2/(1+mu))**2
    for j in range(1,7):
        reject(f'bad centering {j}',gram((1,0),(0,0),mu+F(1,j))==0)
    for m in range(1,D+1):
        mean=sum(comb(2*m,a+m)*comb(2*m,b+m)*avg(a,b) for a,b in product(range(-m,m+1),repeat=2))
        assert mean==comb(2*m,m)**2
    # In the actual group at k=6, the degree-125 moment has an alias modulo q.
    assert avg(0,125)==1
    for j in range(1,6):
        for r in range(5):
            # Scale by log q, take J(0)=1 with no positive powers.
            f=[F(1,factorial(k)) for k in range(j)]
            for ell in range(r):
                f=[(1-F(k,j+ell))*(f[k] if k<len(f) else 0)+(f[k-1] if k else 0)/F(j+ell) for k in range(len(f)+1)]
            n=j+r-1
            assert len(f)==n+1 and f[0]==1 and f[-1]==F(1,factorial(n))
            for k in range(1,n+1):
                assert not sum((-1)**(k-h)*f[h]/factorial(k-h) for h in range(k+1))
            if n:
                reject(f'missing Green term {j},{r}',sum((-1)**(n-h)*f[h]/factorial(n-h) for h in range(n))==0)
    print('folding, weighted Gram, primitive means, scaled germ jets checked')



def spin_rows(blob):
    # Four sets of real moments. Each row is multiplied by two in count
    # only for the 10-dimensional column, to cover |trace|<=10.
    rows=[list(map(int,l.split())) for l in blob.splitlines()]
    assert len(rows)==1152 and sum(x[0] for x in rows)==3878366
    assert all(len(x)==85 for x in rows)
    return [[[(1+(d==0))*q[0]]+[0]*5+q[1+d*K:1+(d+1)*K] for q in rows] for d in range(4)]

def central(blob):
    rows=spin_rows(blob)
    G,H,X,Z=[binned(r,A(0)) for r in rows]
    phi=(1+A(5).sqrt())/2
    def combine(parts,dim,co):
        tab=[[sum(f*t[j][k] for f,t in parts) for k in range(4)] for j in range(len(G))]
        return matrices(None,0,True,shift=1,override=(tab,dim,co))
    return [combine([(1,G)],10,6),combine([(1,H)],6,4),combine([(1,H),(2,X),(1,Z)],10,8)]+[combine([(1,G),(1,X),(p,Z)],12,8) for p in (phi,1-phi)]


def poisson_scale(r,x,d,f):
    a=A('1.5')
    t=18*x
    z=(-2*t).exp()
    k=x/(2*(1+z))
    W0=k*(1-z)
    def psi(u):
        return ((a+u)/2).digamma()
    assert 0<x<a
    arch=k/2*(psi(x)-psi(0)-z*(psi(-x)-psi(0)))
    arch+=A(0,2*k*(-(a+x)*18).exp()*(1/(a+x)+1/(a-x)))
    prime=k*sum(b[0].real-z*c[0].real for b,c in zip(binned(r,0,False,offset=-x),binned(r,0,False,offset=x),strict=True))
    return (f*A(P).log()+d*(psi(0)-A.pi().log()))*W0+2*d*arch-2*prime

def scale_bounds(rows):
    scales=['.25','.3','.35','.4','.5']
    phi=(1+A(5).sqrt())/2
    data={}
    def calc(x):
        k=x.str(15)
        if k not in data:
            g,u,v=[poisson_scale(r,x,d,f) for r,d,f in zip((rows[0],rows[2],rows[3]),(10,2,0),(6,2,0),strict=True)]
            # The Y coefficient has zero archimedean part.
            d=1/(18*x).cosh()
            data[k]=[y/(1+A(0,d)) for y in (g,g+u+phi*v,g+u+(1-phi)*v)]
        return data[k]
    for c in scales:
        x=A(c)
        ra=[(4*q-p)/3 for q,p in zip(calc(x),calc(2*x))]
        for j,a in enumerate(ra[1:]):
            val=a-ra[0]
            print('scale',c,j,val.lower().str(10),val.upper().str(10),flush=True)
            assert val>1 and val<5
            reject(f'scale {c} {j}',val.contains(-A(83)/85))
    return data

def pair_cap(col,b,y0,h):
    # lower bound on the common square across a pair at y in [0,h]
    m=asnp([col])[0]-b
    n=len(col)
    v=np.linalg.solve(m,atom(y0,n).real).real
    v=rounded((v+v[::-1])/2)
    den=toeval(col,v)-b*abs(sum(v))**2
    assert den>0
    ans=0
    for i in range(128):
        t=A(h)*(2*i+1)/256
        l=amplitude(v,t)-sum(abs(w) for w in v)*n*A(h)/(8*256)
        assert l>0
        ans=ans.max(den/(2*l*l)) if i else den/(2*l*l)
    return ans

def force_pair(cols,b,r):
    a=A(r)
    row=[x-a*a*y for x,y in zip(cols[3],cols[1],strict=True)]
    M=asnp([row])[0]+float(a*a)*b
    v=rounded(eigh(M,subset_by_index=[0,0])[1][:,0])
    cost=(toeval(row,v)+a*a*b*abs(sum(v))**2)/sum(abs(t)**2 for t in v)
    assert cost<0
    return cost


from functools import lru_cache
BP=A(47)/4
NPH=32768
PHGAPS={
    4:[(-175,145),(315,418)],8:[(-372,-283),(-131,215)],
    9:[(-438,-232),(-164,183),(599,706)],
    6:[(-452,-329),(-87,97)],
    16:[(-448,-313),(-163,175)],17:[(-217,94),(807,937)],
    18:[(-119,184),(374,439)],19:[(-510,-347),(-176,125)],
    21:[(-412,-247),(-53,192)],22:[(-381,-348),(-129,152)],24:[(-172,109)]
}

def smoothed(i,r):
    assert len(r)==1504
    t=C.zeta_zero(i).imag
    pi=A.pi()
    g=C(A(1)/4,t/2)
    theta=t*(2*A(P).log()-3*pi.log())+6*g.lgamma().imag
    y=g.conjugate()
    f2=y.polygamma(1)/4
    f3=-y.polygamma(2)/16
    arch=6*(A(3)/2*f2/BP**2-A(3)/2*f3/BP**3).imag
    tail=6*2*96*((-BP/2).exp()+(-BP).exp()/8)/BP**4
    v=binned(r,t,raw=True)
    prime=A(0)
    for k,row in enumerate(v):
        u=A(k)/4
        coeff=[4,0,-6,3] if u<BP else [8,-12,6,-1]
        for j,x in enumerate(row):
            prime+=x.imag*sum(coeff[l]*comb(l,j)*u**(l-j)/BP**l for l in range(j,4))/4
    return (theta+arch-prime+A(0,tail))/pi

def residual(t):
    x=abs(t)*BP
    assert x>0
    si,co=x.sin_cos()
    sj,cj=(2*x).sin_cos()
    pi=A.pi()
    v=(3-4*co+cj)/(3*x**3)+(4*si-2*sj)/(6*x**2)+(4*co-4*cj)/(6*x)
    v+=(-4*(pi/2-x.si())+8*(pi/2-(2*x).si()))/6
    return (-1 if t>0 else 1)*3*v/(2*pi)

@lru_cache(maxsize=1)
def mesh():
    step=8*A.pi()/NPH
    return [(j*step, (j*step/8).sinc()**4, residual(j*step) if j else A(0))
            for j in range(1+NPH//2)]

def verify_side(col,i,s,z,m=1):
    n=len(col)
    assert len(z)==2*n-1
    w=[C(z[k],0 if not k else -z[n+k-1])/10**10 for k in range(n)]
    l1=sum(abs(x) for x in w)
    local=(i==4 or (i==6 and m!=1))
    assert l1<(5 if local else A('.65'))
    NPH=131072 if local else 32768
    edge=A('.37') if i==4 else A('-.39')
    def target(t):
        a=int(min(edge,A(0))<t<max(edge,A(0))) if local else 0
        return s*(a+(m*residual(t) if m else 0))
    g=PHGAPS[i]
    costs=sum((x*(y-2)).real for x,y in zip(w,col,strict=True))
    samp=C.dft(w+[C(0)]*(NPH-len(w)))
    assert (samp[1]-sum(x*C(0,-2*A.pi()*j/NPH).exp() for j,x in enumerate(w))).contains(0)
    def covers(x):return any(1000*x>a and 1000*x<b for a,b in g)
    def exact(x):
        m=C(0,-x/4).exp(); q=C(0)
        for a in w[::-1]:q=q*m+a
        return q.real*(x/8).sinc()**4
    mini=A(0)
    # Bound the derivative interpolation on the whole primary period,
    # with true gap endpoints included on both sides.
    gapmax=A(0)
    assert covers(A(0)) and (not local or covers(edge))
    for a,b in g:
        for n0 in (a,b):
            t=A(n0)/1000
            mini=mini.min(exact(t)-target(t))
    for j in range(-NPH//2,NPH//2+1):
        if local:
            x=abs(j)*8*A.pi()/NPH
            d=(x/8).sinc()**4
            rr=0
        else:
            x,d,rr=mesh()[abs(j)]
        val=samp[j].real*d
        if covers(x if j>=0 else -x):
            gapmax=gapmax.max(x**4*(-val))
        else:
            assert j
            mini=mini.min(val-(target(x if j>=0 else -x) if local else (s if j>=0 else -s)*rr))
    delta=8*A.pi()/NPH
    interp=(25**2*l1+abs(m)*3*BP**2*2/(4*A.pi()))*delta**2/8
    # Add the correction everywhere, including on aliases.
    eps=(interp-mini)*(A.pi()/2)**4
    # For |x|<=1 in a tested gap, |d/dx (x^4 h)| <= (4+25)*l1.
    assert max(abs(a) for pair in g for a in pair)<990
    # Include endpoints to cover gaps clipped by the grid.
    for ab in g:
        for a in ab:
            v=A(a)/1000
            gapmax=gapmax.max(-v**4*exact(v))
    gapmax+=29*l1*delta/2
    k=4*abs(m)/(A.pi()*BP**3)
    u=4*A.pi()
    gapmax=gapmax.max((edge**4 if local else 0)+u*k)
    # For each ray a translated Poisson bound at distance 5 from the line.
    tax=20*((25/u**4+1/(16*u**2))*gapmax+(25/u**3+4/(27*u))*k)
    return costs+eps*(col[0].real-2)+tax,(costs,mini,eps,gapmax,tax)


def centre_checks(data):
    cols=central(data)
    for j,(b,h,t,m) in enumerate([(1,'.101','2.523','2.532'),(1,'.27','1.301','1.351'),
              (3,'.055','4.812','4.863'),(4,'.19','4.663','4.694'),(2,'.052','3.843','3.882')]):
        row=cols[j][0]
        a=cap(row)
        z=pair_cap(row,b,float(h),h)
        u=toeval(row,[C(1)]*72)/72**2
        print('centre',j,a.str(11),z.str(11),u.str(11))
        assert a<A(t) and z<1 and u<A(m)
        reject(f'overload pair {j}', z>=1)
    assert pair_cap(cols[4][0],0,.036,'.036')<2
    assert pair_cap(cols[3][0],0,.036,'.036')<3
    for i,b,h in [(0,1,'.203'),(3,0,'.152'),(4,0,'.164')]:
        print('forced',i,force_pair(cols[i],b,h))
    # A close pair and a second pair must fit one common test.
    col=cols[4][0]
    v=rounded(np.linalg.solve(asnp([col])[0]-2,atom(.052,len(col)).real).real)
    v=[(x+y)/2 for x,y in zip(v,v[::-1])]
    norm=abs(sum(v))
    a=toeval(col,v)/norm**2
    c=sum(abs(t) for t in v)/norm
    h=A('.052')
    assert a<A('3.845') and c<A('1.001')
    for j in range(256):
        assert amplitude(v,h*(2*j+1)/512)/norm-c*9*h/512>A('.962')
    assert 2*(A('.962')**2+(1-c*(A('.0022')*9)**2/2)**2)>a
    def R(t):
        y=A(t)*100
        return 4/((1+y*y)*(4+y*y))
    def tail(B):
        return B*4*A('1e-8')*A('2.29')/(A('1.5')*A('.2')**4)
    a,b=A('.9').sinc()**2,A('1.8').sinc()**2
    assert (A('1.532')*R('.101')/b+tail(33))<A('.004')
    def outer(t,m):
        return m*(R(t)/a+R('.10')/b)+tail(50)
    assert 2*R('.0022')+outer('.036',A('3.882'))<A('1.99')
    assert A('3.882')-2*A('.0198').sinc()**2<A('1.89')
    assert 2*R('.00105')+outer('.052',A('1.89'))<A('1.99')
    assert 4*R('.009')+outer('.036',A('4.694'))<A('1.99')
    assert 2*F(4,17*20)-1==F(-83,85) and (85*(2*R('.04')-1)+83).contains(0)
    assert outer('.055',A('3.882'))<A('.04')
    assert A(4)/85+outer('.036',A('4.694'))<A('.17')
    assert 33+A(P).log()+A('1.5').digamma()-A.pi().log()+4<50
    scale_bounds(spin_rows(data))

def shifted_tests():
    from flint import fmpz_mat,nmod_mat
    from collections import Counter
    # 0-based elements, leg labels fixed for every test.
    L=sorted(p for p in permutations(range(5)) if sum(p[j]>p[k] for j in range(5) for k in range(j+1,5))%2==0)
    R=[[{5:0,1:1,2:2,0:3}[sum(x==y for x,y in zip(g,h))] for h in L] for g in L]
    I=fmpz_mat([[int(i==j) for i in range(60)] for j in range(60)])
    def make(m,x,z,w):
        v=[m+6*x+4*z+5*w,m-2*x+w,m+z-w,m+x-z]
        return fmpz_mat([[v[j] for j in row] for row in R])
    u,v=[make(5,3,z,1) for z in [-3,3]]
    assert u*u==v*v and u!=v
    for z,expect,d,t in [(-3,-3,16,11),(3,21,40,7)]:
        assert 6+4*z+3==expect and d*d>2*t*t and 3+z+1>=0
    # Congruences seen on the three modular columns.
    for j in range(5):
        assert (4,0,1,-1,-1)[j]%5==(1+(3,-1,0,3,3)[j])%5
    for mat in (u,v):
        smith=mat.snf()
        assert Counter(int(smith[i,i]) for i in range(60))=={1:16,12:19,60:9,540:6,2700:9,13500:1}
    assert [(j+45*I).rank() for j in [u,v,2*u,2*v]]==[44,60,60,60]
    for a in range(1,9):
        for t in range(1,9):
            b=make(a,a,-a,0)
            assert (b+15*t*I).rank()==(44 if a==t else 60)
        reject(f'positive marked rank suffices {a}',(b+15*(a+1)*I).rank()<45)
    # phi maps to 3, the two triplets become identical, 4 reduces to 1+3.
    for a,b,c in product(range(5),repeat=3):
        vals=[a+3*b,a-b+c,a-c,a+3*b]
        k=nmod_mat([[vals[i] for i in row] for row in R],5)
        expected=(a!=0)+9*(b!=0)+25*(c!=0)
        assert k.rank()==expected
    for x,y,z,w in product(range(-5,6),repeat=4):
        p=x+y
        if min(1+z,p,p+z,w,x+z+w,y+z+w)<0:
            continue
        r5=((1+z)%5!=0)+9*((p+z)%5!=0)+25*(w%5!=0)
        bad=p+4*z+3*w<0
        assert bad==(r5==9 and 1+x*x+y*y+z*z+w*w<=7)
        assert bad==(r5==9 and 1+3*p+4*z+5*w in (3,6))
    assert (1+F(60,2**24))**60 < 2
    assert 60*11==44*15 and (15-1)%4==2
    for z in range(-8,9):
        assert (15*z+45-1)%2==z%2
    for m in range(9):
        reject(f'raw shift at base {m}',(60*m+15-1)%4==0)
    print('marked ranks, Smith, 125 reductions and simple-base sign tests checked')

WITNESSES = {
    (4, 1, 0): [
        230723306,452129954,445198205,437285883,429228294,421436490,413892110,406260153,396110878,
        384858501,371497685,358423411,343975382,329444334,313812222,297614232,281044397,264097262,
        248156885,233302303,218152559,200919951,185198301,168384547,151656612,135335306,121972726,
        110506339,99196043,88719329,77026297,67090376,56273150,47481178,39278288,31457434,
        25485386,20657877,15845333,12457997,9398527,7193118,6082082,3886049,2781965,
        2011798,1875634,4207421,6955056,9733088,13410260,16659934,18336646,19939638,
        22088540,25967900,30505972,34841958,39681708,43581690,45906005,47481531,49348134,
        50669069,53227496,55722037,58806840,59581003,61250329,62691414,63764910,64410470,
        62884926,61460282,59510730,58280724,55463625,54043859,53428152,51441529,47819192,
        44695376,41362451,36964735,33867930,31355671,28856119,25583154,23539165,21189709,
        18795843,16301317,13555950,11084860,7343185,4625885,-18403299,-36365986,-52056224,
        -68612601,-82970557,-96491727,-108570724,-122376003,-136172872,-149179170,-161431986,-173289978,
        -183249001,-189179654,-194675834,-199698355,-203159839,-206109929,-210601850,-213442540,-213694971,
        -213087246,-210676758,-207950352,-202951168,-198320392,-191928190,-185727697,-178612950,-171150541,
        -163661084,-157075372,-149518973,-139898738,-129778493,-117945499,-106528610,-95964679,-86671041,
        -77571888,-69772788,-60986501,-51916964,-42600159,-32792884,-24817181,-17714273,-11646010,
        -5646628,-1189105,4542599,9241172,13749038,18279560,21611904,24732935,26926662,
        28155805,28759213,28290018,26512814,26221313,24761261,23652217,24382615,23455711,
        22097300,19530812,17424045,13486853,10090077,7591077,6370891,4579061,2668987,
        1273815,-40998,-1719488,-3384536,-4562148,-5503631,-6384553,-7801954,-8387267,
        -8499373,-8752550,-8075975,-7273135,-6229238,-6845356,-7251028,-7945395,-7026669,
        -5905924,-4266387,
    ],
    (4, -1, 0): [
        -80166093,-162655886,-163390276,-163368017,-162748029,-161150443,-158685648,-155564566,-152572445,
        -149263337,-145716843,-141372733,-136793518,-131674940,-126176132,-120489177,-114523510,-108204552,
        -101405377,-93964672,-86381594,-79102342,-71381416,-63938139,-56528386,-48848738,-40485226,
        -31738745,-23345399,-15016432,-7218050,585224,7706748,15091787,22312437,29105831,
        36002992,42603213,48565891,54302856,59482792,64353966,68906866,72676180,76211941,
        79212864,81612689,84270467,86549385,88318274,89823855,90808627,90849449,90374470,
        89707718,89059260,88288938,87090670,85821214,84056258,81505823,78573079,75730544,
        72684460,69839019,66972170,64158973,60707154,57527403,54354855,51134753,47962838,
        44396957,40923755,37487812,34393330,31046521,28274822,25931200,23300771,20423309,
        17929123,15574820,13071930,11147938,9673365,8291830,6816835,5817794,4854518,
        3973572,3185296,2477684,1957025,1177776,697891,8692152,17352294,26431010,
        35014108,43736694,52523972,61363847,69531581,77229123,84807042,91956472,98609830,
        105328788,112614877,119332304,125469197,131434536,136728367,140685083,144405837,148239329,
        151430101,154301761,156601690,158621513,159695841,160456663,160538505,160117129,159317119,
        157787485,155515070,152846020,150278300,147487746,144721916,141451626,137488795,132797068,
        127879694,122338137,116974034,111634712,106251393,100942218,95152661,88938770,82634660,
        76494353,70128203,64390743,58588035,52897995,47500262,42055677,36829480,31777962,
        26795563,22059248,17352220,12632938,8738916,4828718,1280802,-1359132,-4056586,
        -6513237,-8894202,-10812492,-12990658,-14803013,-15935654,-16446257,-16876793,-17264671,
        -17229210,-17081590,-16924686,-16507075,-15856661,-15072828,-14193456,-13449139,-12530659,
        -11521046,-10551811,-9309870,-8066169,-6820332,-6043013,-5297531,-4671479,-3698052,
        -2731090,-1802090,
    ],
    (6, 1, 1): [
        26353330,50689290,49806167,48356453,46941239,45595770,44102726,42571214,41073343,
        39336569,37679441,35820255,34373299,32685036,31238473,30033968,28668773,27616647,
        26454891,25474111,24868436,24262741,23884183,23340549,23031674,22479634,22618874,
        22643798,22899917,22850819,22857674,22672258,22527513,22111655,21557078,21156498,
        21041717,20866818,20913029,20758619,20494101,20362256,20330141,20099106,20017028,
        19939433,19676448,19636385,19622149,19548571,19978912,19812433,20105858,20125750,
        20386682,20417057,20448907,20491652,20527044,20827736,20959485,20754976,20625042,
        20086140,19722722,19327009,18640523,18114218,17497699,16966614,16346573,15525357,
        14624671,13495838,12565249,11500378,10576265,9591012,8674682,7735702,6901384,
        6095764,5464463,4891291,4179586,3512990,2987932,2537681,2129240,1796336,
        1497433,1311899,1097783,723375,356550,242934,-21062,2866375,5268015,
        7748469,9882092,11921653,14029254,16248116,18155291,19966124,21659191,23147209,
        24638640,25763797,26683297,27646969,28570311,29300516,29788774,30001790,30183303,
        30275589,30518290,30312356,30291833,29870375,29640764,29434056,29256289,29216456,
        28954347,28887869,28543953,28340786,28235479,27670834,27502775,27161951,27056283,
        27167636,27081287,26807212,26556626,26169927,26069795,25677400,25499388,24845269,
        24710603,24273723,23823223,23303214,22699988,22215004,21933669,21527427,21133748,
        20829839,20379812,20058873,20020802,19769448,19732340,19526562,19317363,19040531,
        19019843,19032061,19187133,19357156,19775273,20062400,20434237,20335095,20312778,
        20117662,20037358,19710406,19366312,18819402,17969391,17333414,16417538,15626192,
        14672828,13515737,12554260,11272256,10045606,8691433,7557058,6474929,5388601,
        4356268,3286022,2133231,1496581,
    ],
    (6, -1, 0): [
        -103020953,-206465764,-205966618,-205086194,-203577217,-201434462,-198891458,-195820042,-192175206,
        -187914214,-183071585,-177768709,-171860419,-165540431,-158639039,-151306652,-143626907,-135531296,
        -127158363,-118443726,-109398534,-100141534,-90763342,-81338029,-71892865,-62527843,-53066259,
        -43834129,-34832893,-26103186,-17599619,-9374856,-1430037,6108142,13199567,20036073,
        26568508,32702110,38435009,43610637,48413249,52817586,56814711,60272245,63228489,
        65778392,67771002,69542623,70801465,71666774,72277067,72311713,72219042,71731740,
        70993396,69914931,68496945,66851790,65015902,63103005,60927020,58514627,56006261,
        53357616,50725329,47979110,45080029,42146971,39179201,36200515,33206233,30182664,
        27114046,24149588,21304177,18527981,15883504,13376702,11050099,8924119,7056013,
        5370444,3923364,2669290,1560961,659397,-67029,-603378,-990231,-1228938,
        -1314009,-1275779,-1170039,-1077457,-931683,-637370,-458368,-9314000,-18743106,
        -28229300,-37789484,-47211246,-56502265,-65658357,-74733230,-83724631,-92384839,-100779227,
        -108705144,-116382968,-123689035,-130392781,-136641287,-142281907,-147535499,-152241126,-156303028,
        -159753035,-162416510,-164580109,-166032584,-166951431,-167080909,-166581842,-165505612,-163900932,
        -161891672,-159284007,-156300907,-152881897,-149060323,-145022079,-140471024,-135698634,-130509419,
        -125052339,-119457517,-113690857,-107762696,-101695731,-95503349,-89370465,-83221283,-77242687,
        -71151175,-65175401,-59290261,-53654703,-48140026,-42774171,-37492313,-32436603,-27609028,
        -23026241,-18713565,-14613032,-10686002,-7137378,-3779266,-782073,2009026,4589515,
        6947793,9108558,10969204,12616789,14057687,15213090,16147669,16658101,16966033,
        16994530,16903670,16517329,15967290,15219364,14276240,13362194,12293427,11227818,
        10070173,8869211,7786957,6636121,5548365,4477201,3571808,2793756,2106130,
        1514517,962344,511357,264654,
    ],
    (6, 1, -5): [
        234942450,466375316,462456759,457117148,450721734,442883669,434172088,424544001,413901690,
        402381390,389907063,376470020,362192893,347222599,331763070,315915917,299781054,283224828,
        266760707,250288107,234212219,218144249,202365555,186648130,171445627,156189770,141771073,
        127812440,114897749,102537565,90905013,79416819,68589204,58623130,49724135,41530596,
        34373457,28096251,22702434,18112446,13850825,10311537,7326673,4879175,3582079,
        2754729,2724760,3283936,4836243,6354471,8705105,10928530,13499746,16230514,
        19392897,22298002,25422110,28804413,32163118,35987049,39744852,43142220,46190348,
        48725843,51087903,52954710,54417915,55560767,56791604,57729805,58572147,58692679,
        58405872,57476577,56549421,55198017,53646634,51844129,49784633,47370640,44761051,
        41901302,39146737,36310278,33392033,30399883,27461316,24543790,21721443,19015101,
        16369635,13877819,11310554,8646210,6349183,4247011,2472662,9323241,18335005,
        27407621,36387005,45216459,53681997,61763325,69306262,76858183,83443905,89178759,
        93779236,97531616,100276328,101909533,102942074,102838515,102207181,100554562,98094803,
        94671126,90380117,85031112,78783057,71695345,63946514,55403293,46160558,37352754,
        28197095,19172722,9712022,334067,-9477798,-19562295,-29439372,-39201524,-48961624,
        -58398835,-67102707,-75661419,-83668113,-91583023,-99029277,-106101178,-112461986,-118280021,
        -123491994,-128355797,-132883526,-136702525,-139771397,-142034259,-143653370,-144573414,-145023896,
        -144827552,-144191034,-142667610,-140322964,-137556445,-134175328,-130219606,-125984297,-121607893,
        -116413811,-111076048,-105243779,-99404529,-92776590,-86140001,-79636685,-73236412,-67005987,
        -61125535,-55532008,-50260644,-45217224,-40337315,-35768191,-31218434,-27157896,-23243228,
        -19767481,-16758290,-13950172,-11714406,-9823659,-8447413,-6822761,-5336816,-3997748,
        -2942690,-2103731,-1365926,-509100,
    ],
    (8, 1, 1): [
        26849518,52277628,51663295,50929183,50274646,49844856,49237703,48573474,47955998,
        47548312,47085432,46660277,46179793,45598470,45188721,44779074,44325210,43895726,
        43374723,42766385,42202150,41761030,41337041,40722345,40226156,39673129,39031872,
        38682225,38298501,37735647,37003024,36368471,35709682,35191722,34607289,33857179,
        33290322,32622837,32013203,31417631,30785909,30138288,29479819,28859565,28233987,
        27509440,26805527,25787685,24952080,24134166,23431331,22859340,22286755,21679348,
        20988623,20370627,19826561,19220981,18740372,18018976,17361268,16846429,16224235,
        15664296,14973410,14360888,13795502,13437403,12857876,12278062,11808872,11155070,
        10662278,10193334,9757116,9189313,8652846,8191226,7708963,7274447,6933430,
        6481240,5942444,5510676,5061537,4690527,4279963,3697674,3122855,2672818,
        2150992,1506083,1074908,1069069,2009693,3131174,4185381,5042177,5918592,
        6623997,7559653,8449772,9260236,9773404,10242319,10836655,11459585,12082083,
        12499857,12854755,13147253,13513364,14082466,14380003,14956466,15163209,15410088,
        15669854,15721944,15800439,15690085,15695176,15733785,15965117,16027368,16000552,
        16087604,15949043,15947651,16225967,16241457,16266098,16134899,16058784,16046691,
        15960211,15900294,15637296,15336928,14965467,14625447,14346649,13915300,13448463,
        12830226,12276585,11863335,11340959,10908509,10186193,9541829,9142221,8626729,
        8221634,7851989,7289662,6812658,6406565,6236930,6038755,5864229,5606973,
        5249360,5037733,4542593,4294382,3896261,3521563,3281656,3097551,2971717,
        2765445,2482744,2233315,2104177,2055992,1849974,1617987,1323484,1199222,
        976768,855016,631076,354791,276500,
    ],
    (8, -1, 1): [
        -4266321,-9087905,-9353429,-9642445,-9935235,-10223124,-10541431,-10893799,-11228745,
        -11476911,-11755174,-12051424,-12366552,-12659042,-12853028,-13075411,-13338327,-13547702,
        -13722066,-13887736,-14038201,-14210047,-14245951,-14414840,-14472547,-14565287,-14662639,
        -14629010,-14596840,-14513542,-14449940,-14310990,-14210957,-14032072,-13827600,-13690048,
        -13414589,-13160811,-12921544,-12640568,-12408327,-12134220,-11824351,-11528705,-11245575,
        -10973765,-10690912,-10486903,-10227856,-9957100,-9666698,-9336523,-8957086,-8590096,
        -8233365,-7823374,-7367056,-6983849,-6510874,-6085076,-5669812,-5189626,-4774659,
        -4359487,-3992803,-3553414,-3129059,-2681728,-2334532,-2023690,-1664736,-1411543,
        -1134214,-869078,-621590,-422101,-181287,41924,214127,372997,564795,
        684583,739144,806481,841437,886238,876733,807012,717064,660370,
        552447,391345,306024,-914043,-1894593,-2783395,-3675619,-4661928,-5563275,
        -6488851,-7378202,-8278718,-9141942,-10061796,-10922353,-11757482,-12625231,-13417841,
        -14213416,-15005514,-15807667,-16489772,-17121700,-17835656,-18402782,-19011026,-19624396,
        -20166995,-20715744,-21256365,-21787478,-22278054,-22663583,-22970352,-23285265,-23630564,
        -23861073,-24118949,-24326965,-24363280,-24482213,-24528328,-24521518,-24468034,-24372907,
        -24237165,-24015055,-23788064,-23543717,-23248137,-22954070,-22629271,-22325988,-21979945,
        -21643167,-21269400,-20827420,-20390977,-19876904,-19451278,-18987228,-18400719,-17860039,
        -17295747,-16685461,-16134952,-15549840,-14935145,-14273566,-13604580,-12899457,-12215884,
        -11567433,-10846707,-10268220,-9575637,-8952722,-8369374,-7750952,-7112821,-6469511,
        -5876832,-5326205,-4777145,-4214787,-3661320,-3177132,-2740433,-2306132,-1859351,
        -1486849,-1109479,-813272,-558848,-325811,
    ],
    (9, 1, 1): [
        14459222,28187472,27770770,27370386,26898888,26411603,25951026,25475145,25037145,
        24528313,24075112,23631585,23081490,22660013,22330050,22049736,21773872,21455723,
        21258724,21045780,20816600,20632822,20574740,20475319,20377318,20294791,20210146,
        20082444,19945299,19958430,19912383,19808393,19664164,19521069,19361602,19185635,
        18968772,18743696,18493100,18238715,17900892,17473008,16990619,16542535,16124779,
        15743892,15367233,15002143,14583397,14156042,13729946,13234891,12641112,12096064,
        11639455,11223894,10808756,10441084,10091226,9758406,9437425,9173048,8903127,
        8626693,8388512,8285296,8066085,7804823,7617106,7486359,7346702,7162493,
        7071593,6909632,6679752,6442218,6263418,6019480,5804188,5567087,5290760,
        4975702,4519930,4118274,3742623,3332016,2956536,2513661,2115262,1710847,
        1281346,889574,593683,746146,1529874,2275500,2996313,3893607,4850620,
        5699406,6477058,7328140,8242045,9157568,10056993,10994385,11951371,12863922,
        13814126,14657338,15562065,16373146,17181719,18106239,18878098,19514806,20185907,
        20823927,21416388,21879040,22290312,22719334,23042314,23270322,23507366,23627878,
        23688344,23761652,23792736,23732478,23611266,23470822,23314164,23143441,22957667,
        22723792,22520195,22355630,22106080,21786448,21430582,21011022,20586866,20191378,
        19820364,19463917,19074816,18690320,18341115,18000204,17584631,17132330,16749580,
        16364701,15825831,15334928,14851907,14277484,13726757,13197658,12616920,11991971,
        11293886,10672871,10029903,9238779,8538359,7913762,7229374,6610258,5908880,
        5256213,4601842,3986127,3411408,2853194,2358965,1903514,1527454,1193581,
        824425,479005,283495,184912,87510,
    ],
    (9, -1, 1): [
        12279545,22943283,22046352,21080231,20094735,19244529,18438664,17536288,16697339,
        15726254,14812435,14000359,12958125,12159170,11611650,11058477,10518963,9774162,
        9336398,8749160,8233383,7928082,7688093,7378427,7130209,6816002,6415537,
        5911506,5404149,5366490,5200117,4958738,4795569,4588578,4360947,4227014,
        4129259,4037276,3999110,4112941,4106213,3955416,3770500,3739477,3880899,
        4185283,4535363,4916467,5275408,5600285,5934110,6148420,6119553,6207327,
        6425823,6711124,6998342,7276920,7545012,7750115,7962264,8165450,8317903,
        8449679,8580311,8926139,8908157,8783264,8722804,8750354,8793850,8793917,
        8959791,8908069,8832119,8674951,8627222,8468274,8344285,8190452,7960055,
        7615856,6977517,6463737,5966850,5376711,4911754,4231807,3587672,2939700,
        2277782,1618279,1112689,-986389,-1927640,-2944596,-3962413,-4670963,-5276700,
        -6022746,-7044823,-7895181,-8635433,-9388252,-10083105,-10828270,-11560474,-12392860,
        -13122380,-13989263,-14727106,-15478898,-16192715,-16561855,-17325461,-18147812,-18741153,
        -19355605,-19962966,-20613496,-21273153,-21970641,-22720202,-23460390,-24128369,-24917394,
        -25733243,-26386605,-27036722,-27722181,-28427669,-29021279,-29503259,-29933293,-30173312,
        -30485331,-30737342,-30693681,-30718154,-30744553,-30684123,-30636004,-30369602,-29928569,
        -29338875,-28636809,-27951953,-27261816,-26426982,-25565423,-24737750,-23901267,-22852349,
        -21786195,-21002865,-20121931,-19197218,-18455706,-17531653,-16585707,-15677279,-14872209,
        -14249872,-13502659,-12749753,-12302007,-11636823,-10795487,-10129197,-9316250,-8720131,
        -8061360,-7472064,-6830546,-6146705,-5578145,-4951221,-4330471,-3681807,-3103680,
        -2701995,-2341525,-1798600,-1144927,-706208,
    ],
    (16, 1, 1): [
        16872029,32149458,31536536,30703413,30261863,29905712,29845761,29488462,29119953,
        28704825,28180592,27676332,27350656,27095771,26638174,26377473,25702097,25151312,
        24402902,23881473,23376200,23523806,23319185,22961664,22510167,22071239,21541650,
        21292709,20988915,20598903,20264592,19870636,19442352,19048753,18787565,18523290,
        18398830,18243630,17997104,17716683,17361852,16793236,16670216,16541255,16429710,
        16322499,16097128,15902695,15480539,15214888,15090273,14827438,14788429,14435845,
        14040104,13778431,13452516,13169041,13032090,12780327,12586128,12321592,11930706,
        11346852,10974268,10531431,10150488,9905125,9637696,9135173,8635234,8210016,
        7805760,7731313,7506372,7147724,6620633,6201501,5561249,5108758,4603086,
        4271692,4044414,3802121,3338119,3001223,2590552,2144219,1896666,1744755,
        1626791,1123869,895712,1138483,2459001,3655083,4951562,6491752,7579208,
        8520481,9179238,10107571,10808711,12014743,13125590,14107461,14840053,15394666,
        15828126,16428064,17133816,17615944,18395932,18892822,19251515,19616213,19990153,
        20172315,20690477,21146511,21540021,21747288,21918066,21751141,21670708,21886186,
        22091454,22322230,22397371,22310757,22063832,22069758,21969382,21984707,22038849,
        21767727,21503938,21202218,20751642,20373808,20197374,19925434,19681945,19391301,
        19059334,18344977,17792028,17171107,16801270,16439550,16078043,15509558,14949284,
        14291831,13741534,13492298,13042230,12552428,11908370,11418004,10634941,10166238,
        9651547,9231214,8781252,8648752,8080042,7653318,7006399,6476270,5997259,
        5642992,5237245,4806581,4385701,3738287,3371367,2940069,2739591,2436423,
        2272081,1878901,1487198,1079771,757145,
    ],
    (16, -1, 1): [
        14445013,27796321,27297796,26550961,26137179,25751385,25423824,24907896,24361035,
        23886478,23297038,22789850,22315109,21787522,21094881,20532581,19728855,19018890,
        18191106,17533999,17005009,16820461,16488089,16055463,15562300,15047189,14557855,
        14182879,13820914,13358896,13005158,12564422,12253215,12033524,11909486,11783096,
        11715423,11672809,11602511,11538988,11423457,11203205,11217060,11275927,11382482,
        11518106,11575366,11740616,11769996,11862273,12007925,12088945,12211491,12121971,
        12008871,12009932,11987997,11973443,12004435,11968111,11968184,11909067,11813206,
        11507298,11265752,10924223,10636595,10403727,10140049,9773918,9399384,9060887,
        8754844,8661532,8413016,8062957,7532139,7074799,6469651,5980625,5439023,
        4981629,4602051,4242879,3786386,3408150,2992330,2528185,2197354,1885892,
        1653211,1124548,816489,-791032,-1586024,-2443387,-3309854,-4005863,-4950592,
        -5871749,-6960656,-7858512,-8802595,-9351968,-9954833,-10579869,-11318021,-12155992,
        -12998479,-13784627,-14429454,-15297099,-15982682,-16858706,-17625220,-18298804,-18899217,
        -19586320,-20054373,-20578680,-21008320,-21510984,-22051120,-22792357,-23467254,-23901470,
        -24288459,-24548438,-24889374,-25250643,-25647961,-25827051,-25974416,-25973948,-25964280,
        -26033692,-26094188,-26051637,-25975558,-25771910,-25356662,-24894970,-24330189,-23714246,
        -23137668,-22704101,-22148924,-21623313,-20892445,-20135214,-19323456,-18661771,-17937524,
        -17216966,-16388636,-15399534,-14558026,-13776679,-13113148,-12364213,-11786051,-11056416,
        -10398235,-9714404,-9036713,-8156566,-7494723,-6719742,-6140208,-5536017,-4917350,
        -4291593,-3726180,-3282506,-2866305,-2629068,-2214492,-1877714,-1410027,-1069457,
        -698136,-502061,-313909,-126281,-5955,
    ],
    (17, 1, 1): [
        -9311442,-19600254,-20030333,-20512794,-21064242,-21681931,-22412235,-22945991,-23645614,
        -24141205,-24704736,-25176722,-25546665,-25852439,-25976829,-26072211,-25931823,-25776948,
        -25530894,-25313747,-25067571,-24392263,-23952180,-23568708,-23156280,-22760809,-22302127,
        -22027739,-21705116,-21447603,-21260782,-21107955,-20959334,-20880225,-20838605,-20821107,
        -20834093,-20839025,-20878387,-20737284,-20603499,-20540223,-20237440,-19791325,-19378973,
        -18906149,-18421505,-17937536,-17258571,-16647521,-15878527,-15252398,-14495018,-13815695,
        -13208676,-12606784,-12110217,-11610021,-11178473,-10823431,-10473897,-10146568,-9877316,
        -9833268,-9618872,-9406403,-9111017,-8940389,-8800964,-8478371,-8256297,-7920508,
        -7613695,-7188068,-6684456,-6267530,-5644757,-5101678,-4470345,-3834568,-3303894,
        -2756814,-2201652,-1590886,-1203019,-775012,-470617,-124004,113067,183674,
        272734,221489,217787,653418,1393100,2004079,2847042,3593015,4526050,
        5621611,6686677,7820674,8866474,10209115,11501815,12729277,13806108,14990210,
        16162624,17160543,18246292,19061045,19869640,20483106,20909634,21366019,21602016,
        21923222,22055963,22076859,22161102,22198461,22200222,21974435,21782680,21755416,
        21747176,21705254,21720261,21795861,21898894,21968342,22079991,22218652,22447585,
        22467107,22584423,22603232,22604912,22491155,22265328,22010162,21640955,21290846,
        20905055,20216194,19538297,18940294,18189297,17421965,16606320,15888868,15146880,
        14434110,13802299,13260221,12698802,12120780,11666080,11138203,10797718,10435193,
        10136052,9830633,9497908,9460766,9184824,8862387,8526580,8166298,7840124,
        7413312,7018369,6522652,5990269,5377021,4752248,4236669,3586964,3050381,
        2447058,1901830,1377498,975801,692799,
    ],
    (17, -1, 1): [
        40078907,78043573,77043648,75892436,74887838,73753766,72619566,71847782,70629617,
        69784479,68769375,68032081,67184885,66208167,65453637,64747124,64292308,63722578,
        63269848,62406323,61560507,61377830,60775493,60034691,59180991,58438548,57731240,
        56758814,55975105,54981316,53863421,52499813,51444055,50366823,49207936,47924143,
        46730264,45482814,44140473,43026863,41914681,40676088,39767111,39077926,38466536,
        37743629,36988800,35947795,35259657,34594807,34199882,33584463,32984237,32182889,
        31352664,30574342,29584111,28654920,27726603,26596295,25584696,24602048,23627991,
        22087126,20834020,19677242,18676265,17550362,16426295,15518680,14354484,13417155,
        12499978,11893086,11208317,10281471,9858840,9324322,8969164,8638550,8141986,
        7622872,7135240,6938496,6386863,5992120,5393959,5002727,4464767,3681789,
        3032595,2103826,1458386,-777707,-1684829,-2982517,-3574873,-4363643,-4783761,
        -5132701,-5287613,-5575109,-5796329,-5395781,-5098089,-5003670,-5137183,-5028740,
        -4844096,-4795783,-4463855,-4605221,-4791092,-5350017,-5696699,-5794741,-6231124,
        -6441334,-6854646,-7099630,-7377685,-7491291,-7725425,-8383448,-9004908,-9233781,
        -9364913,-9528134,-9515395,-9376402,-9147802,-8975220,-8595740,-8110419,-7568211,
        -7199236,-6610725,-6022157,-5426850,-4925776,-4580957,-4207499,-3873907,-3347294,
        -2930548,-2859714,-2728064,-2330848,-2163315,-1990962,-1871708,-1576138,-1356343,
        -1038280,-527589,-6622,300340,397167,739842,824703,1211200,1472096,
        1840886,2057912,2267869,3067949,3465300,3725472,3793973,3830955,3895356,
        3812298,3856356,3679445,3362415,2897325,2492274,2329445,1865797,1635775,
        1276710,1041313,667338,620523,604291,
    ],
    (18, 1, 1): [
        28566433,56152833,55362095,54414590,53403337,52634869,51896933,51328995,50817214,
        50213199,49802701,49331487,48673625,48048910,47264551,46451966,45559110,44547685,
        43590110,42678604,41743197,41078718,40493687,39856712,39217674,38534041,37830219,
        37012257,36340330,35785798,35101422,34554666,33988282,33495234,33035363,32506254,
        32052392,31535969,30950323,30473821,29910604,29341789,28838475,28456608,28298627,
        28054604,27864358,27769547,27526662,27152843,26864292,26353833,25791456,25224165,
        24671705,24177084,23550506,23018559,22520588,22019301,21573330,21040409,20411015,
        19680308,18839723,18117147,17308542,16482172,15746074,15073667,14430669,13786494,
        13171074,12520795,11728999,10958918,10220863,9409972,8643517,7918031,7145961,
        6523921,5912802,5438136,5060111,4543484,4110595,3663693,3136399,2596900,
        1945095,1272721,716888,568452,1210238,1724192,2397212,3077479,3759335,
        4575712,5159939,5852063,6418689,6845884,7408501,7904384,8401249,8963212,
        9379370,9903211,10450666,11003027,11658163,12237726,12794043,13458794,13928010,
        14466721,15107738,15650922,16470314,17211084,17969920,18778449,19262484,19646816,
        19878918,19976251,20141223,20119917,20089381,20045081,19937435,19885397,19938295,
        20053563,20077270,20004463,19802070,19440197,18952776,18384810,17660126,16918215,
        16225539,15570289,14982759,14288243,13645099,13089741,12399495,11855198,11253489,
        10548514,9858951,8919861,8064822,7256798,6393433,5780940,5063182,4341565,
        3705406,2970908,2291690,1772691,1334582,991342,752778,551873,456278,
        259227,134119,47671,-92491,-164484,-312553,-540675,-650472,-863642,
        -920132,-866503,-740109,-464413,-283582,
    ],
    (18, -1, 1): [
        1292161,1410837,581662,-417926,-1409507,-2165199,-2725409,-2986913,-3300586,
        -3415605,-3460637,-3592242,-3712560,-3819257,-3997521,-4223725,-4676073,-5241088,
        -5759756,-6265145,-6744012,-6787481,-6672892,-6606462,-6479566,-6343937,-6255678,
        -6305634,-6081001,-5876245,-5859837,-5642133,-5656973,-5737714,-5842661,-6013744,
        -6024240,-6046239,-6083145,-5933031,-5863925,-5816331,-5738611,-5415217,-5015734,
        -4757443,-4439930,-4212297,-4103552,-4123561,-3994792,-4106435,-4143241,-3949181,
        -3733049,-3429610,-3200320,-2893671,-2605990,-2262886,-1922792,-1690893,-1573475,
        -1641831,-1833952,-1949883,-2177499,-2300406,-2300996,-2148428,-1957110,-1717696,
        -1418115,-1248910,-1110948,-945889,-885413,-868134,-844142,-862340,-998320,
        -970931,-934338,-772671,-462300,-297830,-44444,189555,322470,387501,
        333919,225184,44161,-1413399,-2483144,-3652776,-4832829,-6085889,-7386430,
        -8814626,-10279247,-11555639,-12943264,-14168083,-15133175,-16037929,-16700830,-17423128,
        -18193773,-18836224,-19441289,-20170016,-20769385,-21388366,-22273072,-23057644,-23803715,
        -24535413,-25047959,-25365290,-25416976,-25521110,-25462568,-25394844,-25488728,-25630954,
        -25861480,-26125204,-26315400,-26643965,-26892565,-27212042,-27457165,-27591097,-27369752,
        -26952469,-26687315,-26263033,-25874727,-25540351,-25316699,-24978493,-24795403,-24611424,
        -24216363,-23828668,-23418678,-23096928,-22600215,-21995966,-21396380,-20648781,-19894951,
        -19208704,-18537387,-18116024,-17521407,-16991358,-16577214,-15930034,-15396061,-15001943,
        -14572588,-14152967,-13763489,-13253022,-12475357,-11655551,-10825121,-9987310,-9173112,
        -8493280,-7814287,-7195149,-6604004,-6013632,-5558328,-5191891,-4685400,-4303627,
        -3752575,-3101369,-2363313,-1536154,-922642,
    ],
    (19, 1, 1): [
        7471032,13990256,13165497,12432746,11829366,11008903,10044615,9218414,8424480,
        7623736,6843336,6127553,5516950,5023321,4541278,4022131,3470518,2890615,
        2357238,1692645,1123329,700164,499760,233025,-32880,-336796,-567001,
        -660310,-536489,-388414,-397440,-478133,-335352,-195442,-199641,-282345,
        -250140,-91258,58112,38628,40412,168768,436666,766874,1196323,
        1657065,2133975,2582365,2897515,3134979,3546373,3964238,4243177,4356092,
        4447636,4515041,4595262,4652468,4730416,4726375,4718778,4761732,4730531,
        4548336,4195925,3934921,3743869,3586856,3270916,2957111,2721316,2493586,
        2292021,2005930,1892939,1812429,1707237,1531570,1344190,1276609,1263870,
        1101795,884588,754666,724001,682179,498981,309786,236453,254940,
        245362,172959,102085,1660733,3284607,4865274,6441269,8049422,9515052,
        10734553,11841421,13115954,14456492,15664507,16646333,17584430,18694008,19767158,
        20590639,21263519,21960932,22746299,23512491,23894732,24128469,24323997,24588264,
        24779381,24838602,24972875,25116171,25196506,25102780,25085773,25171401,25331439,
        25437796,25474199,25509167,25467038,25402861,25354690,25298446,25209530,25255400,
        25430967,25608364,25583854,25543254,25547536,25597162,25625053,25536423,25241001,
        24911515,24570860,24144236,23604987,23174246,22843140,22498122,22039687,21559396,
        21197368,20937415,20526444,20116597,19774088,19432298,18969092,18410676,17739189,
        17103628,16514476,16003057,15314240,14502639,13629470,12900552,12159397,11446747,
        10742472,10020260,9320180,8596531,7811541,6941074,6026101,5161717,4385821,
        3496039,2654718,2005384,1360431,767071,
    ],
    (19, -1, 1): [
        30182453,59524732,58847240,58162169,57613105,56973798,56134280,55170064,54183425,
        53282020,52345089,51313412,50214990,49142721,48208780,47167031,46049980,44924411,
        43857852,42738811,41662731,40647030,39791037,38899168,37944315,36995640,36140093,
        35442606,34850168,34219294,33526011,32934565,32486349,32145850,31716831,31294142,
        30955702,30729740,30470974,30130912,29828454,29575573,29430839,29370099,29351138,
        29293849,29166176,29152852,28967112,28766793,28679725,28611458,28426855,28050698,
        27602498,27121829,26695051,26259801,25719079,25133118,24515638,23959434,23343415,
        22603699,21726190,20872287,20088122,19283752,18391550,17441514,16514093,15577634,
        14689253,13784401,12936405,12055133,11174668,10255660,9374475,8564409,7856128,
        7053224,6234646,5498527,4868161,4283281,3609151,2939360,2378499,1927897,
        1536163,1046905,637035,-534815,-922439,-1293618,-1617757,-1822708,-2080361,
        -2535177,-2920948,-3155289,-3409224,-3855279,-4413506,-4993539,-5447664,-5952248,
        -6627472,-7301519,-8042362,-8518909,-9001615,-9710903,-10614728,-11584215,-12410494,
        -13179535,-13982673,-14773847,-15565225,-16339673,-17190358,-17882211,-18560959,-19110844,
        -19560487,-20031593,-20478889,-20861518,-21165261,-21313110,-21467761,-21600516,-21502331,
        -21182235,-20883605,-20637851,-20334319,-19902906,-19365946,-18759961,-18153681,-17618364,
        -16986030,-16222559,-15437134,-14693250,-13813729,-12902765,-11991997,-11103824,-10252176,
        -9343454,-8372424,-7533554,-6617728,-5714460,-4817809,-4004918,-3303424,-2700977,
        -2109675,-1422815,-766382,-287029,-13703,158912,530251,803107,1050317,
        1231144,1350583,1508991,1598874,1623032,1531058,1368232,1211834,1110209,
        900425,667602,524365,357174,167229,
    ],
    (21, 1, 1): [
        48685760,95333957,94139552,92760463,91552769,90595944,89450717,88670138,88206547,
        87683930,86866321,85801002,84258679,82742575,81047415,79244969,77670722,76364515,
        75455248,74389646,73190601,72070019,70937221,69612054,68105857,66514336,64619097,
        62938994,61752181,60642669,59709415,58667885,57570033,56581758,55440252,54020008,
        52500730,51256433,50070075,48910986,47832256,46878211,46169357,45469023,44303023,
        42919601,41660813,40434925,39465745,38337873,37270380,36676191,36153032,35531680,
        34699568,33723612,32684584,31608600,30344638,29309651,28559657,28025052,27615535,
        26904716,26204630,25212907,24280781,23156675,21821269,20549247,19378363,18413120,
        17544053,16955923,16128374,15157772,14444742,13481417,12416401,11271268,10097174,
        9204903,8232047,7356097,6691635,6145972,5700486,5142167,4205531,3356408,
        2668820,1843770,1330669,445627,660573,995409,1616653,2765618,3900429,
        4788639,5287508,5625025,5673892,5645181,5407600,5198091,5270503,5560283,
        5855877,6229390,6619858,6955032,7062701,6603171,6272347,5755383,5420153,
        5325035,5248064,5205700,5085755,5224051,5029700,4766022,3880128,3102884,
        2474667,1771529,1294885,984939,633452,298908,-113756,-840013,-1588099,
        -2152610,-2652052,-3040769,-3630658,-4008771,-3999870,-4122722,-4321713,-4662030,
        -5057855,-5392172,-5825191,-6196751,-6370658,-6438596,-6413348,-6185317,-6027280,
        -6047208,-5751434,-5862852,-6145003,-6612112,-6878093,-7037930,-6872065,-6720467,
        -6528761,-6172746,-6029795,-5663187,-5393703,-5313818,-5384024,-5347249,-5247792,
        -5027300,-4608300,-4025311,-3260121,-2718634,-2314206,-2033207,-1824899,-1758596,
        -1614240,-1709228,-1516930,-1093269,-730029,
    ],
    (21, -1, 1): [
        -4701160,-10433795,-11086888,-11840873,-12619285,-13119180,-13797916,-14504579,-15162946,
        -15916426,-16721207,-17493526,-18489352,-19436412,-20312164,-21209686,-21936407,-22477589,
        -23025589,-23464581,-23939834,-24496788,-24765819,-25052283,-25367136,-25648403,-26089086,
        -26393988,-26501211,-26529932,-26507560,-26512848,-26744065,-26824519,-26925205,-27097620,
        -27148518,-27130167,-27145638,-27036930,-26890825,-26687412,-26235026,-25798985,-25430431,
        -25018445,-24616373,-24096358,-23482540,-22961679,-22324953,-21539737,-20672769,-19631690,
        -18660670,-17747162,-16813289,-15977445,-15182857,-14264455,-13331161,-12337141,-11263777,
        -10469169,-9695612,-9051397,-8381352,-7758279,-7242627,-6819356,-6352338,-5871641,
        -5463149,-4882558,-4509415,-4266686,-3907320,-3652663,-3386239,-3126848,-2943294,
        -2618457,-2397918,-2198578,-1881278,-1567406,-1234173,-929219,-840627,-707610,
        -470526,-293453,-79390,-906160,-2020005,-3005256,-3957833,-4776826,-5332314,
        -6087214,-6927771,-7623506,-8375844,-8958132,-9380291,-9946317,-10313733,-10693030,
        -11189134,-11584153,-12030000,-12390516,-12763923,-13534597,-14293924,-15042495,-15774809,
        -16418695,-17010718,-17751317,-18555058,-19249805,-20120618,-20931973,-21921875,-22914321,
        -23771654,-24569825,-25279730,-25822961,-26363869,-26919696,-27451695,-28114263,-28631018,
        -28912408,-29085599,-29110328,-29165495,-29195415,-29004542,-28766330,-28508169,-28233470,
        -28049226,-27789452,-27454000,-27090238,-26621754,-26066109,-25529470,-24937950,-24348896,
        -23857543,-23176546,-22575422,-22112127,-21626623,-21042311,-20424732,-19571935,-18816659,
        -18101076,-17307795,-16610018,-15725109,-14796699,-13940579,-13042672,-12163642,-11291030,
        -10334304,-9336523,-8329514,-7249751,-6342578,-5553576,-4796658,-4130399,-3532311,
        -2880411,-2428282,-1863753,-1243582,-798727,
    ],
    (22, 1, 1): [
        19806010,37978444,37053384,36062554,34787510,33629096,32495860,31285785,30354327,
        29430846,28645415,28216798,27900441,27689807,27506012,27359607,27270473,27175938,
        26740843,26515563,25978308,25292400,24571346,23877413,23032695,22177431,21510109,
        20698621,20088593,19614030,19286752,19161140,19192967,19145393,19291907,19320523,
        19308335,19411673,19421150,19436455,19326146,18955642,18716494,18649778,18087503,
        17567840,16971127,16334900,15928885,15471316,14988734,14922306,14800895,14642735,
        14668706,14789182,15054326,15289512,15377992,15352976,15180394,14889615,14727861,
        14352581,13776363,13223132,12467378,11756725,11269877,10791715,10317135,10013922,
        9812723,9521512,9350322,9346566,9124358,8982015,8709306,8365149,7909523,
        7193188,6634241,5860705,5010253,4173360,3482568,2790878,2354509,1797772,
        1288952,993108,683007,2026219,3767538,5701869,7342084,8536072,9890468,
        10881403,11622286,12171235,12560375,12784735,13347324,13776464,14447865,15193368,
        16013120,17120920,18190184,19353000,20594538,21588289,22463405,23289002,23915097,
        24320028,24770158,25018830,24856688,24830211,24687547,24449349,24503614,24454126,
        24317782,24320986,24466948,24774172,25149934,25418477,25758512,25910301,25863960,
        26020656,25998345,25761754,25661807,25296445,24603973,24007770,23214005,22642823,
        22121784,21456012,20798845,20208974,19701758,19320597,18901604,18557512,18503636,
        18321170,18099009,17931044,17670605,17167146,16739803,16056110,15258106,14411046,
        13560374,12697805,11864054,11182247,10347359,9767650,9107089,8621231,8241081,
        7920977,7590643,7320481,6943679,6720507,6298159,5735092,5246196,4574541,
        3774597,3145298,2364412,1592802,1079284,
    ],
    (22, -1, 1): [
        11190043,21703178,21276328,20852511,20361410,19821141,19397189,18861053,18283942,
        17641108,17000980,16335274,15815325,15234888,14704578,14213933,13816996,13434550,
        13012563,12615168,12104833,11389189,10811037,10298659,9771576,9279123,8862681,
        8321481,7753697,7297750,6901377,6564461,6396413,6215249,6057776,5950068,
        5906152,5864177,5822484,5795202,5729387,5552507,5540101,5593596,5544856,
        5477562,5411223,5280765,5218882,5201364,5215139,5359930,5572172,5664501,
        5775040,5930533,6126289,6300402,6457098,6612950,6731013,6800783,6923821,
        6951504,6892990,6795630,6600824,6386087,6273055,6153488,6010411,5886708,
        5770896,5519102,5284315,5151074,4996223,4838640,4676772,4505549,4274183,
        3950873,3705341,3357161,2960135,2558486,2206740,1859849,1594580,1286340,
        987442,719100,497573,-862971,-1843406,-2831127,-3791371,-4869360,-5822968,
        -6765900,-7771704,-8738818,-9690272,-10745694,-11775155,-12789339,-13719733,-14702770,
        -15630742,-16413550,-17133996,-17876534,-18489723,-19204414,-19980010,-20715916,-21423956,
        -22149892,-22776101,-23392029,-24117532,-24797729,-25500458,-26245667,-26890946,-27489905,
        -28047471,-28526443,-28922215,-29218313,-29457994,-29611465,-29658527,-29711904,-29801383,
        -29723326,-29541695,-29333381,-29023223,-28709012,-28436921,-28091858,-27737244,-27321123,
        -26770250,-26142710,-25519683,-24877059,-24178258,-23416645,-22649260,-21820733,-20912284,
        -20006475,-19143733,-18147552,-17196604,-16313587,-15375515,-14526165,-13797177,-13019753,
        -12255177,-11486178,-10715155,-9886748,-9184093,-8476974,-7837985,-7198691,-6542118,
        -5843485,-5190376,-4515084,-3899497,-3237868,-2701640,-2236749,-1784289,-1417529,
        -1152083,-816320,-582601,-364941,-175870,
    ],
    (24, 1, 1): [
        -5175357,-10998323,-11298465,-11633813,-11929039,-12330703,-12588379,-12928427,-13288624,
        -13722504,-14012261,-14405649,-14768271,-15166265,-15505576,-15881187,-16241872,-16560923,
        -16868772,-17220414,-17451392,-17587564,-17851957,-18003313,-18071230,-18168047,-18285253,
        -18307016,-18330561,-18329260,-18250158,-18141823,-18053999,-17983719,-17902632,-17770005,
        -17635949,-17488249,-17330895,-17121029,-16911768,-16681908,-16499837,-16361682,-16148468,
        -15916917,-15728322,-15550469,-15407619,-15313195,-15218070,-15037912,-14877897,-14749824,
        -14593547,-14462362,-14313727,-14100948,-13854519,-13611189,-13319004,-12991050,-12706005,
        -12470455,-12210422,-11859498,-11490299,-11153585,-10731298,-10305012,-9924025,-9520326,
        -9020485,-8615093,-8198199,-7659150,-7139261,-6605816,-6064247,-5519118,-5035057,
        -4522972,-4075718,-3591973,-3226611,-2780220,-2378069,-1986844,-1695405,-1338847,
        -1037711,-717969,-500906,1947102,3634344,5371973,7071363,8705532,10229707,
        11782491,13235269,14492553,15739363,16998730,18122157,19144258,20138873,21168852,
        22085909,22979200,23789278,24474426,24972369,25557799,26000489,26295469,26614783,
        26949834,27193090,27399009,27653878,27819597,27933777,28023245,28093699,28092693,
        28128300,28079596,28015011,27856815,27675038,27372479,27130081,26767608,26554100,
        26137813,25707029,25259943,24825134,24316438,23831200,23258902,22643134,21964591,
        21451272,20748417,20112820,19397655,18687569,17940376,17231566,16507433,15787990,
        15038120,14326901,13614670,12847714,12120928,11452750,10716030,9936168,9237202,
        8528847,7779588,7061286,6482756,5804967,5212098,4713032,4277024,3838833,
        3474596,3075572,2647493,2258219,1957977,1655062,1286069,1028378,865441,
        676003,526393,382036,279336,114957,
    ],
    (24, -1, 1): [
        20403890,39751178,39248722,38681633,38217867,37556463,36930522,36347811,35889710,
        35587530,35077374,34553564,34149781,33817058,33349650,32764153,32294676,31916093,
        31466613,30891779,30556932,30271141,29861279,29422750,29127353,28796423,28487803,
        28059059,27509654,27048385,26793385,26346376,25822183,25336663,24929336,24460145,
        23842403,23191152,22606897,22132720,21406568,20841751,20184989,19561785,18951302,
        18302619,17610714,16979036,16395837,15722180,15054544,14648637,14118534,13674393,
        13059120,12557743,12097942,11639160,11054620,10527050,10148470,9767675,9292449,
        8807373,8352234,8024973,7692841,7302218,6992383,6764472,6536538,6208575,
        5902496,5617355,5352569,5030166,4730179,4492532,4293256,4037967,3714640,
        3540017,3276881,3101020,2747891,2499265,2234774,1998029,1608188,1231983,
        886102,603574,408189,-1463537,-2986226,-4521986,-5784727,-6978676,-8111494,
        -9443054,-10660234,-11719657,-12686790,-13901604,-14937694,-15910846,-16816529,-17804954,
        -18801794,-19635766,-20376559,-21154919,-21882933,-22488182,-23005513,-23531762,-24103531,
        -24675579,-25081485,-25395558,-25811076,-26249384,-26387262,-26488399,-26611367,-26800663,
        -26954999,-26974137,-26923548,-27013138,-27019283,-26960486,-26836625,-26778437,-26619626,
        -26557797,-26261561,-25859542,-25546812,-25151733,-24546353,-24006366,-23491337,-22879917,
        -22113550,-21465022,-20714649,-20137274,-19479892,-18725028,-18042652,-17462963,-16922124,
        -16349617,-15749773,-15180792,-14816160,-14269675,-13582254,-13017001,-12579723,-12043590,
        -11563780,-11104584,-10643601,-10134334,-9664197,-9065828,-8510339,-7981359,-7390311,
        -6739408,-6200167,-5799669,-5364652,-4819178,-4341411,-4028582,-3601021,-3041547,
        -2558674,-2029671,-1620694,-1076804,-723907,
    ],
}

def compact_bound(indices):
    s=A('1.5')
    q=arb_series([s,1],prec=2).zeta()
    k=1/s+1/(s-1)+(s/2).digamma()/2-A.pi().log()/2+q[1]/q[0]
    return 2*(1+A('1e-18'))*k-sum(4/(1+C.zeta_zero(i).imag**2) for i in indices)

def ordinary_checks(r):
    # All inequalities are retested on explicit vectors over integer lattices.
    assert len(r)==1568 and sum(sum(x[:6]) for x in r)==1862163177
    cols=matrices(r[:1472],1)
    print('first short cap',cap(cols[0]))
    z,c,b=support_test(cols,2,(-720,-360))
    assert z<A('-.105') and b<A('.968')
    assert cap(matrices(r[:1536],1,False)[0])<A('1.909')
    direct=set()
    for i in range(1,26):
        a=cap(matrices(r,i,False)[0])
        print('ordinary',i,a.str(12),flush=True)
        if a<2:
            direct.add(i)
            reject(f'put two at {i}',a>=2)
        if i in [3,5,15]:
            assert a<1
        assert a<(4 if i in [23,25] else 3)
    assert direct=={1,2,3,5,7,13,15,20}
    # Tax for all aliases, with translated kernel centre gamma +/- 4*pi.
    assert C.zeta_zero(25).imag<89 and (89+4*A.pi())/2<51
    psi=sum(A(1)/j for j in range(1,51))+A(51**2)/(2*50**2)+A('1.75')*A.pi()**2/6
    assert (2*A(P).log()+3*(psi-A.pi().log())+6)/5<10
    assert A(2).log()/32+(A(2).log()+A('.25'))/64<1
    nfloor={8:331,9:371,16:541,17:563,18:587,19:619,21:653,22:686,24:727}
    for i in PHGAPS:
        L=1552 if i==4 else 1568 if i==6 else 1504
        c=matrices(r[:L],i)
        for pair in PHGAPS[i]:
            n,rat=exclude(c[0],2,pair)
            print('excluded',i,pair,n,rat.str(10),flush=True)
            assert rat<1
        avg=smoothed(i,r[:1504]) if i!=4 else A(0)
        for s,m in ([(1,1),(-1,0),(1,-5)] if i==6 else [(1,int(i!=4)),(-1,int(i!=4))]):
            v=WITNESSES[i,s,m]
            cost,t=verify_side(c[1],i,s,v,m)
            value=s*cost+m*(avg-(282 if i==6 else 0))
            print('endpoint',i,s,m,value.str(12),'charges',*[z.str(6) for z in t],flush=True)
            if i==6:
                assert (value<A('.35') if m==1 else value>A('2.77') if m==0 else value<A('2.975'))
            elif i==4:
                assert (value<A('2.973') if s>0 else value>A('2.376'))
            else:
                assert nfloor[i]<value<nfloor[i]+1
            # Subtract three units from the constant with the original charged error.
            x=A(PHGAPS[i][0][0])/1000
            n=len(c[1])
            w=[C(v[j],0 if not j else -v[n+j-1])/10**10 for j in range(n)]
            w[0]-=3
            left=(sum(a*C(0,-x*j/4).exp() for j,a in enumerate(w)).real+t[2])*(x/8).sinc()**4
            right=s*(m*residual(x)+int((i==4 and 0<x<A('.37')) or (i==6 and m!=1 and A('-.39')<x<0)))
            reject(f'missing mean {i} {s} {m}',left>=right)
    indices=direct|set(PHGAPS)
    assert set(range(1,26))-indices=={10,11,12,14,23,25}
    print('cleared conditional',sorted(indices),'mass',compact_bound(indices),'with 64',compact_bound(indices|{64}))
    assert compact_bound(indices)<A('.032179') and compact_bound(indices|{64})<A('.032041')

def parse_args():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--checkpoint',type=Path,required=True)
    p.add_argument('--resume',action='store_true')
    p.add_argument('--selftest',action='store_true')
    p.add_argument('--ledger',type=Path,help='pinned two-column int64 NPY including the ramified prime')
    p.add_argument('--base',type=Path,help='alternative first two-million CSV')
    p.add_argument('--shards',type=Path,help='directory of the 43 continuity and extension CSV files')
    return p.parse_args()

if __name__=='__main__':
    ARGS=parse_args()
    fourpoint()
    shifted_tests()
    folding()
    local_tests()
    grid,raw=stage(ARGS)
    centre_checks(raw)
    ordinary_checks(grid)
    if ARGS.selftest:
        assert len(NEG)==149
        print('rejected',len(NEG),json.dumps(NEG))
    print('PASS conditional conclusions require line support')
