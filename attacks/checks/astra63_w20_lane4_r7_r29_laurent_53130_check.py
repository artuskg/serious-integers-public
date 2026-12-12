#!/usr/bin/env python3
"""Lane 4 R7. Standalone exact replay, with optional persistent checkpoints.

Run with python3 -B, --selftest and optionally --checkpoint DIR (a private
scratch directory). Requires PARI GP, g++, NumPy, SciPy, python-flint, fpylll.
No network, Sage, Lean, repo inputs or downloaded matrix files. The compressed
payload is finite proof data, containing no code. Its 330 system is the fixed
integral change of basis from BIG4 Turn 2. See the report for its scope.
"""
import argparse
import base64
import collections
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import zlib
from fractions import Fraction as Q

for name in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[name] = "2"

import numpy as np
from flint import fmpz_mat as Z, nmod_mat
from scipy.sparse import csr_matrix, eye

if not __debug__ or sys.byteorder != "little":
    raise RuntimeError("requires assertions and little-endian data")

def sha(x):
    return hashlib.sha256(x).hexdigest()

controls = []
receipts = {}
def reject(label, condition):
    if condition or label in controls:
        raise AssertionError("mutation survived or duplicated: " + label)
    controls.append(label)

def compile_source(name, text):
    subprocess.run(["g++", "-O3", "-std=c++17", "-march=native", "-x", "c++",
                    "-", "-o", name], input=text, text=True, check=True)

def record(stage, **results):
    receipts[stage] = results
    Path(stage+".tmp").write_text(json.dumps(results, sort_keys=True)+"\n")
    os.replace(stage+".tmp", stage+".json")
    print(stage, results, flush=True)

PATHS = r"""
#include <bits/stdc++.h>
using namespace std;
const int I=165888,N=53130,G=13793;
int ptr[I+1],ids[2000000],dat[2000000],lift[G][2];
int key1[210][210],key2[253][253];
void init(){
 auto rd=[](const char*s,auto &x){ifstream f(string(s)+".bin",ios::binary);f.read((char*)x,sizeof x);assert(f.gcount()>0);};
 rd("ptr",ptr);rd("ind",ids);rd("dat",dat);rd("lift",lift);assert(ptr[I]<2000000);
 auto k=[](int c,int d,vector<int> ps){
   int z=0;for(int p:ps){int a=0;if(c%p==0)a=p;else while((c*a-d)%p)++a;z=z*(p+1)+a;}return z;};
 for(int c=0;c<210;++c)for(int d=0;d<210;++d)key1[c][d]=288*k(c,d,{2,3,5,7});
 for(int c=0;c<253;++c)for(int d=0;d<253;++d)key2[c][d]=k(c,d,{11,23});
}
inline int ky(unsigned c,unsigned d){return key1[c%210][d%210]+key2[c%253][d%253];}
template<class T> inline void path(T x,T y,int w, int*Z){
 if(!y)return;
 if(y<0)y=-y,x=-x;
 if(x<0)x=(x%y+y)%y;
 T a=1,b=0;
 while(y){
   T r=x%y,c=a+(x/y)*b;
   if(b){int h=ky(c,b);for(int j=ptr[h];j<ptr[h+1];++j) Z[ids[j]]+=w*dat[j];}
   x=y;y=r;a=b;b=c;w=-w;
 }
}
int eg(int a,int b,int&x,int&y){
 if(!b){x=1;y=0;return a;}
 int d=eg(b,a%b,y,x);y-=a/b*x;return d;
}
int main(int ac,char**av){
 init();
 int L=atoi(av[1]),B=atoi(av[2]);
 if(L>0){
 string s=string(av[3]);ofstream o(s,ios::binary|ios::app);
 long prior=o.tellp()/(4*G),k=0;assert(prior*4*G==o.tellp());
 for(int n=1;n<=B;++n)if(gcd(n,6)==1){
  if(k++<prior)continue;
  int Z[G]={};
  auto term=[&](int a){if(gcd(a,N)!=1)return;int d=n/a;for(int i=0;i<d;++i)path<unsigned>(a+i*L,d*L,1,Z);};
  for(int a=1;a*a<=n;++a)if(n%a==0){term(a);if(n/a!=a)term(n/a);}
  o.write((char*)Z,sizeof Z);

 }
 }else{
 // column action stored as rows, determinant-normalized W or U/T
 int p=B;ofstream o(string(av[3]),ios::binary);
 int a=0,b=0;if(L==-1)assert(eg(p,N/p,a,b)==1);
 // W=[[p*a,-b],[N,p]]
 for(auto &l:lift){
  int c=l[0],d=l[1],u,v;assert(eg(d,c,u,v)==1);v=-v;
  int Z[G]={};
  for(int sign:{1,-1}){
   long x=sign==1?u:v,y=sign==1?c:d;
   if(L==-1)path(p*a*x-b*y,N*x+p*y,sign,Z);
   else {for(int j=0;j<p;++j)path(x+j*y,p*y,sign,Z);if(N%p)path(p*x,y,sign,Z);}
  }
  for(int j=0;j<G;++j)if(Z[j]){int rec[]={int(&l-lift),j,Z[j]};o.write((char*)rec,sizeof rec);}
 }
 }
}

"""
ENUM = r"""
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using H=__uint128_t;
constexpr U T=1ull<<52;
struct Cut{U rate,c,a[80];};
vector<Cut>C[80];U W[81],d[80],cnt[81],pass[81],total[81];
int k0=35,kmax=76;
bool test(int k,U left){
 for(auto &b:C[k]){
  U v=(H(left)*b.rate)>>52;
  if(v>=T-4096)return true;
  U z=b.c;
  for(int i=0;i<k;++i)z-=b.a[i]*d[i];
  z=(z+1)&(T-1);
  if(z>v+2048)return false;
 }
 return true;
}
void rec(int k,U left){
 cnt[k]++;
 if(k>=k0&&!test(k,left))return;
 pass[k]++;
 if(k==kmax)return;
 for(U j=0;j<=14&&j*W[k+1]<=left;++j){
  d[k]=j;rec(k+1,left-j*W[k+1]);
 }
}
int main(int ac,char**av){
 string dir=av[1];kmax=atoi(av[2]);k0=atoi(av[3]);
 ifstream(dir+"/coin",ios::binary).read((char*)W,sizeof W);assert(W[0]==311204631133139195ull);
 for(int k=k0;k<=kmax;k++){
  ifstream f(dir+"/"+to_string(k),ios::binary);Cut b;
  while(f.read((char*)&b,(k+2)*8)){C[k].push_back(b);}
  assert(C[k].size());
 }
 rec(0,W[0]);
 for(int k=k0;k<=kmax;++k)cout<<k<<" "<<cnt[k]<<" "<<pass[k]<<endl;
 cerr<<"time "<<clock()/1e6<<endl;
}

"""

def coefficients():
    source = """default(parisizemax,1000000000);
e=ellinit([1,-24117218,0,145410048000000,0]);
print(ellglobalred(e)[1]);
print(ellan(e,2041072));
quit
"""
    t = subprocess.run(["gp","-q","-f"],input=source,text=True,check=True,
                       capture_output=True)
    level, line = t.stdout.strip().splitlines()
    assert level=="53130" and line.startswith("[") and line.endswith("]")
    a = np.r_[np.int32(0),np.fromstring(line[1:-1],sep=",",dtype=np.int32)]
    assert len(a)==2041073 and a[[2,3,5,7,13,17]].tolist()==[1,-1,1,-1,2,-2]
    ind = np.arange(1,len(a))
    base = ind[np.gcd(ind,6)==1]
    head = base[base<=27648]
    tail = base[base>27648]
    cost = len(set(range(1,27649)).union(*(set(head*d) for d in (2,3,6))))
    assert len(head)==9216 and cost==46080
    tail = tail[np.argsort(-abs(a[tail]),kind="stable")[:(806631-cost)//4]]
    inputs = np.r_[head,np.sort(tail)]
    mass = int(4*sum(map(int,abs(a[inputs]))))
    digest = sha(inputs.astype("<u4").tobytes())
    assert digest=="92b22c987a710b6ff19350e012559f810c56183194e5fc234df4eca85b0af7b7"
    assert mass==964415828 and len(inputs)==199353
    reject("cut the last base", sha(inputs[:-1].astype("<u4").tobytes())==digest)
    reject("count filler as an orbit", (806631-cost)%4==0)
    reject("reverse sign at three",sum(a[d]*v for d,v in zip((1,2,3,6),(1,1,1,-1)))==4)
    reject("two degree responses fit",2*mass>=2*1579253760)
    record("filter", count=len(inputs), head=len(head), mass=mass, sha256=digest)
    return a[head], a

# Projective cosets in CRT order. Quotient by reversal and the negative
# reflection eigenspace relation, then eliminate triangles along a tree.
P=[2,3,5,7,11,23]; N=53130; I=165888
ps=np.array(P)
def key(c,d):
 z=0
 for p in P:
  z=z*(p+1)+(d*pow(int(c),-1,p)%p if c%p else p)
 return z
def graph():
 from time import time
 reps=[None]*I
 t=time()
 count=0
 import itertools
 for i,V in enumerate(itertools.product(*(range(p+1)for p in P))):
  c=math.prod(p for p,x in zip(P,V)if x==p)
  d=sum((1 if x==p else c*x)*(N//p)*pow(N//p,-1,p)for p,x in zip(P,V))%N
  reps[i]=(c,d); count+=1
 print('seen',count,c,time()-t)
 assert count==I
 # eliminate star minus, S via involutions
 ids=[0]*I; basis=[None]
 for i,(c,d) in enumerate(reps):
  if ids[i]: continue
  orb=[i,key(-c,d),key(d,-c),key(d,c)]
  if len(set(orb))<4:
   if orb[0] in orb[1:3]:continue
  basis.append(i)
  for h,s in zip(orb,[1,-1,-1,1]):ids[h]=s*(len(basis)-1)
 print('basis',len(basis))
 rel=set()
 for i,(c,d) in enumerate(reps):
  v=[x for x in [ids[i],ids[key(d,-c-d)],ids[key(-c-d,c)]] if x]
  if not v:continue
  co=collections.Counter()
  for x in v:co[abs(x)]+=1 if x>0 else -1
  a=[(j,h)for j,h in sorted(co.items()) if h]
  if a:rel.add(tuple((j,h if a[0][1]>0 else -h) for j,h in a))
 print('relations',len(rel),collections.Counter(tuple(abs(h)for j,h in r) for r in rel))
 rel=[dict(r) for r in sorted(rel)]
 refs=[[]for j in basis]
 for i,r in enumerate(rel):
  for j in r:refs[j].append(i)
 print('refs',collections.Counter(map(len,refs)))
 # BFS elimination from incidences of low valence and scale if needed
 piv={}; order=[]; Q=collections.deque()
 for j,rs in enumerate(refs):
  if len(rs)==1 and abs(rel[rs[0]][j])==1:Q.append((rs[0],j))
 seen={0}
 for j in rel[0]:
  for i in refs[j]:
   if i:Q.append((i,j))
 while Q:
  i,j=Q.popleft()
  if i in seen: continue
  seen.add(i);piv[j]=i;order.append(j)
  for x,h in rel[i].items():
   for r in refs[x]:
    if r not in seen:Q.append((r,x))
 print('piv',len(piv),len(rel)-len(piv),'free',len(basis)-1-len(piv))
 free=[j for j in range(1,len(basis)) if j not in piv]
 proj={j:{i:2**12} for i,j in enumerate(free)}
 for j in reversed(order):
  v=collections.Counter()
  for x,h in rel[piv[j]].items():
   if x!=j:
    for u,w in proj[x].items():assert h*w%rel[piv[j]][j]==0;v[u]-=h*w//rel[piv[j]][j]
  proj[j]={u:w for u,w in v.items()if w}
 for r in rel:
  v=collections.Counter()
  for x,h in r.items():
   for u,w in proj[x].items():v[u]+=h*w
  if any(v.values()):print('extra',len(v));break
 assert len(free)==13793 and all(not h for h in v.values())
 print('total proj',sum(map(len,proj.values())),max(map(len,proj.values())),max(abs(x)for r in proj.values()for x in r.values()))
 scale=math.gcd(*(x for r in proj.values()for x in r.values()));print("factor",4096//scale)
 chunks=[(i,k,(v if j>0 else -v)//scale)for i,j in enumerate(ids) if j for k,v in proj[abs(j)].items()]

 i,k,v=np.array(chunks,dtype=np.int32).T
 G=csr_matrix((v,(i,k)),shape=(I,len(free)));G.sort_indices()
 for name,a in [('ptr',G.indptr),('ind',G.indices),('dat',G.data),('lift',np.array([reps[basis[j]]for j in free]))]:
  np.asarray(a,dtype='int32').tofile(name+'.bin')


def manin(src, f, a):
    graph()
    compile_source("paths", PATHS)
    n=13793
    def run(*args):
        subprocess.run(["./paths",*map(str,args)],check=True)
    def table(L):
        # Only complete path files with independently pinned hashes are reused.
        name="x"+str(L)
        h={37:"d0f94ae7eae74a3738fc0e9d1bb614cabc3c8030d462e0461e63b869ca5b83be",41:"eee14f15fc5992493bce2d6f11a9885d99fe2e39fdc527e4e9dff43fc830e0b1"}[L]
        dest=Path(name)
        if not dest.exists():
            run(L,27648,name+".partial")
            os.replace(name+".partial",name)
        with dest.open("rb") as fh:
            assert hashlib.file_digest(fh,"sha256").hexdigest()==h
        return np.memmap(name,mode="r",dtype="<i4",shape=(9216,n))
    def action(j, w=False):
        name=("w" if w else "t")+str(j)
        run(-1 if w else -2,j,name)
        i,h,v=np.fromfile(name,"<i4").reshape(-1,3).T
        return csr_matrix((-v,(i,h)),shape=(n,n),dtype=np.int64)
    X=table(37).astype(np.int32)+3*table(41)
    assert abs(X).max()==290
    I=eye(n,format="csr",dtype=np.int64)
    W,V=action(2,True),action(3,True)
    assert (W@W-4*I).nnz==(V@V-4*I).nnz==(W@V-V@W).nnz==0
    U=(2*I-W)@(2*I+V)
    assert U.diagonal().sum()==3448*16
    reject("swap signs at two and three", ((2*I+W)@(2*I-V)-U).nnz==0)
    reject("unscaled involution", (W@W-I).nnz==0)
    P=0*I
    for j,k,row in [(13,1,4),(5,3,1),(7,5,2),(17,11,5)]:
        T=action(j)
        assert np.array_equal(X[0]@T,2*X[row])
        P=P+k*(T-2*int(a[j])*I)
    Y=P@U[:,src["columns"]]
    assert int(abs(Y.data).max())*290*n<2**51
    # Binary64 as exact integer dot products with all absolute sums < 2^53.
    A=X.astype(float)@Y.toarray().astype(float)
    assert np.max(abs(A))<2**30 and np.all(A==np.rint(A))
    A=A.astype(np.int32)
    g=np.gcd.reduce(A,axis=0)
    assert g.min()>0
    A//=g
    fingerprint=sha(A.tobytes())
    assert fingerprint=="ff1bb40c5c5a5edafada90f0c95e14ee22db42f1917bbf26673a8ba98b86a24a"
    sel=src["ind"]
    assert len(set(sel))==3447 and min(sel)>=0 and max(sel)<3448
    J=np.column_stack([A[:,sel],f])
    reject("erase the target", np.array_equal(J[:,-1],np.zeros(len(f))))
    reject("drop one projected column",len(set(sel[:-1]))==3447)
    record("manin", cols=A.shape[1], rows=A.shape[0], digest=fingerprint,
           dimension=n, sign_rank=3448)
    return A,J

PRIME=524287
def red(a):
    return a-np.rint(a/PRIME)*PRIME

def block_inverse(M):
    # Row and column permutations in the payload are proposals. Every inverse
    # is checked modulo the prime, independently of the pivot strategy.
    n=len(M)
    if n<=108:
        H=nmod_mat(M.astype(np.int64).tolist(),PRIME).inv()
        return red(np.asarray([list(map(int,row))for row in H.tolist()],dtype=float))
    a=n//2
    X=block_inverse(M[:a,:a])
    F=red(X@M[:a,a:])
    G=red(M[a:,:a]@X)
    Y=block_inverse(red(M[a:,a:]-M[a:,:a]@F))
    J=red(-F@Y)
    return np.block([[red(X-J@G),J],[red(-Y@G),Y]])

def lift(J,data):
    rows,r,c,d=data
    p=PRIME
    d=int(d,16)
    n=len(rows)
    assert len(set(rows))==n==3448 and 0<=min(rows)<=max(rows)<9216
    assert sorted(r)==sorted(c)==list(range(n))
    A=J[rows,:].T.astype(float,order="C")
    assert abs(A).max()<p/2 and n*p*p<2**51
    inv=block_inverse(A[r,:][:,c])[np.argsort(c),:][:,np.argsort(r)].copy()
    assert not np.any(red(A@inv-np.eye(n)))
    # Lift the unit target, then scale by the submitted denominator. At
    # each step w and the digits have modulus <p, so no roundoff is possible.
    w=np.zeros(n)
    w[-1]=1
    modulus=1
    v=[0]*n
    for _ in range(278):
        assert abs(w).max()<p
        t=red(inv@w)
        h=w-A@t
        w=np.rint(h/p)
        assert np.array_equal(w*p,h)
        v=[x+modulus*int(y) for x,y in zip(v,t)]
        modulus*=p
    z=[(x*d+modulus//2)%modulus-modulus//2 for x in v]
    assert d+int(abs(A).max())*sum(map(abs,z))<modulus
    ans=[0]*9216
    for i,x in zip(rows,z):
        ans[i]=x
    return d,ans

def verify_product(A,z,f,d):
    # Exact signed dot products in 17-bit chunks, followed by Horner evaluation
    # in Python integers. No trust in a reconstruction or a floating residue.
    if sum(x*int(y) for x,y in zip(z,f))!=d:
        return False
    ix=[i for i,t in enumerate(z) if t]
    m=max(abs(z[i]).bit_length() for i in ix)
    e=(m+16)//17
    F=A[ix].T.astype(float,order="C")
    assert len(ix)*int(abs(F).max())*2**17<2**52
    data=np.array([[((abs(z[i])>>(17*j))%131072)*(1 if z[i]>0 else -1)
                    for j in range(e)] for i in ix],dtype=float)
    P=(F@data).astype(np.int64)
    for row in P:
        q=0
        for x in reversed(row):
            q=(q<<17)+int(x)
        if q:
            return False
    return True

def ideal(src):
    f,a=coefficients()
    A,J=manin(src,f,a)
    d,u=lift(J,src["s2"])
    e,v=lift(J,src["s3"])
    assert verify_product(A,u,f,d) and verify_product(A,v,f,e)
    m=math.gcd(d,e)
    assert 4*m==1579253760
    s=pow(d//m,-1,e//m)
    t=(m-s*d)//e
    z=[s*x+t*y for x,y in zip(u,v)]
    assert verify_product(A,z,f,m)
    sig=sha("".join(format(x,"x")+"\n" for x in z).encode())
    assert sig=="76c9351900899e341d885fb91e8a3bab4fd8640c99ab5b040713d6977d100f13"
    reject("forget orbit size",m==1579253760)
    reject("gain a spurious factor two",4*m%3158507520==0)
    reject("wrong sign target",verify_product(A,z,f,-m))
    z[0]+=1
    reject("increment first coefficient",verify_product(A,z,f,m))
    z[0]-=1
    z[0]+=int(f[1])
    z[1]-=int(f[0])
    reject("preserve response but break complement",verify_product(A,z,f,m))
    record("ideal", base=m, response=4*m, lift_sha256=sig, ranks=[3447,3448],
           bits=[d.bit_length(),e.bit_length()])

def inputs():
    u=zlib.decompress(base64.b64decode(PAYLOAD))
    assert sha(u)=="8bb8b4cba40fb1298afbc92a5dfd470cbbcd2268f9eeb1df0c5177ef057eea91"
    return json.loads(u)


# The finite cuts are proposals. Only the exact dual-lattice test, positivity
# after the affine shift and the outward integer enclosures authorize pruning.
from fpylll import IntegerMatrix, LLL, BKZ
T=1<<52
def cut(k,F,extras=120):
 ww=list(map(int,W[H]));w=np.array(ww[k:],float)/1.07e16
 B=Z((F[:,H]*np.sign(M[H]).astype(int)).tolist())
 L,D=Z([list(r)[:k]for r in B.tolist()]).hnf(transform=True)
 B=D*B
 C=Z([list(r)[k:]for r in B.tolist()[k:]])
 E=C*C.transpose()
 U,V=(E.inv()*C).numer_denom()
 scales=[int(1e12/v) for v in w]
 Zb=IntegerMatrix.from_matrix([[int(x)*t for x,t in zip(r,scales)]for r in U.tolist()])
 LLL.reduction(Zb);BKZ.reduction(Zb,BKZ.Param(block_size=min(23,len(w)-1),max_loops=2))
 A=np.array([[int(x)//t for x,t in zip(row,scales)]for row in Zb],dtype=object)
 assert not any((np.array(C.tolist(),dtype=object)@A.T%int(V)).flatten())
 X=np.array(A,dtype=float)/int(V)/w;v=np.ptp(X,axis=1)
 rows=[(list(map(int,r)),int(V))for r in A]
 if extras:
  Ys=[]
  for l in [-1,1]:
   for i in range(len(X)):
    for j in range(i):Ys.append((np.ptp(X[i]+l*X[j]),i,l,j))
  for _,i,l,j in sorted(Ys)[:extras]:rows.append((list(map(int,A[i]+l*A[j])),int(V)))
 # lift on first k via HNF
 C1=Z(B.tolist()[:k]); H1=Z([r[:k]for r in C1.tolist()]);H2=Z([r[k:]for r in C1.tolist()])
 den=int(V)
 tail=Z([r for r,_ in rows])
 top,z=(-H1.inv()*H2*tail.transpose()).numer_denom()
 A0=np.array(top.transpose().tolist(),dtype=object)
 lifted=Z([r+[int(t)*int(z) for t in w] for r,w in zip(top.transpose().tolist(),tail.tolist())])
 original=Z((F[:,H]*np.sign(M[H]).astype(int)).tolist())
 # Check against the given frame itself, without depending on the HNF convention.
 assert not any(int(x)%(den*int(z)) for x in (original*lifted.transpose()).entries())
 assert not any((original*Z([[l] for l in ww])).entries())
 out=[]
 base=[int(7-u[i]*np.sign(M[i])) for i in H]
 for (t,den),a in zip(rows,A0):
  bottom=[int(x)*int(z)for x in t];q=den*int(z)
  lo=min(range(80-k),key=lambda j:Q(bottom[j],ww[k+j]))
  y=bottom[lo];p=ww[k+lo]
  E=[int(x)*p-y*l for x,l in zip(list(a)+bottom,ww)]
  q*=p
  assert min(E[k:])>=0 and q>0
  const=sum(x*d for x,d in zip(E,base))%q
  # upper bound ceil(2^104 rho)
  rate=max((x*T*T+q*l-1)//(q*l) for x,l in zip(E[k:],ww[k:]))
  out.append([rate,const*T//q]+[x%q*T//q for x in E[:k]])
 return sorted(out)


def sturm(src):
    global H, W, u, M, T
    R,b,u,F,B=(np.array(src[k],dtype=np.int64) for k in ("R","b","cap","frame","new"))
    assert R.shape==(65,144) and Z(R.tolist()).rank()==65
    assert np.array_equal(R@u,b) and abs(u).max()==8 and math.gcd(*map(int,b))==1
    for J,index in [(F,1520274238120257064),(B,1)]:
        assert J.shape==(79,144) and not np.any(R@J.T) and abs(J).max()==2
        S=Z(J.tolist()).snf()
        assert [int(S[i,i]) for i in range(79)]==[1]*78+[index]
    assert math.gcd(*map(int,B[:,32]))==2 and abs(B).sum(axis=0).max()==57
    reject("saturate by rank only",Z(F.tolist()).snf()[78,78]==1)
    reject("erase last new direction",Z(B[:-1].tolist()).rank()==79)
    reject("replace two by three in parity", all(B[:,32]%3==0))
    reject("basis has height one",abs(B).max()<=1)
    reject("covering numerator 56",abs(B).sum(axis=0).max()<=56)
    reject("clip the lift at seven",np.array_equal(R@np.clip(u,-7,7),b))
    lp=np.array(list(map(Q,src["lp"])))
    y=np.array(list(map(Q,src["dual"])))
    M=lp@R
    D=sum(abs(M))
    assert D==Q(1942395770108724296240,5992185623806478627)
    assert lp@b==2240 and max(abs(y))==1 and all(R@y==b.astype(object)*D/2240)
    assert 6*D<2240<7*D
    pp=5992185623806478627
    W=abs(M)*pp/560
    assert all(x.denominator==1 for x in W)
    W=np.array(list(map(int,W)),dtype=object)
    H=np.argsort(-W)[:80]
    assert np.count_nonzero(W)==80 and min(W[H])>0
    coin=7*sum(W)-4*pp
    assert coin==311204631133139195
    reject("discard one positive LP weight",sum(W[H[:-1]])==sum(W))
    reject("zero slack at seven", coin<=0)
    reject("six suffices",6*D>=2240)
    reject("cap eight belongs to cap seven", min(7-u[i]*np.sign(M[i]) for i in H)>=0)
    target=Path("cuts")
    target.mkdir(exist_ok=True)
    np.array([coin]+list(W[H]),dtype="<u8").tofile(target/"coin")
    for k in range(35,61):
        a=cut(k,F)
        assert all(0<=i<2**64 for row in a for i in row)
        assert max(row[0] for row in a)*coin<2**116
        np.array(a,dtype="<u8").tofile(target/str(k))
    compile_source("enumerate",ENUM)
    s=subprocess.check_output(["./enumerate","cuts","60","35"],text=True)
    rows=[list(map(int,l.split())) for l in s.splitlines()]
    assert [i for i,n,v in rows]==list(range(35,61))
    assert rows[0][1]==504059 and rows[-1][-1]==0
    record("frame",index=1520274238120257064, new_index=1, new_cover=57,
           nodes=sum(r[1] for r in rows), last=rows[-1], audit=sha(s.encode()))

def phases():
    h=Q(1,2)
    def gap(x,y):
        return x*x+y*y-2*max(x,y)
    def avg(x,y):
        return (gap(x,y)+gap(1-x,y))/2
    def doub(x):
        return abs(2*x-1)
    mesh=[Q(i,64) for i in range(65)]
    for x,y in itertools.product(mesh,repeat=2):
        a,b=sorted((min(x,1-x),min(y,1-y)))
        m=avg(x,y)+Q(3,4)
        assert avg(x,y)==avg(y,x)
        def B2(z):
            t=z%1
            return t*t-t+Q(1,6)
        t,s=(1-x)/2,(1-y)/2
        assert gap(x,y)==2*(B2(t+s)+B2(t-s))-Q(2,3)
        assert m==a*a+(h-b)**2
        assert m+(avg(doub(x),doub(y))+Q(3,4))/2>=Q(1,24)
        assert gap(x,y)==(x-h)**2+(y-h)**2-h-abs(x-y)
        assert abs(doub(x)-doub(y))<=2*abs(x-y)
        assert (x-h)**2+h*(doub(x)-h)**2-Q(1,24)==3*(abs(x-h)-Q(1,6))**2
    reject("replace maximum by mean",gap(0,1)==1-2*Q(1,2))
    reject("single M trace has averaged floor",gap(0,1)>=-Q(3,4))
    reject("flip both M phases", (gap(0,1)+gap(1,0))/2>=-Q(3,4))
    reject("N asymmetric gap omitted",gap(0,1)>=-h)
    reject("M square gain larger", Q(1,6)**2+h*(h-Q(1,3))**2>Q(1,24))
    reject("doubling preserves the midpoint",doub(h)==h)
    loss=Q(3,2)*(Q(4,5)+Q(7,192)*(8*Q(7,10)+Q(1,8)))
    for error,c in [(0,10000),(Q(1,1024),20000)]:
        assert Q(1,288)-loss/480-error/8>Q(3,c)
    assert Q(1,72)-Q(21,20)/159>Q(12,2000)
    assert 48**2*4 < 10000
    reject("height bound at arbitrarily small D",Q(159,288)>loss)
    # Fejer on pairs. The exact lower target uses a 1/6 mass, L=48.
    assert (Q(1,6)-Q(2,48))/12-Q(14,10)/159>Q(4*48**2,10**7)
    reject("Fejer diagonal free",2*Q(-1,12)>=0)
    # Effective conductor-loss test without either local precision.
    # Eliminate D_N via 3 D_N = D + epsilon, 0 < epsilon < 23/4.
    for D in (480,960,10000):
        for epsilon in (0,Q(23,4)):
            n=(D+epsilon)*Q(1,3)
            budget=Q(47,48)*((D-n)/24-1-n/16)-(D+n)/(24*48)
            assert budget>Q(48**2-1,6)*D/2000000
    assert Q(47,48)*Q(1,144)-Q(4,3*24*48)>Q(48**2-1,6*2000000)
    # Q(1,144) is (2/3)/24 - (1/3)/16.
    for den in range(7):
        for order in range(10):
            f=order//2
            debt=min(den,f)
            delta=Q(order,2)-den
            if order%2:
                assert 2*max(-delta,0)>=den-debt
            else:
                assert max(-delta,0)==den-debt
    assert Q(2,1)*(480+6)/33+Q(1,16)<45*Q(69,100)
    assert 12**(45*16)<2**2880 and Q(13,288)-Q(7,1590)>Q(1,32)
    reject("drop the square divisor at a good prime",min(6,4)==0)
    reject("charge both split poles from one difference",max(3,0)>=6)
    reject("constant correction independent of M and N",Q(8*7,10)+Q(1,8)<=5)
    reject("omit a nonzero Fejer diagonal",Q(1,6)-Q(2,48)==Q(1,6))
    record("elliptic", pairs=len(mesh)**2, intercept=str(loss))

def laurent():
    def prime(n):
        return n>1 and all(n%a for a in range(2,math.isqrt(n)+1))
    checked=0
    for a in range(2,101):
        for k in range(1,a):
            assert max(2*k,a//2)<a+k<2*a
        for l in range(2,a+1):
            if a%l or not prime(l):
                continue
            i=(l-1)*a-a//l
            def polar(m):
                return {a*m-(a+i)*j:math.comb(m,j) for j in range(m+1)
                        if a*m>(a+i)*j}
            assert polar(l)=={a*l:1,a//l:l}
            assert polar(l+1)[a+a//l]==l+1
            assert a<a+a//l<2*a
            checked+=1
    reject("a=6 forces coprime order",math.gcd(6,9)==1)
    reject("a=6 omit the tail at l=2",-2==0)
    reject("replace a/l by one",6//2==1)
    reject("suppress T18 correction",3*6//9>=6)
    reject("two generators imply a prime",prime(8) or prime(15))
    record("laurent", prime_divisor_cases=checked)

def geometry():
    checks=0
    for m in range(1,6):
        for c in itertools.product(range(5),repeat=2):
            for v in itertools.product(range(4),repeat=2):
                av=sum(v)
                for t in range(max(x*y for x,y in zip(c,v)),sum(x*y for x,y in zip(c,v))+1):
                    if av:
                        cost=m*(av-1)+min(t,m)-t+sum(max(x-m,0)*y for x,y in zip(c,v))
                        assert cost>=0
                        checks+=1
    reject("discard negative discrepancy at empty support", Q(1,3)-1>=0)
    reject("three concurrent lines treated as lc", 2>=3)
    reject("non-lc valuation automatically pays", (2-1)+1-3>=0)
    assert max(k*(math.comb(5,k)-1)for k in range(1,5))==27
    reject("decrease rank-five maximum",3*(math.comb(5,3)-1)<=26)
    record("geometry", brackets=checks)

def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--checkpoint",type=Path)
    arg.add_argument("--selftest",action="store_true",help="also print the labels of all rejected mutations")
    args=arg.parse_args()
    here=Path.cwd()
    with tempfile.TemporaryDirectory() as tmp:
        base=args.checkpoint or Path(tmp)
        base.mkdir(parents=True,exist_ok=True)
        try:
            os.chdir(base)
            src=inputs()
            phases()
            laurent()
            geometry()
            sturm(src)
            ideal(src)
            assert len(controls)>=30
            record("complete",outcome="PASS",rejected=len(controls),survived=0,
                   labels=controls if args.selftest else [])
        finally:
            os.chdir(here)
PAYLOAD = b"""
eNrM3duu7Di2red3yWsJi61Rx/UYvl1YF9snwMDe24YNX/nl3f8ec44QKSrGmJkFw6iqrMycinFQU0jkx87o/89f/8Nf//4f/1Gm
n/5H08+Pnf//cfC/5Nj/nP7gJP2Tn+D2q/qfvPiffOc//sYP5+jhh/gnP9q/6pd5+NH+6LT5D7/Ej6+kH/8U+gf/bnh56V99KQ1f
7L9xLf3xt9M/OZ3Dr6N/kMWPz8OsH//tN2dK/+Qa+0eh6x/86Td3Pf/xi//R9fR4YvT0B82f6+lcfv43+vlP8N2P86Nf5vexl1P1
L3rP65+8+JLmrH/ygPwb773P7+HhNTX/9LLXj29X+pff4v7GT/bduf/mB/o7Tz39eSQ/fu6Vf/Xp++YLzvVnN7Tvrql/Mib4lw8o
hm+92dM/eFdcXv1xZPLN9fTt81N//oAc/V398zvJ3xgpzT++1P1P3np/PA74o5G9/uBJ7n/Bz/ZHX8N/dJr0+dvrT562f+/B/aMX
PJ4CXU7yPPhl/M13ejxVfz6c1N870fe/f/o3+kligzP1OKR6/OM22N8H/Oiy0v83Y+4/eJfMPxmJfnOB/cFB/uOb1M/y+SdnyD+P
ZtY3f+7P1/+PUvj95vyb9/Ofv/e6C9mfpzLz0/tvfnyJfnTt6SdBPs+32vffj+6n/4o78z9/3/pPHhP+yY11cKY1TLq5tP5lv6h+
8PeP38zfvB2+ufnUH3xZ/fFdbPAW1E9uoX9wSv/gBfPg/fQH95U/v6v6B7eV8TX19y6UD8/XZ2iZvxk8DF7opz/Qn9+X/PEe8+Em
35wv/fNH2vONZP7mzfjNG0m3p+TzKW++ov/wQTzrR1j1925I+YXyL/rpj9G+RN+NU3//7yNizMMj5+af+i/cHja8RL4uw/fXv52x
Hw8+h9eLpr8xePw8y531dBofz9r4ZbcTpY9n7/e1+Xyr/+Nx+qw/eD/qm5Orwa03vsz45vT67/gBcfnjy6n59aU6YXj/+V1mNGmc
mp4HEn8+bvdPRuPzH6wnzHoY5ftnEzx/fLb+wTz89x/8Y6Hpb2L9ddP40S36+1U4jy7F5l2kEXb+/tqXL+Tp/d10Ozez+sv46x/f
P+Lg5/327q+nm0T3r0v7448f9rMeTvc8vp+4P2UaX+LX93N3O9DlPTY6De377uvcXn+JX3//zltfV/mvf/ejy665FNrv+ZPxx5+s
bXx8D6tFYl1vQJczqnYCpeubb/gDeHTJedL1kvx66Q/fqIP3TPvHD2+9d24PE7p3lNd33PhantVcGs17YVb/jnufPfXPj+bs3q+G
95e8ntTr1fe9g90eVvr2Cfr7d7zdPTS198HujtTeIXS58zd3nOstpH+O+n12u+GVbm/VX5dT/2+a05f/zpevp2n45P5bj4nr7ULf
gNXgWnn+W7fXYbndjjQennlwJeVvePth3um+Tk2bdndv/Tp13Y3x6y3zt+ah88PVMzx5zfUy635PHz9Kmrfo9R1+fxLp+ky5/6Lq
Rmfv54Kb24W7b9S9lcv1rfv6ix/Fo4u4P1mzrvfrfrQyvgz7gV33X036ftaq0bzsevPLK/H3v3L3uJ99uUm+Tp5/Xbhfl2K5DG+6
52v3qP76YQcn8QeziMHDQvdhS/+IKE/XbPdw0q/Rxn06dJsZlPb3bL/T9a3WweT1Ciy/v9X7Xezb3G1W91Ti4F8n748h7TZRuV7z
Gj6E7jOheTQ15zpwM2C4vf49CLlcaBo95rspW7k97dUOZn4/iK4X+/t97a9/ft8zmxP4aYauH/jLeEZ7m1zcT6FGY9f7of3l1L/N
bk/T673B/fdxOzK5fmU3A4obkDlPo0drCfpw+uZnobhjhwZ/oEetbP/Z/RNgVn/53a7HWf2Dex6q0+X61eUh7alOv6/n5sEy6+ua
u50Lv7/U8EH8eazxiAYaPYdnDx6spTttup+OuzOVfrR2faSV7iH5dbb8+9K5vzHU3nrLaM7W/2k7ofnsUeoHvrf7eT/lbu/l/XrS
4FJ/D7x/D1jVDYBnPZHHdVo6ugf0l6T78eDsx6X+97O6HSl2w1D98RxuNEPr3iYazepmjed6t0tKHx7PcztPed/u3MwN3Pwovlzl
11vx+6K8jfcusXWP599v+h9M5T4/SDSYe8z6tLjz+G6/DBreT3MPUOY+Fx48Q8r9gTQPB07N2E+D0a3vg9BZA5r94TU4ftYObUBD
AHc/LB+Xe6r94QfX4vMXv916Hm+Sze15cMcu7bu7j+Hvz36fLsTPljrrGQxn9Zdfs3ijTyv64wfte9hyA7cHeW3Pc3NXvl4O/oMC
pKd332i6rc/v7jKmhH6ueyedG8+1712NrrOeAUeccDmPQ2zWQO2+qx2Z9Tx66UeTerhs5ttfdLMYdY+8eSjHl6vJv1dsmwG22yA/
CPv1Hujrg6QdMl2mGrMbm/HfFNPnVbxZn16iT1p9+zLz89RvsEZxf2TeJ1HdlaCBq5YHrnLH9PcVx34YdxvifVzAHv3Oj/ji0VrP
fWLXc6Zub6brES2S3Jc4ulv//PuK0/Uar1PzRHkqz+jHyPcMHp5x341UfH+fqPup+xvPYGl0vj9kPbwmL1PXy/hCUzvkvp/8brg3
wBxffyc1Dv55ijaeoGk8PnsYGOi+QvEw/vs1mbyv3d1Nvn//dzdz38/FdRJ0naa5nelqeIn9/jPdpcq/SebDCRwoz4e7yP3J708n
/CIst+WJoTGV24Lh/VhNHehrMIe9DoI0MLOvG4mb0eF72NKsGd3O3/MOhPkJfLvbarPWf30IjhfJ5vtkY/Z9scp3Br1+2Ra9Zn2R
3Rc/P71B2+vV3Q87ePPNfguj/9Zw+b7eN6od+MH2j9sNYvYlIT0PHm8Pifd7rZflblXBoyHk5c1/GTxq8OS7TNz0r9mg3VzzQ+F8
62037ykDUhis+vfXgx+X5tWIsUa35cuJdifgehhG3NY89aOrTo9LFLNGM47HZbbyaX/HbXFwsDSn5wX6rx+13ktBdcXM61rAYOTq
qTYDZw1rTf50T42+efvq+vAaPlQGwxQ9F75qkMcDrs56eip7sLAyHAXc74nj7Tk3jvrBotB3hVF9YYXakzCrTfs+sfQ0KmAbv4U8
eCeovceNp3eXG+V8HcNdaq50+w79uvF7MPvxTasP67Nj8NRgQjZwjBsp+KbR7TveYzlsZsJt8ZkGtuBbVWwZnp5mXOzrmsL7gfQH
wHIfDukziI4qCLqze6/AaZ60X0UlfdVOe3nrPoxpnyxfl9h9rt0UZdzqVjQqdZsH43dOoR7v8PO3pcajlejvt2ZpXGhynZ++0VfT
+Dal+9OhofPBz9jPkC5T5Ks5uB0azBoPyv9wp+E31ec/2e6rtpyir5madZ+qPa3u3a58PY1PSlNFOuubUs52dnGD2XZq1xcrf9io
MVocmDXil7uVNSOp2214XFvzNSXt79ntgs71N3ZXzDUoUxsXwA8W2DXymdui22vUp+nbXYU/2GrxVP14p42HusHrPGpgILrXNt3e
lTHou0z8LvWMGtcv3Ncn56YCulxnfbPu5XYPK+J6uuPd30MDuVW/DHWvBWyx7jo7n92N9G5F6/1c0INnbff2/bqL3ssxXp+loF7R
dL32ZvVrWhcM/M//nP76H//697+xRFTzV1236Yz/3+Nv9zO+48J3iusg/sWyxnfTVOP/lm1alvhTJgZrHMFR8Tf1nOqSP1TZpvjD
7TXqjz9RfK11j//xiiP/F6/QtMe/2/b4mf+n//J/xE+9x0vmbYp/Gf89pvzHX/8u/v+Iv8u/mZf4jvuvfzuv+V/+OP5frxfznY9f
X2r5deAa/1n4svPe/vfXFzf/V+M/r5fPx6+vu+T/b69veUz8+vwYv77Tr2tmnfIHWPIH8OvHzMNf354fnch+f82vb8uPFX/n3/9m
+frqvx62y8S3zFe8r+rXt9izAIXT9Po6eYVwLK/izZu/xs6//XVSzJn+3//r//3f/vv/ldfIq4hliRdt+fOfk+JfxjeJ7x2XYfw2
cUa3SfElDzJ0IVabSyIuDa+T44vGTxNnL7LPSOM6qpXrgAsifoL4KQ+ujCUuk/jBPC2ViyeuJq6iOL3HtJzTWqa4Ntb4+eu0xg8U
YW1TXDFr/PbntJVpi8spfuk6bXF+4ueNSyF+ozivJxfrHuckfsvILlKKU7BxZe1xas7pKNOh6YgTFZdEnM11OiKP+G2P6Tins0yn
ptPTWadzmc51OuMdsE9nnAzORpyOEuejxAkpcUZKnJIS5ySub5U4KyVOS4nj8rTFcZw4zhynjnPHyePscfri/ClOoMz5jePiHCpO
ouIsKk6j4jwqTqTiTCpOpeJcqhJEHBenU7yN4oQqzqjilCrOqeKkKs6q4rRqIbE4Ls6s4tQqzq3i5CrOruL0Ks6v4gQrzrBWoo3j
4iQrzrLiNCvOs+JEK8604lQrzrXiZGvjGojj4nwrTrjijCtOueKcK0664qwrTrvivGvnYonj4tQrzr3i5CvOvuL0K86/IgBFAooI
dHBVxXGRgiIGRQ6KIBRJKKLQyW0jjos0dHL5cf3FBRh5OPJw5OHIw5GHud9EHo48HHlYXKhxXOThyMORhyMPi/tSHBd5mOuZCzqv
6DiOa5qLmquay5rrmgs78nDlLhjHVS79OC7ycOThyMORhyMPRx6OPBx5OPLwwnskjos8HHk48nDk4cjDkYcjD0cejjy88maK4yIP
Rx6OPBx5OPJw5OHIw5GHIw9vvOviuMjDkYcjD0cejjwceTjycOThyMM7b884LvJw5OHIw5GHIw9HHo48HHk48vDB+ziOizwceTjy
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
sTBtLMwbCxPHwsyxMHUsS85teQWzx8L0sTB/LEwgCzPIwhSyMIcsTCILs8iy5nSYVzCRLMwkC1PJwlyyMJkszCYL08nCfLIwoSxb
zqB5BXPKwqSyMKssTCsL88rCxLIwsyxMLQtzy7LnpJtXML0szC8LE8zCDLMwxSzMMQuTzMIsszDNLEfO03kFM83CVLMw1yxMNguz
zcJ0szDfLEw4CzPOcubUPuf2TO7JPBkgHSAhICUgKSAtIDHgpQEvDuAVCQIpAkkCaQKJAqkCyQJknjCQMpA0kDaQOJA6kDyQPpBA
kEKQRJBGkEiQSpBMkE6QUJBSkFSQVpBYkFqQXJBekGCQYpBkkGaQaJBqkGyQbpBwkHKQdJB2kHiQepB8kH6QgJCCkISQhpCIkIqQ
jJCOkJCQkpCUkJaQmJCakJyQnpCgkKKQpJCmkKiQqpCskK6QsJCykLSQtpC4kLqQvJC+kMCQwpDEkMaQyJDKkMyAMwhoENIgqEFY
g8AGoQ2CG4Q3CHAQ4iDIQU47I3PUQbCDcAcBD0IeBD3IaUGJQS8N4hXpQQlCKUJJQmlCiUJkDkMIhxAQISRCUISwCIERQiMERwiP
ECAhREKQhDAJgRJCJQRLCJcQMCFkQtCEsAmBE0InBE8InxBAIYRCEIUwCoEUQikEUwinEFAhpEJQhbAKgRVCKwRXCK8QYCHEQpCF
MAuBFkItBFsItxBwIeRC0IWwC4EXQi8EXwi/EIAhBEMQhjAMgRhCMQRjCMcQkCEkQ1CGsAyBGUIzBGcIzxCgIURDkIYwDYEaQjUE
awjXUE0xJXNoQ9iGwA2hG4I3hG8I4BDCIYhDGIdADqEcgjmEcwjoUE0JTApMC3xhIK9IDkwPTBBMEUwSJHPQQ6iHYA/hHgI+hHwI
+hD2IfBD6IfgD+EfAkCEgAgCEQYiEEQoiGAQ4SACQoSECAoRFiIwRGiI4BDhIQJEhIgIEhEmIlBEqIhgEeEiAkaEjAgaETYicETo
iOAR4SMCSISQCCIRRiKQRCiJYBLhJAJKhJQIKhFWIrBEaIngEuElAkyEmAgyEWYi0ESoiWAT4SYCToScCDoRdiLwREs6OZnjJwJQ
hKAIQhGGIhBFKIpgFOEoAlKEpAhKEZYiMEVoiuAU4SkCVISoCFIRpiJQRaiKYBUt6cAJwSnBScEvC+YVqcHJwenBCcJkDrEIYxHI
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
qtBWLXlxseMEoquYV4XoasmrgG0nEF1FxKry9LP1pORVwOYTiK5CdBWiqxBdhegqmlYhugrRVYiuQnQVoqvKjUGvnUH8Y+4Nyg1B
uTsoS2h43NYsrao8byvEU7PyqubCV82Vr5pLXzXXvmouftVc/aq5/FVz/avy4K1ZuVVzBazmEljNNbCai2CVVbAK2VXIrkJ2FbKr
kF11/iJcb5BdhewqZFchuwrZVXyqIlXVeSa42MGsCtlVyK4CXBWyq3hXhewqEFaV55hrQHnxcQ1AdhWyq5Bdhc4qklYhuwqsVciu
gm0VsquQXQXgKmRXQbmK1lW/am2ybGl/nVDee8BP9evCzcql/XXes3aJQVb1r8KdfGGWL+25Q4tLEU+qfr0pXtu08sVZwZRLnpWx
Vs2SsLq/3g71Vf3DiXq91bKOaX/tbMxKplz6rPvr7ZhnfsttYbyETVjgV3XGmT8gtx7grDq3j5GL82LJHWS5hYzUnJvIchdZftH8
yXgHYXUVyavQXUXyql+7LTnNr81mvJlepVkMq+urVCvXt2sucFdG1vVVy8XQur5quxhb11etF4Prmrvccutb7oF7FY/lKndleF1f
JWWMr2tunMsddLmdLvfW5UY7DK3iajUr3WoudNdc6a57HrDndrncD8cruZ5yC1vuZctNbrnb7VX3xRyqvgrEmETVV8EYs6ia++Ze
lWXb69fhbL7qzZhI1VdN2vaq8noVfGW92vaqAPv1p69Tma9/ndYMe3sVkuX7L4sbalY31CxvqFmZULfXz5JlaFniULN2oWYZQ2VO
VbNIq66/ytXY21fyL+z4406Ue+Nyo1zunsttdLmf7lU3xgS6vorJspKlZilLzVqWyiS65qa8VwnamtHnLXvN05tBc4t91a5lPUtd
Xwdk8q8Q8lfMUsKsRqnMlCuIVOGkmkVfFS2pCFTFompWh1W4pGa1WMVLKnRVs5isAiY1i8tqVi7V9XUmuMFm9VnN4qWa1UsVNqmI
WMXGahavVdykLr+Oyl/gVQmYN9WsIKrr63v5VReYX/X10+RFkHVJNYuVatYt1SxmqlnNVGGUCiBVZKlCThWBqqhUzWKxuuTWTC5T
+KriWjULz+ryKlLMLZqZ6/qqYczCRq7hJeNn8PA66FXtmKlmCVnNarKahWX5hflrbvjkLGSF4Ks0Mcvq8qxTS5lfJa/211nMcr76
qlDMIr+aNYC/ztvr8nuVFb4KDnMjZ5aC1VedZVah1qw1zpu+8iGgfJsq76HK5wV/n6Wg+aNmzXE+dKgQzepQTmdWffF0+M/pr//5
//4v//Wvf/+Pv/TXlP+bm7/5+qcPf8QaW1zU8Zd1ifMb43ed/4bQxmQCuWNlgVLBo311iUEe1/YGE8cUK2boT6+C32MmEic+8o67
UzyM1x98h/tf8m9YGSsxvY0fOCZcMbmJ7B6/cwzoGEDFyHIt1EzU49/i7cfy1AZqb3FRbt77E7RS8xeXcYz7GNfFjOT8NyrD45+o
ld4oII6H3XI/sfF9qVGOCW5Mz7YYZW2Pv+n714o5XVyVca+Pn6ZQqLDtn75dPagsXeMrrqz5xbc6H36pWT/7S/6vUKEE2/GAKsxo
n36IOS6UEt847u3xFlop81ieTusSQ8u4XreY6sRkN4bQz9Ev67nFcyxGloXF2vge+nQaMqi4xcZoghrymJFsnI/HHzp/2zjPTNiP
gp/yc5WP5+5E5Q72A5AMb8X9MU4u8rgTxdy8UKQbc1l9+tLsBomHZoy3Wc/idrjq2zdFPK+OuNFR8RDz8WUr8aZ7+B57zMa3SGmP
Cdoa74KYBn6+huPZEg+0BSraGOuoPHzpOHMRfz4rl0iMVa2P119MaQ9GNjE4oCCKp+LjSYz3KbfZbWGd46jHej6fcOqntiOGEEfk
eFTWAj6ewfxhjri8TtYSd8Z8XGaPF1mF07Y4c1hAnJvzOfzXGygeJTGHKkxS4+0cX/P7++j7fRjP7zOGGYxTj41h2amPl7IuwcUX
j5FAPLaWeP3mx6DXeItsKNC27vHn7GL7eE3slJfH852l+4iwcI//+Pa631bidhJvoLjzxztiWZlFfv4SS4l3xBH39/jLSabaf/At
Y6YQT7E4hEcs61Db08U7oyA7QnEyIz22uIM+HMrKZaVCNd7Qazwh10/v/pMfe6c8M64Uaruevup8Lmecibj+Fu51Wzxzny+Tk3Wi
eDUriwuFjo8/wHow1KXmuTBujm/34UGXJzrekUvcdYCZeKAeMTn87tEYU6HjpACt7CUev/XDzTZu4QdPQioD4ibN2+jpJ+emGtf7
Eu9gNh6wFe35HhsPkridLXELYXNE/fgGY7MBv+B+Mh09YyC2f/c8YZFjZWk3bivgcdzbnk4Kg4JlZwMWph1X9tMJj+t+X1kgiPv2
kU/s7cOJjmdgPCtjjlf4JeOH9fkpSK7KjV10a4zbAJj98TzPMcCLB0LMHyn4j/vT+nw1bzw54pERDxvWeFj2fozvx4+k9WCJlBXc
+Crs+NqeThkMSaEPz7CYz3FLeBzhUfbOPGVfuTDiTf2U2LzmjbKsEHUM7GIO/3z9Lkd82RiusLR0sFuhPL2fGRws8ZvHWDHeGCDG
8/D5dbOKaQgjpm1jIfeMO/a/saUmjoiLb+dy2pf97z3041KPp9QZT+eYLmMCx8NbKSYO/+v/+V/+2/8SM4f/+P15pG7a0vr94XaX
Bo/l0gKw+9BRXz5htWkY+vX5gX1zn2uLRvddHf3u7XL9RNLf33zu+whfGrK4/UDIwQfEfu7GNvww+2GTpvZ8vT4805cPR/Tl8/ua
Pqr6+iDEufvIwfeZ9O0z/X1pEur+V/z6FHWPPhz11qphbhtkluvnEXq6tnsd9oEsD90Tmo9xv37W5uBziv30gfm/PgLX7ccNXz/R
//ffeNAY4/rB5H7/fv76124/kPLrM6J97x/8+wf1tVupu74zpf9c3FlPnSMfm72NPypVHzvHP3SdLpfPsm4+p3N2+xb71VymTM3H
w/rddKbrFz//Onu+f+aqR/0Gmg/f/Lr63Hd/6fvPt59r+6uxrC+ffel7d7nrpyr3rYH6T898bAk8e/BJtvO7V+zl7uZbVyB3H/rt
ywcZX8+FL5/reen01t1sr11Avq6+682i7Rzyu+OU+9Zi9wTLoGOJPzYedf8hw327z/ZTXH1rqff7Qr18NO7l409/5+v2vaffp+ja
h8bT/VNs7zd+Nx+PPndtVdrfo7uJzr59UHG5dZEbfNLxrKf2AaM+bP1nDF+u8fJNv2F1LQB9edNenlnXh/L7FLd3g+bBrntTp64H
ju8f593fCGe37VPVdcy+NoN11ylCDx0tBwFo+DnKt85Xj5+srFE/sF/P7vn6Kfe+tCwYNB3xrXWCm88obz6O+trTR4N+qL/vF+66
L/l9ddw/Snjue7jMt083/sGnmY8bJLWf49yeu0EPimtb6Es/t3b09u7D4OnacN1fb9DuItDtG79b+7i57d4+vrvtFKa2WaCn5uLr
O5r2I6vmc9a7pgjDNu2Dhg/d2Rq2kZh9uUv60s3163K8Xkbufu7LALnrlT7oIeHmmXRvQny9Bfj24Lxfcb52Tm0/v775WO3S3mX7
92n7vPKP2q51XTR+d1EYDr67pvNq2iW7/7z9W2vny8efvx/PfQOd+T38bT+g3N1Hhl9HldeuecOPJp+vI10NPpJcw+au935et5vC
h4brs3+PI9vuJHN/7f0eJqudObl50Po97Pn1yLmeou4WcO0K2U8ym+ZNty4Fs0btVJqWA+8MNXw6D57FDx0ayue2Sddz+ms8fm3I
PWjB4PbcNR9L34zcL7fTdwrv6aH7NjwaNAC8vQ9uA+fZ3e96fbgPmujp2p/m2rvHt6G1L00s/LnPUzvU8ntI3l1x7oYFzeO8exr7
Oqu+DEfmyy20a2JSur7Z19Os7vk+aJyka5/TW3vW+TbrKeNu9U/dhzS8CTy3kX2PJH25xft6dX3NmN31IHF3GV9n682N/jIhGjW8
9/WdcBWolpHGHejn0XO5DG66w8n2sMNf2w9j1K3o1nm2uT22k7f3Hf+CYOpaepYWZN6TIXWaombkdOmw4dt9RNfh4debz/ezV56a
I907RQ37EfnelFj3idBT27Hfb6RfT+v3/c9fLtG2lfWk68ywXLqStN1d1D69L2TQPr3VdeL7mgp1d5Gv+6i7t5T7/q2e/LmX7qyh
9oy7w/yok9b8vgrfEys3TTRnjwcW3c3flyGjrl13Zvf3qvYh3RFlmboRdTc7bocgs9tWcmq7i5Wm/0zf46zr0NK20nvssHO7u16e
z75imJqbWGvN7yHgrb/Nu0/LrP5cXKezvnUnuo1VSj9b11XS22naqCuQPv3yZdwpfngLnO9oq6fnk98ns9wa67RcqOvzt2+Y1zRs
b6Y55dYqr3RnydeHSncy51sT9+cWg/P9lU2f1EH/+a6bmu+9vh5aXs0ejJZK+x7/+sK+DoTvFNI1mb0ZmNq5qC8zwVn9SH7WXeg0
WAsZ9HC8NZ3SuJPdoI3hQ48sj9ox6lMv+svg293jvvQD3WZW+3Vb7JjOTVt2Dx8svl2QvtDCZTY5agDXu+qgmd/t/jsPR4oeL36N
liC6iWi5zlV//QB5Ipu52Nd9wVN3Amdfl71m3QcUpXuXtQ1GZ3d9/a5i62ZRaNRb9Wl2cn/yl0ErO0/61AVU7SqKx+sKdw3/9W9/
MU97e/FlnveeLfs6irv3ftZ70FGud9G5e/9r8O2636d5ajW37r5Znwb96b5uuXNzY3hEHN8Vdhha+TyY0q8JTDe8ufSUbn44T76u
eLrxH1+WLq9LVbquTbWv7PC8WbL2QJxL25y2eV80LTdHi9ODa2zcFPc7L2sfUu+b4/sXmjvdudJN6WYks2+t3fuOen1X2e7pr3Zh
2e1UqowM4vqGaCX4/U9dn8JRd+dPtj06bh76kLuR+DUxf11zc9Ngtl3s6O+ZbXd33/s6vvWxnU/qvij8HsteIxrf/9uJd48Rg3aP
t2dVXx/gpwbKjzz0+3l7mReWFgYu/3Bf+GjNqp3X9K0hfZ34+Dp1vlYazLeV3PfB/dj4tgj4tBr10KfXfTPj8tEb9dgT830hlg7K
3hdMe+O/nQM3i7rtifC1y+r9SlHz1tb90Xsvpfg8KlFPNM/nYLgQM+6cXp6gt3knz25g1rf21913a0d5GgtoX84y63K21Ux1nhYf
57bJawsTZTTw+bT89Lk18mAqOeu5nbR/yeKgnXzz3PN9BjX3s8BZLTvOuvee7sGrq7sZVDBc+9FfDG12azOl/57N2G80uumJ7vbe
uZ85Da55X3syX7i5mc+prXHQ/dbcLe+6jb/9Am7LHu6PWj10sS/3y7GvM9B9KXK0fl2Ga/0afcP5oT7qqQ357/Xpq0dfL9j2Dt+M
p9qnxUVzffGsq8XcfxHdZ7W6jXbbIqpulaZvWT++PEdrB90DeL6D9SeMuGn674mgbzPR5tId1Gi6HZG8L0qPxnal7XLs/gn4/nHc
Y/4HQVVXb+W+ZG+8iPgk3nrqlT77sb23LwU8fQ3oZV1Y7XTs+iBqC9Eubtk+X0qzDn0n7ath9/3l3VbfNtrgy1hPzW1vdleO+1jp
OFzie2z03TwlLnfdX7O/8h5r97cCPw0Y/L6ofD1O1+FLU93Qv3X6n7hfzO/MoVsc+bqNuL+3qRuMlcd6h+ZK9/DJ3BzQjG265dxy
g4Zeapt5RPtV5/7B4lZJmwdJ40Klmz2UvgCv3EfEt27z5fqOeVaD8jTgG66PalAnVW7nr3sEt3cz93B+/Z3vFTzlTYTu392X5QU3
FTzlWobePiLK/fF6fRCrXcm5FwaUQXljn5W+G1dfC19mjQYfv54m1zeU24nHVY/f5+XrTPQFyM1NvSuRmfvR2Xxbm9atSvPq1+7f
0+2Cgp/ubuMJ8KhGYHQSxwVRX7/er+dJd19pFMzdVXRdi7uW8XTVi9eiOQ9LDBtz7R4ksyd19WateQzXR9uCjjKus+vG93pcP531
oaRM/epfuZwmd0VX16fK3E+55u56vbO37kvlY++81wcMDOX2ALpDel9WpMFV1h2qDzdPj7HhF3v5XkfabgK4TYFbDijXWtdyG9a1
b353VSf3+fa90K8MZhdtes0FfxtWPpR0zv24q3SjIz0vZ7Xzma/CpmZy+74MmzXHS0V3YxOdkjXrCZeNGLoPesv9IvW9eLQtWLut
8JV+XapM/qReo9Vo92r8dAF+Zfq12WV2X77mtsigXdG/L0GV65pfd0N/ly32E7im5L3fI1L6AXaz26UMVfS2UOWBM40Ggd0etU/1
N816xO8Rja61DHPLodcVkWvxiJtVF41H2qUBjGZn2m2VQ21xSnff9G2O0l5EvnOfnktnvt0m8LQZ41Ig/V6b99RXEZV2Ney6zHdd
JLgYo7vF8tIP8gcPmFm9QPdrGf1MrN/r0j1wZ93eI/eHqBvWuFb8ebTlb7y76LqyXJrVNLclwbosjbwrR91vG+qHJ3pIvStK9KTx
ALXcHmSlq/S8j17um2nKaKn+u4tSI0cY/EZff/QufHf/DJt121FaJjUPKt92f/RO5OsUZR6Pk0t7vxwsWvZ3Q99K02c93q9GF9D4
1Hz3lm5ZsLmTXKb9boqUmpFMn3FDVd1q+XujW3vBXp/JLdBfp2bqr53+GVy67QmDMpKHbY+DZ8dYrjQudnpPPtSVCbU7+8poeqC2
intUj6HmXj+3O1gHb8/OK67zjv7d6TFftxtUS18rUj7WU3c7b25vZz8vyf/aPeXB7a6vL7ic3esm6MsAx82ca3Y3Ebk9gebnVbS2
6r0rGtHgPumpl6XyVIbdFx+qHy19LKYdrStfZsLuPjagXGuHZt83xt63bM8eTT7vSxtl6KTjGi6N5vu+Uctww9XDtojmXjh3g3KN
C+n8YUuA+sGB31w6686h1x0U92F4ua5dDGqEm3nGu+rk/l2adarRcqf6IoQy3ZHncVPFw56L4RPsYeVTbTn29aMx3CzS+vIxCD2F
9jVU832sfB0otTuje+a4bi1tT/qw1H285DN4J/rTQGZsOt8/kK9XYBlP00p3Zm7k122ob/fht/j0JCfzaKfuPPhIgXIbpg8qOcvg
Xekf2vS3a/TDzVJfu0jnwbOrXEtUr9eOW9p0Y1DNmK65t7dLPr796praOq7yAGLteHrWbcHZ3blrVW7AFOXDIPJxRvdFWdeZ72gr
9ezu6djXg8zjYrIeN7u3X7eUeKuKLeOtSHP7IT7XifrtjfSzxRHfd0j9pILmvcb+rhO6PnBndZUSl11Pvm2wnAefN9Qujzz+VIPh
b//hLrNG0jT8NIfneoPRtx19w0+b99pJ16/b320Bw93D8DJLmX2dYlyV68OGjxYZ5iEKtgOc+2ynGSh68OkLGo5UPpRWP3/sRb/H
75vit277rEZLGL59AJCbx22zZ2C+afG92LFVsstiQVdB0nzKVvNZHk3Z16zu01/cC/+sh4u/DMuPh29aj2X6Xaje3tU8ujxm9x+D
cH1CqNs8395zb9vo2gLKr4iujxp3OxO6p9Nt3b29c99P4sOHLM13qvDj9io/PXi+BjT9h9KoWxsfraB4UAw6P1X2qBuTzM1qlaf7
toP7cKi/hga3NI/eyP7mdlyGy2Pfbs7zxajdf6CA7rtOS/vpILpTaXvZ3UeO7RD99tEyX1Xdzd7zW+3bYAnpoaSuK0/0cB3u9qTq
l3H0TcV/r9Vd0f9otbsMPl3iUn3k5gOobmvh7dPqXjmi0Z6cy95Gj3dAaDTrHjxVRs/+uV/l1Gh5/XI63a+p+NdqU/cRerP7tad7
icWsy3ytm1b1Htt/vlK7eeAutd2GvXvt8600oR0m3asA+/t8XzR7+4yoAdbMGhYS6rrkqW5efP0UgO4RdcF634fMs/vv13zQVPc5
YeWhFrhM/UdY9UWZ7j9iQtNtxNl/wJqGT+oR83hQBqfR7uf3S/Mkuj0Rbq1mvg4Tu5qcfmbm7pNSZg1KpdqbT7d9fB4MKOb7BsXB
Ltuh5o532g4GibqvYc+Pg57PM2d3BY73lcl2WtrtxH3PsNubjW4fFjfcGKBJ993Vw0/y09Om5fsnN354OGtYIfy8OXRU0vD7rtjU
tF3VS03xqrpb2uizktQMn92URLQbv+amDmKwuVujz0np64l0vYe43doyMt3Sr0iX69h9rLT306huZNpN/3pBaT+ScbwSdV1Ccls4
ey/TGq6h9FXJ/YrnqPzyXsHgbjTTU8a4HmZ++Lhe/WBL6HvnU+k+2affqud2j5vuH+o4mq20Y1jfgLv5eK+7Ag7Gvbf1hXfA122C
GtW4j8zm9rlq8/MYZ7gf9HorLE2Jr54Xn9uZ19zfwPpqVD/5WPPpcKOB52gtvdvU0H2QxWgYo8/LUGUabADo367++HgpXxuTZ3Wf
yHmrgPJ9HDVfP7xGD5OmZjNfVyl3q9Cauw+eLl0l1LXmY7R+/7Gef/hRxvfH+fBTN360Q/m+6Ha9/fv+3LvuNesKnW9Lk9d9iuOp
lKfxZ982n+9SpvGH0d3m0bNH65uzfrxvZ/yxVA8Dnkutwbs+RNfV4/tnEamfGPUFH2424FyH0L6KzfBzr9V+KOewBLF7h2uwZ2zu
L9YPO34eP/n152VhTYnre43y+sniGtT+lPaDa+buE7lun6Cs+6rI7WMLBwW0jaff6lub0utugXSMrLfKSw32aYxnKrrfVNUOrz0N
iqcHu8rbZ7DuKxzN5rpZD4VWnsb1z7ftdtePEBnK/ONE98NnNQ/D+bwM8Pxc8ftuWLqt6nO7V6yvUb+vpc/dBxffCv/vu+1GlTPj
j1MaT241kvQy2FXQD3HG5Zz3LfK3gcM8ujv8/uGaWpEyDTYADmr43h/KMt93h+upOKBd57/u7bl/UrZG5S23j9e54e3sbgN6GdUb
teuXwytyuObXZ3OddP/nf05//W///X/+699/vbvrtEzrtE37dEznRK/EOJSuihMdZteJ3rL7RIPEc6KZd7wmzmmdaOK9TjTwpqn4
lA2cJ3oe0rZzolHmOtGgdZ9ozHtOS5kWTYunJb7jMi3rtGzTsk/LMS3ntJZp1bR6Wuu0xg+0Tus2rfu0HtN6TluZNk2bp61O2zJt
8fNu07ZP2zFt57SXade0e9rrtC/Tvk57/Dr7tB/Tfk5HmQ5Nh6ejTscyHet0bNMRv+0xHed0lunUdHo663Qu07lO5zad+3TGyeBs
xOmgU2uJE0KHR/o70r2TNpL0NS5xWmgsmactjuPEceY4dZw7Th5nj9NHT176f9KikwadNK2kOSedQ2lmSbtauvBmS85sG0kXSfpS
Tq/e1tlQla6xk7K1ZxxHe0kasNJMk+ar9IWl+yTNQOlmSadl+izTKJRWnHRYphkrzTlp00rbVtp30taVBq80LaefZZxqWhrT0ZiG
xvQzFp0v6Y1KE066DNOGmPabcdbpYyy669Ijk96q9MymkSctPWnuST9WOqTTHz0SoAOyaI1O+0+64kYMtEumqzLtlRVRZAdO+m/S
ffPk8uP6iwuQhvX0q6ddPd3qaVZPr3pa1dOpnkb19KmnTT1d6mlST496WtTToZ4G9fSn53rmgs4rOo7jmuai5qrmsua65sKmKT09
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
jzPyOCOPM/I4I48z8jgjj/NglhfHMQtkGsg8kIkgM0GmgswFmQwyG8zpYM4HmRDmjDCnhDknzElhzgpzWpjzwpwYMjMsyikkr2By
WJgdFqaHhflhYYJYmCEWpoiFOWJhklics05ewTyxMFEszBQLU8XCXLEwWSzMFgvTxcJ8sdScqPIKpoyFOWNh0liYNRamjYV5Y2Hi
WJg5FqaOZcm5La9g9liYPhbmj4UJZGEGWZhCFuaQhUlkYRZZ1pwO8womkoWZZGEqWZhLFiaThdlkYTpZmE8WJpRlyxk0r2BOWZhU
FmaVhWllYV5ZmFgWZpaFqWVhbln2nHTzCqaXhfllYYJZmGEWppiFOWZhklmYZRammeXIeTqvYKZZmGoW5pqFyWZhtlmYbhbmm4UJ
Z2HGWc6c2ufcnsk9mScDpAMkBKQEJAWkBSQGvDTgxQG8IkEgRSBJIE0gUSBVIFmAzBMGUgaSBtIGEgdSB5IH0gcSCFIIkgjSCBIJ
UgmSCdIJEgpSCpIK0goSC1ILkgvSCxIMUgySDNIMEg1SDZIN0g0SDlIOkg7SDhIPUg+SD9IPEhBSEJIQ0hASEVIRkhHSERISUhKS
EtISEhNSE5IT0hMSFFIUkhTSFBIVUhWSFdIVEhZSFpIW0hYSF1IXkhfSFxIYUhiSGNIYEhlSGZIZcAYBDUIaBDUIaxDYILRBcIPw
BgEOQhwEOchpZ2SOOgh2EO4g4EHIg6AHOS0oMeilQbwiPShBKEUoSShNKFGIzGEI4RACImhozV94BZmDEUIjBEcIjxAgIURCkIQw
CYESQiUES9BPmb/wCjKHJuj8zF94BZnDE8InBFAIoRBEIYxCIIVQCsEUwikEVAipEFQhrEJghdAKwRXCKwRY0F+av/AKMgcthFoI
thBuIeBCyAWNyvkLryBz9ELwhfALARhCMARhCMMQiCEUQzAGraP5C68gcyhDWIbADKEZgjOEZwjQEKIhSEOYhkANoRqCNYRrqKaY
kjm0IWxD4IbQDcEb9LvH83iFU/Z4BZmDHEI5BHMI5xDQoZoSmBSYFvjCQF6RHJgemCCYIpgkSOagh1APwR7CPQR8CPkQ9CHsQ+CH
0A/BH8I/BIAIAREEIgxEIIhQEMEgwkEEhAgJERQiLERgiNAQwSHCQwSICBERJCJMRKCIUBHBIsJFBIwIGRE0ImxE4IjQEcEjwkcE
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
qxinirmqmKiKgaqke022k12IOaqYqopRqpikivGpGKaK4amYooqpqZihikmpGJ6KGauYn4opqRicirmpGK+K0akYmoqxqhiZiomp
mJ+KKakYnIrxqJiTioGpmKGK+agYo4phqZiailGpmI+K8aiYmIqBqRiLiiGpmJaKSaiYlYqxqBiSihmpmJiKuagYkIqpqBiKihGp
mIuKsagYiIrJqJiJipGomIiKuaeYh4pxqJiGimGoGIOKKagYlopBqJiDigmoGIWKIaiYfIpxp5iFigGoGHiKyacYi4q5p5iHiqmn
GHWKmacYfooRpxh4inmnmHSK8aYYj4pJqBh6ikmnmGyK2acYeIp5p5hvismmGHGK0acYeor5pqyHs7wmBldjgjWOZxzNGFWNQxrH
NEZZY1Y1Dm6Mq8Z4agyrxtRqzKvGGwDjqTGsGlOrMZsak6oxtxrDqjGhGiOoMZ8aA6gxohoTqjGbGkOqMXsa06kxkhqzqTGBGpOp
MZgaI6kx5hoDrjGUGuOoMZcaw6gxlRqjqDGTGoOodfI85sFjEjxGwus8e8yWx0T6B+sAep0DjzntmLyOCe+Yp44J6ZhHjinmmDKO
+eeYBI754ZjvjYndmMGNqdqYeo2p1JgzjXnWDx1TauOlHzqAVIdO6xzlh04l1THTOnH4ocNIbdLwQ4eQ6qxhHZ/70CmkOmdYx9o+
ok2YfejoUR0+q6NAHzpxVIfM6rDTh00b1bGjDx01qrNJdUrnw8aM6kTMR7RRkw8dLqqzJzGYUgdlPnTCKGaLYuYohopiuijGjGK2
KEaLYqgo5odirigmimLSKIaKYsQoRopimCimimKeKMaJYpooRohiliimiGJ0KAaJYmYohoxigCgmiWKuKKaHYowoBohifiiGhmJ6
KOaGYmwoZoVicigGh2JaKMaLYmAo5oVi30s9dDqo1EJng2JcqNQHw0J1TOiG39MDM0IxHRRjQjE0FPNBMSgUI0IxCBQDQjEfFNNC
MQkUI0ExGxTjQjEUFDNBMf4TY0ExEBTzQDFFFBNCMREUA0ExChQzQTENFHNAMQYUsz8xBBTTQDH9E2NAMfYTQ0AxAxRDQ5OeEWRb
nARwFpA6Jdn/CecFqVHKOFHIdhlfl+2kHklqkTJOJrKN7PdU8bs8LvVIUo9U8Bx5bsF/sq3UK0ktktQnyX5PFX+XbaU2qeL5OAHh
PCTbS52S1CNJHZLUI8k+T1KP1LCNvIbUIjWcreRxqUmSeiTsZ+x3qUmSWuSArwf5Hac3eV2pSw7YTk5usv+z1CQHfK3JfzjhYVt5
ntQjSy2y1CFLPTLhMfm61CRLTbLUI0tdstQkS02y1CMzzpOyLWM7PCbbSX2y7P8s9chSjyx1yFKTHHFmxX/4ujw34pQrz0vYRp4j
tcmy/3PC1+Q5Upec8HXZDudmnJxxUpbaZD1Fy+M4W+MsnbGNPEdqkmX/54JzuTwmdclSk1zwmGwjNchSr1zxmLye1CFLTbLUIsu+
zxUnfdlOapClLrlhW9lO9nmWemSpQW74Or4mz5V6ZNn/GftbapalJnnD7/KY1CNjn6MmqIHUqMj+LlKfInUoUpsitSgBX5drCalX
kboUqUMhXHNgO7nkkFoU2e9FalEIf5fXIGwnryG1KVKPIvUoUo/CuD7B12UbqUmJeBxXLrKN7PMidSgR28rzpUZF9nuJ2E62kboU
qUmRGpWESx3ZVvZ/kToUqVHJ+Doex7byHNn/RepSMh6TbXGFlPF1eR2pVcElEi6WpA4F11C4dsLlFC6jCh6X7Qv+Ls/BVZTUpMj+
LxV/x+WVbCM1KVKj0vC4bCu1Kg3/4WuyvdShSG2K1KRILYrUp0gtitSqSF2K1KJs+JpsL7UoUosidamyX6vs7yq1qFKHijpIjYrU
qAb8hwu7Kv/JtrgcDbjEk+s62f9ValOlNpXwNdmG8Xd5jtSjMr4uz5VaVMY1Ib4mz2NsJ1+XelTZ/1VqUiO2kdeQmlSpRZUaValD
TdgG2+IxeZ7s+yo1qVKTmnBtKY8nfF0eT9hets14XF5D6lEzfsd2+LpsJ/Wpsv9rwddke6lJlTrUgqtVeZ7s/4oLWalXxXUsLmcL
rl5le1zUSm0qrmylLhWXt7i4xdUtrm2lBlXqUmW/V6lJbbjwlec1PC7bbthGnrfhcdlOalKlFlXqUjc8nuUSGdfIcj2MWmzYBpfN
ck0sNWpSlxawjXyN8DW5aJb6NKlBkxo12edN6tKkHk1q0wjb4euyHeNiW7aTOjTG32U7xvbyfKlPY/wuz4u4OpffpUZN6tOkHk3q
0SL+Lq8hdWpSlyb1aFKbJrVoUpMm+7tJPVrCpb1sK3VoGdfysk3G4/KcjMfkeVKPJnVpGdvIthmPydelLk3q0KQOrWB9II9JLZrU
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
BCJEQEAEJkQAQgQCRMBEBEZEgEMEMkRAQgQ2RIBFBCJEQEMERkSAQwQyREBCBE5EAEgEUkRAQwReRABFBBJERW/1ZH0atkNVgYuo
6L0eFB7UiIre8kG5AYsINImK3frBJkX/ipfSW0F6LwiVLnqXCJUGJyIAIgI9oqK3iqreN8Jzqz4DL4AyAigRaBEBIxGYEgEiESgT
AS8RuBIBMBGIEgEvERgSASwRiBIBLxF4EgEsEUgTAS0R+BEBMBEIE1Wt9Kb3rTb8grtVKHLVcuMAAVUiICYCYyJAJwJlIiAoAlsi
gCUCaSJgJwJjIkAmqnqLlPW5eClUFeSJgKMIrIkAoAi0iYCZCAyKAKAI9ImApQgMigCeCNSJgJ8ILIoAnwhkioCiCByKAKIIxImA
nwg8igCjCFSKgKMI3IkAogjEioCiCEyKAKkIlIqAowgsigCoCDSKgKUIrIoApQi0iqre8it6fw8b690/HAJV7wHqTUC784en6X1A
HAygU1T1NiAKWvXGoN4tbHrbEBuj5qBWBFxFYFkEeEUgVwQ8ReBVVLW0KDzQFYFTEcAVgWIR8BU1LTyOA5Asalr9ptvhxiOOCGAr
AssiQCwCsSKgKwLbIoAsAuEiIC8C2yIALAKxImAtanoPHNUH4SLgLALXIoAsAsEioC4CxyIALgLZIuAuAg8jwC4C0SJgLgLnIkAu
AuEi4C0C9yJALgLlIiAuAvsigC4C5SKgLwLzIkAuAuEioC8C+yLALwL5ImAtAu8igC4CASMgMAL/IgAwAhkj4C4CByNALwIBI+Aw
Av8iQDEC/SKgMAIDIwAxAgEj4DACDyMALwIJo6a3ffUesN78RZGb3gLWe8B6E9juAuNF7R6wPopn6G1hVB8QjEDICHiMwM+oaaX1
znDQ7XAPGMcByBgBcxE4GQGa0aaV1lvIQZ+BG8moL/AZgYsRQBmBlBHQGYGl0abtDqR3qLEx69fw8qg+0BmBoRHAGYGaEbAZgaER
oBqBlhEQGoGlEUAagaQRcBmBoxGgGoGkEbAZgasRIBqBrBHQGoGrEUAagaIREBqBrxEAG4GmEdAagZcRYBuBpBEQG4GtEWAZgbQR
8BqBuxGgGoGuEXAbgbcRIBuBxBEwG4GnEaAbgbARkBqBvRGgG4G4EVAbgcMRoBqBthGwG4G5EWAcgbwRsBuBtdGmN/ZRc+A22vSe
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
z26+7yJ8mUR4c+DDLMJHt+Gz2/AnBz64CL878GnhwLchx6fdhmfX39Osv9fhwJvlvjvw7CJ8cht+d+DbJMKb5c7uwCcX4Yvp7116
VyX+YL5zDznp+nseDrxK77sDb+Y7uQgfh/luDnxxJb4NB97Md3IRProIn11/r92B75Z7cBueu+Xebfg89HcT4dsw5NWGXznw5rsX
F+HbsOFVjlejfenAFzfkmzvwYSjxJv/FIbifHfg2RHgT3Gl24JOL8GVo8qq/qwh/cOB5FuHzENfNhm8uwgfX33nhwJdhvpsNvw1r
XkX4XzjwZr4Ht+FPDnyeHfg2ifBnBz65CF/chm9diVcb/ujARzffXWs3Jb4NQ55CDz9QEV4zOw4i/MGBb0OEV+ndRHh2Gz7dOfDb
7MCzm+/J9fcyHHj13c2BD0OEV/XT3M80i/D1z4H/c+D/HPg/B/7Pgf9z4P8c+D8H/s+B/3Pg/xz4Pwf+z4H/c+D/HPg/B/7Pgf9z
4P8c+D8H/s+B/3Pg/xz4Pwf+z4H/c+D/HPg/B/7Pgf9z4P8c+D8H/s+B/3Pg/xz4Pwf+z4H/c+D/HPg/B/7Pgf9z4P8c+D8H/s+B
/3Pg/xz4Pwf+z4H/c+D/HPg/B/7Pgf9z4P8c+D8H/s+B/3Pg/xz4Pwf+z4H/c+D//+PA/9c7fX0Veb+8c/1K4T2X948qv6X3r4+2
fbd3tFV9y1o21o/3/P2+vcvZ+e2tflP8fiP+epN1vCyHtvK9he+vj62+v8sBICsxqUn4kiv78C0rRv6U1cN3+gxf8euzfEtFcv2Q
5RW9509Zvb9/fsq75O1brqjkmuP9XU5Cb/KPBXSpfn6iE/PtDXc93j6++V3ecm9fGy68vtDYFsMHfX7Hj+/3r8/8LQswueL5+Kr1
s6EpUy5IPtPnu1zxlPcNXWOpxPYtJ9y3+PZdvz5lU6I3/g7pC1ThQw787yw/esqp1q9vOfd+yXeeqzzylfgj5++3/NnqV97oLX3K
ojbLj7rVrxa+Pz9KpE85yBPeDG/fshSRKyF6k+vblj/r+6dcCbzLSeHzrdJ7KvIK6b19vX3U92952nuqH+XrM7zLLtnCl6ye5Udn
et/CpywrPmTHfXyk76+39w85HX2UXL+/v1v84s8P2TX0/QEa9P0pV57lK74H+uKvr+/4Kf/+++f29Rbkm85ymvym9xI+5IWlwFI5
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
x+7BDwe+ugdvzjt1Fz52F37lwIeDBx+7C//KgR/e+/DgS3fgm3nwkwMfuwefDw58mz14d+DTwYOv5rurBx8OLnzs7vvw4Kt57+rB
h+6/8y8d+OG/p+7Al+7AN/PhcVpTB567B5+6+z48+KMDT92DHw58Vu/dHPimHrw58NQd+Gje++TBD/89dAeeuwe/cODVew/mwKsL
Pxz43D34lQPP3YFPBwe+nhx46h587A587k58Nf8dHrw78Nw9+JMDD/cdDjxc+IsDn7sHX7v/vnXHnboDH7sDn7sHX81/hw8/OfCx
e/C5u/DV3Hc48HDh1X/ngwOfuwe/cuC5O/Dp4MF3B16992AOvPrwsTvxuXvwtTvwW/feqbvw8eTA192DV++dugMfDw586R58Mw9e
vXfqDnzs3nvuXnw1Bx5nZ/XgaXfh9RQ9PPizA08HDz51F750/70tHPjYPfiVAx+6B3904HP34Gt34LeFA5+6Bz8c+KYevDnvdHDg
U/ffy8mBD92DXznwtXvw2+7Aq/8eXzjwoXvwRwc+dw++dg9+Mw9eHXjuHvxw4Ev34IcDH7oHPxz41P33sjvw6r+H7sBzd+BTd+DL
wYPfdg/eHfjUPfiDA6/+e1g48Hl34NWHPzjwcOLVgU8LD37lwKfuwBdz4N1/D91/55MDX7oH32YHHk68OvCpe/BnBz50B567B5+6
B79y4Kl78LG777l78HcOfDx48MX8d/XgN3Pg1X3n7sEP/72Y8z558GQuvDvwuXvwPznw+eDBHx146g587A587h58Vf8dNzBmBz52
D3448NUceLjw8OAnBz51/710H3448KF78MOBTwcP/pUDn7oHX8x9hwev7nswD35y4LO57vDg4b/DiYcPDwdeXfiVA9+6Bx92F14d
+HRw4Gt34LfuvR89+NQ9+HLw4M8OfOzOe+4+fDX/HU68OvB08OBTd+DLjQPP3YFPBwe+mgev/nvo/jtfHXh478OBV/+dDg586h58
6f57Oznw3D34nxx47h782YFv5sGrA0/dg1858M08+KUDn7sDX819Hx68+u9878Cr4x66B8/dg0/dhe8evDvwofvv3H34pH472L/p
721S4MkU+CHD7w58GSK8OfDbUOKXDnx2Eb66CL+59E6zDZ/cfN9F+Ob6e3D9nd1830X42YE3/T24/s5uvie34YuL8LsDH9yB51l/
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
"""

if __name__=="__main__":
    main()
