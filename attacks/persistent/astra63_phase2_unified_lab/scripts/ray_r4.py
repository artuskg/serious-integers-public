#!/usr/bin/env python3
"""Regenerate oriented shards and signed jet moments, or reuse hash-checked intermediates."""
from verify_r3 import ck,ROOT,sha,load,cutoff,logs,Z as Z3,PRIME_SHA,poly
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import prod,comb
import subprocess,json

P=41959
CACHE=ROOT/'r4partial';CACHE.mkdir(exist_ok=True)
# GP determinant chart and segmentation of the Lane 2 grid checker (Round 5).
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
    out=CACHE/Path('classes_%d_%d.csv'%bounds)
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
ALL='c55beb3d7dd61b4af87ce0d5490b4a7827f1a1510139c1a92e8a3efae9278c15'
CENTRES='53221cad39a9011c760583708e47f05f6f33615e196c0110d55d44c3340a6202'
ENGINE='71a44c74bef845e22d87c7ed606f44e74a5056de95ed562d76598c4d0a2557ad'
CUTS=[2**i for i in range(23,27)]+[CUT]
Z=1<<192

def primecheck(data):
    ck(sha256(data).hexdigest()==ALL,'prime hash')
    ck(data.count(b'\n')==4998469 and data.splitlines()[-1].startswith(b'85999937,'),'size')
    ck(sha('spin_primes.json')==PRIME_SHA,'lift')
    prefix=[]
    for line in data.splitlines()[:82025]:
        p,c=map(int,line.split(b','));a=2*c if abs(c)<=2 else (1 if c>0 else -1)
        if p<=1<<20:prefix.append([p,a,0 if abs(c)<=2 else a if abs(c)==3 else -a])
    ck(prefix==[r for r in load('spin_primes.json') if r[0]!=P],'oriented overlap')

def ledger():
    early=[shard((3,41958)),shard((41960,2000000))];ext,h=collect(2);ck(h==EXT,'extended labels')
    data=b'2,4\n'+b''.join(z.read_bytes() for z in early)
    ck(data.count(b'\n')==148932 and data.endswith(ext[0].read_bytes()) and ext[0].read_bytes().count(b'\n')==714,'overlap')
    data+=b''.join(z.read_bytes() for z in ext[1:]);primecheck(data)
    out=CACHE/'primes.csv'
    if not out.exists():out.write_bytes(data)
    ck(out.read_bytes()==data,'inputs');return out

def centres(force=False):
    primes=ledger();src=ROOT/'scripts/ray_r4.cc';out=CACHE/'centres3.txt'
    ck(sha(src)==ENGINE,'engine')
    if force or not out.exists():
        binary=CACHE/'jet-run';subprocess.run(['g++','-O3','-std=c++17',str(src),'-lgmpxx','-lgmp','-o',str(binary)],check=True)
        stage=CACHE/'centres3-recheck.txt'
        with primes.open('rb') as f,stage.open('wb') as g:subprocess.run([str(binary)],stdin=f,stdout=g,check=True)
        ck(sha(stage)==CENTRES,'new moments')
        if not out.exists():stage.rename(out)
    ck(sha(out)==CENTRES,'moments')
    table={}
    for line in out.read_text().splitlines():
        c,n,j,k,N,x,y,d=map(int,line.split());ck((c,n,j,k) not in table and 0<=N<=c and d>=0,'bin');table[c,n,j,k]=[N,x,y,d]
    ck(len(table)==5*9*18*7,'rectangle');return table

def check_kernel():
    for a,n in [(3,66),(32768,7)]:ck(2*Z*a*a<(2*n+1)*a**(2*n+1)*(a*a-1),'series remainder')
    ck((27*66+7)*10+28<2**20 and logs(CUT)[1]<19*Z3,'log bound')
    ck(prod([3,5,7,11,13,17,19,23])>CUT,'factor count')
    ck([cutoff(n) for n in range(12,21)]==list(zip([6,7,7,8,8,8,8,9,9],[16,18,21,25,28,32,36,22,25])),'cutoffs')
    e=[1];coeff=[[F(1)]]
    for n in range(1,21):
        a=coeff[-1];b=coeff[-2] if n>1 else [];u=[F(0)]*(n+1)
        for j,c in enumerate(a):u[j+1]+=60*c;u[j]-=30*(n-1)*c
        for j,c in enumerate(b):u[j]-=9*(n-2)*c
        u=[c/(25*n) for c in u];p,q=poly(n);ck(u==[F(c,q) for c in p],'independent polynomial');coeff.append(u)
        e.append(2+((60*19+30*(n-1))*e[-1]+9*max(0,n-2)*(e[-2] if n>1 else 0)+60*2**20+1)//(25*n))
    ck(max(e)<10**26,'rounding');return max(e)

def add(*bins):return [sum(v) for v in zip(*bins)]
def dot(u,v):return u[1]*v[1]+u[2]*v[2]
def intervals(x,err,unit=Z*Z):
    lo=(x-err)*10**9//unit;hi=-((-(x+err)*10**9)//unit);ck(0<=hi-lo<=2,'outward');return [lo,hi]

def summary(z,E):
    # Any channel of any subset: error <=256*M*E; use measured integer centres.
    b=add(*z);N,x,y,D=b;R=256*CUT*E
    Q=2*256**2*CUT*E*(2*Z+E)
    L=sum(abs(a)+abs(b) for _,a,b,_ in z);J=2*L*R+2*R*R
    def cv(t):return intervals(t,12*J+2*Q)[0]
    def cross(u,v):return cv(2*dot(u,v))
    more=add(*z[2:]);a,b0=z[:2];odd,even=add(*z[::2]),add(*z[1::2])
    tri=[add(*z[j::3]) for j in range(3)]
    W=sum(dot(t,t) for t in tri);B=dot(b,b);A=dot(odd,even)
    return [N,cv(B-D),cv(D),cross(a,b0),cross(a,more),cross(b0,more),cv(2*A),cv(B-4*A),cv(W-D),cv(B-W),cv((3*W-B)//2)]

def rays(T):
    E=check_kernel();old=load('rays_r3.json');data={};overlap=0
    for n in range(12,21):
        layers={}
        for c in CUTS:
            bins=[]
            for f in range(-2,16):
                z=[T[c,n,f,j] for j in range(7)];v=summary(z,E);bins.append(v)
                if c==2**23 and n<=14 and f<8:
                    compare=old[str(n)]['layers']['23'];w=compare[{-2:'base',-1:'high'}.get(f,str(f))]
                    ck([v[0],v[1],v[2]]==[w[0],w[5][0],w[4][0]],'R3 check')
                    if f==-2:ck(v[3:6]==[x[0] for x in compare['between']],'R3 cofactor')
                    overlap+=1
                if f>=0:
                    t=0 if f<8 else 10
                    ck(v[0]<=bins[t+1][0] if t==0 else v[0]<=c,'support')
                ck(abs(v[8]+v[9]-v[1])<=1 and abs((2*v[10]+v[1]+v[2])-3*(v[8]+v[2]))<=4,'DFT')
            layers[str(c)]=bins
        data[str(n)]=layers
    ck(overlap==30,'overlap count');print('86M signed prefixes',len(T),'bins; R3 overlaps',overlap,'unit error <=',E,flush=True)
    return data
if __name__=='__main__':
    data=rays(centres());(CACHE/'rays_r4.json').write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
