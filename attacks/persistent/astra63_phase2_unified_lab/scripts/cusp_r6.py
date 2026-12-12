"""Certified split and polynomially filtered signed-binomial series at 41959."""
from math import comb
from flint import arb as A,arb_series as S,ctx
import subprocess,shutil
import cusp_r5 as prev
from verify_r3 import ROOT,ck,sha,dump
from ledger_r6 import C,paths,seal,charts
N=24
DEG=46
X=1206000000
FILTERS=(0,2,4,6,8)

def build(cut):
    src=ROOT/'scripts/euler_r6.cc';exe=C/'moments';tmp=C/('cells%d.partial'%cut)
    subprocess.run(['g++','-std=c++17','-O3',str(src),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
    with tmp.open('wb') as w,subprocess.Popen([str(exe),str(cut)],stdin=subprocess.PIPE,stdout=w,stderr=subprocess.PIPE) as proc:
        for f in paths(cut):
            with f.open('rb') as v:shutil.copyfileobj(v,proc.stdin)
        proc.stdin.close();ck(proc.wait()==0,'enumeration');count=int(proc.stderr.read())
    record=seal(cut);ck(count==record[1],'prime count')
    dest=C/('cells%d.txt'%cut);tmp.replace(dest)
    return record+[sha(dest),sha(src)]

def cells(cut,receipt,rebuild):
    if not all(x.exists() for x in paths(cut)):charts(cut)
    f=C/('cells%d.txt'%cut)
    if rebuild or not f.exists():
        rec=build(cut)
        if receipt:ck(rec==receipt,'recomputed prime moments')
    else:rec=seal(cut)+[sha(f),sha(ROOT/'scripts/euler_r6.cc')]
    if receipt:ck(rec==receipt,'ledger and cells')
    print('ledger',rec,flush=True)
    small={}
    with paths(cut)[0].open('rb') as handle:
        for line in handle:
            p,c=map(int,line.split(b','))
            if p*p>cut:break
            small[p]=c
    return f,rec,small

def logs(f,rec,small):
    cut,count=rec[:2]
    x=S([0,1]);J=[S([0]) for _ in range(4)];err=A(0);last=1;total=0
    for line in f.read_text().splitlines():
        lo,hi,h,*v=map(int,line.split())
        ck(lo==last+1 and h==(lo+hi)//2 and 16*max(h-lo,hi-h)<=h and len(v)==4*DEG and v[0]>=0,'cells')
        last=hi;total+=v[0]
        Y=((x-2)*A(h).log()).exp();u=[S([0]) for _ in J]
        for l in range(DEG):
            for i in range(4):u[i]+=Y*v[4*l+i]
            Y*= (x-2-l)/((l+1)*h)
        J[0]+=u[0];J[1]+=(u[1]+A(5).sqrt()*u[2])/2;J[2]+=(u[1]-A(5).sqrt()*u[2])/2;J[3]+=u[3]
        err+=A(40)*v[0]/(h*A(h).sqrt())/8**DEG*8/7
    ck(total==count and last==cut<41959**2 and err<A('1e-38'),'count or remainder')
    J[0]+=((x-2)*A(41959).log()).exp()
    for p,t in small.items():
        l=A(p).log();r=p*p;a=2;V=prev.traces(t);P=[A(2)]*4;Q=V[:]
        while r<=cut:
            H=((x-2)*l*a).exp()/a
            P,Q=Q,[A(1)]+[V[i]*Q[i]-P[i] for i in range(1,4)]
            for i in range(4):J[i]+=H*Q[i]
            r*=p;a+=1
    J=[z+S([A(0,err*2**j) for j in range(N+1)]) for z in J]
    M=((2*((2-x).zeta().log()-J[0])).exp()-1)*(-A(cut).log()*x).exp()
    ck(all(M[j]>0 for j in range(N+1)) and M[0]<A('2e-9'),'majorant')
    return J,M

def compute(J,M,B,cut):
    x=S([0,1]);v=x*3/2;w=-3*x/(1-x);L=A(cut).log()
    out=[]
    for i in range(3):
        U=((3-x)/2).gamma()**2*J[i+1].exp();F=U-B[i];b=F(w);u=F(v)
        for n in range(1,N+1):
            ck((u[n]-sum((-1)**j*comb(n-1,j-1)*b[j] for j in range(1,n+1))/2**n).contains(0),'signed binomial')
        rows={}
        for h in FILTERS:
            pol=(1-2*x)**h;V=pol*u;T=pol*(U*(x*L).exp())(v)
            rows[str(h)]=[]
            for j in range(N+1):
                ck((V[j]-sum((-2)**k*comb(h,k)*u[j-k] for k in range(min(j,h)+1))).contains(0),'filter')
                E=sum(M[k]*abs(T[j-k])*(A(3)/2)**k for k in range(j+1))
                rows[str(h)].append(prev.scales(V[j]+A(0,E)))
        out.append(rows)
        print('signs',i,[''.join('+' if a>0 else '-' if b<0 else '?' for a,b in q) for q in rows.values()])
        print('raw',i,rows['0'][11:14])
    return out

def run(rec=None,rebuild=False,cut=X):
    ctx.cap=N+1;ctx.prec=400;prev.N=N
    f,proof,s=cells(cut,rec,rebuild);J,M=logs(f,proof,s)
    B=prev.bulk(s);rows=compute(J,M,B,cut)
    return {'ledger':proof,'order':N,'scale':10**18,'major_e40':[prev.scales(M[j],40) for j in range(N+1)],'series':rows}

if __name__=='__main__':
    import sys
    k=int(sys.argv[1]) if len(sys.argv)>1 else X
    dump(C/('cusp%d.json'%k),run(cut=k))
