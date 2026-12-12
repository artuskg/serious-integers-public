#!/usr/bin/env python3
"""Enclosures of actual split coefficients, not a time window. python-flint 0.9.0."""
import subprocess
from math import factorial,comb,isqrt
from flint import arb as A,arb_series as S,ctx
from verify_r3 import ROOT,dump,ck,sha
from ray_r4 import ledger,ALL,CUT as X
C=ROOT/'r5partial';C.mkdir(exist_ok=True)
DIG='9fb21f9023f846c1e8e73bb04f6b7568668c6d16d11b5a39aeb469bcf83a3ed8'
N=14;DEG=46;MARK=[33554593,67109131]

def moments(rebuild=False):
    src=ROOT/'scripts/euler_r5.cc';f=ROOT/'r4partial/primes.csv';out=C/'primebins.txt'
    if not f.exists():f=ledger()
    ck(sha(f)==ALL and sha(src)=='9610b5ac5a55d0e959f52e7c0c2686dc9efad2b10ab0371d338ed3efe615be24','Euler input')
    if not out.exists() or rebuild:
        exe=C/'euler';subprocess.run(['g++','-O3',str(src),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        with f.open('rb') as inp,out.open('wb') as dest:subprocess.run([str(exe)],stdin=inp,stdout=dest,check=True)
    ck(sha(out)==DIG,'bin seal')
    small={};marks={};tot=0
    with f.open('rb') as fd:
        for line in fd:
            p,t=map(int,line.split(b','));tot+=1
            if p*p<=X:small[p]=t
            if p>=1<<25 and t==3:marks.setdefault(p.bit_length()-1,p)
    ck(tot==4998469 and list(marks.values())==MARK,'marks')
    return out,small

def traces(c):
    t=2*c if abs(c)<=2 else (1 if c>0 else -1);v=0 if abs(c)<=2 else (t if abs(c)==3 else -t)
    return [A(1),(t+v*A(5).sqrt())/2,(t-v*A(5).sqrt())/2,A(c if abs(c)<=2 else -2*t)]

def logjets(f,small):
    # variable x = 2-s. Use moments through degree 45 in (p-h)/h.
    x=S([0,1]);J=[S([0]) for _ in range(4)];err=A(0);last=1;total=0
    for row in f.read_text().splitlines():
        lo,hi,h,*v=map(int,row.split());ck(last+1==lo and 16*max(h-lo,hi-h)<=h and len(v)==4*DEG,'cells');last=hi;total+=v[0]
        Y=((x-2)*A(h).log()).exp();u=[S([0]) for _ in J]
        for l in range(DEG):
            for i in range(4):u[i]+=Y*v[4*l+i]
            Y*= (x-2-l)/((l+1)*h)
        J[0]+=u[0];J[1]+=(u[1]+A(5).sqrt()*u[2])/2;J[2]+=(u[1]-A(5).sqrt()*u[2])/2;J[3]+=u[3]
        # On |x|=1/2, |z|=1/2: |h^(-2+x) (1+z)^(-2+x)| <= 16/h^(3/2).
        err+=A(40)*v[0]/(h*A(h).sqrt())/8**DEG*8/7
    ck(total==4998469 and last==X and err< A('1e-38'),'cell error')
    # Add ramified prime to log zeta only. Terms beyond X deliberately unknown.
    J[0]+=((x-2)*A(41959).log()).exp()
    for p,t in small.items():
        l=A(p).log();r=p*p;a=2;V=traces(t);P=[A(2)]*4;Q=V[:]
        while r<=X:
            H=((x-2)*l*a).exp()/a
            P,Q=Q,[A(1)]+[V[i]*Q[i]-P[i] for i in range(1,4)]
            for i in range(4):J[i]+=H*Q[i]
            a+=1;r*=p
    J=[z+S([A(0,err*2**j) for j in range(N+1)]) for z in J]
    tail=2*((2-x).zeta().log()-J[0]);L=A(X).log()
    # Every nonconstant Euler-expansion product of omitted log terms is supported above X.
    major=(tail.exp()-1)*(-L*x).exp()
    ck(all(major[j]>0 for j in range(N+1)) and major[0]<A('2e-9'),'translated zeta tail')
    return J,major

def bulk(small):
    # Integrate x=-log(pi*y) on [-4,0] for every Taylor jet in 2-s.
    a={1:[A(1)]*3}
    for n in range(2,81):
        p=next(p for p in small if n%p==0);v=traces(small[p])[1:];q=n//p
        a[n]=[t*a[q][i]-(a[q//p][i] if q%p==0 else 0) for i,t in enumerate(v)]
    B=[[A(0)]*(N+1) for _ in range(3)];order=96;pi=A.pi()
    gl=[A.legendre_p_root(order,i,weight=True) for i in range(order)]
    for j in range(-4,0):
        h=A(j)+A('0.5');d=(-h-1).exp();q=(-d).exp()
        bound=8*(-3*(h-1)).exp()*(pi/(2*d)).sqrt()*q*(1+q)/(1-q)**3*(abs(h)+1).exp()
        ck(bound*4/2**(2*order)<A('1e-46'),'quadrature bound')
        for v,w in gl:
            y=h+v/2;u=(-y).exp();base=[A(0)]*3
            for n in range(1,81):
                z=2*n*u
                if z>140:break
                k=z.bessel_k(0)*n
                for i in range(3):base[i]+=k*a[n][i]
            for i in range(3):
                t=2*w*u**3*base[i]
                for l in range(N+1):B[i][l]+=t;t*=y/(l+1)
    # Omitted nodes: u<=55; n>70/u, sum n^2 e^(-2nu) <= e^-140 sum_{k>=0}(81+k)^2 e^-2k.
    ck(16*55**4*10000*A(-140).exp()<A('1e-43'),'Bessel truncation')
    # u>=exp 4>54: K0(2nu)<=e^-2nu; sum n^2 e^-2nu <=2e^-2u, dx=du/u.
    ck(16*54**3*A(-108).exp()/(2-A(3)/54)<A('1e-39'),'infinite bulk')
    return [S([v+A(0,'1e-38') for v in z]) for z in B]

def scales(q,d=18):
    t=q*10**d
    return [int(t.lower().floor().unique_fmpz()),int(t.upper().ceil().unique_fmpz())]

def sweep(J,major,B):
    x=S([0,1]);z=x;w=-3*z/(1-z);L=A(X).log();gamma=((3-x)/2).gamma()**2
    # C(2-x): b = x=-3z/(1-z); u = x=(3/2)z.
    out=[]
    for i in range(3):
        U=gamma*J[i+1].exp();F=U-B[i];chan={}
        for name,xi in [('b',w),('u',3*z/2)]:
            Q=F(xi);T=(U*(x*L).exp())(xi);R=[T]
            for l in range(N):R.append(R[-1]*xi)
            E=[sum(major[k]*abs(R[k][l]) for k in range(l+1)) for l in range(N+1)]
            chan[name]=[scales(Q[l]+A(0,E[l])) for l in range(N+1)]
            chan[name+'_center']=[scales(Q[l]) for l in range(N+1)]
            if name=='b':
                for n in range(1,N+1):
                    r=sum((-1)**j*comb(n-1,j-1)*Q[j] for j in range(1,n+1))/2**n
                    ck((r-F[n]*(A(3)/2)**n).contains(0),'binomial')
        print('split',i,'b',chan['b'][:10],'u',chan['u'][:10],flush=True);out.append(chan)
    return out

def solve(rebuild=False):
    from thin_r5 import diff
    ctx.prec=320;ctx.cap=N+1
    inp,small=moments(rebuild);J,M=logjets(inp,small);print('residual',M[0],M[N],flush=True)
    B=bulk(small);print('bulk constants',[u[0] for u in B],flush=True)
    return {'scale':10**18,'cut':X,'bins':DIG,'marks':MARK,'major_e40':[scales(M[j],40) for j in range(N+1)],'series':sweep(J,M,B),'thin':diff(J,M)}
if __name__=='__main__':dump('r5partial/cusp.json',solve())
