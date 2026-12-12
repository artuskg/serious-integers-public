"""Oriented Euler, Poisson and signed product-jet checks. No zero assumption on a or b."""
from math import comb
from fractions import Fraction as F
from functools import lru_cache
import json
from flint import arb as A,acb,arb_series as S,ctx
from ray_r4 import CACHE,ALL,ledger
from verify_r3 import sha,ck
from cusp_r5 import scales,traces
from brox_r7 import HERE
P=41959
CUT=2000000
N=15
def bound():
    # t-translate, R(t) <= B. Put z=(y/d)^2, u=(t/d)^2.
    # B*((1+z+u)^2-4zu) - (1+z+u)*(1+z) >= 0.
    def poly(t,B):
        # minimum over the whole real z, times 4(B-1), concave in u
        # The leading coefficient of the result is -8B-1.
        def coeff(u):
            return 4*(B-1)*(B*(1+u)**2-(1+u))-(2*(B-1)-(2*B+1)*u)**2
        # slope squared term 4B(B-1)-(2B+1)^2 = -8B-1
        ck(coeff(0)==0 and coeff(t*t)>0,'translate positivity')
        return str(coeff(t*t))
    tests=[poly(2,F(25,8)),poly(9,F(43))]
    ck(F(25,32)+F(43,200)<1,'global')
    # For a right leading location, 0<=x<=1/2 and y^2<=.16+3x-x^2.
    # Bound both reflected points together. Rational box majorant.
    def box(i):
        a=F(i,200);b=F(i+1,200);Y=F(4,25)+3*b-b*b
        total=0
        for lo,hi in [(F(3,2)-b,F(3,2)-a),(F(3,2)+a,F(3,2)+b)]:
            # P0 >= lo/(hi^2+Y), P_t <= hi*(hi^2+t^2+Y)/denominator.
            # For a sharper bound split into closed y cells.
            def price(j):
                v=F(j,100);w=F(j+1,100)
                def T(t):return hi/2*(1/(lo*lo+(t-w)**2)+1/(lo*lo+(t+v)**2))
                return lo/(hi*hi+w*w)-T(2)/4-T(9)/200
            total+=min(price(j) for j in range(120) if F(j,100)**2<=Y)
        return total if i else total/2
    vals=[box(i) for i in range(100)]
    ck(vals[0]>F(55,100) and min(vals[1:])>F(55,100),'leading price')
    return tests+[str(vals[0]),str(min(vals[1:]))]

@lru_cache(None)
def packet(c,k):
    a,b,t=traces(c)[1:]
    def single(v):
        m,x=A(2),v
        for i in range(1,k):m,x=x,v*x-m
        return x
    x,y,w=map(single,[a,b,t])
    # Independent symmetric-cube and symmetric-fifth derivations at the powered element.
    h=x**5-4*x**3+3*x
    g=h+x**3-2*x
    ck((2*h-g-w).contains(0) and (x**5-5*x**3+5*x-w).contains(0),'Adams')
    def integral(x):
        n=x.unique_fmpz();ck(n is not None,'trace');return int(n)
    return [integral(q) for q in (g,h,x+y,w,2*w)]
def poisson_and_jets():
    ctx.prec=300;ctx.cap=N+1;packet.cache_clear()
    f=CACHE/'primes.csv'
    if not f.exists():f=ledger()
    ck(sha(f)==ALL,'prime input')
    times=[0,2,9]
    G=[3*A(P).log()+5*(acb(A(3)/2,A(t)/2).digamma().real-A.pi().log()) for t in times]
    L=[[A(0) for _ in range(N+1)] for a in range(4)]
    seen=total=0
    def add(p,k,v):
        nonlocal total
        total+=1
        z=A(p).log(); d=z*k; w=A(1)/(k*p**(2*k))
        if v[0]:
            for j,t in enumerate(times):G[j]-=z*v[0]*(d*t).cos()/p**(2*k)
        # six, a+b, twice theta, scalar zeta
        for j in range(N+1):
            for i,r in enumerate([v[1],v[2],v[4],1]):
                if r:L[i][j]+=w*r
            w*=d/(j+1)
    with f.open('rb') as stream:
        for line in stream:
            p,c=map(int,line.split(b','))
            if p>CUT:break
            k=1;seen+=1
            while p**k<=CUT:
                add(p,k,packet(c,k));k+=1
    add(P,1,[-4,-2,0,0,0])
    ck((seen,total)==(148932,149235),'cut')
    tail=10*(A(CUT).log()+1)/CUT
    G=[v+A(0,tail) for v in G];price=G[0]-G[1]/4-G[2]/200
    ck(price<A('19.10') and G[2]>A('33.9418') and G[2]<A('33.9420'),'local price')
    center=F(2,3)-F(3,2)/(F(9,4)+4)/4-F(3,2)/(F(9,4)+81)/200
    ck(center>F(60,100) and F(191,10)-center<34*F(55,100),'block length')
    x=S([0,1]);v=3*x/2;w=-3*x/(1-x)
    L=list(map(S,L))
    m=(10*((2-x).zeta().log()-L[3])).exp()-1
    ck(all(m[j]>0 for j in range(N+1)),'majorant')
    out=[]
    for J in L[1:3]:
        T=((3-x)/2).gamma()**10*(L[0]+J).exp()
        # Signed binomial conversion of the entire input germ (bulk restored).
        b=T(w);u=T(v)
        row=[]
        for j in range(N+1):
            if j:
                U=sum((-1)**i*comb(j-1,i-1)*b[i] for i in range(1,j+1))/2**j
                ck((U-u[j]).contains(0),'signed')
            err=sum(abs(u[j-i])*m[i]*(A(3)/2)**i for i in range(j+1))
            row.append(scales(u[j]+A(0,err)))
        out.append(row)
    return {'poisson':[scales(q) for q in G+[price]],'joint':out,'terms':[seen,total],
            'tails':[scales(tail),scales(m[0])],'scale':10**18,'prime_sha':ALL}
def run():
    info=poisson_and_jets()
    info['boxes']=bound()
    return info
if __name__=='__main__':
    r=run();(HERE/'spectral_r7.json').write_text(json.dumps(r,separators=(',',':'))+'\n')
    print(r)
