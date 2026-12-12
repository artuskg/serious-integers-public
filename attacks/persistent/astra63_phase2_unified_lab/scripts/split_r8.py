"""Complete split probes for the cofactor criterion, including beta=3/4."""
from fractions import Fraction as F
from math import gcd
from pathlib import Path
import json
from flint import arb as A,ctx
import sympy as s
from verify_r3 import sha,ck
from ray_r4 import ALL,CACHE,ledger
from rank_r8 import endpoints
ROOT=Path(__file__).resolve().parents[1]
def run():
    ctx.prec=260
    f=CACHE/'primes.csv'
    if not f.exists():f=ledger()
    ck(sha(f)==ALL,'prime input')
    split=[]
    with f.open('rb') as fp:
        for line in fp:
            p,c=map(int,line.split(b','))
            if c==2:
                split.append(p)
                if len(split)==8:break
    x,y,p=s.symbols('x y p')
    phi=lambda z:2*p*z-z*z-p
    ck(s.expand(phi(y)-phi(x)-(y-x)*(2*p-x-y))==0,'split factor')
    # At rho=3/4 compare the rotated split and trace-zero polynomials
    # in x=p^(1/4). Squared inertia sends x to -x.
    rem=[]
    for q in split:
        d=x**4-q
        tr=s.rem(phi(x**3).subs(p,q)-phi(-x**3).subs(p,q),d,x)
        ck(tr==4*q*x**3 and s.rem(x**6-(-x)**6,d,x)==0,'fourth roots')
        rem.append([q,int(tr.coeff(x,3))])
    cycl=[]
    for n in range(3,41):
        # tau: j -> j+1 and complex conjugation j -> -j on n-th roots.
        nontrivial=[m for m in range(1,n) if n<2*m<2*n and gcd(m,n)==1]
        ck(all((2*m)%n for m in nontrivial),'inertia')
        cycl.append([n,len(nontrivial),sum((2*m)%n for m in nontrivial)])
    cuts=[]
    for _,a,_ in endpoints()[0]:
        t=(5*10**24-a[1])//6
        ck(6*t<=5*10**24-a[1]<=5*10**24-a[0]<=6*(t+1),'endpoints')
        cuts.append([t,t+1])
    alpha=F(67701,100000);beta=F(7205,10000);d=1-beta
    eps=F(1,200000);u=1-eps/2
    price=[1+alpha-max(6*d,3*d+F(1,2)),1+alpha-eps-6*d,
           2*u-1-3*(1-alpha),eps+u-1]
    ck(min(price)>0 and alpha*10**24<endpoints()[0][0][1][0],'strict choices')
    # All signed spin orders in a box with H absent, including B-compensation.
    cone=[]
    for k in range(1,7):
        for g in range(k,7):
            for b in range(k,7):
                cone.append([k,g,b,g-k,g+b,b-k,-2*k])
    return dict(split=rem,cycl=cycl,thresholds=cuts,margins=list(map(str,price)),cone=cone)
if __name__=='__main__':
    v=run();(ROOT/'split_r8.json').write_text(json.dumps(v,separators=(',',':'))+'\n')
    print(v['split'],v['thresholds'],v['margins'],len(v['cone']))
