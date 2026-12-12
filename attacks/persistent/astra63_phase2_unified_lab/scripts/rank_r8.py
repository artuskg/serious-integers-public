"""Confluent cofactor interpolation and an actual CRT Euler norm."""
import json
from pathlib import Path
from math import comb, gcd
from fractions import Fraction as F
from sympy import primerange,primitive_root
from flint import arb as A,ctx
from verify_r3 import ck
from ray_r4 import CACHE,ALL,ledger
from verify_r3 import sha
ROOT=Path(__file__).resolve().parents[1]

def rank(data,p):
    rows=[list(t) for t in data]
    n=len(rows);k=0
    for j in range(len(rows[0])):
        i=next((i for i in range(k,n) if rows[i][j]%p),n)
        if i==n:continue
        rows[k],rows[i]=rows[i],rows[k]
        a=pow(rows[k][j],-1,p)
        for i in range(k+1,n):
            b=rows[i][j]*a%p
            rows[i][j:]=[(x-b*y)%p for x,y in zip(rows[i][j:],rows[k][j:])]
        k+=1
    return k
def rank_data():
    q=83;r=41;g=int(primitive_root(q))
    idx={pow(g,i,q):i for i in range(q-1)}
    ps=list(primerange(2,q))
    logs=[idx[int(p)] for p in ps]
    hist=[sum(t%2==i for t in logs) for i in (0,1)]
    m=min(hist)
    # Each group uses m distinct r frequencies. Their projections are disjoint.
    supp=[(i+j*m,j) for j in range(2) for i in range(m)]
    def plain(ts,S):
        return rank([[pow(g,2*e*t+41*d*t,q) for e,d in S] for t in ts],q)
    def conf(ts):
        return rank([[comb(t%r,i)*(-1)**(t*d) for d in range(2) for i in range(m)] for t in ts],r)
    ks=[plain(logs,supp),conf(logs)]
    ck(2*m<=r and ks==[2*m,2*m],'ordinary and confluent')
    top=[t for t in range(82) if t%r!=0]
    full=[(i,0) for i in range(r)]
    masks=[plain(top,full[:-1]),plain(top,full),plain(top+[0],full)]
    ck(masks==[40,40,41],'sharp')
    return dict(generator=g,primes=ps,logs=logs,hist=hist,support=[list(t) for t in supp],ranks=ks,masks=masks)
def norm():
    # At a trace-zero helper the two distinct norm summands can be tested
    # coefficientwise at n=m*l^k, in the free module of additive phases e_q(t).
    f=CACHE/'primes.csv'
    if not f.exists():f=ledger()
    ck(sha(f)==ALL,'ledger')
    with f.open('rb') as h:
        trace={int(row[0]):int(row[1]) for row in (next(h).split(b',') for i in range(15))}
    q=83
    rows=[]
    for l in (3,13,17,23):
        a=trace[l];ck(abs(a)<=2,'integral trace case')
        b=[1,a]
        for i in range(2,9):b.append(a*b[-1]-b[-2])
        gen=int(primitive_root(l))
        ids=[pow(gen,i,l) for i in range(l-1)]
        ck(sorted(ids)==list(range(1,l)),'cyclic kernel')
        z=[(i-1)%(l-1)-i for i in range(l-1)]
        ck(z==[l-2]+[-1]*(l-2),'derivative')
        checks=0;bad=0
        for u in range(1,q):
            lifts=[u+j*q for j in range(l)]
            lost=[t for t in lifts if t%l==0]
            ck(len(lost)==1 and lost[0]//l==u*pow(l,-1,q)%q,'excluded cell')
            for m in (1,2,5,7):
                ck(gcd(m,l*q)==1,'base')
                for k in range(9):
                    n=m*l**k
                    # Coefficients at n^-s after removing (l*q)^(2s-1).
                    # Represent each q-th root by its own formal label.
                    c=u*n*pow(l,-1,q)%q
                    left=(l*int(k>0)-1)*b[k]
                    right=-b[k]+(l*a*b[k-1] if k else 0)-(l*b[k-2] if k>1 else 0)
                    ck(left==right and n*(lost[0]//l)%q==c,'norm')
                    if k:ck(u*(n//l)%q==c,'trace phase')
                    if k>1:ck(l*u*(n//l**2)%q==c,'determinant phase')
                    bad+=int(k>1 and b[k-2]!=0)
                    checks+=1
        rows.append([l,a,gen,b,checks,bad])
    return rows
def endpoints():
    ctx.prec=260
    def enclosure(x):
        i=int((x*10**24).floor().unique_fmpz())
        return [i,i+1]
    def B(x):return x*(A(4)/3).log()-(1-x)*(1-x).log()-x*x.log()
    f=A(565)/1000
    C=A(928556324390071)/7687008000000000+A(14)/13*((12-13*f)*5/21).log()-B(A(4)/7)+B(f)
    out=[]
    for c in (A(23904)/100000,C):
        a=3-A(12)/5*((c-A(1)/2)/8).exp()
        out.append([enclosure(c) if out else [23904*10**19]*2,enclosure(a),enclosure((9-a)/10)])
    ck(out[1][2][1]<out[0][2][0],'endpoints')
    # A peak-worked example with beta strictly inside R9's remaining strip.
    d=F(19,100);a=F(677,1000);eps=F(1,100);x=F(999,1000)
    v=[2*x-1-3*(1-a),x-1+eps,1+a-eps-max(6*d,F(1,2)+3*d),
       10*d-1-a,a-2*F(1,3)]
    ck(min(v)>0,'margins')
    return out,list(map(str,v))
def run():
    e,u=endpoints()
    return dict(rank=rank_data(),local=norm(),cut=e,margins=u)
if __name__=='__main__':
    o=run()
    (ROOT/'rank_r8.json').write_text(json.dumps(o,indent=1)+'\n')
    print(o)
