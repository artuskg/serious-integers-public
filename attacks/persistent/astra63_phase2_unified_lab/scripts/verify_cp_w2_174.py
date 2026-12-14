"""Exact cyclic model of the full projection, singular roots and lifted rational branches."""
from math import gcd,prod,isqrt
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def divs(n):
    return [d for d in range(1,n+1) if n%d==0]


@lru_cache(None)
def cyclo(n):
    a=[-1]+[0]*(n-1)+[1]
    for d in divs(n)[:-1]:
        f=cyclo(d)
        t=[0]*(len(a)-len(f)+1)
        for j in reversed(range(len(t))):
            t[j]=a[j+len(f)-1]
            for i,c in enumerate(f):
                a[j+i]-=t[j]*c
        check(not any(a),'cyclotomic division')
        a=t
    return tuple(a)


P=900
Q=1762
weights={1:2,2:-1,3:-1,5:-1,6:1}


def reduce_ring(a):
    f=cyclo(P)
    x=[a[i] for i in range(P)]
    nz=[(i,v) for i,v in enumerate(f) if v]
    for j in reversed(range(P-len(f)+1)):
        c=x[j+len(f)-1]
        if c:
            for i,v in nz:
                x[i+j]-=v*c
    return tuple(x[:len(f)-1])


@lru_cache(None)
def mf(n):
    return [(p,max(v for v in divs(n) if all(v%d for d in (2,3,5) if d!=p)))
            for p in (2,3,5) if n%p==0]


@lru_cache(None)
def counts(n):
    rows=[0]*n
    for j in range(n): rows[j*j%n]+=1
    return rows


def kernel(m,D,k):
    return prod((w-w//p)*(counts(w)[D%w]-counts(w//p)[D%(w//p)])+int(w==p and k%p!=0)
                for p,w in mf(m))


def phi(n):
    return sum(gcd(j,n)==1 for j in range(n))


@lru_cache(None)
def grid(r):
    out={}
    for q in (1,2,3):
        g=gcd(r*r,q)
        for a in range(q):
            if gcd(a,q)>1: continue
            for shift in range(-g*g-1,g*g+2):
                u=(a*P//q+shift)%P
                check(u not in out,'separate centers')
                out[u]=(g*g+2-abs(shift),int(shift!=0),q)
    return out


def verify():
    check(len(cyclo(P))==phi(P)+1,'cyclotomic degree')
    seen=set()
    for m,n,k,G in product((3,5,9,15,45),(1,7,13),(0,1,3,5),(-4,4)):
        D0=Q*Q*k*k-G*n
        direct=Counter()
        origin=Counter()
        positive=Counter()
        low=Counter()
        center=Counter()
        offset=Counter()
        for r,weight in weights.items():
            r2=r*r
            for D in range(-P//2,P//2):
                if D%r2: continue
                h=weight*kernel(m,D,k)
                target=origin if D==0 else positive if D>0 and isqrt(D)**2==D else low
                if target is low and (D-D0)%P==0:
                    direct[0]+=P*h
                for u,(w,displaced,q) in grid(r).items():
                    target[u*(D0-D)%P]+=w*h
            for e in divs(m):
                t=m//e
                if gcd(e,t*k)>1 or any(w>p for p,w in mf(e)):
                    continue
                d=gcd(t,r2)
                c=isqrt(d)
                if c*c!=d: continue
                l=t//d
                gain=prod(p-1 if l%p else p for p,w in mf(c))
                check(P%(r2*l)==0 and prod(p for p,w in mf(c))==c,'common period')
                for j in range(r2*l):
                    if gcd(j,l)>1: continue
                    u=j*(P//(r2*l))
                    if u not in grid(r): continue
                    w,displaced,q=grid(r)[u]
                    check(displaced or l==q//gcd(q,r2),'center condition')
                    out=offset if displaced else center
                    for s in range(l):
                        out[(u*D0-j*s*s*(P//l))%P]+=weight*phi(t)*gain*w*(P//(r2*l))
        check(not any(reduce_ring(origin)),'balanced origin')
        full=Counter(center)
        full.update(offset)
        full.subtract(positive)
        check(reduce_ring(full)==reduce_ring(low),'literal roots versus lifted complete modes')
        for name,v in [('positive',positive),('center',center),('offset',offset),('low',low),('direct',direct)]:
            if any(reduce_ring(v)): seen.add(name)
    check(len(seen)==5,('nontrivial branches',seen))

# Controls

def mutations(entry, changes):
    source = Path(__file__).read_text().split('\n# Controls\n', 1)[0]
    for label, old, new in changes:
        if old == new or source.count(old) != 1:
            raise RuntimeError(('mutation anchor', label, source.count(old)))
        scope = {'__name__': 'altered'}
        exec(compile(source.replace(old, new), label, 'exec'), scope)
        try:
            scope[entry]()
        except AssertionError as error:
            print('Detected', label, 'by', error.args[0])
        else:
            raise RuntimeError(('undetected mutation', label))

if __name__ == "__main__":
    verify()
    mutations("verify", [
        ("miss terminal drop", "counts(w)[D%w]-counts(w//p)[D%(w//p)]", "max(0,counts(w)[D%w]-counts(w//p)[D%(w//p)])"),
        ("unbalance origin", "6:1", "6:2"),
        ("wrong primitive range", "if gcd(j,l)>1: continue", "if gcd(j,r2*l)>1: continue"),
        ("miss unit correction", "if gcd(e,t*k)>1", "if e!=1 or gcd(e,t*k)>1"),
        ("wrong exponential", "u*D0-j*s*s", "u*D0+j*s*s"),
        ("drop positives", "full.subtract(positive)", "full.subtract({})"),
    ])
    print("PASS CP-W2-174 finite controls")
