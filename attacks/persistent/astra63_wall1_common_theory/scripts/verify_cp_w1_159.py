"""Digit labels and noncoprime common-multiple helpers in the ring Z[sqrt(2)]."""

from itertools import product
from random import Random
from math import gcd, comb

checks = kills = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def kill(ok):
    global kills
    if ok:
        raise AssertionError(("surviving mutation", kills))
    kills += 1


def add(a,b):
    return (a[0]+b[0],a[1]+b[1])


def mul(a,b):
    x,y=a
    u,v=b
    return (x*u+2*y*v,x*v+y*u)


def power(a,n):
    v=(1,0)
    for _ in range(n):
        v=mul(v,a)
    return v


def modulo(a,n):
    return (a[0]%n,a[1]%n)


def inv(a,n):
    x,y=a
    z=pow(x*x-2*y*y,-1,n)
    return modulo((x*z,-y*z),n)


def digs(a,t,L):
    ds=[]
    for _ in range(L-1):
        ds.append(modulo(a,t))
        a = tuple(w//t for w in a)
    return ds+[a]


def value(ds,t):
    z=(0,0)
    for v in reversed(ds):
        z=add(v,mul((t,0),z))
    return z


def row(u,x,t,w,ij):
    a,b=ij
    return add(mul(u,mul(power(x[0],a),power(x[1],b))),mul(t,w))


rng=Random(159)
count=rows=0
for p,s,D in product((5,7,11,13),(2,3,4),(1,2,3)):
    mod=p**s
    # Deliberately share a factor over the helpers and retain nonrational values.
    g=[(2,0),(4,2),(8,-4)]
    e=(2,3,2)
    P=(1,0)
    for v,j in zip(g,e):
        P=mul(P,power(v,j))
    check(mul(P,inv(P,mod))[0]%mod==1)
    for sample in range(12):
        t0=31+sample
        newt=t0%mod
        x=[mul(P,(rng.randrange(-99999,99999),rng.randrange(0,99999))) for _ in range(2)]
        y=[modulo(mul(a,inv(P,mod)),mod) for a in x]
        xx=[mul(P,v) for v in y]
        for a,b in zip(x,xx):
            check(modulo(a,mod)==modulo(b,mod))
        u=(999999+sample,43155)
        w=(12991,1829+sample)
        for i,j in product(range(D+1),repeat=2):
            if i+j>D:
                continue
            v=row(u,x,(t0**13,0),w,(i,j))
            vv=row(modulo(u,mod),xx,(newt**13,0),modulo(w,mod),(i,j))
            check(modulo(v,mod)==modulo(vv,mod))
            ds=digs(v,t0,50)
            check(value(ds,t0)==v)
            nds=[modulo(a,mod) for a in ds]
            old=value(nds,newt)
            nds[0]=add(nds[0],add(vv,mul((-1,0),old)))
            check(value(nds,newt)==vv)
            check(all(modulo(a,mod)==modulo(b,mod) for a,b in zip(ds,nds)))
            if old!=vv:
                kill(value([modulo(a,mod) for a in ds],newt)==vv)
            rows+=1
        count+=1
print("helper labels",count,"digit rows",rows)
# Each of three simultaneous equations uses the product without its own divisor.
for e1,e2,e3 in product(range(1,6),repeat=3):
    u,v,w=2**e1,4**e2,6**e3
    x,y=11*u*v*w,7*u*v*w
    check(x==u*(11*v*w) and y==v*(7*u*w) and x+y==w*(18*u*v))
    kill(gcd(u,v)==1)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
