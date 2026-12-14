"""Integrated rank profiles on graph-supported families of matrix units."""

from fractions import Fraction as F
from collections import Counter
from itertools import product
from random import Random
from math import isqrt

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


def points(G):
    dim=len(G)
    return [(s.bit_count(),sum(1 for row in G if row&s))
            for s in range(1<<width(G))]


def width(G):
    return max(x.bit_length() for x in G)


def graph(n,m):
    # All columns and rows are active.
    v=[rng.randrange(1,1<<n) for _ in range(m)]
    for j in range(n):
        v[rng.randrange(m)] |= 1<<j
    return tuple(v)


def hull(G):
    n=width(G)
    data=points(G)
    y=[min(b for a,b in data if a==i) for i in range(n+1)]
    a=b=0
    pieces=[]
    while a<n:
        lam,h=min((F(y[i]-b,i-a),-i) for i in range(a+1,n+1))
        h=-h
        pieces.append((h-a,y[h]-b))
        a,b=h,y[h]
    return pieces


def tensor(G,H):
    return tuple(sum(t<<(i*width(H)) for i in range(width(G)) if r>>i&1)
                 for r in G for t in H)


def digest(pieces):
    Z=Counter()
    for a,b in pieces:
        Z[F(b,a)]+=a
    return Z


def radical(pieces):
    C=Counter()
    for a,b in pieces:
        r=a*b
        k=max(j for j in range(1,isqrt(r)+1) if r%(j*j)==0)
        C[r//(k*k)]+=k
    return C


rng=Random(145)
trials=multi=0
for r,m,u,v in product(range(1,5),repeat=4):
    if r*u>10:
        continue
    for _ in range(4):
        G,H=graph(r,m),graph(u,v)
        J=tensor(G,H)
        A,B=hull(G),hull(H)
        M=[(a*c,b*d) for a,b in A for c,d in B]
        L=hull(J)
        check(digest(L)==digest(M))
        check(radical(L)==radical(M))
        trials+=1
        multi+=len(L)>1
        data=points(G)
        for s in [F(1,4),F(1,2),F(1),F(2),F(4)]:
            check(sum(min(a,s*b) for a,b in A)==min(r-j+s*d for j,d in data))
        U=G+tuple(b<<r for b in H)
        check(radical(hull(U))==radical(A+B))
check(multi>0)
print("tensor products",trials,"multiple slopes",multi)
# Same singleton ranks, different values. First tensor has constant slope.
for k in range(2,10):
    full=tuple((1<<(k+1))-1 for _ in range(k+1))
    split=((1<<k)-1,)+tuple(1<<k for _ in range(k))
    check(hull(full)==[(k+1,k+1)])
    check(hull(split)==[(k,1),(1,k)])
    kill(radical(hull(full))==radical(hull(split)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
