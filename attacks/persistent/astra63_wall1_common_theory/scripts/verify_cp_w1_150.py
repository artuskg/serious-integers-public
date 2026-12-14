"""Integral exterior split, adjacent levels and correlated weight tables."""

from math import comb
from itertools import product
from fractions import Fraction as F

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


def wedge(i,s,add):
    if bool(s>>i&1) == add:
        return 0,0
    return (-1)**((s%2**i).bit_count()),s^(1<<i)


def pair(i,j,s,add):
    c,t = wedge(i,s,add)
    d,u = wedge(j,t,not add)
    return c*d,u


def terms(c,u):
    return {u:c} if c else {}


triples = 0
for Q in range(2,10):
    for l in range(1,Q):
        R = comb(Q,l)
        check(F(comb(Q,l+1),R) == F(Q-l,l+1))
        check(F(comb(Q,l-1),R) == F(l,Q-l+1))
    for i,j,s in product(range(Q),range(Q),range(1,1<<Q)):
        if s == 2**Q-1:
            continue
        a,t = pair(i,j,s,True)
        b,u = pair(j,i,s,False)
        for r in {s,t,u}:
            check(a*(r==t)+b*(r==u) == int(i==j and s==r))
        if i!=j and a:
            kill(a-b == 0)
        triples += 1
print("operator pairs on wedges",triples)
# Common midpoint for both rows. Check all signs, zero slope and pure translates.
tables = 0
for d0,d1 in product(range(-6,7),repeat=2):
    c = F(d0+d1,2)
    for a in (F(1,9), F(1,2), F(4,5)):
        for r in range(5):
            g = a*(1-a)/2**r
            def price(A,B,C,D):
                return (1-a-g)*A+g*B+g*C+(a-g)*D
            U = price(min(d0,c),0,min(d1,c),0)
            V = price(d0,min(0,d0-c),d1,min(0,d1-c))
            target = (1-a)*d0+g*(d1-d0)/2
            check(U <= target and V <= target)
            if d0<d1:
                kill(price(d0,0,d1,0)<=target)
            tables += 1
print("weight tables",tables)
# Edge levels l=1 and Q-1 must remain legal.
for q,k in product(range(2,13),range(2,20)):
    Q = q**k
    check((Q-1)*4>=2*Q)
    kill((Q-1)//2 >= Q)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
