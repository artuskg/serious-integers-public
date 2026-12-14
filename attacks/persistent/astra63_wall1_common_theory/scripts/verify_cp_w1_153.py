"""Exact tests of simultaneous alternative recovery, probe norms, and one-block extraction."""

from itertools import product
from random import Random
from math import lcm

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


rng = Random(153)
def mat(n,m,q):
    return [[rng.randrange(q) for j in range(m)] for i in range(n)]


def mm(A,B,q):
    return [[sum(a*b for a,b in zip(u,v))%q for v in zip(*B)] for u in A]


def sub(A,B,q):
    return [[(a-b)%q for a,b in zip(u,v)] for u,v in zip(A,B)]


def add(A,B,q):
    return [[(a+b)%q for a,b in zip(u,v)] for u,v in zip(A,B)]


def mul(A,B):
    return [[a*b for a in x for b in y] for x in A for y in B]


reps = 0
for p,n,d,h in product([2,3,5,7],[2,3,4],[1,2,3],[1,3,5]):
    q = p**n
    S = mat(d+1,d,q)
    R = mat(2,2,q)
    # Each target difference has two summands. The second multiplier corrects the first.
    for tag in range(h):
        V = mat(d+1,d,q)
        D = sub(S,V,q)
        F = mat(d+1,d,q)
        B = mat(d,d,q)
        E = sub(D,mm(F,B,q),q)
        R1 = add(R,[[0,0],[0,0]],q)
        R1[0][0]+=q
        R2 = [r[:] for r in R]
        R2[1][1]+=2*q
        full = add(mul(R1,mm(F,B,q)),mul(R2,E),q)
        goal = [[v%q for v in row] for row in mul(R,D)]
        check(full==goal)
        if any(k%q for row in mul(R,E) for k in row):
            kill([[k%q for k in row] for row in mul(R1,mm(F,B,q))]==goal)
        reps+=1
print("simultaneous blocks",reps)
tags=0
for m in range(1,7):
    for a in (2,3):
        projected = []
        for w in product((0,1,2,3),repeat=m):
            if w.count(a)==1 and w.count(2)+w.count(3)==1:
                i=w.index(a)
                projected.append((i,w[:i]+(0,)+w[i+1:]))
        check(len(set(projected))==m*2**(m-1))
        kill(len(set(projected))==m*2**m)
        tags+=len(projected)
print("distinguished words",tags)
# The same minimizing probe need not work at every place, even with overlapping rows.
for l in range(2,30):
    S,T,V = (l,0),(l+1,0),(1,0)
    check(min(max(map(abs,A)) for A in (S,T,V))==1)
    check(lcm(*(A[0] for A in (S,T,V))) == l*(l+1))
    kill(lcm(*(A[0] for A in (S,T,V))) == max(A[0] for A in (S,T,V)))
# Exponential charge at X>=100 in base two, a conservative direct bound.
for x in range(100,1001,10):
    check(2**(101*x)*48*(1+490*x)<2**(490*x))
    check(2**(100*x+1)*16<2**(149*x))
    check(20*x*2**(101*x+1) < 2**(9999*x))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
