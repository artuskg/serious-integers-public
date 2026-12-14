"""Exact determinant, torsion threshold and integer square-root guards."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from random import Random
from sympy import Rational, eye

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


# Full-rank lattices arising from an integral map into Z^r.
# Use det >= 1 in these models separately from the volume argument.
rng = Random(117)
gram = sample = 0
for r in range(1,7):
    for j in range(28):
        M = eye(r)
        for _ in range(4*r):
            a,b = rng.randrange(r),rng.randrange(r)
            if a != b:
                M[a,:] += rng.choice((-2,-1,1,2))*M[b,:]
        for i in range(r):
            M[i,i] += rng.randrange(-2,3)
        if not M.det():
            continue
        B = rng.choice((7,19,101,1009))
        threshold = rng.choice((1,2,3,4,10,23))
        lam = Q(max(4,threshold),B)
        G = M.T*M*Rational(lam.numerator,lam.denominator)
        for e in (3,4,5,11):
            J = G*Rational(e,3)
            check(J.det() == M.det()**2*Rational(e*lam.numerator,3*lam.denominator)**r)
            check(J.det() >= (lam/r)**r)
            check((B*r)**r*J.det() >= threshold)
            gram += 1
        check((G*2).det() == 2**r*G.det())
        kill((G/2).det() == G.det())
for B in (1,2,3,4,5,7,11,16,29,37):
    for T in (0,1,2,3,5,7,11,16,23):
        m = isqrt(B*T)+1
        check((m-1)**2 <= B*T < m*m)
        check(4*m*m > 4*B*T)
        bound = isqrt(B*T//4)
        for r in range(4):
            coords = set()
            for v in product(range(-bound,bound+1), repeat=r):
                if 4*sum(x*x for x in v) <= B*T:
                    u = tuple(x%m for x in v)
                    check(u not in coords)
                    coords.add(u)
            check(len(coords) <= m**r)
            for tau in (1,B):
                check(tau*len(coords) <= B*m**r)
            sample += len(coords)
print("determinants",gram,"subgroup representatives",sample)
# Endpoints -1,+1 at B=4,T=1,lambda=1 show the need for +1.
kill((-1)%isqrt(4) != 1%isqrt(4))
# For only lambda=1/B, taking B=T=1 gives -1,+1 in one class mod 2.
kill((-1)%2 != 1%2)
kill(3 <= (isqrt(1)+1))
check(2**(13+3)-3 == 65533)
for d in (1,2,3,5,13,31,103,1009):
    for A in (158,180,512):
        B = (2*d)**A
        check(3*B >= 4*2**156*d**5)
        for r in (1,2,3,5,13):
            for t in (1,2,4,11,99):
                check(t**r >= t)
                check(Q((B*r)**r*t**r,(B*r)**r) == t**r)
for d in (1,2,3,4,24,31,83):
    for t in (1,2,17,29):
        check(t*(isqrt(t*0)+1)**d == t)
        kill((t+1)*(isqrt(t*0)+1)**d <= t)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
