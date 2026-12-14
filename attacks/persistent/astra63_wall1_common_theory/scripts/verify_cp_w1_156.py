"""Valuation and weighted-box tests for a single multiplier clearing many quotients."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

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


rng = Random(156)
finite = arch = 0
for l in range(1,15):
    for d in (1,2,3,7,13,37):
        C = F(rng.randrange(1,100),5)
        e = [rng.randrange(1,11) for j in range(l)]
        weights = [rng.randrange(1,3) for i in range(d)]
        norm = sum(weights)
        def mean(vals):
            return sum(x*w for x,w in zip(vals,weights))/norm
        target = [[F(rng.randrange(-100,110),7) for _ in weights] for _ in e]
        excess = [[F(0) for _ in weights] for _ in e]
        for j in range(l):
            v=rng.randrange(d)
            excess[j][v]=C*norm/weights[v]
        shifts = [[target[j][v]+C-excess[j][v] for v in range(d)] for j in range(l)]
        for j in range(l):
            check(mean(shifts[j])==mean(target[j]))
        for v in range(d):
            q = C-sum(e[j]*target[j][v] for j in range(l))
            r = q+sum(e[j]*shifts[j][v] for j in range(l))
            check(r <= (1+sum(e))*C)
            for j in range(l):
                corrected = r-e[j]*shifts[j][v]+e[j]*target[j][v]
                check(corrected<=(1+sum(e)-e[j])*C)
                if excess[j][v]>3*C:
                    kill(-shifts[j][v]+target[j][v]<=2*C)
                arch+=1
        for repeat in range(5):
            base = [rng.randrange(0,11) for j in range(l)]
            extra = [rng.randrange(1,8) for j in range(l)]
            val = [u+z for u,z in zip(base,extra)]
            qval = -sum(a*b for a,b in zip(e,base))
            rval = qval+sum(a*b for a,b in zip(e,val))
            check(rval==sum(a*b for a,b in zip(e,extra)))
            for a,b,c in zip(e,base,val):
                check(rval+a*b>=a*c)
                kill(a*b>=a*c)
                finite+=1
print("valuation quotients",finite,"archimedean quotients",arch)
# Explicit overlapping divisors over the rationals, always with nonprincipal-style excess.
for a,b,u,v in product((2,4,6,10),(3,6,9),(1,2,5),(2,3,7)):
    g,h = 5*a,7*b
    q = F(1,a**u*b**v)
    r = q*g**u*h**v
    check(r.denominator==1)
    check((r*a**u/g**u).denominator==1 and (r*b**v/h**v).denominator==1)
    kill((F(a,g)**u).denominator==1)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
