"""Tame inertia pair counts with nontrivial residue field actions."""

from fractions import Fraction as F
from math import gcd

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


def orbits(domain,gen):
    remaining = set(domain)
    while remaining:
        seed = min(remaining)
        orbit = {seed}
        todo = [seed]
        while todo:
            x = todo.pop()
            for f in gen:
                z = f(x)
                if z not in orbit:
                    orbit.add(z)
                    todo.append(z)
        remaining.difference_update(orbit)
        yield orbit


count = orbpairs = nontrivial = 0
for e in range(2,25):
    for f in (1,2,3,5):
        for p in (127,131,173):
            check(p>e*f)
            for a in (0,1):
                # Inertia acts on e roots over each residue conjugate.
                def inertia(x):
                    return ((x[0]+1)%e,x[1])


                def frobenius(x):
                    return ((p*x[0]+a*x[1])%e,(x[1]+1)%f)


                def lift(g):
                    return lambda z:(g(z[0]),g(z[1]))


                emb = [(i,j) for i in range(e) for j in range(f)]
                check(len(list(orbits(emb,[inertia,frobenius]))) == 1)
                for r in range(2,e+1):
                    if e%r:
                        continue
                    pairs = {(x,y) for x in emb for y in emb
                             if x[1] == y[1] and (x[0]-y[0])%r}
                    check(len(pairs) == e*f*(e-e//r))
                    value = 0
                    for w in orbits(pairs,[lift(inertia),lift(frobenius)]):
                        check(w <= pairs)
                        cycles = list(orbits(w,[lift(inertia)]))
                        check(all(len(c) == e for c in cycles))
                        check(len(w) == e*len(cycles))
                        value += len(cycles)
                        orbpairs += 1
                        if len(cycles)>1:
                            nontrivial += 1
                    check(value == e*f*F(r-1,r))
                    check(2*value >= e*f)
                    kill(len(pairs) == value)
                    if r == 2:
                        kill(2*value > e*f)
                    count += 1
check(nontrivial>0)
print("profiles",count,"selected pair orbits",orbpairs,"residue degree above one",nontrivial)
# One rational branch can have many prolongations.
for e in (2,3,4,6,12):
    for a in range(1,10):
        for b in range(1,15):
            d = e*(a+2*b)
            for r in (2,3):
                if e%r:
                    continue
                num = (e-e//r)*a+(e-e//r)*2*b
                check(F(num,d*d) == F(r-1,r*d))
                kill(F(num,d*d) == F(r-1,r))
# Distinct global factors can share the same first coordinate.
for d in range(2,40):
    # S_d on ordered pairs has the diagonal and its complement.
    check(d+d*(d-1) == d*d)
    # Cyclic regular action has d pair orbits of size d.
    for r in range(d):
        check(len({(a,(a+r)%d) for a in range(d)}) == d)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
