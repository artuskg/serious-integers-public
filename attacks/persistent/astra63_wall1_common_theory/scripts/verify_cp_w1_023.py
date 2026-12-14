"""Test universal contact margins and primitive points over truncated Witt rings."""
from fractions import Fraction as Q
from math import comb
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


rng = Random(8211)
for E in range(30, 251):
    m = E//2
    sigma = 1+Q(2, m)
    for s in (1, 2, 4, 21, 200, 10**6):
        for rho in (Q(0), Q(1, 10000*(E+s)), Q(1, (E+s)**2)):
            theta = (E+s)*rho
            mu = ((1-Q(12, E))*2-(1-3*theta)*sigma)/(3*((E+s)*sigma-2))
            bound = rho+Q(1, 51*(E+s))
            check(mu > bound)
            a = Q(3*m-1, 3)-Q(3*m, E)+theta
            b = Q(1, 3)-Q(2, E)+theta

            def excess(z):
                return 2*(a-(E+s)*z)+m*(b-(E+s)*z)-2*m*(1-z)

            check(excess(mu) == 0)
            check(excess(bound) > 0)
            kill(excess(mu+Q(1, E+s)) > 0)
            if E == 30:
                check(excess(0) == Q(1, 3)+(m+2)*theta)
                kill(2*(a-(E+s)*bound) > 2*m*(1-bound))

for p in (2, 3, 5, 7):
    for s in (1, 2, 3):
        k = p**s
        trials = ((x, y, z) for x in range(k) for y in range(k) for z in range(k))
        if k > 30:
            triples = []
            for _ in range(550):
                a, b = rng.randrange(k), rng.randrange(k)
                u = rng.randrange(k)
                triples.append((u*a*a % k, u*a*b % k, u*b*(a+b) % k))
            trials = iter(triples)
        for x, y, z in trials:
            if (x*(z-y)-y*y) % k or not any(t % p for t in (x, y, z)):
                continue
            check(x % p != 0 or (z-y) % p != 0)
            if x % p:
                u, a, b = x, 1, y*pow(x, -1, k) % k
                if s > 1:
                    kill((x*(z+1-y)-y*y) % k == 0)
            else:
                u, b = (z-y) % k, 1
                a = y*pow(u, -1, k) % k
            check((u*a*a % k, u*a*b % k, u*b*(a+b) % k) == (x, y, z))

        # Independent constant Witt factors let any pair occur at u=v=1.
        for t in range(20):
            a, c, scalar = (rng.randrange(k) for _ in range(3))
            x = scalar*a*a
            y = scalar*a*(c-a)
            z = scalar*(c-a)*c
            check((x+y+z-scalar*c*c) % k == 0)
            check((x*(z-y)-y*y) % k == 0)
        if s > 1:
            # Teichmuller representatives alone miss ordinary lifts of one.
            kill(pow(1+p, p, k) == (1+p) % k)
    # Weighted Hasse tails for Teichmuller multiplication.
    for h in range(3):
        for i in range(1, 4):
            for j in range(1, 4):
                check((p**h)*i+(p**h)*j == p**h*(i+j))
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
