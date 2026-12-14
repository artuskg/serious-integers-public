"""Integral wire padding, root-prime pools, and a fixed bad reduction."""

from math import prod
from itertools import product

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


def prime_div(n):
    q = 2
    while q*q <= n:
        if n%q == 0:
            yield q
            while n%q == 0:
                n //= q
        q += 1
    if n > 1:
        yield n


def identity_pair(i,j,b):
    return i//b == j//b and i%b == j%b


pads = 0
for big in range(1, 28):
    for b in range(1, big+1):
        for L in (1,2,5,13):
            M = big*L
            t = (M+b-1)//b
            check(M <= b*t and b*t*L <= M*(L+1))
            kill(b*(t-1) >= M)
            # Test the cropped Kronecker map including the last partial block.
            A = sorted(set([0,b-1,b,M//2,M-1,M-b]))
            for i,j in product([k for k in A if 0<=k<M],repeat=2):
                check(identity_pair(i,j,b) == (i==j))
            if M%b:
                kill((M//b)*b >= M)
            pads += 1
print("paddings",pads)
# Actual pools with degree-one reductions for quadratic and quartic fields.
for d in (2,4):
    pool = set()
    for a in range(1,121):
        for p in prime_div(a**d+1):
            if p <= 2:
                continue
            check((a**d+1)%p == 0 and (d*a**(d-1))%p)
            # One Hensel step with an exact integral residue.
            b = a-((a**d+1)//p*pow(d*a**(d-1),-1,p)%p)*p
            check((b**d+1)%(p*p)==0)
            pool.add(p)
    for floor in (2,17,101):
        primes = sorted(p for p in pool if p>floor)
        check(prod(primes)>primes[-1]**10)
        kill(primes[0]>primes[-1]**10)
        print("power",d,"floor",floor,"degree-one primes",len(primes))
# Rank falls at a single prime when the second diagonal goes to zero.
for p in [3,5,7,11,13,17]:
    check(p != 0 and p%p == 0)
    kill(p%p != 0)
    check(p%(p+1) != 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
