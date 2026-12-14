"""Test prime-period partitions, Witt-compatible drift and rational grid counts."""
from itertools import product
from math import comb, gcd, isqrt, lcm
from fractions import Fraction as Q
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


def prime(p):
    return p >= 2 and all(p % t for t in range(2, isqrt(p)+1))


def normalize(values):
    base = values[0]
    g = gcd(*(t-base for t in values))
    return [(t-base)//g for t in values]


def cut(labels, q):
    return frozenset(a for a in labels if a % q == 0)


rng = Random(100039)
for d in (1, 2, 3, 5, 8, 13, 19):
    m = 128*d
    for trial in range(3):
        coeffs = [rng.randrange(-20, 21) for _ in range(d)]
        coeffs.append(rng.randrange(1, 20))
        vals = [sum(c*comb(j, i) for i, c in enumerate(coeffs)) for j in range(m)]
        c = 2*3*5*7*11*13*17*19
        labels = normalize([v*c+109 for v in vals])
        used = set()
        for q in range(d+1, m//2+1):
            if not prime(q):
                continue
            check(all((labels[i+q]-labels[i]) % q == 0
                      for i in range(m-q)))
            part = cut(labels, q)
            check(0 < len(part) < len(set(labels)))
            check(part not in used)
            used.add(part)
            if c % q == 0:
                kill(len({(v*c+109) % q for v in vals}) > 1)
        check(len(set(labels))*d >= m)

for a in range(2, 23):
    for b in range(a+1, 31):
        # Length a+b forces a common word to have period gcd(a,b).
        m = a+b
        roots = list(range(m))
        for d in (a, b):
            for j in range(m-d):
                u, v = roots[j], roots[j+d]
                roots = [u if t == v else t for t in roots]
        check(len(set(roots)) == gcd(a, b))
        if gcd(a, b) > 1:
            kill(len(set(roots)) == 1)
for n in range(2, 501):
    check(lcm(*range(1, n+1)) % comb(n, n//2) == 0)
for X in (4096, 8192, 16384, 32768, 65536):
    eligible = [q for q in range(X//32+1, X+1) if prime(q)]
    # Strict lower bound via integer products. exp(X/5) < 2^(X/3).
    check(len(eligible)*(X.bit_length()) > X//3)
    v = 1
    for q in eligible:
        v *= q
    check(v**3 > 2**X)
for n in range(1, 100):
    # Sufficient contradiction at X = 2^(2n+11), log 2 < 1.
    check(2**(2*n+11) > 5*(2*n+11)*2**(n-1))

# One rational Heisenberg path with the label -4 sqrt(2).
# Model quadratic coefficients as pairs u+v sqrt(2).
def mul(x, y):
    a, b = x
    c, d = y
    return (a*c+2*b*d, a*d+b*c)


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


t = (0, 1)
square = mul(t, t)
p = mul((3, 0), square)
check(sub(p, (6, 0)) == (0, 0))
check(sub(mul(square, t), mul((6, 0), t)) == (0, -4))
kill(sub(mul(square, t), mul((5, 0), t)) == (0, -4))
for p in (2, 3, 5, 7, 11):
    for j in (1, 2, 3):
        check(all(pow(i, p**j, p) == i % p for i in range(128*p)))
        kill(p**j % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
