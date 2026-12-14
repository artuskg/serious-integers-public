"""Count distinct conjugate branches and test both contact thresholds."""
from fractions import Fraction as Q
from math import comb, gcd, isqrt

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


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in compositions(n-i, k-1):
                yield (i,)+tail


def mul(a, b, p):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(x % p for x in c)


def at(f, x, p):
    z = 0
    for c in f[::-1]:
        z = (z*x+c) % p
    return z


p = 2521
check(all(p % q for q in range(2, isqrt(p)+1)))
g = next(a for a in range(2, p) if all(pow(a, (p-1)//q, p) != 1
                                       for q in (2, 3, 5, 7)))
total = 0
for m in range(2, 9):
    check((p-1) % m == 0)
    w = pow(g, (p-1)//m, p)
    roots = [pow(w, j, p) for j in range(m)]
    check(len(set(roots)) == m)
    seen, reps = set(), set()
    for e in compositions(m-1, m):
        shifts = [e[i:]+e[:i] for i in range(m)]
        check(len(set(shifts)) == m)
        reps.add(min(shifts))
        P = (1,)
        for r, z in zip(roots, e):
            for _ in range(z):
                P = mul(P, (1, -pow(r, -1, p)), p)
        check(len(P) == m and P[0] == 1 and P[-1] != 0)
        check(P not in seen)
        seen.add(P)
        F = (0,)+P[1:]+(1,)
        check(at(F, 0, p) == 0)
        for r, z in zip(roots, e):
            check((at(P, r, p) == 0) == (z > 0))
            check(at(F, r, p) == at(P, r, p))
        for x in (0, 1, 2, 13):
            t = (1, -pow(x, m, p), -at(P, x, p), at(F, x, p))
            check(sum(t) % p == 0)
        kill((2*P[0]-1) % p == 0)
        # All m conjugates have pairwise distinct leading coefficients.
        check(len({P[-1]*pow(r, m-1, p) % p for r in roots}) == m)
    count = comb(2*m-2, m-1)
    check(len(seen) == count == len(reps)*m)
    total += count
    kill(count < 4**(m-1)//(2*m-1))
    check(gcd(m-1, m) == 1)
    # If the last exponent is m, stabilizers really occur.
    kill(len(set((1,)*m for _ in range(m))) == m)
    kill((pow(g, m, p)-1) % p == 0)
    for E in (14*m, 14*m+1, 15*m, 50*m):
        gap = m*(1-Q(12, E))-(m-1+Q(2, E//m))
        check((gap > 0) == (E > 14*m))
    for E in (3600*m, 3600*m+1):
        check((4*m-(3+Q(3600, E))*m-(m-1) > 0) == (E > 3600*m))
check(total == 4706)
for j in range(2, 13):
    t = 2**j
    for sign in (-1, 1):
        P = 1+sign*t
        F = t*t+P-1
        check(F % t == 0 and F % P == 0)
        check(abs(F//t) <= 2*t)
        kill((t*t+2*P-1) % t == 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
