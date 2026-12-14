"""Exact two-axis degree count and universal Witt ghost checks on the conic."""
from fractions import Fraction as Q
from math import comb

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


def price(n, E, pattern):
    v = sum(pattern)
    return Q(v-1, n)-Q(v, E)


def evaluate(columns, m, E):
    n = len(columns)-1
    d = sum(columns[0])
    r = len(columns[0])
    check(all(sum(c) == d for c in columns))
    cost = Q(0)
    for j in range(r):
        a = tuple(c[j] for c in columns)
        check(min(a) == 0 and max(a) > 0)
        scaled = [x*(m if j < 2 else 1) for x in a]
        check(max(scaled) <= E)
        scaled.remove(0)
        cost += (1 if j < 2 else m)*price(n, E, scaled)
    ratio = (1-Q(n*(n+1), E))*d-(r-2+Q(2, m))
    check(cost-m*d == Q(m, n)*ratio)
    return cost-m*d


conic = [(2, 0, 0), (1, 0, 1), (0, 1, 1), (0, 2, 0)]
cubic = [(3, 0, 0), (0, 3, 0), (0, 0, 3), (1, 1, 1)]
for E in range(30, 220):
    m = E//2
    check(evaluate(conic, m, E) > 0)
    check(evaluate(cubic, E//3, E) > 0)
    kill(evaluate(conic, 1, E) > 0)
    check(price(3, E, (1, 1, 0)) > 0)
    kill(2*price(3, E, (m, 2*m, 0)) > 2*m)
check(evaluate(conic, 15, 30) == Q(1, 3))
check(evaluate(conic, 14, 28) == 0)
kill(evaluate(conic, 14, 28) > 0)


def add(f, g, scale=1):
    out = f.copy()
    for j, x in g.items():
        out[j] = out.get(j, 0)+scale*x
    return {k: v for k, v in out.items() if v}


def mul(f, g):
    out = {}
    for j, x in f.items():
        for i, y in g.items():
            out[i+j] = out.get(i+j, 0)+x*y
    return {k: v for k, v in out.items() if v}


def power(f, n):
    a = {0: 1}
    for _ in range(n):
        a = mul(a, f)
    return a


def ghost(B, j, p):
    out = {}
    for i in range(j+1):
        out = add(out, power(B[i], p**(j-i)), p**i)
    return out


def scaled(B, t, p):
    return [{k+t*p**i: v for k, v in f.items()} for i, f in enumerate(B)]


for p in (2, 3, 5, 7):
    B = []
    for j in range(4 if p <= 5 else 3):
        n = p**j
        raw = {n: 1, 0: -1}
        for i in range(j):
            raw = add(raw, power(B[i], p**(j-i)), -p**i)
        check(all(x % n == 0 for x in raw.values()))
        B.append({u: v//n for u, v in raw.items()})
        check(ghost(B, j, p) == {n: 1, 0: -1})
        check(sum(B[j].values()) == 0)
        check(max(B[j]) <= n)
        check(sum(k*v for k, v in B[j].items()) == 1)
        if j > 0:
            kill(sum(k*v for k, v in B[j].items()) % p == 0)
        G = ghost(scaled(B, 1, p), j, p)
        check(G == {2*n: 1, n: -1})
        check(add(add(ghost(B, j, p), G), {0: 1}) == {2*n: 1})
        kill(add(add(ghost(B, j, p), G), {0: 1}) == {n: 1})
    # The m-th-power substitution is injective on monomials even for p dividing m.
    for m in (1, p, 15):
        for e in range(2, 16):
            check(len({(m*i, m*(e-i)) for i in range(e+1)}) == e+1)
    for a in range(p):
        for c in range(p):
            b = c-a
            x, y, z = a*a, a*b, b*c
            check((x*z-x*y-y*y) % p == 0)
            check((x+y+z-c*c) % p == 0)
            check((a**3+b**3-c**3+3*a*b*c) % p == 0)
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(p % p != 0)

for j in range(2, 145):
    a, c = 1, 2**j
    b = c-a
    check(2*b < 2*c and c*c == 2**(2*j))
    if j > 2:
        kill(2*b >= c*c)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
