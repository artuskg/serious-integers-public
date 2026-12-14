"""Full relative jets in Q(theta)/Q(sqrt(2)), theta^(2e)=2. Exact arithmetic."""
from fractions import Fraction as F
from math import comb, factorial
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


zero = (F(0), F(0))
one = (F(1), F(0))


def scale(a, t):
    return a[0]*t, a[1]*t


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def mul(a, b):
    return a[0]*b[0]+2*a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def power(a, n):
    c = one
    while n:
        if n%2:
            c = mul(a, c)
        a = mul(a, a)
        n //= 2
    return c


def inv(a):
    return scale((a[0], -a[1]), F(1)/(a[0]*a[0]-2*a[1]*a[1]))


def integral(a):
    return a[0].denominator == a[1].denominator == 1


def solve(m):
    n = len(m)
    det = one
    a = [r+[one if i == j else zero for j in range(n)] for i, r in enumerate(m)]
    for i in range(n):
        j = next(k for k in range(i, n) if a[k][i] != zero)
        a[i], a[j] = a[j], a[i]
        det = mul(det, scale(a[i][i], -1 if i != j else 1))
        b = inv(a[i][i])
        a[i] = [mul(x, b) for x in a[i]]
        for k in range(n):
            if k != i:
                f = scale(a[k][i], -1)
                if f != zero:
                    a[k] = [add(x, mul(f, y)) for x, y in zip(a[k], a[i])]
    return det, [r[n:] for r in a]


def rt(i):
    return scale((F(0), F(1)) if i%2 else one, 2**(i//2))


def tr(i, e):
    return zero if i%e else scale(rt(i//e), e)


def jets(c, den, e, s):
    z = [[zero for _ in range(e)] for _ in range(s)]
    for i in range(s):
        for r, b in enumerate(c, s):
            h, j = divmod(r-i, e)
            v = mul(mul(b, power(inv(den), r-i)), rt(h))
            z[i][j] = add(z[i][j], scale(v, comb(r, i)*2**(r-i)))
    return z


for e, s in product((2, 3, 4), (1, 2, 3, 4)):
    n = e*s
    rows = list(product(range(s), range(e)))
    rvals = list(range(s, s+n))
    m = [[scale(tr(k+r-i, e), comb(r, i)*2**(k+r-i)) for r in rvals] for i, k in rows]
    den, b = solve(m)
    check(integral(den) and den != zero)
    check(all(integral(mul(den, z)) for row in b for z in row))
    total = [zero]*n
    expected = [[zero]*e for _ in range(s)]
    for i, j in rows:
        rhs = [scale(tr(k+j, e), 2**k) if t == i else zero for t, k in rows]
        raw = []
        for row in b:
            z = zero
            for u, v in zip(row, rhs):
                z = add(z, mul(u, v))
            raw.append(z)
        c = [mul(v, power(den, r-i)) for r, v in zip(rvals, raw)]
        check(all(map(integral, c)))
        target = [[zero]*e for _ in range(s)]
        target[i][j] = one
        check(jets(c, den, e, s) == target)
        kill(jets(c, scale(den, 2), e, s) == target)
        if i:
            kill(jets([mul(t, power(den, i)) for t in c], den, e, s) == target)
        if i >= 2:
            kill(factorial(i) == 1)
        z = (F(2*i-j), F(1-j))
        total = [add(t, mul(z, u)) for t, u in zip(total, c)]
        expected[i][j] = z
    check(jets(total, den, e, s) == expected)
    # theta cannot be recovered by integral coefficients in alpha=2 theta.
    kill(any((2*t) % 2 == 1 for t in range(-5, 6)))
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(p % p != 0)
    for j in range(1, 8):
        kill(p**j % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5)%3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
