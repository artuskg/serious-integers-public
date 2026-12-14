"""Exact growth, elementary mask words, Hermite denominator and rank checks."""
from math import comb, factorial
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


rng = Random(1043)
O, I, root = (0, 0), (1, 0), (0, 1)


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def scale(x, k):
    return x[0]*k, x[1]*k


def mul(x, y):
    return x[0]*y[0]+2*x[1]*y[1], x[1]*y[0]+x[0]*y[1]


def pw(t, n):
    y = I
    for _ in range(n):
        y = mul(y, t)
    return y


def mat(s):
    return [[I if i == j else O for j in range(s+1)] for i in range(s+1)]


def rand(s, w, integer=False):
    z = mat(s)
    for i in range(s):
        for j in range(i+w, s+1):
            z[i][j] = (rng.randint(-4, 4), 0 if integer else rng.randint(-4, 4))
    return z


def times(*ms):
    c = ms[0]
    s = len(c)-1
    for b in ms[1:]:
        out = mat(s)
        for i in range(s):
            for j in range(i+1, s+1):
                v = O
                for k in range(i, j+1):
                    v = plus(v, mul(c[i][k], b[k][j]))
                out[i][j] = v
        c = out
    return c


def inv(a):
    s = len(a)-1
    z = mat(s)
    for j in range(1, s+1):
        for i in reversed(range(j)):
            for k in range(i+1, j+1):
                z[i][j] = plus(z[i][j], scale(mul(a[i][k], z[k][j]), -1))
    return z



def elementary(s, i, value):
    v = mat(s)
    v[i][i+1] = value
    return v


def product_word(s, start, vals):
    first = elementary(s, start, vals[0])
    if len(vals) == 1:
        return [first]
    tail = product_word(s, start+1, vals[1:])
    return [first]+tail+[inv(first)]+[inv(t) for t in reversed(tail)]


def decompose(u, M):
    s = len(u)-1
    out = []
    for i in reversed(range(s)):
        for l in range(1, s+1-i):
            z = u[i][i+l]
            for j in range(l):
                w = (z[0]//M, z[1]//M) if j < l-1 else O
                v = plus(z, scale(w, -M))
                check(max(map(abs, v)) <= M)
                factors = [v]+[(M, 0)]*j+[I]*(l-1-j)
                out += product_word(s, i, factors)
                z = w
    return out


for s in range(2, 6):
    for M in (2, 3, 7):
        u = mat(s)
        for i in range(s):
            for j in range(i+1, s+1):
                r = M**(j-i)
                u[i][j] = tuple(rng.randrange(-r, r+1) for _ in range(2))
        word = decompose(u, M)
        check(len(word) <= 3*s**3*2**s)
        check(times(*word) == u)
        if any(u[i][i+2] != O for i in range(s-1)):
            kill(all(g[i][i+1] == O for i in range(s) for g in word))
        F = mat(s)
        g = rand(s, 1)
        for n, letter in enumerate(word):
            if n % 7 == 0:
                j = next((i for i in range(s) if letter[i][i+1] != O), 0)
                off = elementary(s, j, (2, 0))
                conj = times(F, off, inv(F))
                check(times(g, conj, F) == times(g, F, off))
                check(times(g, conj, F, letter) == times(g, F, letter, off))
                if conj != off:
                    kill(times(g, off, F) == times(g, F, off))
            F = times(F, letter)
        check(F == u)


def compose(a, b):
    return [[sum((a[i][k]*b[k][j] for k in range(len(b))), Q(0))
             for j in range(len(b[0]))] for i in range(len(a))]


def eye(n):
    return [[Q(int(i == j)) for j in range(n)] for i in range(n)]


def inverse(a):
    n = len(a)
    r = [x+y for x, y in zip(a, eye(n))]
    for j in range(n):
        k = next(i for i in range(j, n) if r[i][j])
        r[j], r[k] = r[k], r[j]
        invlead = 1/r[j][j]
        r[j] = [u*invlead for u in r[j]]
        for i in range(n):
            if i != j:
                r[i] = [u-r[i][j]*v for u, v in zip(r[i], r[j])]
    return [x[n:] for x in r]


def evaljet(m, v, t):
    return [[comb(j, k)*(t+i)**(j-k) if j >= k else Q(0) for j in range(m*v)]
            for i in range(m) for k in range(v)]


for m in range(2, 7):
    for v in range(1, 4):
        n = m*v
        pinv = inverse(evaljet(m, v, Q(0)))
        check(all((x*factorial(m)**(2*v)).denominator == 1 for r in pinv for x in r))
        for t in (Q(1, 2), Q(5, 7), Q(-4, 3), Q(3)):
            p = evaljet(m, v, t)
            r = compose(p, pinv)
            s = compose(evaljet(m, v, -t), pinv)
            check(compose(r, s) == eye(n))
            check(compose(r, evaljet(m, v, Q(0))) == p)
            kill(compose(r, r) == eye(n))
            b = max(abs(t.numerator), t.denominator)
            scalar = factorial(m)**(2*v)*t.denominator**n
            check(all((x*scalar).denominator == 1 for row in r for x in row))
            check(max(sum(abs(x)*scalar for x in row) for row in r) <= ((2+m)*b)**(10*n))
            if t.denominator == 7 and m < 6:
                kill(all((x*factorial(m)**(2*v)).denominator == 1 for row in r for x in row))
for s in (2, 3, 5, 23, 10**6):
    rr = 1+Q(1, 8*s)
    check((s-1)*(rr+Q(1, 50*s))+Q(1, 10) <= s-Q(1, 2))
    check(rr-1-Q(1, 100*s) > Q(1, 10*s))
    check((1-Q(1, 40*s))**2 * rr > 1)
    kill(rr**2 == 1)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, j)%p == 0 for j in range(1, p)))
    kill(p%p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5)%3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
