"""Painted row insertion in integral quadratic arithmetic. No floating calculations."""
from math import prod, comb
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


def poly(w):
    # 8^w times t times the Taylor series of (t^2/2)^(-1/2) at t^2/2=1.
    f = [0]*(2*w)
    for k in range(w):
        for j in range(k+1):
            f[2*j+1] += 8**w*(-1)**j*comb(2*k, k)*comb(k, j)//(4**k*2**j)
    return f


def jet(f, t, j):
    a = O
    for r in reversed(range(j, len(f))):
        a = plus(mul(a, t), (comb(r, j)*f[r], 0))
    return a


def motion(s, i, w, weights, c, t):
    a = mat(s)
    f = poly(w)
    for k in range(1, w+1):
        x = O
        for j, u in enumerate(c):
            x = plus(x, scale(jet(f, plus(t, (-j, 0)), w-k), u))
        a[i][i+k] = scale(x, prod(weights[:k]))
        for l in range(1, k):
            a[i+l][i+k] = scale(pw(t, k-l), comb(w-l, w-k)*prod(weights[l:k]))
    return a


for s in range(2, 6):
    for w in range(1, s+1):
        check(jet(poly(w), root, 0) == (0, 8**w))
        check(all(jet(poly(w), root, i) == O for i in range(1, w)))
        for i in range(s+1-w):
            weights = [1]+[rng.randint(1, 15) for _ in range(w-1)]
            E = mat(s)
            E[i][i+w] = (0, prod(weights)*8**w)
            for j in range(5):
                c = [rng.randint(0, 3) for _ in range(5)]
                c[j] = 2
                d = list(c)
                d[j] += 1
                g = rand(s, 1, True)
                u = rand(s, w+1)
                start = motion(s, i, w, weights, c, (j, 0))
                check(all(y[1] == 0 for row in start for y in row))
                for h in (2, 3, 5):
                    shift = motion(s, i, w, weights, c, (j+h, 0))
                    inc = times(inv(start), shift)
                    check(all(inc[l][k][0] % h**(k-l) == 0
                              for l in range(s) for k in range(l+1, s+1)))
                a = motion(s, i, w, weights, c, (j, 1))
                b = motion(s, i, w, weights, d, (j, 1))
                check(b == times(E, a) == times(a, E))
                z = times(inv(E), u, g, E, inv(g))
                check(all(z[l][k] == O for l in range(s) for k in range(l+1, min(l+w, s)+1)))
                check(times(u, g, b) == times(E, z, g, a))
                if u != z:
                    kill(times(u, g, b) == times(E, u, g, a))
                kill(times(u, g, a) == times(E, z, g, a))
                d[j] = 0
                kill(motion(s, i, w, weights, d, (j, 1)) == times(E, a))
s = 2
g = mat(2)
g[0][1] = I
E = mat(2)
E[1][2] = root
z = times(inv(E), g, E, inv(g))
check(z[0][2] == root)
kill(z == mat(2))
kill(z[0][2][1] == 0)

# Exact integer analogue of the two-scale digit splitting.
def rnd(v, m):
    return (v+m//2)//m


for s in (2, 3, 5, 10):
    for depth in (1, 2, 5):
        U = (10*s+10)*depth
        R = 10*(U+s)
        m = 2**(R-2)
        P = 2**(U+6)
        check(P <= m)
        for i in range(1, depth+1):
            f = (10*s+10)*i
            max_digit = 2**(R-(f-10*s-10)-4)
            for w in range(1, s+1):
                limit = 2**(w*R-f+w)
                for y in (limit, -limit, 1, 0, rng.randrange(-limit, limit+1)):
                    parts = []
                    v = y
                    for t in range(w-1):
                        u = rnd(v, m)
                        h = v-m*u
                        r = rnd(h, P)
                        parts.extend([(h-P*r, [m]*t), (r, [m]*t+[P])])
                        v = u
                    parts.append((v, [m]*(w-1)))
                    check(sum(x*prod(a) for x, a in parts) == y)
                    check(all(abs(x) <= max_digit and len(a) <= w-1 for x, a in parts))
                    check(all(abs(x*prod(a)) <= 2*limit for x, a in parts))
                    if w > 1 and y == limit:
                        kill(abs(y) <= max_digit)
        a, eta = Q(1, 100), Q(1, 10**5)
        sigma = a*eta/(1000*depth*(s+1)**6)
        count = 2*depth*(s+1)**3
        check(count*20*s**3*sigma/a <= eta/10)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5)%3 == 0)
for p in (2, 3, 5, 7):
    check(all(comb(p, i)%p == 0 for i in range(1, p)))
    kill(p%p != 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
