"""Pure row moves at the leaves, exact mixed Taylor shifts and additive margins."""
from fractions import Fraction as Q
from math import comb, lcm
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


rng = Random(690003)
tau = (Q(0), Q(1, 2))
one = (Q(1), Q(0))
zero = (Q(0), Q(0))


def plus(a, b):
    return (a[0]+b[0], a[1]+b[1])


def times(a, b):
    return (a[0]*b[0]+2*a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def sc(r, a):
    return (r*a[0], r*a[1])


def jet_x(p, s, x=tau):
    v = [zero]*s
    for c in reversed(p):
        v = [plus(times(x, a), b) for a, b in zip(v, [(c, 0)]+v[:-1])]
    return v


def translate(p, t, degree):
    return [sum(comb(i, h)*p[i]*t**(i-h) for i in range(h, len(p)))
            for h in range(degree)]


def indicator(k, s):
    return [0]+[(-1)**(i+1)*comb(s, i)*k**i for i in range(1, s+1)]


def flat_x(s, a, b):
    # a + 2*b*X*(1 + (2*X^2-1))^(-1/2), truncated at order s.
    p = [Q(a)]+[Q(0)]*(2*s-1)
    for i in range(s):
        factor = Q((-1)**i*comb(2*i, i), 4**i)
        for l in range(i+1):
            p[2*l+1] += 2*b*factor*comb(i, l)*2**l*(-1)**(i-l)
    return p


for s in range(2, 8):
    D = 4*s
    C = 2*s-2
    labels = [(h, c) for h in range(s) for c in range(C)]
    weight = lambda h, c: max(1, s-h-c)
    check(len(labels) == s*(2*s-2))
    for h, c in labels:
        if c >= s-1:
            check(weight(h, c) == 1)
        if c < s-1:
            for i in range(s):
                check(weight(h, c+i) <= s-i and c+i < C)
            check(weight(0, c) > 1)
            kill(all(weight(k, c) == 1 for k in range(s)))
    for scale in (1, 2**256, 10**1024):
        a = scale*53+89
        b = scale*17-129
        p = flat_x(s, a, b)
        k = lcm(*(x.denominator for x in p))
        ps = [k*x for x in p]
        check(all(x.denominator == 1 for x in ps))
        check(jet_x(p, s) == [(a, b)]+[zero]*(s-1))
        kill(jet_x(p[:-1], s) == [(a, b)]+[zero]*(s-1))
        # A reciprocal of k is sufficient even when the target is huge.
        check(k <= 4**(s-1))
        pol = indicator(k, s)
        check(translate(pol, Q(1, k), s) == [1]+[0]*(s-1))
        check(all((c*x/k).denominator == 1 for c in pol for x in ps))
        if k > 1:
            kill(translate([Q(c, k) for c in pol], Q(1, k), s)[0] == 1)
        kill(translate(pol[:-1], Q(1, k), s) == [1]+[0]*(s-1))
        for i in range(5):
            seed = [rng.randint(-500, 500) for _ in range(2*s)]
            si = translate(seed, -i, len(seed))
            check(jet_x(si, s, plus(tau, (i, 0))) == jet_x(seed, s))
            if i:
                kill(jet_x(si, s, tau) == jet_x(seed, s))
        target = jet_x(seed, s)
        check(any(x[1] for x in target))
        for k in (2, 3, 2**(s*s)):
            f = indicator(k, s)
            colours = [rng.randint(0, 63) for _ in range(7)]
            grid = [translate(f, -i, s+1) for i in range(len(colours))]
            B = [sum(c*z for c, z in zip(colours, col)) for col in zip(*grid)]
            for u in range(7):
                shifted = Q(1, k)+u
                inc = [v+w for v, w in zip(B, grid[u])]
                delta = [x-y for x, y in zip(translate(inc, shifted, s),
                                               translate(B, shifted, s))]
                check(delta == [1]+[0]*(s-1))
                kill(translate(grid[(u+1) % 7], shifted, s) == delta)
                check(all(isinstance(x, int) for x in translate(B, u, s)))
                for c in range(C):
                    count = s if c < s-1 else 1
                    before = [sc(v, y) for v in translate(B, shifted, count)
                              for y in target]
                    after = [sc(v, y) for v in translate(inc, shifted, count)
                             for y in target]
                    check([plus(v, sc(-1, w)) for v, w in zip(after, before)]
                          == target+[zero]*((count-1)*s))
                    # A single unshifted row value cannot replace this polynomial.
                    kill(sc(translate(grid[u], u, 1)[0], target[0]) == target[0])

    for T in (0, 1, 5, 39, 150):
        h = {j: rng.randrange(10, 10000) for j in range(-1, T+1)}
        h[T] = 10**9
        R = 512
        for J in (0, 10**40):
            def width(j, c):
                return J+sum(h[k] for k in range(j, T+1))+((T-j+1)*(2*s+1)-c)*R

            check(width(T, C-1) == J+h[T]+4*R)
            keep = [0]*C
            for j in range(T+1):
                for c in (range(C) if j < T else range(1)):
                    count = s if c < s-1 else 1
                    for v in range(count):
                        check(keep[c+v] == j)
                        goal = width(j+1, c) if j < T else J
                        check(width(j, c+v) >= goal+h[j]+(s+2)*R)
                        if j == T:
                            kill(width(j, c+v)-h[T] >= goal+h[T])
                    keep[c] += 1
            check(keep == [T+1]+[T]*(C-1))
            check(width(-1, 0) == J+sum(h.values())+(T+2)*(2*s+1)*R)
            for i in range(8):
                for m in range(i+1, 9):
                    for l in range(m+1, 10):
                        w = lambda i, j: (j-i)*R+(J if i == 0 else 0)
                        check(w(i, l) == w(i, m)+w(m, l))
                        if J and i == 0:
                            kill(w(i, l)-J >= w(i, m)+w(m, l))
for p in (2, 3, 5, 7, 11):
    for k in range(1, 4):
        check(p**k % p == 0)
        kill(1 % p == p**k % p)
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
