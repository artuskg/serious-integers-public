"""Exact rotated leaf shifts, module changes and mixed critical steps."""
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


rng = Random(50088)


# Q(sqrt(2),sqrt(-5)), basis 1,x,w,xw. No floating point.
def plus(*vs):
    return tuple(sum(col) for col in zip(*vs))


def sc(t, v):
    return tuple(t*u for u in v)


def mul(u, v):
    out = [0]*4
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            out[i ^ j] += a*b*(2 if i & j & 1 else 1)*(-5 if i & j & 2 else 1)
    return tuple(out)


one, x, w, xw = [tuple(int(i == j) for i in range(4)) for j in range(4)]
zero = sc(0, one)
tau = sc(Q(1, 2), x)
z = sc(Q(1, 2), plus(x, xw))


def field_pow(t, n):
    out = one
    for _ in range(n):
        out = mul(out, t)
    return out


def line(v, i):
    if i % 2:
        a, b = v[1], v[3]
        return v[0] == v[2] == 0 and int(a+b) == a+b and int(a-b) == a-b
    return v[1] == v[3] == 0 and all(int(a) == a for a in v)


def shift(f, t, D=None):
    return [plus(*(sc(comb(i, j), mul(field_pow(t, i-j), f[i]))
                   for i in range(j, len(f)))) for j in range(D or len(f))]


def rowadd(f, g):
    return [plus(a, b) for a, b in zip(f, g)]


check(mul(tau, x) == one and mul(z, z) == plus(sc(-2, one), w))
check(line(z, 1) and line(mul(z, x), 0))
kill(line(mul(z, tau), 0))

for s in range(2, 7):
    q = 2*s
    C = 2*s-2
    slots = [(h, c) for h in range(s) for c in range(C)]
    weight = lambda h, c: max(1, s-h-c)
    order = sorted(slots, key=lambda a: (weight(*a), -a[0], -a[1]))
    check(order[-1] == (0, 0) and len(order) == s*(2*s-2))
    for h, c in slots:
        if h:
            check(order.index((h, c)) < order.index((h-1, c)))
            check(0 <= weight(h-1, c)-weight(h, c) <= 1)
        if c:
            check(order.index((h, c)) < order.index((h, c-1)))
            check(0 <= weight(h, c-1)-weight(h, c) <= 1)
        if c >= s-1:
            check(weight(h, c) == 1)
    for T in (1, 2, 6, 19):
        radius = lambda j, c: (T-j+1)*(2*s+1)-c
        level = [0]*C
        for j in range(T):
            for c in range(C):
                if c < s-1:
                    for k in range(s):
                        check(level[c+k] == j)
                        check(radius(j, c+k)-radius(j+1, c) == 2*s+1-k)
                level[c] += 1
        check(min(radius(T, c) for c in range(C)) >= 4)
        check(level == [T]*C)
        kill(all(k == 0 for k in range(s) if radius(j, k) > radius(j+1, 0)))
    f = [sc(rng.randrange(1, 9), z if i % 2 else one) for i in range(q)]
    seed = [mul(u, field_pow(x, i)) for i, u in enumerate(f)]
    check(all(line(u, 0) for u in seed))
    target = [mul(field_pow(x, h), plus(*(sc(comb(i, h), u) for i, u in enumerate(f))))
              for h in range(s)]
    for j in range(5):
        t0 = plus(tau, sc(j, one))
        moved = shift(seed, sc(-j, one))
        check(all(line(u, 0) for u in moved))
        check(shift(moved, t0, s) == target)
        lam = shift(target, sc(-1, t0))
        check(shift(lam, t0) == target)
        for v in lam:
            cleared = mul(v, field_pow(x, s-1))
            check(line((cleared[0], 0, cleared[2], 0), 0))
            check(line((0, cleared[1], 0, cleared[3]), 1))
        offset = [zero]*(s-1)+[one]
        check(shift(shift(offset, t0), sc(-1, t0)) == offset)
        kill(all(line(u, 0) for u in shift(offset, sc(-1, t0))))
        kill(shift(target, t0) == target)
    # Translation on the two axes commutes, including overlap of successive chains.
    mat = {(h, c): sc(rng.randrange(-4, 8), z) for h, c in slots}

    def on_x(A):
        B = {}
        for c in range(C):
            for h, a in enumerate(shift([A[h, c] for h in range(s)], tau)):
                B[h, c] = a
        return B

    def on_c(A, c, t):
        B = A.copy()
        for h in range(s):
            for k, a in enumerate(shift([A[h, c+k] for k in range(s)], sc(t, one))):
                B[h, c+k] = a
        return B

    for c in range(s-1):
        check(on_x(on_c(mat, c, 3)) == on_c(on_x(mat), c, 3))
        check(on_c(on_c(mat, c, -3), c, 3) == mat)
        check(all(line(v, 1) for v in on_c(mat, c, 3).values()))
        fixed = {(h, a): mat[h, a] if a == c else zero for h, a in slots}
        check(on_c(fixed, c, 4) == fixed)
        fixed[0, c+1] = z
        kill(on_c(fixed, c, 4) == fixed)

# Verify total variation by explicit boundary counts in an ideal-lattice class.
for R in (5, 12, 35, 83):
    S = {(a, b) for a in range(-R, R+1) for b in range(-R, R+1) if (a+b) % 2 == 0}
    for u in (1, 2, 3):
        S1 = {(a+u, b-u) for a, b in S}
        check(len(S) == len(S1))
        check(len(S1-S)*R <= 3*u*len(S))
        kill(len({(a+u, b-u+1) for a, b in S}-S) < len(S))
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
