"""Common prime support, every primitive triple and contact separation."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, prod
from random import Random
from sympy import factorint, Poly, symbols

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


def multiple(x, a, b, top):
    # x((j+1)P)x((j-1)P) via a product of two chords.
    t = (x*x+a*b)**2/(4*x*(x-a)*(x+b))
    pts = [None, x, t]
    for j in range(3, top+1):
        if t == x or not pts[-2]:
            return None
        t = (x*t+a*b)**2/(x-t)**2/pts[-2]
        pts.append(t)
    return pts

def val_labels(x, a, b):
    X, V = x.numerator, x.denominator
    return (gcd(X, a), gcd(X, b), gcd(X-a*V, a+b))


def common(A, B):
    return prod(gcd(i, j) for i, j in zip(A, B))


def check_configuration(a, b, pts, m):
    vs = [Q(0), Q(a), Q(-b)] + pts[1:m+1]
    D = prod(z.denominator for z in vs)
    big = max(z.denominator for z in pts[1:2*m+1])
    L = [val_labels(z, a, b) for z in vs]
    xs = [int(D*z) for z in vs]
    q = a*b*(a+b)*prod(z.denominator for z in pts[1:2*m+1])
    E = {}
    U = {}
    for i, j in combinations(range(m+3), 2):
        h = abs(xs[i]-xs[j])
        u = common(L[i], L[j])
        check(h % u == 0)
        E[i, j] = h//u
        U[i, j] = u
        check(E[i, j] <= 2*D*big)
        while (g := gcd(h, q)) > 1:
            h //= g
        check(h == 1)
    total = 0
    for s in combinations(range(m+3), 3):
        pairs = list(combinations(s, 2))
        i, j, k = s
        os = sorted(xs[z] for z in s)
        gaps = [os[1]-os[0], os[2]-os[1], os[2]-os[0]]
        g = gcd(*gaps)
        u = gcd(*(U[p] for p in pairs))
        R = prod(E[p] for p in pairs)
        check(g % u == 0 and R % (g//u) == 0)
        left, right, height = [d//g for d in gaps]
        check(gcd(left, right) == 1 and left+right == height)
        check((height*R*u)**3 >= prod(U[p] for p in pairs))
        check(max(U[p] for p in pairs) <= height*R*u)
        if g != 1:
            kill(height == gaps[-1])
        total += 1
    return total

def tri(t):
    z = t % 1
    return 2*min(z, 1-z)


def label_contacts(a, b, x):
    X, V = x.numerator, x.denominator
    return gcd(X, a), gcd(X, b), gcd(X-a*V, a+b)



rng = Random(103311)
arr = tot = 0
for a, b in ((1, 1), (3, 1), (8, 1), (9, 7), (27, 5), (81, 64),
             (512, 17), (128, 115), (5**6, 3**4)):
    for _ in range(10):
        z = Q(rng.randint(-200, 400), rng.randint(1, 13))
        if z in (0, a, -b):
            continue
        pts = multiple(z, a, b, 14)
        if not pts or 0 in pts[1:] or len(set(pts[1:])) < 14:
            continue
        tot += check_configuration(a, b, pts, 7)
        arr += 1
print(f"{arr} configurations, {tot} primitive triples")
for ts in product(range(14), repeat=3):
    ps = [min(ts[i], ts[j]) for i, j in combinations(range(3), 2)]
    s, t, r = sorted(ts)
    check(sum(ps)-3*min(ps) == t-s)
    if r > t:
        kill(sum(ps)-3*min(ps) == r-s)
    for eps in ((0, 0, 0), (0, 2, 4), (4, 1, 3)):
        u, v, _ = sorted(x+y for x, y in zip(ts, eps))
        check(v-u >= t-s-4)
for d in range(1, 48):
    for r in range(d):
        t = Q(r, d)
        for i, j in combinations(range(1, 10), 2):
            check(abs(tri(i*t)-tri(j*t)) == min(tri((j-i)*t), tri((i+j)*t)))
            if tri((i+j)*t) < tri((j-i)*t):
                kill(abs(tri(i*t)-tri(j*t)) == tri((j-i)*t))
# Haar-grid layer argument including every permitted mixture of roots.
# The grid is prime and the nonzero frequencies are all smaller.
d = 997
ts = {n: [min(2*(n*i % d), 2*(-n*i % d)) for i in range(d)]
      for n in range(1, 15)}
samples = 0
for num in range(4):
    for ns in combinations(range(1, 15), num):
        for roots in ({(),} if num == 3 else
                      {(1,)*(3-num), (0,)+(1,)*(2-num)}):
            mass = 0
            for z in range(d):
                row = sorted([q*d for q in roots]+[ts[n][z] for n in ns])
                mass += row[1]-row[0]
            if roots == (1, 1, 1):
                # Three roots cannot all lie in the one colliding pair.
                check(mass == 0)
                kill(Q(mass, d*d) >= Q(1, 12)-Q(2, d))
                continue
            check(Q(mass, d*d) >= Q(1, 12)-Q(2, d))
            samples += 1
print(f"{samples} layer checks on a grid of size {d}")
for m in range(1, 3000):
    check(2+3*(1+27*(m+1)) <= 200*m)
    check(2+54*2**(2/3) < 100)
check(3072**3*4 < 180**5)
check(200**3*4 < 320**3)
check(680*72 < 2**17)
check(Q(1, 3)+Q(2, 2**36)+Q(44, 2**18) < Q(1, 2))
check(Q(1, 3)*Q(1, 12) == Q(1, 36))
kill(Q(1, 3)*Q(1, 12) == Q(1, 12))
# In characteristic p the simultaneous obstruction fails. Compute
# the actual reduced triple heights and finite radical polynomials.
t = symbols("t")
for p in (2, 3, 5, 7):
    pts = [Poly(t**i, t, modulus=p) for i in range(1, 7)]
    base = set()
    for i, j in combinations(range(6), 2):
        base.update(g.monic() for g, e in (pts[j]-pts[i]).factor_list()[1])
    for q in (p, p*p):
        lifted = [Poly(t**(i*q), t, modulus=p) for i in range(1, 7)]
        support = set()
        for i, j in combinations(range(6), 2):
            f0 = lifted[j]-lifted[i]
            check(f0 == (pts[j]-pts[i])**q)
            for g0, e in (pts[j]-pts[i]).factor_list()[1]:
                check(f0.rem(g0**(e*q)).is_zero)
                support.add(g0.monic())
        check(support == base)
        for i, j, k in combinations(range(6), 3):
            h = (pts[k]-pts[i]).degree()-(pts[k]-pts[i]).gcd(pts[j]-pts[i]).degree()
            f0 = lifted[k]-lifted[i]
            hq = f0.degree()-f0.gcd(lifted[j]-lifted[i]).degree()
            check(hq == q*h and h > 0)
            kill(hq == h)
for p in (2, 3, 5, 7, 11, 13, 17):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact and constant checks, {kills} adversarial mutations killed")
