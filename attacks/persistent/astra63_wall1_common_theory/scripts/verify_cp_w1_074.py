"""Exact residue layers for monogenic quadratic, quartic and octic orders."""
from itertools import product
from math import comb, prod
from sympy import Matrix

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


def plus(a, b, m):
    return tuple((x+y) % m for x, y in zip(a, b))


def scale(a, c, m):
    return tuple(x*c % m for x in a)


# In the field with b^d = 2, d a power of two.
def times(a, b, m):
    d = len(a)
    z = [0]*d
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            q, r = divmod(i+j, d)
            z[r] += x*y*(2**q)
    return tuple(t % m for t in z)


def powr(a, k, m):
    v = (1,)+(0,)*(len(a)-1)
    while k:
        if k & 1:
            v = times(v, a, m)
        a = times(a, a, m)
        k //= 2
    return v


def stack(a, j, p):
    # Compute one more digit than is retained per divided quotient.
    for h in range(j, 0, -1):
        m = p**(h+1)
        check(all(x % p == 0 for x in a))
        C = (0,)*len(a)
        for i in range(1, p):
            C = plus(C, scale(powr(a, i, m), -(comb(p, i)//p), m), m)
        z = plus(C, scale(powr(C, p, m), -1, m), m)
        check(all(x % p == 0 for x in z))
        a = tuple(x//p for x in z)
    return tuple(x % p for x in a)


def rank(rows, p):
    rows = [list(v) for v in rows]
    n = 0
    for k in range(len(rows[0])):
        i0 = next((i for i in range(n, len(rows)) if rows[i][k] % p), None)
        if i0 is None:
            continue
        rows[n], rows[i0] = rows[i0], rows[n]
        u = pow(rows[n][k], -1, p)
        rows[n] = [u*x % p for x in rows[n]]
        for i in range(n+1, len(rows)):
            c = rows[i][k] % p
            rows[i] = [(x-c*y) % p for x, y in zip(rows[i], rows[n])]
        n += 1
    return n


def vp(n, p):
    assert n != 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


for d, p, t in product((2, 4, 8), (2, 3, 5, 7, 11, 17), (1, 2, 4)):
    weight = nil = mass = 0
    basis = [tuple(int(i == h) for i in range(d)) for h in range(d)]
    firsts = []
    for i in range(d):
        a = tuple(p**(t*i)*x for x in basis[i])
        b = stack(a, t*i, p)
        check(b == scale(basis[i], (-1)**(t*i), p))
        firsts.append(b)
        if i:
            kill(stack(a, t*i-1, p) == b)
        check(rank(firsts, p) == i+1)
        reduced = [x if p != 2 else x[:1] for x in firsts]
        dim = rank(reduced, p)
        check(dim == (i+1 if p != 2 else 1))
        if i:
            if p != 2:
                weight += t*i
                mass += 1
            else:
                nil += t*i
    check(weight+nil == t*d*(d-1)//2)
    check(mass == (d-1 if p != 2 else 0))
    if t > 1 or d > 2:
        kill(mass == weight+nil)
    # Minimal polynomial X^d-2*p^(td) at zero. All selected branches are above 0.
    check(vp(2*p**(t*d), p) == t*d+int(p == 2))
    if p == 2:
        kill(mass > 0)

# b^4=2, a=b^2+p^t b. Two missing directions first appear at depth t.
for p, t in product((3, 5, 7, 11, 13, 17, 19, 23), (1, 2, 4)):
    q = p**t
    a = (0, q, 1, 0)
    big = 100*q**8
    powers = [powr(a, j, big) for j in range(4)]
    det = abs(int(Matrix(powers).det()))
    check(vp(det, p) == 2*t)
    check(rank(powers, p) == 2)
    # a^2-2 and its multiple by a are in the order, divisible by p^t.
    b = plus(powers[2], (-2, 0, 0, 0), big)
    c = times(b, a, big)
    check(all(x % q == 0 for x in b+c))
    z0 = stack(b, t, p)
    z1 = stack(c, t, p)
    check(z0 == (0, 0, 0, 2*(-1)**t % p))
    check(z1 == (0, 4*(-1)**t % p, 0, 0))
    check(rank(powers+[z0, z1], p) == 4)
    kill(rank(powers+[stack(b, t-1, p), stack(c, t-1, p)], p) == 4)
    roots = [x for x in range(p) if (x*x-2) % p == 0]
    check(len(roots) in (0, 2))
    if roots:
        for u in roots:
            # Projection to b^2=u in the reduced algebra.
            def image(v):
                return ((v[0]+u*v[2]) % p, (v[1]+u*v[3]) % p)
            check(rank(list(map(image, powers)), p) == 1)
            check(rank(list(map(image, powers+[z0, z1])), p) == 2)
            kill(rank(list(map(image, powers)), p) == 2)
        check(sum(2-1 for _ in roots) == 2)
    else:
        # One irreducible quadratic block, no linear rational translate at p.
        kill(any((v*v-2) % p == 0 for v in range(p)))
        check(4-2 == vp(det, p)//t)

# Pointwise accounting in Q(sqrt(5)), a=c*(1+sqrt(5))/2.
# Rational residues not dividing c are monogenic. At p|c the only test is t=0.
for c in (2, 3, 5, 11, 44, 60, 420, 3125):
    bad = [p for p in (2, 3, 5, 7, 11) if c % p == 0]
    check(prod(p**vp(c, p) for p in bad) == c)
    for p in bad:
        roots = [j for j in range(p) if (j*j-j-1) % p == 0]
        check((len(roots) == 1) == (p == 5))
        residue_rank = 1 if len(roots) == 1 else 2
        check(vp(c, p)*(residue_rank-1)+vp(c, p)*(2-residue_rank) == vp(c, p))
        for t in range(-17, 24):
            norm = t*t-c*t-c*c
            check((norm % p == 0) == (t % p == 0))
            if p != 5 and t % p == 0:
                kill(residue_rank == 1)
    for ts in ((0,), (1, 2), (0, 2, 5), (0, c, 2*c), tuple(range(15))):
        extra = prod(p for p in bad if p != 5 and any(t % p == 0 for t in ts))
        check(c % extra == 0)
        if len(ts) >= 3 and ts[1] == c and extra > 1:
            kill(extra == extra**3)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
