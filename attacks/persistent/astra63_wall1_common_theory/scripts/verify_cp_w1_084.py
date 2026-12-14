"""Minimum j height with arbitrary exact poles and prescribed smooth reductions."""
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, prod
from sympy import Poly, symbols, factorint, primerange, expand
from sympy.ntheory.modular import crt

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


x, B, t = symbols("x B t")
d = 1728*B-125*t
A, C = 15*t*d, 2*t*d*d
D = -16*(4*A**3+27*C**2)
check(expand(D+1728**2*t*t*B*d**3) == 0)
check(expand(B*(-48*A)**3-125*t*D) == 0)
kill(expand(D+1728**2*t*B*d**3) == 0)


def val5(n):
    v = 0
    while n % 5 == 0:
        n //= 5
        v += 1
    return v


for w in range(-200, 201):
    if w == 0 or w % 5 == 0:
        continue
    for k in range(-8, 9):
        z = w*Q(5)**k
        j = (z*z+10*z+5)**3/z
        v = val5(j.numerator)-val5(j.denominator)
        check(v == (5*k if k <= 0 else 3-k))
        kill(v == 3)
check([b for b in range(1, 125) if b % 5 and b % 32 == 0] == [32, 64, 96])
for b in range(1, 125):
    if b % 5 == 0:
        continue
    for v in range(1, 4):
        if b % (v**5):
            continue
        for u in range(-40, 41):
            if not u or gcd(u, v) != 1:
                continue
            F = u*u+10*u*v+5*v*v
            check(gcd(F, v) == 1)
            if F < 0:
                check(abs(F) >= 3 and -18 <= u <= -1)
            kill(u*v**5 == b*F**3)
check(pow(32, -1, 11) == 10)
check({pow(u, 5, 11) for u in range(1, 11)} == {1, 10})
kill(125 % 11 in {pow(u, 5, 11) for u in range(1, 11)})


def dup(X, Z, a, c):
    return (X**4-2*a*X*X*Z*Z-8*c*X*Z**3+a*a*Z**4,
            4*Z*(X**3+a*X*Z**2+c*Z**3))


def jmod(a, c, p):
    return 1728*4*a**3*pow(4*a**3+27*c*c, -1, p) % p


for j, a, c, coeff in [(-1, 5, 3, [1, 5, 4, -2, -2, 4]),
                       (4, 8, 6, [1, 0, -4, 4, 3, -5]),
                       (-4, 6, 9, [1, 1, -2, -5, -3, 2])]:
    check(jmod(a, c, 11) == j % 11)
    f = Poly.from_list(coeff, gens=x, modulus=11)
    q = Poly(x, x, modulus=11)
    r = q
    for i in range(1, 6):
        r = (r**11).rem(f)
        check((r == q) == (i == 5))
    check(f.is_irreducible)
    y, w = dup(x, 1, a, c)
    U, V = dup(y, w, a, c)
    H = Poly(U-x*V, x, modulus=11)
    check(H.rem(f).is_zero)
    for h in (w, V, y-x*w, H.diff().as_expr()):
        kill(Poly(h, x, modulus=11).rem(f).is_zero)
    kill(Poly(U+x*V, x, modulus=11).rem(f).is_zero)
    for h in range(1, 11):
        Y, W = dup(h*x, 1, h*h*a, h**3*c)
        check(expand(Y*w-h*W*y) == 0)

# The exact sieve and the uniform constants, including the fifth-power branch.
for p in primerange(7, 10000):
    check(4*p <= (p-1)**2)
check(25*6 < 13**2 and 125*13 == 1625)
for b in range(1, 420):
    if b % 5 == 0:
        continue
    for L in (1, 7, 11, 77):
        P = [p for p in factorint(5*b) if L % p]
        density = prod(Q(p-1, p) for p in P)
        check((2**len(P)/density)**2 <= 150*b)
        for h in (1, 2, 5):
            n = 53*b
            count = sum(gcd(m, 5*b) == 1 for m in range(h if L > 1 else 1, n+1, L))
            check(abs(count-Q(n, L)*density) <= 2**len(P))

# Interpolate actual linear reductions. Both perfect-fifth witnesses occur.
for b in (2**40*3, 2**50, 11**15, 11**10*3**5, 2**25*3**15*11**5):
    facts = factorint(b)
    fifth = all(e % 5 == 0 for e in facts.values())
    S = [7, 13] if fifth else [7, 11, 13]
    M = prod(S)
    L = 11*M if fifth else M
    check(b > (1625*L)**2)
    for aa, cc in product(range(1, 8), range(1, 8)):
        if gcd(aa*cc*(4*aa**3+27*cc**2), M) != 1:
            continue
        j0 = [jmod(aa, cc, p) for p in S]
        residues = [v*b*pow(125, -1, p) % p for p, v in zip(S, j0)]
        u = int(crt(S+([11] if fifth else []), residues+([1] if fifth else []))[0])
        while gcd(u, 5*b) > 1:
            u += L
        check(125*u <= b)
        j = Q(125*u, b)
        check(j.denominator == b and val5(j.numerator) == 3)
        d = 1728*b-125*u
        a, c = 15*u*d, 2*u*d*d
        h = int(crt(S, [cc*a*pow(c*aa, -1, p) % p for p in S])[0])
        check((a*h*h-aa) % M == 0 and (c*h**3-cc) % M == 0)
        kill((a*(2*h)**2-aa) % M == 0)
        if fifth:
            if b % 11 == 0:
                check(125*u % 11 == 4)
            else:
                check(jmod(a, c, 11) in (4, 7))

for p in (2, 3, 5, 7, 11, 13):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
