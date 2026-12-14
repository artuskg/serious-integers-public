"""Bounded projective charts. Check elimination, a bad extra component, and exact size inequalities."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from sympy import Poly, symbols, expand, cancel, rem, factor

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


# Reducing a nonmonic relation: retain the same denominator for every exponent.
X, z, U, Y, Z = symbols("X z U Y Z")
for d in range(1, 5):
    coeff = [(j+1)*X**2+(2-j)*X+1 for j in range(d+1)]
    P = Poly(sum(a*z**j for j, a in enumerate(coeff)), z)
    a = coeff[-1]
    L = sum(sum(abs(b) for b in Poly(t, X).all_coeffs()) for t in coeff)
    v = [1]+[0]*(d-1)
    D = 7
    for e in range(D+1):
        out = [expand(w*a**(D-e)) for w in v]
        red = sum(w*z**j for j, w in enumerate(out))
        check(rem(Poly(a**D*z**e-red, z), P).is_zero)
        check(all(Poly(w, X).degree() <= 2*D for w in out))
        check(sum(sum(abs(b) for b in Poly(w, X).all_coeffs()) for w in out) <= L**D)
        if e > 0:
            kill(rem(Poly(a**(D-1)*z**e-red, z), P).is_zero)
        v = [expand((a*v[j-1] if j else 0)-v[-1]*coeff[j]) for j in range(d)]

# Actual branch xy=1 of (xy-1)(y-x)=0. Low projection (U, x+v y), high xy.
# Homogenized relation below contains a non-monic extraneous factor.
V, A = symbols("V A")
good = U*Z-A
extra = (1+V)**2*A*Z-U*Y**2
R = expand(good*extra)
check(Poly(R, Z).degree() == 2)
kill(Poly(R, Z).degree() == 3)
check(expand(R.subs({A: U, Y: X+V/X, Z: 1})) == 0)
check(expand(R.subs({A: U, Y: X+V*X, Z: X**2})) == 0)
kill(expand(good.subs({A: U, Y: X+V*X, Z: X**2})) == 0)
for u, v in product(range(1, 5), range(4)):
    p = Poly(R.subs({U: u, V: v}), A, Y, Z)
    h = Poly(good.subs(U, u), A, Y, Z)
    check(p.rem(h).is_zero)
    check(h.coeff_monomial(Z) == u)
    kill(p.coeff_monomial(Z**3) != 0)
    # Kronecker substitution in base D+1 for degree D=3.
    k = symbols("k")
    image = lambda f, base: Poly(f.as_expr().subs({A: k, Y: k**base, Z: k**(base**2)}), k)
    check(image(p, 4).rem(image(h, 4)).is_zero)
    check(sum(abs(b) for b in image(p, 4).all_coeffs()) == sum(abs(b) for b in p.coeffs()))
    if u == 1:
        kill(image(Poly(A**3-Y, A, Y, Z), 3).as_expr() != 0)

# Rational affine charts x and m/x, with arbitrary numerator and denominator.
def vp(q, p):
    a, b = abs(q.numerator), q.denominator
    n = 0
    while a % p == 0:
        n += 1
        a //= p
    while b % p == 0:
        n -= 1
        b //= p
    return n


for a, b, c, d in product(range(1, 10), repeat=4):
    m = Q(a, b)
    x, y = Q(c, d), m/Q(c, d)
    check(min(max(1, x), max(1, y)) <= max(1, m.numerator))
    for p in (2, 3, 5):
        needed = min(max(0, -vp(x, p)), max(0, -vp(y, p)))
        check(needed <= vp(Q(m.denominator), p))
        if needed:
            kill(needed <= vp(Q(m.numerator), p))

# Bounds with only integer comparisons. Never materialize the final exponential towers.
for t in range(2, 80):
    n, g, l, c = t-1, t-1, t*t, t**t
    f = g**l*(g*l+n+1)**n
    D = 1+factorial(n+1)*f
    A0 = f*D**n
    P0 = D*(A0+1)
    H = (D+1)**(n+2)
    check(D.bit_length() <= 8*t**3+1)
    check(A0.bit_length() <= 8*t**4+1)
    check(P0.bit_length() <= 13*t**4+1)
    check(H.bit_length() <= 13*t**4+1)
    B0 = (A0+1)*(A0+1).bit_length()+A0*D*(g*l+c.bit_length())+P0*(2*P0).bit_length()
    check(B0.bit_length() <= 15*t**4+1)
    check((B0+H*(B0+2)+(2*P0*c).bit_length()).bit_length() <= 30*t**4)
    check(D > factorial(n+1)*f)
    kill((D-1) > factorial(n+1)*f)
    if t < 9:
        check(comb(D+n+1, n+1) > A0)
        check(g**l*comb(g*l*D+n, n) <= A0)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(pow(p, 2, p) != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
