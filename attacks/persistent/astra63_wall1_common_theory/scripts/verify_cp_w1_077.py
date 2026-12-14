"""Finite logarithmic norms on elliptic curves, with no elliptic library."""
from fractions import Fraction as Q
from itertools import product
from sympy import expand, symbols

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


X, Y, Z, L, T, U, k = symbols("X Y Z L T U k")
r = L**2/3
a = 2*L*T-3*r**2
b = T**2-r**3-a*r
f = X**3+a*X+b
check(expand(3*r**4+6*a*r*r+12*b*r-a*a) == 0)
D, C = 2*L/U, 2*T/U**3
check(expand((T+L*U**2*X+U**3*Y)**2-f.subs(X, r+U**2*X)
             - U**6*(Y**2+D*X*Y+C*Y-X**3)) == 0)
check(expand(U**4*(D**4-24*D*C)+48*a) == 0)
check(expand(U**12*C**3*(D**3-27*C)+16*(4*a**3+27*b**2)) == 0)
kill(expand(U**4*(D**4-12*D*C)+48*a) == 0)
kill(expand(U**12*C**3*(D**3+27*C)+16*(4*a**3+27*b**2)) == 0)
r = -U**2*(1+k)/3
f = expand((X-r)*(X-r-U**2)*(X-r-k*U**2))
a, b = f.coeff(X, 1), f.coeff(X, 0)
check(expand(f-X**3-a*X-b) == 0)
check(expand(f.subs(X, r+U**2*X)-U**6*X*(X-1)*(X-k)) == 0)
check(expand(-48*a-16*(k*k-k+1)*U**4) == 0)
check(expand(-16*(4*a**3+27*b**2)-16*k*k*(1-k)**2*U**12) == 0)
kill(expand(-48*a-16*(k*k+k+1)*U**4) == 0)
a1, a2, a3, a4, a6 = symbols("a1 a2 a3 a4 a6")
H = Y**2*Z+a1*X*Y*Z+a3*Y*Z**2-X**3-a2*X**2*Z-a4*X*Z**2-a6*Z**3
check(expand(X*H.diff(X)+Y*H.diff(Y)+Z*H.diff(Z)-3*H) == 0)
check(H.diff(Z).subs({X: 0, Y: 1, Z: 0}) == 1)
F = H.subs(Z, 1)
R, S = F.diff(X), F.diff(Y)
DR, DS = R.diff(X)*S-R.diff(Y)*R, S.diff(X)*S-S.diff(Y)*R
check(expand(DR+R.diff(Y)*R-R.diff(X)*S) == 0)
check(expand(DS+S.diff(Y)*R-S.diff(X)*S) == 0)
det = R.diff(X)*S.diff(Y)-R.diff(Y)*S.diff(X)
check(expand(det+12*X+4*a2+a1**2) == 0)
kill(expand(det+12*X+4*a2) == 0)

# Hessian invertibility and the choice of logarithmic generator.
for p in [2, 3, 5, 7, 11, 13, 17, 19]:
    for x, z in product(range(p), repeat=2):
        if p == 2:
            if (x, z) == (0, 0):
                continue
            d = z**3*(x**3-27*z)
            c = x**4-24*x*z
            h11, h12, h22 = 0, x, 2
        else:
            d, c = 16*z*z*(1-z)**2, 16*(z*z-z+1)
            if d % p == 0:
                r = z
                check((r*(r-1)*(r-z)) % p == 0)
                check((3*r*r-2*(1+z)*r+z) % p == 0)
            h11, h12, h22 = -6*z+2*(1+z), 0, 2
        check(d % p != 0 or c % p != 0)
        if d % p:
            continue
        check((h11*h22-h12**2) % p != 0)
        for i, j in product(range(p), repeat=2):
            if (i, j) == (0, 0):
                continue
            a, b = h11*j-h12*i, h12*j-h22*i
            check(a % p != 0 or b % p != 0)
            if a % p == 0:
                kill(b % p == 0)


def ordp(n, p):
    if not n:
        return 10**6
    if isinstance(n, Q):
        return ordp(n.numerator, p)-ordp(n.denominator, p)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def fee(a, b, c, p):
    return (Q(min(ordp(-16*(4*a**3+27*b**2), p), 3*ordp(-48*a, p)), 12)
            - ordp(c, p))


for a, b in product(range(-15, 16), repeat=2):
    delta = -16*(4*a**3+27*b*b)
    if not delta:
        continue
    for p in [2, 3, 5, 7, 11, 13, 31]:
        v = fee(a, b, 1, p)
        Qj = Q((-48*a)**3, delta)
        check(v == Q(ordp(delta, p)+min(0, ordp(Qj, p)), 12))
        for s in [Q(p), Q(1, p)]:
            check(fee(a*s**4, b*s**6, s, p) == v)
            kill(fee(a*s**4, b*s**6, 1/s, p) == v)
        for e in [2, 3, 4, 12, 24]:
            check((e*v-e*ordp(6, p))/e == fee(a, b, 6, p))
            if v:
                kill(e*v == v)

# A direct split-model check includes good, nodal and nonintegral equations.
for p in [2, 3, 5, 7, 13]:
    for i, j in product(range(-3, 4), repeat=2):
        x, z = Q(p)**i, Q(p)**j
        if p == 2:
            l, t = x/2, z/2
            r = l*l/3
            a = 2*l*t-3*r*r
            b = t*t-r**3-a*r
            v = min(i, Q(j, 3))
        else:
            if x == z:
                continue
            r = -(x+z)/3
            a = x*z-3*r*r
            b = -r*(r+x)*(r+z)
            v = Q(min(i, j), 2)
        if 4*a**3+27*b*b:
            check(fee(a, b, 1, p) == v)
check(fee(1, 1, 1, 2) == Q(1, 3))
check(fee(1, 1, 1, 31) == 0)
kill(fee(1, 1, 1, 31) == Q(1, 12))
kill(fee(1, 1, 1, 2) == 0)
check(fee(0, 1, 1, 3) == Q(1, 4))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
