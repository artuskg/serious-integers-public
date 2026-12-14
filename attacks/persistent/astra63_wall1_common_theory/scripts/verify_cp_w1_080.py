"""Integral smooth multipliers, descent and the shape of the wild correction."""
from fractions import Fraction as Q
from itertools import product
from math import gcd
from subprocess import run
from sympy import symbols, expand, diff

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


x, y, a, b, c, d, h = symbols("x y a b c d h")
r, t, X, Y = symbols("r t X Y")


def F(x, y):
    return y*y+d*x*y+c*y-x**3-a*x*x-h*x-b


# Translate the critical point, allowing wild residue characteristic.
f = F(x, y)
fr, ft = [diff(f, u).subs({x: r, y: t}) for u in [x, y]]
shift = expand(F(X+r, Y+t)-F(r, t)-fr*X-ft*Y)
check(expand(shift-Y*Y-d*X*Y+X**3+(a+3*r)*X**2) == 0)
check(expand(diff(fr, r)*diff(ft, t)-diff(fr, t)*diff(ft, r)
             +d**2+4*(a+3*r)) == 0)
kill(expand(shift-Y*Y-d*X*Y+X**3+a*X**2) == 0)
# Generic differential in the chart around infinity with extra denominators.
U, V, l = symbols("U V l")
g = V-U**3-a*U*V**2-b*V**3
g1 = V-l**2*(U**3+a*U*V**2+b*V**3)
check(expand(g.subs({U: l*U, V: l*V})-l*g1) == 0)
check(expand(diff(g, V).subs({U: l*U, V: l*V})-diff(g1, V)) == 0)
kill(expand(g.subs({U: l*U, V: l*V})-l*g) == 0)
for e2, e3 in [(0, 0)]+[(j, 0) for j in range(1, 18)]+[(0, j) for j in range(1, 18)]:
    for i, j in product(range(27), range(28)):
        m = min(i//4, j//6)
        A, B = i-4*m, j-6*m
        check(0 <= min(A, B) and (A <= 3 or B <= 5))
        x, y = 2*e2+3*i, 3*e3+2*j
        for extra in ([0, 1, 10, 501] if x == y else [0]):
            delta = 4*e2+min(x, y)+extra
            c4 = 4*e2+e3+i
            beta = Q(min(delta, 3*c4), 12)
            check(m <= beta <= m+Q(5, 6)+e2+Q(e3, 2))
            check(m <= int(beta) <= m+e2+e3)
            if not e2 and not e3:
                check(int(beta) == m)
            for e in [2, 3, 12, 24]:
                # A generator of relative differentials stays a generator.
                v = -int(beta)
                check(e*v+e*beta >= 0)
                kill(e*(v-1)+e*beta >= 0)
                if beta.denominator != 1:
                    kill(e*v+e*beta == 0)
# Independent comparisons with integral local changes of model.
curves = []
for A, B in product(range(-7, 8), repeat=2):
    if 4*A**3+27*B*B:
        for s in (1, 6, 25):
            curves.append((A*s**4, B*s**6))
# Short equations coming from generalized integral models by clearing 2 and 3.
for m in [1, 2, 4, 5, 7, 11, 13, 16, 29]:
    # y^2+xy+y = x^3 + m*x + 1
    b2, b4, b6 = 1, 1+2*m, 5
    c4 = b2*b2-24*b4
    c6 = -b2**3+36*b2*b4-216*b6
    curves.append((-27*c4, -54*c6))
gp = "V="+str([list(w) for w in curves])+";\n"
gp += "for(i=1,#V,E=ellinit(V[i]);M=ellminimalmodel(E,&z);print([z[1],M.disc,M.c4]))\n"
out = run(["gp", "-q", "-f"], input=gp, text=True, capture_output=True, check=True)
check(out.stderr == "" and len(out.stdout.splitlines()) == len(curves))


def vp(a, p):
    if a == 0:
        return 10**6
    k = 0
    while a % p == 0:
        a //= p
        k += 1
    return k


seen = set()
for (A, B), line in zip(curves, out.stdout.splitlines(), strict=True):
    u, disc, c4 = map(int, line[1:-1].split(","))
    check(disc*u**12 == -16*(4*A**3+27*B**2))
    check(c4*u**4 == -48*A)
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 29, 31]:
        m = min(vp(A, p)//4, vp(B, p)//6)
        beta = Q(min(vp(disc, p), 3*vp(c4, p)), 12)+vp(u, p)
        check(m <= vp(u, p) <= int(beta) <= m+(p in (2, 3)))
        if gcd(disc, c4) % p:
            check(beta == vp(u, p))
        if m < vp(u, p):
            seen.add(p)
            kill(vp(u, p) == m)
check(seen == {2, 3})
# Multiplier and norm scaling for a form c*omega, at a fixed extension prime.
for m, e, v, f in product(range(9), range(1, 10), range(-3, 4), range(1, 6)):
    check((m*e-v*e)*f+v*e*f == e*f*m)
    if v:
        kill((m*e+v*e)*f+v*e*f == e*f*m)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
