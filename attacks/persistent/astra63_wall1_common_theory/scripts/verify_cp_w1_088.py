"""Wild mod-five abscissa fields, corrected Kummer parameter and Frey tests."""
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd
from subprocess import run
from sympy import symbols, Poly, expand, factorint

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


x, b, d, W = symbols("x b d W")
F = lambda X, Z: X**4-8*b*X*Z**3-b*Z**4
G = lambda X, Z: 4*X**3*Z+X**2*Z**2+4*b*Z**4
f, g = F(x, 1), G(x, 1)
q3 = 3*x**4+x**3+12*b*x+b
q4 = 2*x**6+x**5+40*b*x**3+10*b*x*x+b*x-16*b*b
H = expand(g*g*q4-q3**3)
check(expand(F(f, g)-x*G(f, g)+q3*H) == 0)
kill(expand(F(f, g)-x*G(f, g)-q3*H) == 0)
jinv = -b*(1+432*b)
param = expand(jinv*(1+744*jinv))
check(expand(param+b-312*b*b).coeff(b, 2) == 0)
kill(expand(jinv+b-312*b*b).coeff(b, 2) == 0)
T = Poly(H.subs({x: d+2*d*d, b: -d**5+312*d**10}), d)
check([T.nth(i) for i in range(10, 17)] == [0, 0, -15, -340, -3655, -23955, -101940])
R = Poly(H.subs({x: d+2*d*d, b: -d**5}), d)
kill(R.nth(15) % 5 == 0)
R = Poly(H.subs({x: d, b: -d**5+312*d**10}), d)
kill(R.nth(11) % 25 == 0)
for (i, k), c in Poly(H, x, b).terms():
    if (i, k) in ((10, 0), (5, 1)):
        check(c == 1)
        continue
    check(i+5*k >= 10)
    if i+5*k < 15:
        check(c % 5 == 0)
    if i+5*k == 15 and c % 5:
        check(i in (0, 5))
# Substituting b to precision d^15 is enough after division by d^10.
for (i, k), c in Poly(H, x, b).terms():
    if k:
        check(i+5*(k-1)+15 >= 20)


def val5(n):
    if n == 0:
        return 10**6
    v = 0
    while n % 5 == 0:
        n //= 5
        v += 1
    return v


def reduce5(coeff, q):
    a = list(coeff)
    for i in range(len(a)-1, 4, -1):
        a[i-5] += a[i]*q
    return a[:5]


def ord_gauss(coeff, q):
    s = val5(q)
    return min(Q(5*val5(v)+i*s, 5) for i, v in enumerate(reduce5(coeff, q)))


def lift_data(h, q):
    # Evaluate H(d+2d^2) and d H'(d+2d^2) exactly in Q[d]/(d^5-q).
    c = [0]*25
    e = [0]*25
    for i, w in enumerate(h):
        for j in range(i+1):
            c[i+j] += w*comb(i, j)*2**j
            if j < i:
                e[i+j] += w*i*comb(i-1, j)*2**j
    return ord_gauss(c, q)-2*val5(q), ord_gauss(e, q)-2*val5(q)


cases = [(s, u) for s in range(1, 16) for u in range(-17, 18) if u % 5]
inputs = [5**s*u for s, u in cases]
lines = [f"print(Vec(elldivpol(ellinit([1,0,0,0,{n}]),5)))" for n in inputs]
out = run(["gp", "-q", "-f"], input="\n".join(lines)+"\n",
          capture_output=True, text=True, check=True)
check(not out.stderr)
for n, l in zip(inputs, out.stdout.splitlines(), strict=True):
    h = list(reversed(list(map(int, l.strip()[1:-1].split(",")))))
    v = val5(n)
    j0 = -n*(1+432*n)
    q = j0*(1+744*j0)
    check(len(h) == 13 and h[10] == 1)
    check(val5(q) == v)
    check(val5(n+q-312*q*q) >= 3*v)
    f0, f1 = lift_data(h, q)
    check(f0 >= Q(7, 5) and f1 == 1)
    if v == 1:
        kill(lift_data(h, j0)[0] > Q(5, 4))
        kill(pow(1+744*j0, 4, 25) == 1)
    else:
        check(pow(1+744*j0, 4, 25) == 1)
check({pow(n, 5, 25) for n in range(25) if n % 5} ==
      {n for n in range(25) if pow(n, 4, 25) == 1})
for u in range(1, 25):
    if u % 5 == 0:
        continue
    for y in range(1, 25):
        if gcd(5*u, y) > 1:
            continue
        for e in (5, 10, 15):
            x = u*5**e
            a, b = x, y
            for a, b in ((x, y), (y, x), (y, x-y)):
                c = a+b
                L = a*a+a*b+b*b
                j0 = ((a*b*c//(5**e))**2*pow(256*L**3, -1, 25)) % 25
                w = u*pow(16*y, -1, 25) % 25
                check(j0 == w*w % 25)
                check((pow(j0, 4, 25) == 1) == ((w-w**5)//5 % 5 == 0))
                kill((pow(j0, 4, 25) == 1) == ((w-w**5)//5 % 5 != 0))
check(pow(pow(16, -1, 25), 4, 25) != 1)
check(pow(pow(16*11, -1, 25), 4, 25) == 1)
for p in (2, 3, 5, 7, 11, 13):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))
print(f"{len(cases)} independent fifth division polynomials and corrected lifts")

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
