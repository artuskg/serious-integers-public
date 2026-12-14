"""Exact content of the two-chord quadratic on rational abscissae."""
from math import comb, gcd, isqrt
from fractions import Fraction as Q
from random import Random
from sympy import factorint, symbols, expand, cancel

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


def vp(m, p):
    if m == 0:
        return 10**7
    v = 0
    while m % p == 0:
        m //= p
        v += 1
    return v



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

def label_contacts(a, b, x):
    X, V = x.numerator, x.denominator
    return gcd(X, a), gcd(X, b), gcd(X-a*V, a+b)


def polynomial(x, y, d, g):
    X, V = x.numerator, x.denominator
    Y, W = y.numerator, y.denominator
    A = (X*W-Y*V)**2
    S = 2*(X*W+Y*V)*(X*Y+d*g*V*W)-4*(d+g)*X*Y*V*W
    T = (X*Y-d*g*V*W)**2
    return A, S, T


def chord_parameters(x, y, a, b):
    A, B, C = label_contacts(a, b, x)
    D, E, F = label_contacts(a, b, y)
    H = gcd(A, D)*gcd(B, E)*gcd(C, F)
    d1 = vp(A*B*C, 2)
    d2 = vp(D*E*F, 2)
    omega = 2 if 0 < d1 == d2 < vp(a*b*(a+b), 2) else 1
    return H, omega


def checkpair(x, y, a, b, plus=None, minus=None):
    A, S, T = polynomial(x, y, a, -b)
    H, omega = chord_parameters(x, y, a, b)
    G = gcd(A, S, T)
    check(G == (H*omega)**2)
    if omega == 2:
        kill(G == H*H)
    if plus is not None:
        P, Q0 = plus.numerator, plus.denominator
        U, W = minus.numerator, minus.denominator
        check(A == G*Q0*W)
        check(S == G*(P*W+U*Q0))
        check(T == G*P*U)
        check(isqrt(Q0*W)**2 == Q0*W)
        if Q0 != W:
            kill(A == G*Q0**2)
    return omega

x, y, a, b, z, r = symbols("x y a b z r")
f = lambda x: x*(x-a)*(x+b)
A = (x-y)**2
S = 2*(x+y)*(x*y-a*b)-4*(a-b)*x*y
T = (x*y+a*b)**2
check(expand(S-2*((a-b-x-y)*A+f(x)+f(y))) == 0)
check(expand(S*S-4*A*T-16*f(x)*f(y)) == 0)
kill(expand(S*S-4*A*T+16*f(x)*f(y)) == 0)
D, G = -a, -a-b
X, Y = x-a, y-a
Sp = 2*(X+Y)*(X*Y+D*G)-4*(D+G)*X*Y
Tp = (X*Y-D*G)**2
check(expand(A*(z+a)**2-S*(z+a)+T-(A*z*z-Sp*z+Tp)) == 0)
rng = Random(102771)
counts = [0, 0]
for _ in range(35000):
    a, b = rng.randint(1, 300), rng.randint(1, 200)
    if gcd(a, b) != 1:
        continue
    x = Q(rng.randint(-3000, 3000), rng.randint(1, 70))
    y = Q(rng.randint(-3000, 3000), rng.randint(1, 70))
    if x == y:
        continue
    omega = checkpair(x, y, a, b)
    counts[omega-1] += 1
print("rational pairs by parity", counts)
paths = tested = 0
for a, b in ((1, 1), (3, 1), (8, 1), (9, 7), (27, 5),
             (81, 64), (512, 17), (128, 115), (5**6, 3**4)):
    for i in range(20):
        x = Q(rng.randint(-300, 500), rng.randint(1, 12))
        if x in (0, a, -b):
            continue
        pts = multiple(x, a, b, 18)
        if not pts or 0 in pts[1:] or len(set(pts[1:])) != 18:
            continue
        for n in range(1, 10):
            for m in range(1, n):
                checkpair(pts[n], pts[m], a, b, pts[n+m], pts[n-m])
                tested += 1
            for r in (0, a, -b):
                # Each resulting abscissa is the same order-two translate.
                delta, gamma = [t-r for t in (0, a, -b) if t != r]
                out = r+delta*gamma/(pts[n]-r)
                checkpair(pts[n], Q(r), a, b, out, out)
        paths += 1
print(f"{paths} paths, {tested} multiple pairs, {27*paths} root pairs")
check(counts[1] > 50)
check(paths > 100)
for p in (2, 3, 5, 7, 11, 13, 17):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))
check(chord_parameters(Q(5), Q(9), 3, 1) == (2, 2))
kill(chord_parameters(Q(5), Q(13), 3, 1) == (2, 1))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
