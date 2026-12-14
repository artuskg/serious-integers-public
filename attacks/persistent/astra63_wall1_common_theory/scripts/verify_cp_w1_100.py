"""Primitive cubic factors, dyadic parity and heights of multiples."""
from fractions import Fraction as Q
from math import comb, gcd
from random import Random
from sympy import factorint, symbols, expand
from mpmath import mp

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


def contact(X, V, a, b, p, e):
    r = 0 if a*b % p == 0 else a
    return min(vp(X-r*V, p), e)


def loss(t, e, p):
    base = Q(t*(2*e-t), 4*e)
    if p != 2:
        return base
    if e <= 4:
        if (e, t) == (2, 1):
            return Q(5, 8)
        return min(Q(t, 2), Q(e, 4))
    E = e-4
    r = min(E, max(0, t-2))
    return Q(min(t, 2), 2)+Q(r*(2*E-r), 4*E)


def step(t, e, p):
    if not t:
        return (0, 0)
    if p != 2:
        return (2*t, 2*min(t, e-t))
    if t == e:
        return (2*e, 0)
    if 2*t == e:
        return (2*t+2, e)
    d = min(4*t, 2*e)
    w = min(d, 2*t+2)
    return (w, min(e, d-w))


def dup(X, V, a, b):
    return (X*X+a*b*V*V)**2, 4*X*V*(X-a*V)*(X+b*V)


def vp(m, p):
    if m == 0:
        return 10**7
    v = 0
    while m % p == 0:
        m //= p
        v += 1
    return v



def bern(t):
    x = t % 1
    return x*x-x+Q(1, 6)


def energy(xs, d):
    size = len(xs)
    h = [0]*d
    for x in xs:
        h[x % d] += 1
    running = 0
    totals = []
    for n in h:
        running += n*d-size
        totals.append(running)
    assert running == 0
    # totals/d are partial sums of the centered histogram.
    return Q(d*sum(t*t for t in totals)-sum(totals)**2, d**3)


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

def residual(x, a, b):
    X, V = x.numerator, x.denominator
    Y, Z = X-a*V, X+b*V
    A, B, C = gcd(X, Y), gcd(X, Z), gcd(Y, Z)
    u, v, w = X//(A*B), Y//(A*C), Z//(B*C)
    assert X == A*B*u and Y == A*C*v and Z == B*C*w
    return X, V, Y, Z, A, B, C, u, v, w





mp.dps = 55
x, y, z = symbols("x y z")
check(expand(x*x+(x-y)*(z-x)-(x*y+x*z-y*z)) == 0)
check(expand(x*x-2*x*(x-y)-(x-y)*(z-x)-(x*y-x*z+y*z)) == 0)
check(expand(x*x+2*x*(z-x)-(x-y)*(z-x)-(-x*y+x*z+y*z)) == 0)
kill(expand(x*x+(x-y)*(z-x)-(x*y+x*z+y*z)) == 0)
rng = Random(100033)
cases = 0
parities = [0, 0]
products = 0
for _ in range(30000):
    a, b = sorted((rng.randint(1, 300), rng.randint(1, 300)), reverse=True)
    if gcd(a, b) != 1:
        continue
    x = Q(rng.randint(-5000, 5000), rng.randint(1, 100))
    if x in (0, a, -b):
        continue
    X, V, Y, Z, A, B, C, u, v, w = residual(x, a, b)
    check((A, B, C) == (gcd(X, a), gcd(X, b), gcd(Y, a+b)))
    check(gcd(A, B) == gcd(B, C) == gcd(A, C) == 1)
    check(gcd(u, v) == gcd(v, w) == gcd(u, w) == 1)
    e = vp(a*b*(a+b), 2)
    t = vp(A*B*C, 2)
    omega = 2 if 0 < t < e else 1
    parities[omega-1] += 1
    f, g = dup(X, V, a, b)
    G = gcd(f, g)
    check(G == (omega*A*B*C)**2)
    if omega == 2:
        kill(G == (A*B*C)**2)
    else:
        kill(G == (2*A*B*C)**2)
    x2 = Q(f, g)
    check(x2.denominator == (2//omega)**2*V*abs(u*v*w))
    r, s, t0 = A*u*v, B*u*w, C*v*w
    sign = 1 if g > 0 else -1
    for num, root in zip((x2.numerator, x2.numerator-a*x2.denominator,
                          x2.numerator+b*x2.denominator),
                         (r+s-t0, r-s+t0, -r+s+t0)):
        check(root % omega == 0)
        check(num == sign*(root//omega)**2)
    cases += 1
    if products >= 240:
        continue
    pts = multiple(x, a, b, 16)
    if not pts or 0 in pts[1:]:
        continue
    for n in range(1, 9):
        for m in range(1, 16//n+1):
            check(pts[m*n].denominator % pts[n].denominator == 0)
            check(max(1, abs(pts[m*n])/a)*8*m*m >= max(1, abs(pts[n])/a))
        _, _, _, _, _, _, _, u1, v1, w1 = residual(pts[n], a, b)
        check(pts[2*n].denominator % (pts[n].denominator*abs(u1*v1*w1)) == 0)
    products += 1
print(f"{cases} primitive triples of factors, dyadic branches {parities}, {products} paths")
check(parities[1] > 500)
check(products == 240)
for d in range(1, 24):
    for r in range(d):
        x = Q(r, d)
        for K in range(2, 19):
            bsum = sum(2*(K-j)*bern(j*x) for j in range(1, K))
            check(bsum >= -Q(K, 6))
            if bsum < 0:
                kill(bsum >= 0)
for j in range(-1, 700):
    H = max(mp.log(2), mp.mpf(2)**(mp.mpf(j)/10))
    base = (mp.log(2+H)**2/(256*H**2))**(mp.mpf(1)/3)
    kap = max(base, 1/H)
    check(mp.log(2+H)/H <= 8*kap)
    for n in (1, 2, 7, 23, 113):
        T = n**(mp.mpf(2)/3)*kap
        if T <= 1:
            K = 1+int(mp.ceil(1/T))
            check(K <= 3/T+mp.mpf("1e-30"))
            check(mp.log(8*K*K)/(2*H) <= 11*kap)
            price = K*K*T**3/(3*2**35)+kap+1/(6*mp.mpf(K-1))+mp.log(8*K*K)/(2*H)
            check(price <= 13*T)
for p in (2, 3, 5, 7, 11, 13, 17):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact or high-precision checks, {kills} adversarial mutations killed")
