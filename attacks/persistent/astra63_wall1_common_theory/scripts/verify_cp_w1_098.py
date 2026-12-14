"""Frey contact bound with real reflection and a selected local arc."""
from fractions import Fraction as Q
from math import gcd, comb
from random import Random
from sympy import symbols, factorint, cancel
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


def mf(t):
    return mp.mpf(t.numerator)/t.denominator


def dist(t):
    return abs(t-round(t))


def normlog(a, b, x):
    X, V = x.numerator, x.denominator
    for _ in range(5):
        X, V = dup(X, V, a, b)
    return mp.log(abs(X))/(2*4**5)


def parameters(a, b, x):
    w = {}
    angles = {}
    total = mp.mpf(0)
    for p, e in factorint(a*b*(a+b)).items():
        t = contact(x.numerator, x.denominator, a, b, p, e)
        total += mf(loss(t, e, p))*mp.log(p)
        h = 2 if p == 2 else 0
        E = max(0, e-2*h)
        if E:
            w[p] = E*mp.log(p)
            angles[p] = Q(min(E, max(0, t-h)), E)
    return w, angles, total


def realphase(a, b, x):
    f, g = dup(x.numerator, x.denominator, a, b)
    if g > 0:
        A, C = a, b
    else:
        A, C = b, a
    X = abs(mp.mpf(f)/g)
    m = -mp.mpf(C)/A
    omega = mp.ellipk(m)/mp.sqrt(A)
    z = mp.ellipf(mp.asin(mp.sqrt(A/X)), m)/mp.sqrt(A)
    check(X > A)
    check(omega <= 2*(1+mp.log(mp.mpf(a)/b))/mp.sqrt(a))
    check(z >= mp.asinh(mp.sqrt(a/X))/mp.sqrt(a)-mp.mpf("1e-50"))
    return z/(2*omega), omega


def choose(size, alpha, beta):
    # alpha, beta are the real and selected local phases.
    bins = {}
    for i in range(1, 2048*size+1):
        tag = (int((128*i*alpha) % 128), int((16*i*beta) % 16))
        ns = bins.setdefault(tag, [])
        ns.append(i)
        if len(ns) == size:
            return ns
    raise AssertionError("missing arc")

f, g = dup(3, 1, 8, 1)
check(Q(f, g) == Q(-289, 240))
check(vp(f, 2)-vp(g, 2) == -4)
kill(vp(f, 2)-vp(g, 2) == -2)
mp.dps = 75
x, y, r, v, A, C, t = symbols("x y r v A C t")
f = t*(t-A)*(t+C)
line = y+(t-x)*v
third = v*v+A-C-x-r
diff = f-line**2-(t-x)*(t-r)*(t-third)
check(cancel(diff.diff(t, 2)) == 0)
# Derivative identity for translation, after using the chord derivative.
dx = 2*v*((x-r)*(x-third)/(2*y))/(x-r)-1
check(cancel(dx*y-(-y+v*(x-third))) == 0)
kill(cancel(dx*y-(-y-v*(x-third))) == 0)
D = (x*x+A*C)**2/(4*x*(x-A)*(x+C))
check(cancel((D-A)*4*x*(x-A)*(x+C)-(x*x-2*A*x-A*C)**2) == 0)
for j in range(1, 300):
    check(2*j*j == (j+1)**2+(j-1)**2-2)
rng = Random(980012)
for t in [mp.mpf(1)+mp.mpf(j)/20 for j in range(500)] + [
        mp.mpf(10)**j for j in range(1, 48)]:
    check(mp.log(t) <= t/20+mp.log(20)-1+mp.mpf("1e-70"))
    check((t-1)/6-mp.log(2)/6-mp.log(2)-mp.log(mp.sinh(t/32))
          >= t/12)
for _ in range(10000):
    M = rng.randint(1, 2000)
    i, j = rng.sample(range(1, 2048*M+1), 2)
    delta = Q(rng.randint(-10000, 10000), 10000*131072*M)
    phase = Q(rng.randint(-10000, 10000), 160000)
    check(bern(phase+(i-j)*delta) >= Q(1, 12))
kill(bern(Q(1, 8)) >= Q(1, 12))
kill(bern(Q(1, 16)+Q(1, 16)) >= Q(1, 12))
curves = [(1, 1), (2, 1), (3, 2), (8, 1), (27, 5), (81, 32),
          (125, 3), (257, 256), (2**24, 1), (3**40, 2**11),
          (2**120, 1), (3**9*5**9, 2**25), (31**12, 17**12)]
tested = {1: 0, -1: 0}
pairs = 0
strict = 0
for a, b in curves:
    H = mp.log(a*b*(a+b))
    rho = mp.log(mp.mpf(a)/b)
    fs = factorint(a*b*(a+b))
    for x in (Q(1, 3), Q(-1, 3), Q(a+3), Q(-b-7), Q(6, 7),
              Q(3**4*5**4, 2), Q(a, 2), Q(-b, 2)):
        if x in (0, a, -b):
            continue
        w, theta, loss0 = parameters(a, b, x)
        lower = normlog(a, b, x)-loss0
        if lower <= 0:
            continue
        alpha, omega = realphase(a, b, x)
        f, g = dup(x.numerator, x.denominator, a, b)
        alpha2, _ = realphase(a, b, Q(f, g))
        check(abs(alpha2-dist(2*alpha)) < mp.mpf("1e-38"))
        if abs(alpha-alpha2) > mp.mpf("1e-35"):
            kill(abs(alpha-alpha2) < mp.mpf("1e-38"))
        if f*g < 0:
            kill(Q(f, g) >= a)
        if abs(x) < a:
            kill(mp.log(mf(abs(x))) >= mp.log(a))
        tested[1 if x*(x-a)*(x+b)>0 else -1] += 1
        for k in (1, 2, 5):
            th = {p: k*t for p, t in theta.items()}
            if w:
                q = max(w, key=lambda p: w[p]*(1-Q(1, th[p].denominator**2)))
                beta = th[q]
            else:
                beta = Q(0)
            S = {p for p in w if min(dist(th[p]-beta), dist(th[p]+beta)) == 0}
            Z = 1+rho+sum(w[p] if p in S else w[p]/th[p].denominator**2 for p in w)
            M = 1+int(mp.ceil(4*H/Z))
            strict += int(len(S) > 1)
            check(H+Z <= 4*H)
            check(Z/12-H/(6*(M-1)) >= Z/24-mp.mpf("1e-63"))
            check(lower >= Z**3/(3*2**35*k*k*H**2))
            ns = choose(M, k*alpha, beta)
            check(len(set(ns)) == M and max(ns) <= 2048*M)
            for i in ns:
                for j in ns:
                    if i == j:
                        continue
                    z = 2*omega*dist(k*(i-j)*alpha)
                    check(z <= omega/64)
                    check(mp.log(a/mp.sinh(mp.sqrt(a)*z)**2)/2
                          -mp.log(2)-H/6 >= (1+rho)/12)
                    for p in S:
                        check(bern((i-j)*th[p]) >= Q(1, 12))
                    pairs += 1
            for p in set(w)-S:
                value = sum(bern((i-j)*th[p]) for i in ns for j in ns)
                check(value >= Q(M*M, 6*th[p].denominator**2))
print(f"{tested} real forms, {pairs} ordered pairs, {strict} multi-prime groups")
check(min(tested.values()) >= 20)
check(strict > 5)
for p in (2, 3, 5, 7, 11, 13, 17):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact or high-precision checks, {kills} adversarial mutations killed")
