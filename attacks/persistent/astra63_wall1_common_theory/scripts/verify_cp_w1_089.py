"""Exact symbolic identities and ramified 5-adic Miller tests through 15 digits."""
from math import comb, gcd
from sympy import symbols, cancel, factorint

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


# Arithmetic in two totally ramified degree-twenty fields. All
# coefficient lists use a common scale 5^r, with spare working digits.
PREC = 37
MOD = 5**PREC
REL = ()


class Local:
    def __init__(self, value, r=0):
        if isinstance(value, Local):
            self.c, self.r = value.c, value.r
            return
        if isinstance(value, int):
            value = [value]
        a = [x % MOD for x in value]
        a += [0]*(20-len(a))
        if not any(a):
            self.c, self.r = tuple(a), 0
            return
        while all(x % 5 == 0 for x in a):
            r += 1
            a = [x//5 for x in a]
        self.c, self.r = tuple(a), r

    def order(self):
        for i, x in enumerate(self.c):
            if x % 5:
                return 20*self.r+i
        return 10**6

    def __neg__(self):
        return Local([-x for x in self.c], self.r)

    def __add__(self, other):
        b = Local(other)
        r = min(self.r, b.r)
        p, q = 5**(self.r-r), 5**(b.r-r)
        return Local([p*x+q*y for x, y in zip(self.c, b.c)], r)

    __radd__ = __add__

    def __sub__(self, other):
        return self+(-Local(other))

    def __rsub__(self, other):
        return (-self)+other

    def __mul__(self, other):
        if isinstance(other, int):
            return Local([other*x for x in self.c], self.r)
        c = [0]*39
        for i, x in enumerate(self.c):
            if x:
                for j, y in enumerate(other.c):
                    if y:
                        c[i+j] += x*y
        for j in range(38, 19, -1):
            if c[j]:
                for k, v in REL:
                    c[j-20+k] += v*c[j]
        return Local(c[:20], self.r+other.r)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        x, t = self, Local(1)
        while exponent:
            if exponent % 2:
                t = t*x
            x = x*x
            exponent //= 2
        return t

    def inverse(self):
        k = self.order()-20*self.r
        if k >= 20:
            raise ArithmeticError("zero denominator")
        j = (20-k) % 20
        a = pow(self.c[k], -1, MOD)
        t = Local([0]*j+[-a if k else a], -self.r-int(k != 0))
        for _ in range(11):
            t = t*(2-self*t)
        if (self*t-1).order() < 600:
            raise AssertionError("inverse precision")
        return t

    def __truediv__(self, other):
        return self*Local(other).inverse()


def newton(c, f, df):
    for _ in range(14):
        v = f(c)
        w = df(c)
        if v.order()-w.order() >= 470:
            break
        c = c-v/w
    if f(c).order()-df(c).order() < 440:
        raise AssertionError("Newton accuracy")
    return c


def poly(coeff, x):
    r = Local(0)
    for c in reversed(coeff):
        r = r*x+c
    return r


def line(P, Q, tangent):
    x, y = P
    X, Y = Q
    m = (3*x*x-y)/(2*y+x) if tangent else (Y-y)/(X-x)
    h = y-m*x
    u = m*m+m-x-X
    return (u, -(m+1)*u-h), m


def neg(P):
    return (P[0], -P[0]-P[1])


def miller(P, Q):
    x, y = P
    a, b = Q
    v = a-x
    T = P
    for i in (1, 2, 3):
        T, m = line(P, T, i == 1)
        v = v*(b-y-m*(a-x))/(a-T[0])
    check(min((l-r).order() for l, r in zip(T, neg(P))) >= 300)
    return v


def test_wild(s, a):
    global REL
    REL = ((0, -5),) if a == 0 else ((0, -5), (4, -5), (8, 10), (12, -10), (16, 5))
    z = Local([0, 1])
    if a == 0:
        d = (-z**4)**s
    else:
        d = 5**(s//5)*(1-z**4)**a
    q = 5**s*6**a
    check((d**5-q).order() > 660)
    r = newton(z**5, lambda u: u**4+5*u**3+10*u*u+10*u+5,
               lambda u: 4*u**3+15*u*u+20*u+10)
    root = r+1
    check(r.order() == 5 and (root**5-1).order() >= 450)
    j0 = lambda b: -b*(1+432*b)
    b = newton(Local(-q), lambda b: j0(b)*(1+744*j0(b))-q,
               lambda b: -(1+864*b)*(1+1488*j0(b)))
    check(b.order() == 20*s)
    # H from two doublings, coefficients in increasing order.
    h = [-256*b**4-b**3, -20*b**3, -400*b**3, 5*b*b-1600*b**3,
         15*b*b, b-120*b*b, 15*b-240*b*b, 90*b, 285*b, 380*b, 1, 5, 5]
    h1 = [i*v for i, v in enumerate(h)][1:]
    P = []
    for i in range(5):
        w = d*(root**i)
        x = newton(w+2*w*w, lambda t: poly(h, t), lambda t: poly(h1, t))
        check((x/w-1-2*w).order() > 5)
        u = x+b/(x*x)
        v = newton(Local(0), lambda y: y*y+y-u, lambda y: 2*y+1)
        check(v.order() > 0 and (x*x*(v*v+v-x)-b).order() >= 420)
        P.append((x, x*v))
    T, slope = line(P[1], neg(P[0]), False)
    t = -T[0]/T[1]
    check(t.order() == 5 and (t-r).order() > 5)
    check((slope*r-1).order() > 0)
    kill((t+r).order() > 5)
    for i in range(5):
        W, m = line(T, P[i], False)
        check(min((u-v).order() for u, v in zip(W, P[(i+1) % 5])) >= 300)
    pairing = -miller(T, P[0])/miller(P[0], T)
    check((pairing-root).order() >= 300)
    kill((pairing-root**4).order() > 5)
    kill((pairing-root**2).order() > 5)
    return (pairing-root).order()


t, w = symbols("t w")
x = lambda z: (1-z)/z**2
v = t+w-t*w
m = x(w)*(1/t-1/w)/(x(w)-x(t))
check(cancel(x(t)*m+(1-v)/(t*w*v)) == 0)
kill(cancel(x(t)*m-(1-v)/(t*w*v)) == 0)
check(cancel(x(t)**2/(t*t*x(t).diff(t))+(1-2*t+t*t)/(t*t*(2*t-t*t))) == 0)
check(cancel(-(-t/(1-t))/t-1/(1-t)) == 0)
jobs = [(s, 0) for s in (1, 2, 3, 4, 5, 7, 10)]
jobs += [(s, a) for s in (5, 10) for a in range(1, 5)]
print(f"{len(jobs)} ramified Miller computations, minimum accuracy {min(test_wild(s,a) for s,a in jobs)}/20")


def beta(u):
    return (1-pow(u, 4, 25))//5 % 5


for u in range(1, 25):
    if u % 5 == 0:
        continue
    check(pow(u*pow(6, -beta(u), 25), 4, 25) == 1)
    if beta(u):
        kill(pow(u*pow(6, beta(u), 25), 4, 25) == 1)
    for v in range(1, 25):
        if v % 5:
            check(beta(u*v) == (beta(u)+beta(v)) % 5)
for x in range(1, 40):
    for y in range(1, 40):
        if not (x*y) % 5 or gcd(x, y) > 1:
            continue
        for e in (1, 2, 5):
            r = 5**e*x
            for a, b, m in ((r, y, 2*y+r), (y, r, 2*y+r), (y, r-y, 2*y-r)):
                if b <= 0:
                    continue
                c = a+b
                L = a*a+a*b+b*b
                W = x*pow(8*m, -1, 25) % 25
                U = (a*b*c//(5**e))**2*pow(256*L**3, -1, 25) % 25
                check(U == W*W % 25)
                check(beta(U) == 2*beta(W) % 5)
                if e == 1:
                    kill(beta(U) == 2*beta(x*pow(16*y, -1, 25)) % 5)
                for i, j in ((1, 0), (0, 1), (1, 2)):
                    check((2*e*i+beta(U)*j) % 5 == 2*(e*i+beta(W)*j) % 5)
for p in (2, 3, 5, 7, 11, 13):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
