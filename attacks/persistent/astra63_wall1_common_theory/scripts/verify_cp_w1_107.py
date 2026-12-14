"""The exact finite pair remainder over ramified local rings."""
from fractions import Fraction as Q
from random import Random
from math import comb
from sympy import factorint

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


# Integers in the Eisenstein extension pi^m=p over the unramified
# quadratic at two, with omega^2+omega+1=0. At odd p only the
# rational subring is used. All arithmetic is exact.
class O:
    m = 1
    p = 2

    def __init__(self, val):
        if isinstance(val, O):
            self.coeff = val.coeff
            return
        if isinstance(val, int):
            val = [(val, 0)]
        self.coeff = tuple(val)+((0, 0),)*(self.m-len(val))

    def __add__(self, other):
        return O([(a+c, b+d) for (a,b),(c,d) in
                  zip(self.coeff, O(other).coeff)])

    __radd__ = __add__

    def __neg__(self):
        return O([(-a, -b) for a,b in self.coeff])

    def __sub__(self, other):
        return self+(-O(other))

    def __rsub__(self, other):
        return other+(-self)

    def __mul__(self, other):
        if isinstance(other, int):
            return O([(a*other,b*other) for a,b in self.coeff])
        z = [(0, 0)]*self.m
        for i,(a,b) in enumerate(self.coeff):
            if not (a or b):
                continue
            for j,(c,d) in enumerate(other.coeff):
                if not (c or d):
                    continue
                k = (i+j) % self.m
                s = self.p if i+j >= self.m else 1
                x,y = z[k]
                z[k] = (x+s*(a*c-b*d), y+s*(a*d+b*c-b*d))
        return O(z)

    __rmul__ = __mul__

    def __pow__(self, e):
        x, t = self, O(1)
        while e:
            if e & 1:
                t = t*x
            x = x*x
            e //= 2
        return t

    def v(self):
        def vp(x):
            if x == 0:
                return 10**6
            if self.p == 2:
                x = abs(x)
                return (x & -x).bit_length()-1
            z = 0
            while x % self.p == 0:
                x //= self.p
                z += 1
            return z
        return Q(min(self.m*min(vp(a), vp(b))+i
                     for i,(a,b) in enumerate(self.coeff)), self.m)


def power(j):
    q, r = divmod(j, O.m)
    return O([(0, 0)]*r+[(O.p**q, 0)])


def lift(X, V, d, g):
    return (X*X-d*g*V*V)**2, 4*V*X*(X-d*V)*(X-g*V)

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



def profile(x, y, h, e):
    E = e-2*h
    v0 = min(x.v(), y.v())
    t = min(e, x.v()-v0)
    u = min(E, max(Q(0), t-h))
    d = min(t, h)
    beta = d+u-u*u/(2*E)
    return v0, t, u, d, beta


def kernel(s, t):
    return bern(s+t)+bern(s-t)

rng = Random(107191)
counts = {}
ties = endpoints = 0
for p in (2, 3, 5, 7):
    O.p = p
    counts[p] = 0
    for m in (1, 2, 3, 4, 7, 11):
        O.m = m
        h = O(4).v()
        for j in range(int(2*h*m)+1, int(2*h*m)+4*m+4):
            d, g = power(j), O(-1)
            e = d.v()
            E = e-2*h
            D = 2*m*E
            check(D.denominator == 1 and D > 0)
            for i in range(12):
                x = power(rng.randrange(j+m+1))*(1+rng.randint(0, 12)*p)
                v = power(rng.randrange(m+2))
                if i < 4:
                    x, v = (O(0), d, g, O(1))[i], O(int(i < 3))
                    endpoints += 1
                if i == 4 and j % 2 == 0:
                    x, v = power(j//2), O(1)
                    ties += 1
                y, w = power(rng.randrange(j+1))*(1+p), O(1)
                a, t, u, B, l = profile(x, v, h, e)
                b, r, z, C, L = profile(y, w, h, e)
                X, V = lift(x, v, d, g)
                q, t2, u2, b2, l2 = profile(X, V, h, e)
                check(4*(a+l) == q+l2)
                check(u2 == 2*min(u, E-u))
                check((D*u/(2*E)).denominator == 1)
                delta = (x*w-y*v).v()-a-b
                remainder = delta+h-B-C-min(u, z)
                check(remainder >= 0)
                local = delta+(e+h)/3-l-L
                check(local == remainder+E*kernel(u/(2*E), z/(2*E)))
                if remainder:
                    kill(local == E*kernel(u/(2*E), z/(2*E)))
                if E != e and 0 < t < e:
                    check(l > t-t*t/(2*e))
                    kill(l == t-t*t/(2*e))
                else:
                    check(l == t-t*t/(2*e))
                counts[p] += 1
print(f"{counts} exact local pairs, {ties} middle ties, {endpoints} root or infinity inputs")
for d in range(1, 51):
    for m in (2, 3, 8, 14, 37):
        xs = [rng.randrange(d) for _ in range(m)]
        term = 2*energy(xs+[-x for x in xs], d)/d
        total = sum(kernel(Q(x, d), Q(y, d)) for x in xs for y in xs)
        check(2*total == Q(4*m*m, 6*d*d)+term)
        diag = sum(kernel(Q(x, d), Q(x, d)) for x in xs)
        check(diag <= Q(m, 3))
        check(total-diag >= Q(m*m, 3*d*d)-Q(m, 3))
        if diag > 0:
            kill(total == total-diag)
for i in range(385):
    for j in range(i, min(i+9, 385)):
        check(kernel(Q(i, 768), Q(j, 768)) >= Q(1, 16))
kill(kernel(Q(0), Q(1, 2)) >= 0)
for p in (2, 3, 5, 7, 11, 13, 17):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
