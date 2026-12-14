"""Dyadic flex centers with fractional root distances and translations."""
from fractions import Fraction as Q
from math import comb
from random import Random
from sympy import symbols, expand, factorint, discriminant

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

def psi(x, v, d, g):
    return (3*x**4-4*(d+g)*x**3*v+6*d*g*x*x*v*v-(d*g)**2*v**4)


def center(x, v, d, g, e):
    return min(psi(x, v, d, g).v()/4, v.v()+(e+2)/3)

x, a, d, g, z, A, C = symbols("x a d g z A C")
f = x*(x-d)*(x-g)
p = psi(x, 1, d, g)
h, b, l = f.subs(x, a), f.diff(x).subs(x, a), 3*a-d-g
check(expand(f.diff(x)**2-4*f*(3*x-d-g)+p) == 0)
check(expand(p.diff(x)-12*f) == 0)
check(expand(p.subs(x, a+z)-p.subs(x, a)-3*z**4-4*l*z**3
             -6*b*z*z-12*h*z) == 0)
check(expand(((x*x-d*g)**2-4*a*f).subs(x, a+z)
             -(z**4-2*b*z*z-8*h*z)+p.subs(x, a)) == 0)
kill(expand(((x*x-d*g)**2-4*a*f).subs(x, a+z)
            -(z**4-2*b*z*z+8*h*z)+p.subs(x, a)) == 0)
check(expand(16*discriminant(x**3+(A*x+C)**2/4, x)
             -C**3*(A**3-27*C)) == 0)
check(expand(16*discriminant(f, x)-16*d*d*g*g*(d-g)**2) == 0)
rng = Random(106900)
cases = pairs = 0
for m in (1, 2, 3, 4, 5, 7, 11, 13):
    O.m = m
    omega = O([(0, 1)])
    check((omega*omega+omega+1).v() > 100)
    check(power(1).v() == Q(1, m))
    for j in range(4*m+1):
        e = Q(j, m)
        depth = (e+2)/3
        d = power(j) if j else omega
        g = O(-1)
        check(d.v() == e and (d-g).v() == 0)
        check(2 >= depth and 2+e/2 >= 2*depth)
        check(2+e == 3*depth)
        if e < 4:
            kill(depth == 2)
        for i in range(14):
            x = power(rng.randrange(5*m+1))*(rng.randrange(1, 30, 2)+omega*rng.randint(0, 6))
            v = power(rng.randrange(m+1))*rng.randrange(1, 20, 2)
            if i in (0, 1, 2):
                x, v = (O(0), d, g)[i], O(1)
            if i == 3:
                x, v = O(1), O(0)
            u = center(x, v, d, g, e)
            X, V = lift(x, v, d, g)
            check(center(X, V, d, g, e) == 4*u)
            y = power(rng.randrange(4*m+1))*(omega+rng.randint(1, 20))
            w = O(1)
            z = center(y, w, d, g, e)
            check((x*w-y*v).v()-u-z+depth >= 0)
            pairs += 1
            cases += 1
print(f"{cases} ramified flex recurrences and {pairs} local pair inequalities")
O.m = 1
d, g, x, v = O(-4), O(-3), O(2), O(1)
check(center(x, v, d, g, Q(2)) == Q(5, 4))
kill(center(x, v, d, g, Q(2)) == Q(1))
kill(center(x, v, d, g, Q(2)) == Q(4, 3))
for p in (2, 3, 5, 7, 11, 13, 17):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
