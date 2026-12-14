"""Scalar sign and the nodal duplication lift in all residue characteristics."""
from fractions import Fraction as Q
from random import Random
from sympy import expand, resultant, symbols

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



def sel(x,y,b):
    return x**4-8*b*x*y**3-b*y**4, 4*x**3*y+x*x*y*y+4*b*y**4


def profile(x,y,m):
    w = min(x.v(),y.v())
    t = min(x.v()-w,m/2)
    return w,t,t-t*t/m


def bern(x):
    x = x%1
    return x*x-x+Q(1,6)


def is_square(a,p):
    if a == 0:
        return True
    val = 0
    while a%p == 0:
        a //= p
        val += 1
    return val%2 == 0 and (a%8 == 1 if p == 2 else pow(a,(p-1)//2,p) == 1)


x,b = symbols("x b")
f = x**3+x*x/4+b
G = 4*f
F = expand(f.diff(x)**2-4*(2*x+Q(1,4))*f)
check(expand(F-x**4+8*b*x+b) == 0)
check(expand(resultant(F,G,x)-b**2*(1+432*b)**2) == 0)
kill(expand(resultant(F,G,x)-b**2) == 0)
kill(expand(F-x**4+8*b*x-b) == 0)
rng = Random(112)
count = ties = 0
for p in (2,3,5,7,11,13):
    O.p = p
    for r in (1,2,3,5,7):
        O.m = r
        for m in range(1,25):
            bb = power(m)
            s = bb.v()
            if p == 2:
                bb *= O([(0,1)]) if (m%3) else 1
            for i in range(9):
                X,Y = power(rng.randint(0,m))*(1+p*rng.randrange(20)),O(1)
                if i == 0:
                    X,Y = O(1),O(0)
                if i == 1:
                    X,Y = O(0),O(1)
                if i == 2 and m%4 == 0:
                    X = power(m//4)
                    ties += 1
                U,V = power(rng.randint(0,m))*(1+p*rng.randrange(30)),O(1)
                if (X*V-Y*U).v() > 10**4:
                    continue
                a,t,l = profile(X,Y,s)
                c,u,h = profile(U,V,s)
                X1,Y1 = sel(X,Y,bb)
                e,t1,l1 = profile(X1,Y1,s)
                check(4*(a+l) == e+l1)
                check(t1 == min(2*t,s-2*t))
                d = (X*V-Y*U).v()-a-c
                check(d >= min(t,u))
                check(d-l-h+s/6 == d-min(t,u)+s/2*(bern((t-u)/s)+bern((t+u)/s)))
                count += 1
print("ramified pairs",count,"midpoint inputs",ties)
inside = outside = split = 0
for p in (2,3,5,7,11,13,17,19):
    for m in range(1,17):
        for t in range(1,m+2):
            for k in (1,-1,1+p,1-p,2*p+1):
                b = p**m*k
                x = p**t
                val = x*x+4*(x**3+b)
                check(is_square(1+864*b,p))
                for C in (1,-1,2,3,5,7,p,p*(p+1)):
                    ok = is_square(C**3*val,p)
                    trivial = is_square(C,p)
                    if 2*t < m:
                        check(ok == trivial)
                        inside += 1
                        split += int(ok)
                    elif m%2 and trivial:
                        check(not ok)
                    if ok and not trivial:
                        check(2*t >= m)
                        outside += 1
print("interior cases",inside,"split",split,"nonsplit endpoint cases",outside)
check(0 < split < inside and outside > 0)
check(3*3+4*(3**3+27) == 15**2)
kill(is_square(-225,3))
kill(is_square(5*68,2))
check(is_square(68,2))
for M in range(2,50):
    for h in range(M+1):
        energy = (h*h+(M-h)**2-M)*Q(1,3)-2*h*(M-h)*Q(1,6)
        check(energy >= M*M*Q(1,12)-Q(M,3))
        if 2*h == M:
            kill(energy >= M*M*Q(1,12))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
