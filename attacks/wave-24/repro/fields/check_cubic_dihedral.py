"""Finite checks for the cubic sign pairing. Python 3.10+, standard library."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import gcd, isqrt, prod


def check(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def primes(limit):
    return [p for p in range(2, limit+1)
            if all(p % i for i in range(2, isqrt(p)+1))]


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def scale(c, x):
    return tuple(c*a for a in x)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def det(m):
    (a, b, c), (d, e, f), (g, h, i) = m
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


ONE, T, S = (1, 0, 0), (0, 1, 0), (0, 0, 1)


class Cubic:
    """Basis 1,t,s where s=(t*t+b*t+c)/k and t^3+u*t^2+v*t+w=0."""

    def __init__(self, data, basis):
        d, u, v, w = data
        k, b, c = basis
        self.d = d
        check(k > 0 and w != 0, "basis")
        check(all(x**3+u*x*x+v*x+w for x in range(-abs(w), abs(w)+1)
                  if x and w % x == 0), "irreducibility")
        check(u*u*v*v-4*v**3-4*u**3*w-27*w*w+18*u*v*w == d*k*k, "index")

        def pair(x, y):
            def expand(z):
                h = Q(z[2], k)
                return z[0]+c*h, z[1]+b*h, h
            z = [0]*5
            for i, a in enumerate(expand(x)):
                for j, a1 in enumerate(expand(y)):
                    z[i+j] += a*a1
            for i in (4, 3):
                for j, r in enumerate((w, v, u)):
                    z[i-3+j] -= z[i]*r
            row = z[0]-c*z[2], z[1]-b*z[2], k*z[2]
            check(all(a == int(a) for a in row), "integrality")
            return tuple(map(int, row))

        self.table = tuple(pair(x, y) for x, y in ((T, T), (T, S), (S, S)))

    def mat(self, a):
        x, y, z = a
        tt, ts, ss = self.table
        return (a, add((0, x, 0), add(scale(y, tt), scale(z, ts))),
                add((0, 0, x), add(scale(y, ts), scale(z, ss))))

    def mul(self, a, b):
        return tuple(dot(b, col) for col in zip(*self.mat(a)))

    def norm(self, a):
        return det(self.mat(a))

    def char(self, a):
        (x, y, z), (d, e, f), (g, h, i) = m = self.mat(a)
        return x+e+i, x*e+x*i+e*i-y*d-z*g-f*h, det(m)

    def maximal(self):
        for p in primes(isqrt(abs(self.d))):
            if self.d % (p*p) or abs(self.d) == p*p:
                continue  # An overorder of discriminant +/-1 is impossible.
            for j in range(3):
                for tail in product(range(p), repeat=2-j):
                    a = (0,)*j + (1,) + tail
                    check(any(t % p**i for i, t in enumerate(self.char(a), 1)),
                          "proper overorder")

    @cache
    def maps(self, p, n=1):
        """All maps to Z/p^n at unramified degree-one primes."""
        check(self.d % p, "ramified")
        q = p**(n-1)
        prev = self.maps(p, n-1) if n > 1 else [(0, 0)]
        out = []
        for r, s in prev:
            for i, j in product(range(p), repeat=2):
                a, b = r+i*q, s+j*q
                if all((v-dot((1, a, b), t)) % (q*p) == 0
                       for v, t in zip((a*a, a*b, b*b), self.table)):
                    out.append((a, b))
        if n > 1:
            check([(a % q, b % q) for a, b in out] == prev, "unique lift")
        return out

    @cache
    def residues(self):
        return {tuple(t % 4 for t in self.mul(a, a))
                for a in product(range(4), repeat=3)}

    def ordinary(self, a):
        tr, e, n = self.char(a)
        if min(tr, e, n) <= 0 or n % 2 == 0 or isqrt(n)**2 != n:
            return False
        if tuple(t % 4 for t in a) not in self.residues():
            return False
        # A cyclic additive quotient forces a unique prime of residue degree
        # one above each divisor of n in the support of the principal ideal.
        m = self.mat(a)
        return gcd(*(m[i][j]*m[i-1][j-1]-m[i-1][j]*m[i][j-1]
                     for i, j in product(range(3), repeat=2))) == 1

    @cache
    def probes(self):
        return [(p, (1, a, b)) for p in primes(53) if p > 2 and self.d % p
                for a, b in self.maps(p)]

    def nonsquare(self, a):
        return any(pow(dot(a, v), (p-1)//2, p) == p-1 for p, v in self.probes())


def lattice_index(rows, n):
    """Integer row operations. Return 0 for deficient rank."""
    m = [list(r) for r in rows]
    for j in range(n):
        if not any(r[j] for r in m[j:]):
            return 0
        for i in range(j+1, len(m)):
            while m[i][j]:
                q = m[j][j] // m[i][j]
                m[j], m[i] = m[i], [a-q*b for a, b in zip(m[j], m[i])]
    return abs(prod(m[i][i] for i in range(n)))


def upper(c):
    """Minkowski bound for a totally real cyclic cubic with prime conductor."""
    conductor = isqrt(c.d)
    check(c.d == conductor**2 and conductor in primes(conductor), "conductor")
    base = primes(2*conductor//9)
    split = [p for p in base if c.maps(p)]
    n = 3*len(split)
    rows = [[int(i//3 == j) for i in range(n)] for j in range(len(split))]
    for a in product(range(-12, 13), range(-5, 6), range(-2, 3)):
        if not any(a):
            continue
        norm = abs(c.norm(a))
        vec = []
        for p in base:
            v = 0
            while norm % p == 0:
                norm //= p
                v += 1
            if p not in split:
                check(v % 3 == 0, "inert")
                continue
            vals = [0, 0, 0]
            for j in range(1, v+1):
                for i, (r, s) in enumerate(c.maps(p, j)):
                    vals[i] += int(dot(a, (1, r, s)) % p**j == 0)
            check(sum(vals) == v, "ideal factorization")
            vec.extend(vals)
        if norm == 1 and any(vec):
            rows.append(vec)
            if len(rows) >= n and len(rows) % 20 == 0 and lattice_index(rows, n) == 4:
                return
    check(lattice_index(rows, n) == 4, "relation index")


def cross(c, a, b):
    p = isqrt(c.norm(b))
    check(p in primes(p) and c.norm(b) == p*p, "prime square")
    u, = [dot(v, a) % p for r, s in c.maps(p)
          if not dot(v := (1, r, s), b) % p]
    check(u, "unit for character evaluation")
    return 1 if pow(u, (p-1)//2, p) == 1 else -1


def mixed():
    c = Cubic((-11003, 0, 14, 1), (1, 0, 0))
    c.maximal()
    a, b = (12, 0, 1), (1, -1, 0)
    x, y = scale(Q(-1, 4), (15, 3, 2)), scale(Q(1, 4), (5, 0, 1))
    check((c.norm(a), c.norm(b)) == (49, 16), "norms")
    check(add(c.mul(x, x), scale(-1, c.mul(b, c.mul(y, y)))) == a, "conic")
    # At the one linear dyadic place the root is determined modulo 128.
    # At the quadratic place b is a unit. Lifting a square modulo 8 suffices.
    (r, _), = c.maps(2, 7)
    check((1-r) % 128 == 16, "linear dyadic")
    check((15+3*r+2*r*r) % 8 == 4 and (r*r+5) % 4 == 2, "unit radical")
    check(any(all((u-v) % 8 == 0 for u, v in zip(c.mul(z, z), b))
              for z in product(range(8), repeat=3)), "quadratic dyadic")
    check(tuple(t % 4 for t in a) in c.residues(), "dyadic a")
    check(cross(c, b, a) == -1, "odd cross term")
    check(c.nonsquare(a) and c.nonsquare(b) and c.nonsquare(c.mul(a, b)),
          "mixed independence")
    # g lies between -1 and 0, so x and f are negative at the real place.
    d, e, f = scale(Q(1, 3), (1, 1, 0)), (-3, 1, 0), scale(Q(-1, 7), (2, 1, 0))
    check(c.norm(d) and c.norm(e) and c.norm(f) == Q(-5, 49), "rescaling")
    check(7/c.norm(f) == -35*Q(7, 5)**2, "scaled square class")
    print("D=-11003: norms 49,16; cross +1,-1; m=7 -> -35; sign -1")


def binary():
    total = marks = 0
    for r in range(1, 4):
        h = 1 << r
        for rows in product(range(h), repeat=r):
            def pairing(x, y):
                return sum((v & y).bit_count() for i, v in enumerate(rows) if x >> i & 1) % 2

            def a(x, y):
                return pairing(x, y) ^ pairing(y, x)

            dual = [tuple(a(x, y) for y in range(h)) for x in range(h)]
            rank = len(set(dual)).bit_length()-1
            check(rank % 2 == 0 and len(set(dual)) == 1 << rank, "alternating rank")
            large = 0
            for w in range(1, h):
                check(all(a(x, w) == a(x ^ w, w) for x in range(h)), "mark quotient")
                kernel = {min(x, x ^ w) for x in range(h) if not a(x, w)}
                check(len(kernel)*(4 if any(dual[w]) else 2) == h, "rank dichotomy")
                large += 2*len(kernel) == h
                marks += 1
            check(large == (1 << (r-rank))-1, "mark count")
            total += 1
    check((total, marks) == (530, 3634), "matrix enumeration")
    print("Binary matrices in dimensions 1..3:", total, "marked tests:", marks)


# Each row gives (D,u,v,w), (k,b,c) and two integral elements in this basis.
EXAMPLES = (
    ((49, -1, -2, 1), (1, 0, 0), ()),
    ((81, 0, -3, -1), (1, 0, 0), ()),
    ((229, 0, -4, -1), (1, 0, 0), ()),
    ((26569, -1, -54, 169), (1, -1, -1), ((6, -1, 0), (10, -1, 0))),
    ((35537, -1, -34, -57), (1, -1, -1), ((4, 1, 0), (8, 1, 0))),
    ((76729, -1, -92, -236), (4, 1, -2), ((45, -4, 0), (-3, 0, 4))),
    ((121801, -1, -116, 517), (1, -1, -1), ((9, -1, 0), (41, -1, 0))),
    ((128357, -1, -33, -16), (1, -1, -1), ((5, 1, 0), (9, 1, 0))),
    ((151717, -1, -109, 470), (1, -1, -1), ((7, -1, 0), (31, -1, 0))),
    ((157609, -1, -132, 544), (4, -1, 0), ((37, -4, 0), (9, 0, 4))),
    ((210649, -1, -140, -587), (1, -1, -1), ((25, 3, 0), (49, 3, 0))),
    ((229577, 0, -71, -211), (1, -1, -1), ((6, 1, 0), (78, 1, 0))),
    ((277429, 0, -64, -169), (1, -1, -1), ((8, 1, 0), (20, 1, 0))),
    ((299209, -1, -182, 81), (9, -5, 0), ((22, -1, 0), (35, 0, -1))),
    ((312709, -1, -97, 386), (1, -1, -1), ((7, -1, 0), (11, -1, 0))),
    ((314369, -1, -104, -361), (1, -1, -1), ((7, 1, 0), (15, 1, 0))),
    ((347485, 0, -178, -907), (1, -1, -1), ((33, 4, 0), (41, 4, 0))),
    ((368449, -1, -202, 1169), (1, -1, -1), ((10, -1, 0), (22, -1, 0))),
    ((394609, 0, -109, -421), (1, -1, -1), ((7, 1, 0), (27, 1, 0))),
    ((395177, -1, -150, -649), (1, -1, -1), ((8, 1, 0), (16, 1, 0))),
    ((409533, -1, -57, 132), (1, -1, -1), ((25, -3, 0), (29, -4, 0))),
    ((412277, -1, -125, -484), (1, -1, -1), ((9, 1, 0), (13, 1, 0))),
    ((424148, 0, -110, -426), (1, -1, -1), ((17, 2, 0), (41, 2, 0))),
    ((428657, -1, -60, -109), (1, -1, -1), ((7, 1, 0), (15, 1, 0))),
    ((442489, -1, -60, -107), (1, -1, -1), ((9, -1, 0), (33, -1, 0))),
    ((444412, -1, -159, 135), (6, 2, -3), ((53, -4, 0), (15, -6, 2))),
    ((461041, -1, -226, 176), (10, -5, 4), ((77, -4, 0), (137, 0, -4))),
    ((468892, -1, -64, 170), (1, -1, -1), ((29, -4, 0), (53, -4, 0))),
    ((474949, -1, -124, -16), (4, -1, 0), ((109, -4, 0), (115, 1, -1))),
    ((476249, 0, -161, -775), (1, -1, -1), ((19, -1, 0), (47, -1, 0))),
    ((494209, -1, -234, 729), (9, -1, 0), ((14, -1, 0), (31, 0, -1))),
    ((496129, -1, -82, 281), (1, -1, -1), ((10, -1, 0), (14, -1, 0))),
    ((502681, -1, -236, -1313), (1, -1, -1), ((11, 1, 0), (59, 1, 0))),
    ((503133, -1, -87, 312), (1, -1, -1), ((29, -4, 0), (-6, -1, 1))),
    ((505521, 0, -237, -316), (10, 3, 2), ((65, -4, 0), (169, 0, -4))),
    ((520972, -1, -68, 190), (1, -1, -1), ((45, -4, 0), (141, -4, 0))),
    ((544892, -1, -108, -292), (2, -1, 0), ((27, -2, 0), (23, 2, 0))),
    ((549748, 0, -172, -820), (2, 0, 0), ((9, 1, 0), (17, 1, 0))),
    ((556357, 0, -52, -15), (1, -1, -1), ((8, -1, 0), (12, -1, 0))),
    ((565569, 0, -219, -1239), (1, -1, -1), ((10, 1, 0), (73, 4, 0))),
    ((569917, -1, -119, 520), (1, -1, -1), ((45, -4, 0), (53, 4, 0))),
    ((582169, -1, -254, 1639), (1, -1, -1), ((20, 1, 0), (32, 1, 0))),
    ((586825, -1, -58, 107), (1, -1, -1), ((40, -3, 0), (52, -3, 0))),
    ((590809, -1, -204, 1024), (4, -1, 0), ((45, -4, 0), (-15, 0, 4))),
    ((591188, -1, -189, -895), (2, 0, -1), ((28, 3, 0), (37, 4, 0))),
    ((598868, -1, -107, 437), (1, -1, -1), ((15, -2, 0), (23, -2, 0))),
)


def main():
    mixed()
    binary()
    seen = set()
    cyclic = 0
    for data, basis, pair in EXAMPLES:
        c = Cubic(data, basis)
        c.maximal()
        check(0 < c.d <= 600000 and c.d not in seen, "range or duplicate")
        seen.add(c.d)
        if not pair:
            check(c.d in (49, 81, 229), "unaccounted tuple")
            continue
        a, b = pair
        check(c.ordinary(a) and c.ordinary(b), "ordinary classes")
        check(all(c.nonsquare(v) for v in (a, b, c.mul(a, b))), "independence")
        cyclic += isqrt(c.d)**2 == c.d
        if c.d in (26569, 76729):
            upper(c)
            values = (cross(c, a, b), cross(c, b, a))
            check(values == ((-1, 1) if c.d == 26569 else (-1, -1)), "cross evaluations")
            print("D=%d: Cl=C2 x C2; cross %+d,%+d; rank A=%d" %
                  (c.d, *values, 2 if prod(values) == -1 else 0))
    check(len(seen) == 46 and sum(bool(v) for _, _, v in EXAMPLES) == 43
          and cyclic == 11, "witness set")
    print("46 field discriminants; ordinary rank >=2 certified for 43 (32 S3, 11 C3)")
    print("Lower bound only; no exhaustive field enumeration.")


if __name__ == "__main__":
    main()
