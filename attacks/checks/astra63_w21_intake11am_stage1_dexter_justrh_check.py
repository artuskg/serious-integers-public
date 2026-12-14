#!/usr/bin/env python3
"""Independent finite controls for the quarantined Dexter / JustRH intake.

Python standard library only. No downloads, file access, source imports or Lean.
Run with python3 -B. Every mutant is a separately evaluated false predicate.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, gcd, prod

checks, killed = Counter(), []


def check(part, ok):
    if not ok:
        raise AssertionError((part, checks[part] + 1))
    checks[part] += 1


def reject(name, false_prediction):
    if false_prediction or name in killed:
        raise AssertionError(("surviving/duplicate mutation", name))
    killed.append(name)


def rref(rows, p):
    a = [list(row) for row in rows]
    pivots = []
    for col in range(len(a[0])):
        i = len(pivots)
        j = next((j for j in range(i, len(a)) if a[j][col] % p), None)
        if j is None:
            continue
        a[i], a[j] = a[j], a[i]
        inv = pow(a[i][col], -1, p)
        a[i] = [v * inv % p for v in a[i]]
        for j, row in enumerate(a):
            if j != i and row[col] % p:
                a[j] = [(x - row[col] * y) % p for x, y in zip(row, a[i])]
        pivots.append(col)
    return pivots, a


def rank(rows, p):
    return len(rref(rows, p)[0]) if rows else 0


def ordinary():
    # (Z/125)[u]/(u^4-2), unramified as X^4-2 is irreducible mod 5.
    # Evaluate [25] via Jacobian coordinates. No division at the last addition.
    tag = "D1-ordinary"
    zero, one = (0, 0, 0, 0), (1, 0, 0, 0)

    def scale(k, x):
        return tuple(k * v % 125 for v in x)

    def add(x, y, k=1):
        return tuple((i + k*j) % 125 for i, j in zip(x, y))

    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a*e+2*(b*h+c*g+d*f)) % 125, (a*f+b*e+2*(c*h+d*g)) % 125,
                (a*g+b*f+c*e+2*d*h) % 125, (a*h+b*g+c*f+d*e) % 125)

    def sq(x):
        return mul(x, x)

    def inv(x):
        # Euler exponent in this local ring divides 624*25.
        a, b, n = one, x, 624*25-1
        while n:
            if n & 1:
                a = mul(a, b)
            b, n = sq(b), n//2
        check(tag, mul(a, x) == one)
        return a

    def twice(point, a):
        x, y, z = point
        s = scale(4, mul(x, sq(y)))
        m = add(scale(3, sq(x)), scale(a, sq(sq(z))))
        xx = add(sq(m), s, -2)
        return xx, add(mul(m, add(s, xx, -1)), sq(sq(y)), -8), scale(2, mul(y, z))

    def plus(P, R):
        x, y, z = P
        u, v, w = R
        xx, uu = mul(x, sq(w)), mul(u, sq(z))
        yy, vv = mul(y, mul(w, sq(w))), mul(v, mul(z, sq(z)))
        h, r = add(uu, xx, -1), add(vv, yy, -1)
        t, h3 = mul(xx, sq(h)), mul(h, sq(h))
        X = add(add(sq(r), h3, -1), t, -2)
        return X, add(mul(r, add(t, X, -1)), mul(yy, h3), -1), mul(h, mul(z, w))

    def five(P, a):
        return plus(twice(twice(P, a), a), P)

    def res(x, n=5):
        return tuple(v % n for v in x)

    def affine(P):
        x, y, z = P
        u = inv(z)
        return res(mul(x, sq(u))), res(mul(y, mul(u, sq(u))))

    def lift(xy, a, b):
        x, y = xy
        rhs = add(add(mul(x, sq(x)), scale(a, x)), scale(b, one))
        for _ in range(2):
            y = add(y, mul(add(rhs, sq(y), -1), inv(scale(2, y))))
        check(tag, sq(y) == rhs)
        return x, y, one

    def disk(P, n):
        x, y, z = P
        check(tag, res(z) == zero)
        t = scale(-1, mul(mul(x, z), inv(y)))
        # Short Weierstrass log = t+O(t^5/5), sufficient at this precision.
        return tuple(v//5 % n for v in t)

    G = ((2, 0, 2, 0), (0, 2, 0, 3))
    P = lift(G, 1, 1)
    F = five(P, 1)
    VG = affine(plus(F, twice(F, 1)))
    check(tag, affine(plus(F, twice(P, 1))) ==
          tuple(tuple(v * 2**i % 5 for i, v in enumerate(t)) for t in G))
    check(tag, sum((y*y-x**3-x-1) % 5 == 0 for x, y in product(range(5), repeat=2)) == 8)
    # u -> 7u mod 25 is arithmetic Frobenius (7^2=-1, 7=2 mod 5).
    check(tag, (7*7+1) % 25 == (7*15-5) % 25 == 0)
    counts, bad = Counter(), 0
    for a, b in product(range(1, 125, 5), repeat=2):
        raw = disk(five(five(lift(G, a, b), a), a), 25)
        check(tag, raw[0] == raw[2] == raw[3] == 0)
        t = raw[1]*pow(7, -1, 25) % 25
        low = disk(five(lift(VG, a, b), a), 5)
        check(tag, low == (0, t % 5, 0, 0) and (7*t+3*t+5*pow(7, -1, 25)*t) % 25 == 0)
        size = gcd(t, 25)
        counts[size] += 1
        j = 1728*4*a**3*pow(4*a**3+27*b*b, -1, 125) % 125
        check(tag, size == gcd((j+32768)//5, 25))
        bad += sum(i*(raw[1]-low[1]) % 5 != 0 for i in range(25))
        if a == 1 and b in (1, 16, 66):
            check(tag, (raw[1], t) == {1: (19, 17), 16: (5, 15), 66: (0, 0)}[b])
    check(tag, counts == {1: 500, 5: 100, 25: 25} and bad == 10000)
    reject("omit inverse Frobenius", bad == 0)
    reject("reduction fixes ordinary gluing", len(counts) == 1)
    print("D1 ordinary 625 generators, kernel sizes", dict(counts), "raw failures on multiples", bad)


def supersingular():
    tag = "D1-infinitesimal"
    # Recover slots by ghosts on a Teichmueller parameter Z, T=Z^25.
    # [25] is zero mod (5,Z^625). Thus log([25]Z)=[25]Z mod 125 here.
    c = {}
    for i in range(104):
        n = 6*i+1
        a = Q(25*comb(3*i, i)*576**i, n)
        check(tag, a.denominator % 5 != 0)
        c[n] = a.numerator * pow(a.denominator, -1, 125) % 125
        check(tag, c[n] % 5 == 0)
    first = {n//5: v//5 % 5 for n, v in c.items() if n < 125 and v % 25}
    check(tag, all(n % 5 == 0 for n in c if n < 125 and c[n] % 25))
    # y1 = -Z^125 mod 5, so its fifth power vanishes mod (25,Z^625).
    second = {n: v//25 % 5 for n, v in c.items() if n < 25 and v % 125}
    check(tag, (first, second) == ({5: 4}, {1: 1, 7: 4, 19: 1}))

    # A separate chord computation over F5[X,Y]/(X^25,Y^25).
    def add(*pairs):
        out = Counter()
        for k, f in pairs:
            for ij, v in f.items():
                out[ij] += k*v
        return {ij: v % 5 for ij, v in out.items() if v % 5}

    def mul(f, g):
        out = Counter()
        for (i, j), u in f.items():
            for (a, b), v in g.items():
                if i+a < 25 and j+b < 25:
                    out[i+a, j+b] += u*v
        return {ij: v % 5 for ij, v in out.items() if v % 5}

    def power(f, n):
        if not n:
            return {(0, 0): 1}
        h = power(f, n//2)
        return mul(mul(h, h), f) if n % 2 else mul(h, h)

    def value(coefs, t):
        return add(*((v, power(t, n)) for n, v in coefs.items()))

    X, Y = {(1, 0): 1}, {(0, 1): 1}
    # s=-1/y satisfies s=z^3+576s^3. Line s=A z+B, negate third intersection.
    s = [0]*50
    for n in range(1, 50):
        s[n] = (int(n == 3)+576*sum(s[i]*s[j]*s[n-i-j]
                                     for i in range(1, n) for j in range(1, n-i))) % 5
    slope = {(i, j): s[i+j+1] for i, j in product(range(25), repeat=2) if s[i+j+1]}
    intercept = add((1, {(i, 0): s[i] for i in range(25)}), (-1, mul(X, slope)))
    inv = add(*(((-576)**i, power(slope, 3*i)) for i in range(9)))
    law = add((1, X), (1, Y), (3*576, mul(mul(power(slope, 2), intercept), inv)))
    u, v = value(first, X), value(first, Y)
    high = add((1, value(second, X)), (1, value(second, Y)))
    carry = add(*((-(comb(5, i)//5), mul(power(u, i), power(v, 5-i))) for i in range(1, 5)))
    check(tag, value(first, law) == add((1, u), (1, v)))
    check(tag, value(second, law) == add((1, high), (1, carry)))
    check(tag, not power(u, 5) and not add((1, power(value(second, X), 5)), (1, u)))
    check(tag, len(carry) == 4 and power(value(second, X), 24) == {(24, 0): 1})
    reject("geometric singleton gives trivial character", not value(second, X))
    reject("ordinary addition of second digits", value(second, law) == high)
    # Pointwise graph model V=5 on Z/25, chi(g)=2g, L=5.
    def image(x, t):
        return 5*x % 25, (2*x+t) % 25

    for x, t in product(range(25), repeat=2):
        fibre = [(y, (2*x+t-2*y) % 25) for y in range(25) if 5*(y-x) % 25 == 0]
        check(tag, set(fibre) == {((x+g) % 25, (t-2*g) % 25) for g in range(0, 25, 5)})
        check(tag, all(image(x, t) == image(y, u) and 5*(u-t) % 25 == 0 for y, u in fibre))
    reject("graph with plus sign", image(0, 0) == image(5, 10))
    print("D1 inert chi_2", first, second, "mixed Witt carry terms", len(carry))


def qm():
    # k=F25=F5[s]/(s^2-2). Count O/p=M2(F5) orbits via the two independent rows.
    tag, hist = "D1-QM", Counter()
    pairs = list(product(range(5), repeat=2))
    for (a, b), (c, d) in product(pairs, repeat=2):
        span = {((a*i+c*j) % 5, (b*i+d*j) % 5) for i, j in pairs}
        # Frobenius sends s to -s. The Moore determinant is 2(bc-ad)s.
        rank1 = 2 if 2*(b*c-a*d) % 5 else int(any((a, b, c, d)))
        check(tag, len(span)**2 == 5**(2*rank1))
        hist[len(span)**2] += 1
    check(tag, hist == {1: 1, 25: 144, 625: 480})
    reject("all marked depths fixed by p-rank", len(hist) == 1)
    print("QM linear model D2/D1", dict(hist))


def torsor():
    tag = "D2-torsor"
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        b = p//3
        for u, v, w in ((1, 1, 1), (-1, 2, 3), (3, -1, 2), (6, -3, 1)):
            # Coefficient of u1^-1 u2^2 u3^-1 from the integral mixed carry,
            # after substituting c2 u2^3 = -c1 u1^3-c3 u3^3.
            terms = Counter()
            for l in range(1, p):
                for j in range(b+1):
                    a, c = l+j, p-l+b-j
                    terms[3*a-2*p, p % 3, 3*c-2*p] += (
                        -(comb(p, l)//p)*comb(b, j)*(-1)**b*u**a*w**c
                        * pow(9*u*w*v**b, -1, p))
            gamma = terms[-1, 2, -1] % p
            if p % 3 == 1:
                check(tag, gamma == 0)
                continue
            a = 2*b+1
            expected = (-u**(2*b)*w**(2*b)*factorial(b)**2
                        * pow(9*v**b*factorial(a), -1, p)) % p
            check(tag, gamma == expected != 0)
            ds = 3*u*pow(gamma, p, p)*pow(-pow(v, -1, p), a, p)*comb(a, b+1)*u**b*w**(b+1)
            check(tag, ds % p == 1 and 2*p % 3 == 1)
            if p == 5 and (u, v, w) == (1, 1, 1):
                reject("inert origin after scalar extension", gamma == 0)
                reject("inert differential loses sign", -ds % p == 1)
        for M in (2, 4, 6):
            for s in range(2*p*M):
                t = 2*p*M-1-s
                m = min(M-1, s//(2*p))
                check(tag, 2*p*m <= s and 2*p*(M-1-m) <= t)
    reject("floor budget also gives M", 9//10+10//10 >= 2)
    # The split orbit cover at a rational marked point, in affine coordinates.
    u, v, w, a, b, c = 1, 5, 4, 3, 1, -2
    check(tag, a*u**3+b*v**3+c*w**3 == 0)
    sign = a*b*c//6
    t = Q(-a*u**3, c*w**3)
    X, Y = Q(-24*sign*u*v, c*w*w), 24*(1-2*t)
    check(tag, (X, Y) == (Q(-15, 4), Q(183, 8)) and Y**2 == X**3+576)
    check(tag, Q(144*a*u*u, c*w**3)/(3*X**2) == Q(a*b*c, 4)*Q(w, 3*b*v*v))


def wronskian():
    # Actual split Fermat cubic 1+x^3+w^3=0, p=37. M=2, h=18, d=7.
    # This small example tests the determinant, not the sufficient p cutoff.
    # In the split coordinate T=D/C with nabla(T)=1, the slice T has
    # derivative 1/(3 w^2) mod x^(p-1), T(0)=0. See the report.
    tag, p, h, d, M = "D2-Wronskian", 37, 18, 7, 2
    roots = [r for r in range(p) if (r**3+1) % p == 0]
    check(tag, len(roots) == 3)
    cols = [(i, j, m) for m in range(M+1) for j in range(3) for i in range(d-j+1)]

    def series_mul(f, g):
        a = [0]*h
        for i, x in enumerate(f):
            if x:
                for j in range(h-i):
                    a[i+j] = (a[i+j]+x*g[j]) % p
        return a

    def powers(x):
        a = [[1]+[0]*(h-1)]
        for _ in range(2):
            a.append(series_mul(a[-1], x))
        return a

    def branch(r):
        w = [r]+[0]*(h-1)
        for i in range(1, h):
            w[i] = -(series_mul(series_mul(w, w), w)[i]+int(i == 3))*pow(3*r*r, -1, p) % p
        q = series_mul(w, w)
        t = [0]*h
        for i in range(h-1):
            residual = int(i == 0)-3*sum(q[i-j]*t[j+1]*(j+1) for j in range(i))
            t[i+1] = residual*pow(3*q[0]*(i+1), -1, p) % p
        return powers(w), powers(t)

    constraints, branches = [], [branch(r) for r in roots]
    for W, T in branches:
        values = [series_mul(W[j], T[m]) for i, j, m in cols]
        constraints.extend([[f[k-i] if k >= i else 0 for (i, j, m), f in zip(cols, values)]
                            for k in range(h)])
    pivots, mat = rref(constraints, p)
    free = [i for i in range(len(cols)) if i not in pivots]
    coeffs = [0]*len(cols)
    for k, i in enumerate(free):
        coeffs[i] = (k+1)**2 % p
    for i, row in zip(pivots, mat):
        coeffs[i] = -sum(row[j]*coeffs[j] for j in free) % p
    check(tag, len(cols) == 3*d*(M+1) and len(free) >= 3*d*(M+1)-3*h)
    check(tag, all(sum(a*b for a, b in zip(row, coeffs)) % p == 0 for row in constraints))
    check(tag, any(v and c[2] == 2 for v, c in zip(coeffs, cols)))

    # Derivation acts by (3w^2,-3x^2,1), reducing w^3 each time.
    def deriv(f, vertical=1):
        z = Counter()

        def put(i, j, m, v):
            if v:
                if j >= 3:
                    put(i, j-3, m, -v)
                    put(i+3, j-3, m, -v)
                else:
                    z[i, j, m] += v

        for (i, j, m), v in f.items():
            put(i-1, j+2, m, 3*i*v)
            put(i+2, j-1, m, -3*j*v)
            put(i, j, m-1, vertical*m*v)
        return {k: v % p for k, v in z.items() if v % p}

    rows = [dict(zip(cols, coeffs))]
    for _ in range(17):
        rows.append(deriv(rows[-1]))
    for W, T in branches:
        columns = []
        for m in range(3):
            vals = []
            for row in rows[:3]:
                vals.append([sum(v*W[j][q-i] for (i, j, t), v in row.items()
                                 if t == m and i <= q) % p for q in range(h)])
            columns.append(vals)
        from itertools import permutations
        det = [0]*h
        for a, b, c in permutations(range(3)):
            term = series_mul(series_mul(columns[a][0], columns[b][1]), columns[c][2])
            sign = 1 if (b-a) % 3 == 1 else -1
            det = [(x+sign*y) % p for x, y in zip(det, term)]
        check(tag, not any(det[:h-M]))
    orders, nonzero = Counter(), 0
    for x, w in product(range(1, p), repeat=2):
        if (1+x**3+w**3) % p:
            continue
        a = [[sum(v*x**i*w**j for (i, j, t), v in row.items() if m == t) % p
              for m in range(3)] for row in rows]
        nonzero += rank(a[:3], p) == 3
        for t in range(p):
            order = next((j for j, (u, v, y) in enumerate(a) if (u+v*t+y*t*t) % p), None)
            check(tag, order is not None and order <= 7*M+3)
            orders[order] += 1
    check(tag, nonzero > 0 and orders[0] < sum(orders.values()))
    reject("value alone works at every target", orders[0] == sum(orders.values()))
    reject("allow m=p in derivative argument", bool(deriv({(0, 0, p): 1})))
    reject("omit vertical component on T", bool(deriv({(0, 0, 1): 1}, 0)))
    print("D2 Fermat p=37 rank/free", len(pivots), len(free), "open nonzero W", nonzero,
          "orders", dict(orders))
    for M in range(2, 52, 2):
        for p in (1000*M**2+1, 1000*M**3+1):  # integer inequalities, no primality used
            h, a = p//2, p//(100*M)
            d, A = h//(M+1)+1, 7*M+3
            check(tag, d < h and d < p and A < a and 3*(d*(M+1)-h+M) <= 6*M+3)
            check(tag, h > M*d+M-1 and (p <= 1000*M**3 or h > M*(d+2*A)+M-1))
            for N in (2, 6, 32):
                T = M*N
                r = N*a + T*p//(100*M*M)
                check(tag, N*A <= r and ((3*M*p+d)*N+5*r)*M*M <= (3*M*M+4)*T*p)
    # Homogeneous conic substitution and the O(2b-2pm) degree obstruction.
    for a, b in product(range(1, 12), repeat=2):
        if gcd(a, b) != 1:
            continue
        x, y, z = a*a, a*b, b*(a+b)
        check(tag, x*z == x*y+y*y and b*x-a*y == 0)
        check(tag, min(max(abs(b*t), abs(-a*t-(a+b)*s), abs(a*s))
                       for t, s in product(range(-2, 3), repeat=2) if t or s) == max(a, b))
    reject("ignore conic Frobenius twist", 2*7-2*37 >= 0)


def witt_degree():
    tag = "D2-Witt"
    # Test the entire linear implication on low-Y rows via rank equality.
    # rho=1, sigma=1/3, T=3, f=1, l=1. Test X degree up to weight 6p.
    for p in (3, 5, 7):
        mon = [(i, b) for b in (0, 1) for i in range(6*p-p*b+1)]
        for x, y in ((0, 1), (1, 2), (2, 1)):
            carry = [y]+[-(comb(p, j)//p)*x**(p-j) % p for j in range(1, p)]

            def xpower(i, k):
                return comb(i, k)*pow(x, i-k, p) if 0 <= k <= i else 0

            def coeff(i, b, k, j):
                if b == j:
                    return xpower(i, k)
                if b < j:
                    return 0
                return sum(v*xpower(i, k-t) for t, v in enumerate(carry))

            jets = [[coeff(i, b, k, j) % p for i, b in mon]
                    for j in (0, 1) for k in range(3*p-p*j+1)]
            extract = [[xpower(i//p, k) if i % p == b == 0 else 0 for i, b in mon]
                       for k in range(2)]
            check(tag, rank(jets, p) == rank(jets+extract, p))
            if x == 0:
                # (Y-1)^4 at (0,1) becomes eta^4. Restriction at Y=0 is 1.
                poly = [comb(4, i)*(-1)**(4-i) for i in range(5)]
                errors = [sum(poly[i]*comb(i, j) for i in range(j, 5)) % p for j in range(5)]
                check(tag, errors == [0, 0, 0, 0, 1])
                reject(f"evaluate Y=0 unconditionally p={p}", poly[0] % p == 0)
        # High coefficient row annihilates all projected errors but not G itself.
        high, probes = [[1, 0, 0], [0, 0, 1]], [[1, 0], [0, 1], [0, 0]]
        projected = [[sum(x*y for x, y in zip(row, col)) for col in zip(*probes)] for row in high]
        check(tag, rank(high, p) == 2 and rank(projected, p) == 1)
    # T=2, rho=1, sigma=0, f=1, l=1, D=17, k=100, z=0,1,2.
    # r=3,d=1,H=T*h. The coefficients are Taylor rows of (1,X,...,X^17).
    differences, prime = [], 1009
    for z in range(3):
        H = 200*2**z
        a, b, c = (u**H for u in (2, 3, 5))
        v = (b*c, a*c, a*b)
        check(tag, gcd(*v) == 1 and a*v[0] == b*v[1] == c*v[2] == 30**H)
        # Exact one-slice covolume inequalities after squaring, before translation.
        norm2 = sum(t*t for t in v)
        check(tag, (30**H)**2 <= norm2*a*a and norm2 <= (a*a+b*b)*(a*a+c*c))
        check(tag, 108**100 <= 2**(23*H) and (1+z)**100 <= 2**H)
        jets = [[comb(i, k)*z**(i-k) if i >= k else 0 for i in range(18)] for k in (0, 1)]
        common = []
        for t in jets:
            A, B, C = [[v*n % prime for n in t] for v in (a, b, c)]
            O = [0]*18
            differences.extend([A+[-n for n in B]+O, A+O+[-n for n in C]])
            common.append(A+O+O)
        q = rank(differences, prime)
        check(tag, q == 4*(z+1) and rank(differences+common, prime)-q == 2)
    reject("transfer every rational rank at all primes", rank([[2, 0], [0, 1]], 2) == 2)
    print("D2 ordinary extraction 9 jet systems, prefix ranks 4,8,12 and target gains 2,2,2")


def masks():
    tag, p, P = "D2-masks", 1009, 4
    heights = [16*2**i for i in range(P)]
    scales = [[a**h for a in (2, 3, 5)] for h in heights]
    check(tag, 2*P*3 <= Q(5, 2)**(heights[0]//4))
    # For cyclic R_i and full U every (y,x) selects just one label.
    for y, x in product(range(P), repeat=2):
        s = scales[(y-x) % P]
        K = [pow(a, -1, p) for a in s]
        check(tag, all(a*b % p == 1 for a, b in zip(K, s)))
    feasible = 0
    partitions = [z for z in product(range(P), repeat=P)
                  if z[0] == 0 and all(z[i] <= 1+max(z[:i]) for i in range(1, P))]
    for masks_at in partitions:
        s, t = [], []
        for mask in sorted(set(masks_at)):
            Y = [y for y, l in enumerate(masks_at) if l == mask]
            prev, diff = 0, []
            for i, (a, b, c) in enumerate(scales):
                target = []
                for y in Y:
                    x = (y-i) % P
                    for v in ([a, -b, 0], [a, 0, -c], [a, 0, 0]):
                        row = [0]*(P*3)
                        row[3*x:3*x+3] = v
                        (target if v[1:] == [0, 0] else diff).append(row)
                current = rank(diff, p)
                while len(s) <= i:
                    s.append(0)
                    t.append(0)
                s[i] += current-prev
                t[i] += rank(diff+target, p)-current
                prev = current
            check(tag, prev == (2 if len(Y) == 1 else 3)*P)
        check(tag, sum(s) <= len(set(masks_at))*P*3)
        check(tag, t[-1] == sum(masks_at.count(y) == 1 for y in set(masks_at)))
        feasible += min(t) >= P
        costs = [Q(sum(s[j]*heights[j] for j in range(i+1)), h) for i, h in enumerate(heights)]
        check(tag, sum(costs)+costs[-1] <= 2*sum(s))
        check(tag, all(t[i] <= 7*costs[i] for i in range(P)))
    check(tag, feasible == 1 and len(partitions) == 15)
    # Dense rational map. One minor in Q^2 tensor Q^3, simultaneous replacements.
    R = [[Q(1, 2), Q(2, 3)], [Q(-1, 3), Q(1, 2)]]
    a, b, c = scales[0]

    def determinant(rows):
        v = [list(row) for row in rows]
        out = Q(1)
        for i in range(len(v)):
            pos = next((j for j in range(i, len(v)) if v[j][i]), None)
            if pos is None:
                return Q(0)
            if pos != i:
                v[pos], v[i] = v[i], v[pos]
                out *= -1
            pivot = v[i][i]
            out *= pivot
            for j in range(i+1, len(v)):
                q = v[j][i]/pivot
                v[j] = [u-q*w for u, w in zip(v[j], v[i])]
        return out

    probes = [[a, 0, 0], [0, b, 0], [0, 0, c]]
    minors = []
    for i, j in product(range(3), repeat=2):
        cols = [[x*y for x in row for y in v] for row, selected in zip(R, (i, j))
                for v in ([a, -b, 0], [a, 0, -c], probes[selected])]
        minors.append(determinant(cols))
    check(tag, set(minors) == {determinant(R)**3*(a*b*c)**2})
    reject("replace before differences", determinant([[Q(a)]]) == determinant([[Q(b)]]))
    reject("merged masks keep all directions", feasible == len(partitions))

    # A literal nonlinear decoder satisfies (2) for 29 labels but 29>14*2.
    # K_i kills inputs off the first axis and scales that axis by 2^(-H_i).
    # Check all tensors in F_7 and the projected lines for each prefix.
    N, p = 29, 7
    for i in range(N):
        k = pow(2, -(8 << i), p)

        def decode(x, y):
            return k*x % p if y % p == 0 else 0

        for j in range(i+1):
            A, B, C = (pow(u, 8 << j, p) for u in (2, 3, 5))
            for v in range(p):
                check(tag, decode(v*A, -v*B) == decode(v*(A-C), -v*C) == 0)
                if j == i:
                    check(tag, decode(v*A, 0) == v)
        check(tag, decode(1, 0) != (decode(1, 1)+decode(0, -1)) % p)
    reject("no linearity needed", N <= 14*2)
    reject("ignore doubling", sum(Q(1) for _ in range(3)) <= 2)
    print("D2 cyclic masks", feasible, "of", len(partitions), "dense minors", len(minors),
          "nonlinear N=29 > 28")


def wild():
    tag = "D2-local"

    def vp(a, p):
        n = 0
        while a and a % p == 0:
            n += 1
            a //= p
        return n

    # Pure tower pi^e=p, tau^f=pi. A rational z=p^m has log coefficient m*e.
    for p, e, f in product((3, 5, 7), (1, 2, 3, 5, 9, 25), (1, 2, 3, 5, 7)):
        LR, LS = e*(1+vp(e, p)), e*f*(1+vp(e*f, p))
        rel = f-1 + e*f*vp(f, p)
        check(tag, LS-e*f*vp(f, p) == f*LR and LS-1 == f*(LR-1)+rel)
        for m in (1, 2, 3, 5, 7, 15, 25):
            x = max(0, LR-e*vp(e*m, p))
            y = max(0, LS-e*f*vp(e*f*m, p))
            check(tag, y == f*x == e*f*int(m % p != 0))
            check(tag, LS-y == f*(LR-x)+rel-(f-1))
    # In pi^5=5 compute valuation by first reducing numerator in the basis
    # 1,pi,...,pi^4. The denominator 1+pi^s is a unit.
    table = []
    for m, s in ((1, 0), (5, 1), (5, 6), (10, 1), (10, 4), (10, 6)):
        coeffs = [m, 0, 0, 0, 0]
        if s:
            coeffs[s % 5] += (m+s)*5**(s//5)
        z = min(5*vp(v, 5)+i for i, v in enumerate(coeffs) if v)
        lam, rho = max(0, 10-z), max(0, 9-(m-1+z))
        check(tag, rho == max(0, lam-m))
        table.append((lam, rho, m+rho-lam))
    check(tag, table == [(10, 9, 0), (9, 4, 0), (5, 0, 0), (9, 0, 1), (6, 0, 4), (5, 0, 5)])
    lengths = [max(0, 10-5*vp(m, 5)) for m in (15, 75)]
    check(tag, lengths == [5, 0])
    reject("wild image via v(z) mod p", lengths[0] == lengths[1])
    reject("always form K/J", all(rho == 0 for _, rho, _ in table))
    reject("full different replaces rho", all(rho == 9 for _, rho, _ in table))
    # Quadratic family. Determine s with integer comparisons, never logarithms.
    for j in range(2, 13):
        r, s = 60*j, 0
        while 7**(s+84) <= 5**r:
            s += 84
        N = 5**(3*r)+576*7**(3*s)
        check(tag, s >= 84 and s % 14 == r % 5 == 0 and 7**s <= 5**r < 7**(s+84))
        check(tag, N % 13 == 5 and pow(5, 6, 13) == 12 and gcd(N, 210) == 1)
        check(tag, 5**(3*r) <= N <= 577*5**(3*r))
    for p, m in product(range(5, 20), range(101)):
        ordinary_loss, loss = max(0, m-1), m-int(m % p != 0)
        check(tag, m//2 <= ordinary_loss <= 2*(m//2) and m//2 <= loss and 2*loss <= 5*(m//2))
    reject("Euler upper factor two", 5 <= 2*(5//2))
    # Triple for n=1 with R=2*3*5, U=4, Z=1.
    a, b, H, R, U, Z = 3, 125, 128, 30, 4, 1
    check(tag, a+b == H and a*b*H == 6*(R*U*Z//6)**3)
    check(tag, 9*Q(H, R)**3 == Q(H*H, 4*a*b)*U**3*Z**3)
    print("D2 wild (lambda,rho,D+)", table, "base changed images", lengths)


def covariance():
    # Polynomials are sparse dictionaries keyed by sorted D indices (row-major).
    tag = "D3-frames"

    def tr(A):
        return list(zip(*A))

    def mm(A, B):
        return [[sum(x*y for x, y in zip(r, c)) for c in tr(B)] for r in A]

    def eye(n):
        return [[int(i == j) for j in range(n)] for i in range(n)]

    def inverse(A):
        n = len(A)
        T = [list(map(Q, x+y)) for x, y in zip(A, eye(n))]
        for i in range(n):
            q = T[i][i]
            T[i] = [x/q for x in T[i]]
            for j in range(n):
                if i != j:
                    T[j] = [x-T[j][i]*y for x, y in zip(T[j], T[i])]
        B = [v[n:] for v in T]
        check(tag, mm(A, B) == eye(n))
        return B

    def mul(*args):
        f = {(): 1}
        for g in args:
            h = Counter()
            for a, x in f.items():
                for b, y in g.items():
                    h[tuple(sorted(a+b))] += x*y
            f = {k: v for k, v in h.items() if v}
        return f

    def lin(A, B, i, j):
        return {(4*r+s,): A[i][r]*B[s][j] for r in range(2) for s in range(4)
                if A[i][r]*B[s][j]}

    def transfer(A, Y, m, k):
        # A acts on G only. The determinant in T(g.G) stays det((DY)_[2]).
        a, b, c, d = (lin(eye(2), Y, i, j) for i, j in product(range(2), repeat=2))
        det = Counter(mul(a, d))
        det.subtract(mul(b, c))
        return mul(*([lin(A, Y, 0, 0)]*m+[det]*k))

    def pair(P, f):
        return sum(v*f.get(a, 0)*prod(factorial(t) for t in Counter(a).values())
                   for a, v in P.items())

    # nu=(2,0), k=0, G=X11^2, f=D11^2/2. Keep the factorial.
    g, Y = [[2, 0], [0, 1]], eye(4)
    left = transfer(tr(g), Y, 2, 0)
    old = pair(left, mul({(): Q(1, 2)}, *[lin(tr(g), Y, 0, 0)]*2))
    new = pair(left, mul({(): Q(1, 2)}, *[lin(inverse(g), Y, 0, 0)]*2))
    rhs = pair(transfer(eye(2), Y, 2, 0), {(0, 0): Q(1, 2)})
    check(tag, (old, new, rhs) == (16, 1, 1))
    reject("old same substitution on series", old == rhs)
    reject("drop factorial", Q(1, 2) == rhs)
    # An integral witness with nonzero k. T(X11) = D11 det(D_[2]).
    P = transfer(tr(g), Y, 1, 1)
    f = {(0, 0, 5): 1}
    old_k, new_k = (pair(P, mul(lin(A, Y, 0, 0), lin(A, Y, 0, 0), lin(A, Y, 1, 1)))
                    for A in (tr(g), inverse(g)))
    rhs_k = Q(pair(transfer(eye(2), Y, 1, 1), f), 2)
    check(tag, (old_k, new_k, rhs_k) == (16, 1, 1))
    reject("old action with nonzero twist", old_k == rhs_k)
    print("D3 old LHS=%s vs RHS=%s, corrected LHS=%s" % (old, rhs, new))

    # Nonsymmetric frames, actual 2x4 transfer incl. determinant twist.
    g, h = [[2, 3], [1, 4]], [[1, 2, 3, 1], [0, 2, 1, 1], [0, 0, 1, 3], [0, 0, 0, 2]]
    Y = [[2, 3, 1, 0], [1, 4, 0, 0], [2, -1, 1, 0], [-2, 2, 0, 1]]
    gi, hi = inverse(g), inverse(h)
    detg = g[0][0]*g[1][1]-g[0][1]*g[1][0]
    bad = [0, 0, 0]
    from itertools import combinations_with_replacement
    for m, k in ((1, 0), (2, 0), (0, 1), (1, 1)):
        P = transfer(tr(g), Y, m, k)
        T = transfer(eye(2), mm(tr(h), Y), m, k)
        for I in combinations_with_replacement(range(8), m+2*k):
            def subst(A, B):
                return mul(*(lin(A, B, i//4, i % 4) for i in I))

            target = pair(T, {I: 1})
            value = pair(P, subst(gi, h))
            check(tag, value*detg**k == target)
            bad[0] += pair(P, subst(tr(g), tr(hi)))*detg**k != target
            bad[1] += pair(P, subst(tr(gi), tr(h)))*detg**k != target
            bad[2] += value != target*detg**k
    for name, errors in zip(("same M", "plain inverse", "wrong determinant sign"), bad):
        reject(name, errors == 0)
    # g=[(p,0),(1,1)] by columns. F=(X11-X21)/p on first column.
    A, U, F = [[5, 1], [0, 1]], [[1, 1], [1, 2]], [[Q(1, 5), Q(-1, 5)]]
    check(tag, mm(F, A) == [[1, 0]] and mm(F, mm(A, U)) == mm(mm(F, A), U))
    reject("transpose basis membership", all(x.denominator == 1 for x in mm(F, tr(A))[0]))
    for n, step, j, w, h0 in product((2, 4), (2, 6), (0, 1, 2), (1, 3), (-1, 0)):
        a, a1 = j*step//2, (j+1)*step//2
        star = (n+step)//2+a
        e, k, h1 = w+star, h0+w, -w
        check(tag, star == n//2+a1 and (k+(n+step)//2-e-h0+a, e-n//2+h1-a1) == (0, 0))
        check(tag, -h0+k == -h1 == w)
    print("D3 nonsymmetric failures among 200 monomials", bad)


if __name__ == "__main__":
    ordinary()
    supersingular()
    qm()
    torsor()
    wronskian()
    witt_degree()
    masks()
    wild()
    covariance()
    print("PASS", sum(checks.values()), "exact checks", dict(checks))
    print("REJECTED", len(killed), "mutants", ", ".join(killed))
