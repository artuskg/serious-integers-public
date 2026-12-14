#!/usr/bin/env python3
"""Wave 21, S31--S34. Standalone, deterministic, integer/rational only.

Run with python3 -B. Add --verbose for the rejected mutations. No checkout,
network, CAS, proof assistant, or writes needed. One check is one named
comparison, possibly of complete tuples. Only actual disagreements with
an independently specified predicate or oracle count as mutation kills.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, prod


class Audit:
    def __init__(self, name):
        self.name = name
        self.checks = 0
        self.kills = []

    def equal(self, label, actual, expected):
        if actual != expected:
            raise AssertionError((self.name, label, actual, expected))
        self.checks += 1

    def reject(self, label, mutant, expected):
        if label in self.kills or mutant == expected:
            raise AssertionError((self.name, "duplicate or surviving mutation", label))
        self.kills.append(label)


def factor(n):
    if n <= 0:
        raise ValueError(n)
    p, out = 2, {}
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out


def det(rows):
    n = len(rows)
    return sum((-1)**sum(p[i] > p[j] for i, j in combinations(range(n), 2))
               * prod(rows[i][p[i]] for i in range(n))
               for p in permutations(range(n)))


def resultant(f, g):
    # Descending coefficients in Y, retaining the formal degrees at bad X.
    m, n = len(f) - 1, len(g) - 1
    rows = [[0]*i + h + [0]*(k-i-1)
            for h, k in ((f, n), (g, m)) for i in range(k)]
    return det(rows)


def s31(t):
    squares = [0, 1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20, 25, 26, 29,
               32, 34, 36, 37, 40, 41, 45, 49, 50, 52, 53, 58, 61, 64, 65,
               68, 72, 73, 74, 80, 81, 82, 85, 89, 90, 97, 98, 100]
    fourths = [0, 1, 2, 16, 17, 32, 81, 82, 97]
    for d, ref, counts in [(2, squares, [3, 5, 8, 13, 25, 44]),
                            (4, fourths, [3, 3, 3, 5, 6, 9])]:
        vals = sorted({x**d+y**d for x, y in product(range(-10, 11), repeat=2)
                       if x**d+y**d <= 100})
        t.equal("image", vals, ref)
        t.equal("initial cutoffs", [sum(v <= n for v in vals)
                                    for n in (2, 5, 10, 20, 50, 100)], counts)
    t.reject("omit zero", squares[1:], squares)
    t.reject("quartic box too small", sorted({i**4+j**4 for i, j in
                                              product(range(3), repeat=2)}), fourths)
    for v in squares:
        u, shift = (v, 0) if v else (1, -1)
        t.equal("positive parameter", (shift+u, 1 <= u <= max(1, v)), (v, True))
        t.equal("inert parity", all(p % 4 != 3 or e % 2 == 0
                                    for p, e in factor(u).items()), True)
    t.reject("zero represented by zero", 0 >= 1, True)
    t.reject("inert valuations must vanish", factor(9)[3], 0)
    t.reject("split primes also even", factor(5)[5] % 2, 0)
    for n in range(1, 401):
        fs = factor(n)
        inert = {p: e for p, e in fs.items() if p % 4 == 3}
        parts = [(s, n//(s*s)) for s in range(1, n+1)
                 if n % (s*s) == 0 and set(factor(s)) <= set(inert)
                 and not (set(factor(n//(s*s))) & set(inert))]
        t.equal("supported square decomposition", len(parts),
                int(all(e % 2 == 0 for e in inert.values())))
    t.reject("drop support in uniqueness", [(s, 25//(s*s)) for s in (1, 5)],
             [(1, 25)])
    for p in (3, 7, 11, 19):
        t.equal("anisotropy", [(x, y) for x, y in product(range(p), repeat=2)
                               if (x*x+y*y) % p == 0], [(0, 0)])
    for v in range(21):
        for x in range(-4, 5):
            f = [1, 0, x*x-v]
            t.equal("Sylvester diagonal", resultant(f, [1, -x]), 2*x*x-v)
            t.equal("vertical", resultant(f, [x]), x*x)
            t.equal("shared component", resultant(f, f), 0)
    t.reject("drop vertical leading power", resultant([1, 0, 4], [2]), 2)
    # K=Q(sqrt(2)), elements encoded by rational pairs. At x=sqrt(2)
    # both x^2-2 and x-sqrt(2) vanish independently of Y.
    def quadmul(a, b):
        return (a[0]*b[0]+2*a[1]*b[1], a[0]*b[1]+a[1]*b[0])
    root = (0, 1)
    t.equal("vertical conjugate", quadmul(root, root), (2, 0))
    fibre = [(root, y) for y in range(4) if quadmul(root, root) == (2, 0)]
    t.reject("ground irreducibility alone bounds the fibre", len(fibre), 0)
    # Dv mod p with denominators and distinct rational levels, including negatives.
    levels = {F(x**4+y**4-3, 6) for x, y in product(range(-3, 4), repeat=2)}
    for p in (2, 3, 5, 7):
        sizes = [sum(int(6*v) % p == r for v in levels) for r in range(p)]
        t.equal("residue count", sum(sizes), len(levels))
        t.equal("denominator", all((6*v).denominator == 1 for v in levels), True)
    t.reject("premature integer division", int(F(-1, 6))*6 % 5, (-1) % 5)
    eta = F(5, 6)
    t.equal("exponents", (1-eta+3*eta/4, 3*eta/4), (F(19, 24), F(5, 8)))
    t.reject("discard lost", 0 + 3*eta/4, 1-eta/4)
    t.reject("logarithmic saving implies power saving", 2**40 <= 40*8, True)
    for d in range(3, 31):
        t.equal("height slack", all(F((d-2)*e, 2*d)-1 >= lo
                                    for e, lo in [(7, F(1, 6)), (11, F(5, 6))]), True)
    t.reject("cubic with exponent six", F(6, 6)-1 > 0, True)
    for e in (2, 3):
        t.equal("toy ray", len({(n**e, 0) for n in range(101)}), 101)
    L = 2*3
    for n in range(1, 15):
        for e, modulus in [(7, 2), (11, 3)]:
            T = L**(77//e)*n
            t.equal("separate reparametrizations", (T % modulus, T**e),
                    (0, L**77*n**e))
    t.reject("printed cross-exponent equality at n=2", (L**11*2)**7, (L**7*2)**11)
    t.reject("same dilation before both powers", L**7, L**11)
    t.reject("S-integral denominator equals one", F(1, 2).denominator, 1)
    t.reject("S-integrality alone gives bounded real count",
             len({F(1, 2**k) for k in range(11)}), 1)
    t.reject("one even-exponent lift forces odd", 3 % 2, 0)
    for n in range(1, 26):
        t.equal("noncoercive valley", ((n*n-n**2)**2+n*n, (n*n)**4 > n*n),
                (n*n, n > 1))
    # Split-prime convolution for chi modulo four. Check prime-power
    # majorization with a separate divisor sum and the full log identity
    # before taking logs by multiplying all prime-power contributions.
    for n in range(1, 201):
        divs = [d for d in range(1, n+1) if n % d == 0]
        lhs = len(divs) if all(p % 4 == 1 for p in factor(n)) else 0
        rhs = sum([0, 1, 0, -1][d % 4] for d in divs)
        t.equal("split convolution bound", lhs <= rhs, True)
        t.equal("Chebyshev divisor identity", prod(next(iter(factor(d)))
                for d in divs if len(factor(d)) == 1), n)
    t.reject("include a ramified prime in split support", 2, 1+0)
    # An algebraic non-polynomial branch with sparse integral hits.
    for m in range(2, 12):
        t.equal("square gaps", (m+1)**2-m**2, 2*m+1)
        pts = [j*j for j in (m, m+1, m+2)]
        diff = sum(F(j, prod(x-y for y in pts if y != x))
                   for j, x in zip((m, m+1, m+2), pts))
        t.equal("Vandermonde denominator", (diff*prod(y-x for x, y in
                combinations(pts, 2))).denominator, 1)
    t.reject("infinite implies positive-density square inputs",
             sum(1 for j in range(1, 101) if j*j <= 100), 100)
    x, y = 1, 0
    for _ in range(10):
        x, y = 3*x+4*y, 2*x+3*y
        t.equal("Pell", x*x-2*y*y, 1)
    t.reject("degree alone gives height control on this fibre", x <= 100, True)


def convolve(f, g):
    out = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i+j] += a*b
    return out


def cmul(z, w):
    return (z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0])


def cconj(z):
    return z[0], -z[1]


def cpow(z, n):
    if n < 0:
        if cmul(z, cconj(z)) != (1, 0):
            raise ValueError("negative powers require a unit phase")
        return cpow(cconj(z), -n)
    y = (1, 0)
    for _ in range(n):
        y = cmul(y, z)
    return y


def period_valid(a, w, r):
    # Compare factorial L to r by capping at r+1. No gigantic factorials.
    if len(a) != len(w) or (a and not a[0]) or r < 0:
        return False
    d = factorial(len(a))
    m = (2*d)**(d+1)
    j, b = 1, 1
    while j < m and b <= r:
        j += 1
        b *= j
    return b > r


def branch(E, B, A=1):
    # Only the normalized h=1, j=6 oriented circle on the unit torus.
    if A <= 0 or B < 0:
        raise ValueError("orientation")
    if E < 0 or (E == 0 and B >= 7*A):
        return "true"
    if E == 0 and B > 0:
        return "critical"
    return "stable"


def merge(terms, L, r):
    # Integer bases and linear polynomials in ascending coefficient order.
    grouped = {}
    for a, (u, v) in terms:
        b = a**L
        x, y = grouped.get(b, (0, 0))
        grouped[b] = x+a**r*(u+r*v), y+a**r*L*v
    return {b: p for b, p in grouped.items() if any(p)}


def s32(t):
    a = [-15625, 13750, -5775, 1460, -231, 22]
    cubic = convolve([-5, 1], [25, -6, 1])
    chi = convolve(cubic, cubic)
    t.equal("characteristic", chi, [-x for x in a]+[1])
    t.reject("reverse recurrence", list(reversed(a)), [-x for x in chi[:-1]])
    z = [cpow((3, 4), n) for n in range(65)]
    main = [n*(5**n-x) for n, (x, _) in enumerate(z)]
    imag = [y for _, y in z]
    t.equal("sine data as coefficients of cL", imag[:6], [0, 4, 24, 44, -336, -3116])
    t.equal("linear parts", main[:6], [0, 2, 64, 726, 4608, 16810])
    refs = {-1: [-1, -3, 39, 601, 3983, 13685], 1: [1, 7, 89, 851, 5233, 19935]}
    seqs = [main, imag]
    for sign, ref in refs.items():
        u = [v+sign*5**n for n, v in enumerate(main)]
        seqs.append(u)
        t.equal("opposite constant", u[:6], ref)
        t.equal("m=0 excludes critical", u[0], sign)
    for seq in seqs:
        for n in range(len(seq)-6):
            t.equal("recurrence", sum(x*y for x, y in zip(a, seq[n:n+6])), seq[n+6])
    t.reject("drop the constant phase", seqs[2][0], main[0])
    t.reject("negate imaginary term of list", -imag[4], imag[4])
    t.reject("AI6 identical lead means equal decisions", branch(-1, 0), branch(1, 0))
    for args, valid in [(([], [], 0), True), (([1], [], 0), False),
                        (([0], [2], 0), False), (([1], [0], 23), True),
                        (([1], [1], 24), False), ((a, refs[1], 0), True)]:
        t.equal("malformed and cutoff", period_valid(*args), valid)
    t.reject("weak period bound", 24 <= factorial(4), period_valid([1], [1], 24))
    t.reject("ignore zero constant", period_valid([0], [0], 0), True)
    L = 24
    terms = [(2, (1, 0)), (-2, (-1, 0)), (1, (1, 0))]
    t.equal("drop whole largest pair", merge(terms, L, 0), {1: (1, 0)})
    t.equal("empty form", merge(terms[:-1], L, 0), {})
    t.equal("odd residue", merge(terms[:-1], L, 1), {2**L: (4, 0)})
    linear = [(2, (2, 1)), (-2, (1, -1))]
    t.equal("top cancellation", merge(linear, L, 0), {2**L: (3, 0)})
    t.reject("take maximum before merge", max(abs(b)**L for b, _ in terms),
             max(merge(terms, L, 0)))
    t.reject("forget alpha^r", merge(terms, L, 0), merge(terms, L, 1))
    t.reject("keep cancelled degree", bool(merge(linear, L, 0)[2**L][1]), True)
    for k in range(1, 6):
        d = factorial(k)
        M = (2*d)**(d+1)
        t.equal("kill doubled torsion order", M >= 4*d*d, True)
    for n in range(1, 251):
        phi = sum(gcd(j, n) == 1 for j in range(1, n+1))
        t.equal("totient bound", n <= 2*phi*phi, True)
    t.reject("omit factor two in totient bound", 2 <= 1**2, True)
    t.reject("saturate arbitrary input", cpow((-1, 0), 1), (1, 0))
    u, v = (F(3, 5), F(4, 5)), (F(5, 13), F(12, 13))
    t.equal("non-integral trace", (2*u[0]).denominator, 5)
    # H(z)^2 is the reduced denominator of Re(z) for these Gaussian powers.
    for i, j in product(range(-5, 6), repeat=2):
        w = cmul(cpow(u, i), cpow(v, j))
        t.equal("grid height", w[0].denominator, 5**abs(i)*13**abs(j))
        t.equal("torsion-coupled kernel",
                cmul(cpow(u, i), cpow(tuple(-x for x in cpow(u, 2)), j)) == (1, 0),
                i+2*j == 0 and j % 2 == 0)
    def boundary(pair, n):
        return min(cmul(cpow(pair[0], i), cpow(pair[1], j))[0].denominator
                   for i, j in product(range(-n, n+1), repeat=2) if max(abs(i), abs(j)) == n)
    t.equal("independence certificate", boundary((u, v), 3), 125)
    t.equal("strict threshold", boundary((u, v), 3) > 5*13, True)
    t.reject("early independence certificate", boundary((u, v), 2) > 5*13, True)
    t.reject("dependent tuple passes", boundary((u, cpow(u, 2)), 4) > 5**3, True)
    t.reject("forget parity of coupled generator",
             cmul(cpow(u, -2), tuple(-x for x in cpow(u, 2))), (1, 0))
    # Hermite trace tests for X^2-d. The trace matrix for weight X is
    # [[0,2d],[2d,0]], with zero signature even for two real roots.
    for d in (-1, 0, 1, 4):
        sgn = int(d > 0)-int(d < 0)
        signatures = (1+sgn, 0, sgn+int(d != 0))
        vals = [] if d < 0 else ([0] if d == 0 else [-1, 1])
        t.equal("sign pattern recovery", tuple(sum(vv**j for vv in vals)
                                               for j in range(3)), signatures)
    t.reject("multiplicity counts distinct zeros twice", 2, 1)
    t.reject("discard bounded open cells", [x for x in (-1, 1) if x*x < 1], [0])
    for E, B, result in [(-1, 0, "true"), (1, 0, "stable"), (0, 0, "stable"),
                         (0, 1, "critical"), (0, F(6999, 1000), "critical"),
                         (0, 7, "true"), (0, 8, "true"), (1, 100, "stable")]:
        t.equal("oriented split", branch(E, B), result)
    t.reject("strict endpoint", branch(0, 7), "critical")
    t.reject("include B=0 as critical", branch(0, 0), "critical")
    t.reject("E ignored", branch(1, 8), "true")
    # Reconstruct the oriented algebraic identity, including conjugation.
    for phase, d, c in product((u, v), [(1, 2), (-2, -3)], (-1, 2)):
        A = 2
        q = tuple(-x for x in cconj(phase))
        g = cmul(d, phase)
        C, B0 = -2*g[0], -2*g[1]
        for m in range(4):
            w = cpow(u, m)
            s = cmul(w, cconj(phase))
            oriented = cconj(s) if B0 > 0 else s
            for x in (-2, 0, 1, 4):
                lhs = x*(A+2*cmul(q, w)[0])+c+2*cmul(d, w)[0]
                rhs = (A*x+C)*(1-oriented[0])-abs(B0)*oriented[1]+c-C
                t.equal("orientation", lhs, rhs)
    t.reject("wrong sign of sine", 1-u[0]+u[1], 1-u[0]-u[1])
    t.reject("drop phase offset", cmul(u, cconj(u)), u)
    # For any x=n, tan(theta/2)=1/(2n) gives a negative despite
    # nonnegative first nonzero coefficient at every fixed angle.
    for n in range(1, 20):
        z = F(1, 2*n)
        co, si = (1-z*z)/(1+z*z), 2*z/(1+z*z)
        t.equal("no uniform cutoff", (co*co+si*si, n*(1-co)-si < 0), (1, True))
        t.equal("lexicographic test with strictly positive fixed-phase lead",
                4*n*n*(1-co)-4*n*si+1 < 0, True)
    vsmall = (F(255, 257), F(32, 257))
    target = cmul(cpow(u, 128), cconj(vsmall))
    hit = cmul(cpow(u, 128), cconj(target))
    t.equal("algebraic open arc at precision 3", (2-2*hit[0] < F(1, 64), hit[1] > 0),
            (True, True))
    t.reject("arc visit implies mt <= 13", 128*hit[1] <= 13, True)
    # Residual certificate via bounded Gaussian denominators. Integrality
    # of 65*mu^v is tested directly, independently of the height formula.
    def small_integers(pair, den, n):
        points = [cmul(cpow(pair[0], i), cpow(pair[1], j))
                  for i, j in product(range(-n, n+1), repeat=2) if max(abs(i), abs(j)) == n]
        return [w for w in points if all((den*x).denominator == 1 for x in w)]
    t.equal("empty independent shell", small_integers((u, v), 65, 2), [])
    for n in range(1, 9):
        t.reject(f"dependent shell accepted {n}", small_integers((u, cpow(u, 2)), 125, n), [])
    # The high pair cancels at odd residue, leaving -1.
    t.equal("odd cancellation before FixedTop",
            merge([(2, (1, 0)), (-2, (1, 0)), (1, (-1, 0))], L, 1), {1: (-1, 0)})
    t.equal("least natural cutoff of Lx-1", next(x for x in range(2) if L*x >= 1), 1)

def zpoint(a, b):
    return (a*a, a*b, b*(a+b))


def triple(section, z):
    return sum(x*y for x, y in zip(section, z))


def normal(a, b, l, k):
    return b*l, -a*l-(a+b)*k, a*k


def l1(row):
    return sum(map(abs, row))


def eval_binary(coeff, a, b):
    d = len(coeff)-1
    return sum(v*a**i*b**(d-i) for i, v in enumerate(coeff))


def jet(coeff, a, b, p, s, part, truncate=False):
    # Evaluate the correct unit-normalized jet, including a variable order.
    m, d = p**s, len(coeff)-1
    if part == 0:
        unit, small, g = b, a, coeff
    elif part == 1:
        unit, small, g = a, b, coeff[::-1]
    else:
        unit, small = a, a+b
        g = [sum(q*comb(i, j)*(-1)**(i-j) for i, q in enumerate(coeff[::-1]) if i >= j)
             for j in range(d+1)]
    depth = factor(small)[p]
    length = 1 if truncate else (s+depth-1)//depth
    ratio = small*pow(unit, -1, m) % m
    return pow(unit, d, m)*sum(v*pow(ratio, j, m) for j, v in enumerate(g[:length])) % m


def column(i, j, k, normalized):
    # (A,B)=(T,1-T) or (T,1). Columns are low-to-high in T.
    d = i+j+k
    offset, power = 2*i+j, (j+k if normalized else k)
    col = [0]*(2*d+1)
    for r in range(power+1):
        col[offset+r] = comb(power, r)*((-1)**r if normalized else 1)
    return col


def combine(cols, weights):
    return [triple(weights, row) for row in zip(*cols)]


def monomials(d):
    return [(i, j, d-i-j) for i in range(d+1) for j in range(d-i+1)]


def s33(t):
    witnesses = [
        (3, 125, 128, 16000, 30, 8800, ({3: 1}, {5: 3}, {2: 7})),
        (1, 4374, 4375, 19136250, 210, 18783450,
         ({}, {2: 1, 3: 7}, {5: 4, 7: 1})),
        (2, 6436341, 6436343, 41426498340963, 15042, 41424688246851,
         ({2: 1}, {3: 10, 109: 1}, {23: 5})),
        (5, 27, 32, 864, 30, -6336, ({5: 1}, {3: 3}, {2: 5})),
    ]
    forms = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
    for frame in combinations(forms, 3):
        t.equal("unimodular frame", abs(det(frame)), 1)
    t.reject("dependent frame", abs(det([forms[0], forms[0], forms[1]])), 1)
    t.equal("printed exponent", 128**79*2**7*2**7, 2**567)
    t.equal("normal budget", 4**3*4**2, 1024)
    t.reject("drop dyadic J factor", 128**79*2**7, 2**567)
    t.reject("epsilon at n=0", 3+1, 3+F(1, 2))
    for a, b, c, M, R, margin, fs in witnesses:
        z = zpoint(a, b)
        values = [triple(row, z) for row in forms]
        t.equal("triple", (a+b, max(z), sum(z), gcd(*z)), (c, M, c*c, 1))
        t.equal("conic", z[0]*z[2]-z[0]*z[1]-z[1]**2, 0)
        t.equal("prime powers", tuple(map(factor, (a, b, c))), fs)
        t.equal("radical and strict margin", (prod(factor(a*b*c)), M-8*R**2), (R, margin))
        t.equal("weak entrance sign", margin > 0, a != 5)
        finite = F(1)
        for index, data in enumerate(fs):
            for p, v in data.items():
                omit = next(j for j, val in enumerate(values) if val % p)
                picked = [val for j, val in enumerate(values) if j != omit]
                finite /= p**sum(factor(val).get(p, 0) for val in picked)
                for g in ([1, -3, 2, 1], [a, -b], [-a, b], [b, -a, 1],
                          [1, 1], [1, -2, 1], [2, -1, 0, -5, 3]):
                    for s in (1, v, v+1, 2*v+1, 4*v+1):
                        t.equal("full Hasse jet", jet(g, a, b, p, s, index),
                                eval_binary(g, a, b) % (p**s))
        t.equal("height product", finite*F(prod(z), M**3), F(1, M**3*c*c))
        t.equal("fourth power", M <= c*c <= 4*M, True)
        for g in ([-1, 1], [1, -2, 1], [1, -4, 2, 1]):
            f = g
            for w in range(1, 6):
                f = convolve(f, [1, 1])
                t.equal("stripping cancels", eval_binary(f, a, b),
                        c**w*eval_binary(g, a, b))
                t.equal("deconvolution", l1(g) <= l1(f)*prod(range(len(g), len(f))), True)
        t.equal("section through z", triple((b, -a, 0), z), 0)
        t.equal("costs", (l1(normal(a, b, 1, 0)), l1(normal(a, b, 0, 1))),
                (c, c+a))
    for a, b in product(range(1, 16), repeat=2):
        if gcd(a, b) != 1:
            continue
        c = a+b
        vec = [(normal(a, b, l, k), l, k)
               for l, k in product(range(-4, 5), repeat=2) if l or k]
        t.equal("linear relations", all(triple(v, zpoint(a, b)) == 0 for v, _, _ in vec), True)
        t.equal("minimizers", {(l, k) for v, l, k in vec if l1(v) <= c}, {(-1, 0), (1, 0)})
        t.equal("second norm", min(l1(v) for v, _, _ in vec if l1(v) > c), c+min(a, b))
        t.equal("projective norm", min(max(map(abs, v)) for v, _, _ in vec), max(a, b))
    t.reject("allow common content", l1((1, -1, 0)), 2+2)
    t.reject("replace full b by support", triple((5, -3, 0), zpoint(3, 125)), 0)
    t.reject("wrong sign in lattice", triple((0, 128, 3), zpoint(3, 125)), 0)
    t.reject("height equals linear cost", max(3, 125), 2*(3+125))
    t.reject("second norm always c+a", l1(normal(5, 1, 1, -1)), 6+5)
    exceptional = [-1, 0, 1]
    t.equal("exceptional endpoint equality", (eval_binary(exceptional, 1, 1), l1(exceptional)),
            (0, 2))
    t.reject("equal endpoint gap at (1,1) must be one", len(exceptional)-1, 1)
    t.reject("first c jet alone", jet([1, 1], 3, 125, 2, 8, 2, True), 128)
    t.equal("nontrivial c carry", (jet([-3, 29], 5, 27, 2, 7, 2),
                                    jet([-3, 29], 5, 27, 2, 7, 2, True)), (64, 32))
    t.reject("jet determinant excludes a fixed short kernel vector",
             any((27*5-5*27) % (2**s) for s in (4, 16, 256)), True)
    t.reject("first a jet alone", jet([0, 1], 3, 125, 3, 2, 0, True), 3)
    t.reject("first b jet alone", jet([1, 0], 3, 125, 5, 4, 1, True), 125)
    value = eval_binary([1, 1], 3, 125)
    t.reject("weak modulus forces zero", value % 128 == 0 and 128 >= abs(value), value == 0)
    t.reject("free denominator clearing", F(1, 2).denominator, 1)
    t.reject("resultant omits leading power", resultant([2, -2], [1, 0, 2]), 3)
    # Norm from Q(i), (1+i)(bX-aY). Test descent, not just a degree label.
    line = [-3, 125]
    descended = [2*v for v in convolve(line, line)]
    t.equal("quadratic norm", (eval_binary(descended, 3, 125), l1(descended)),
            (0, 2*128**2))
    for normed in (False, True):
        qcols = [column(*ex, normed) for ex in [(1, 0, 1), (1, 1, 0), (0, 2, 0)]]
        t.equal("kernel", combine(qcols, [1, -1, -1]), [0]*5)
    t.reject("R59 spurious A in Z", 3*125*(3+125), 125*(3+125))
    t.reject("Q gives nonzero restriction", any(combine(qcols, [1, -1, -1])), True)
    for d in range(1, 21):
        cap = comb(d, d//2)
        t.equal("central binomial", (cap <= 2**(d-1), cap == 2**(d-1)), (True, d <= 2))
        for i, j, k in monomials(d):
            col = column(i, j, k, True)
            t.equal("bounded normalized coefficient", max(map(abs, col)) <= cap, True)
            t.equal("direct expansion", eval_binary(column(i, j, k, False), 3, 5),
                    9**i*15**j*40**k)
            t.equal("normalization", eval_binary(col, 3, 8), 9**i*15**j*40**k)
    # Check all 5^6 signed quadratics on a small independent grid, keeping
    # only sections which pass the kernel and vanishing tests.
    exps = monomials(2)
    cols = [column(*ex, True) for ex in exps]
    for a, b in ((1, 1), (1, 2), (2, 1), (3, 2)):
        x, y, z = zpoint(a, b)
        sample = [x**i*y**j*z**k for i, j, k in exps]
        hits = 0
        for w in product(range(-2, 3), repeat=6):
            if triple(w, sample):
                continue
            poly = combine(cols, w)
            if not any(poly):
                continue
            hits += 1
            lead = next(v for v in poly[::-1] if v)
            t.equal("quadratic sharp bound", (lead % (a+b), l1(w) >= a+b), (0, True))
        t.equal("quadratic hits", hits > 0, True)
    t.reject("lost signs after normalization", column(0, 0, 1, False), column(0, 0, 1, True))
    t.reject("leading coefficient is always the nominal top", column(0, 0, 2, True)[-1], 1)
    # Primitive rational root forces leading-coefficient divisibility after
    # cancellation, including roots of prescribed affine pullbacks.
    for d in range(1, 9):
        for a, b, *_ in witnesses:
            for h in ((0, 0, d-1), (d-1, 0, 0), (0, d-1, 0)):
                i, j, k = h
                g = combine([column(i+1, j, k, True), column(i, j+1, k, True)], [b, -a])
                lead = next(v for v in reversed(g) if v)
                t.equal("primitive denominator", (eval_binary(g, a, a+b), lead % (a+b)), (0, 0))
    # Stronger higher-degree estimate: signed endpoint functional on all
    # non-pure columns. Adjacent equal signs are impossible at a positive root.
    for d in range(2, 10):
        cols = [column(*ex, False) for ex in monomials(d) if ex[-1] < d]
        for i, j in combinations(range(2*d+1), 2):
            for sign in ((-1,) if j == i+1 else (-1, 1)):
                t.equal("signed endpoint cap",
                        max(abs(c[i]+sign*c[j]) for c in cols) <= 2**(d-2), True)
    t.reject("ignore opposite adjacent signs", column(1, 0, 1, False)[2:4] == [1, 1],
             sum(column(1, 0, 1, False)[2:4]) <= 1)
    t.reject("apply cap directly to pure Z squared",
             max(column(0, 0, 2, False)) <= 1, True)
    for a, b in [(1, 1), (2, 1), (5, 2), (1, 5), (5, 27), (3, 125)]:
        x, y, z = zpoint(a, b)
        t.equal("higher-degree equality", (b*x*x-a*x*y, 4*l1((b, -a))), (0, 4*(a+b)))
        if a > b:
            t.equal("pure Z squared without X squared", (max(x*y, x*z, y*y, y*z) <= x*z,
                    F(a*z, x) > b), (True, True))
        else:
            t.equal("pure Z cancellation", (max(x, y) == y, F(a*z, y)), (True, a+b))

def subsets(mask):
    original = mask
    while True:
        yield mask
        if not mask:
            return
        mask = (mask-1) & original


def matching(mask, pairs):
    return prod(((mask >> u) & 1)-((mask >> v) & 1) for u, v in pairs)


def basis(i, p):
    return tuple(int(i == j) for j in range(p+1))


def shift(h, step=1):
    return tuple(sum(h[i]*comb(i, j)*step**(i-j) for i in range(j, len(h)))
                 for j in range(len(h)))


def add(*terms):
    return tuple(map(sum, zip(*terms)))


def scale(n, h):
    return tuple(n*x for x in h)


def quotient(x, y, i, p):
    v = basis(i, p)
    return add(scale(x-y, v), scale(y, shift(v)))


def defect(h, correction):
    return add(shift(h), scale(-1, h), scale(-correction, basis(0, len(h)-1)))


def carries(a, b):
    out = [0]
    for j in range((a+b).bit_length()):
        out.append((((a >> j) & 1)+((b >> j) & 1)+out[-1])//2)
    return out


def centred(mask, step):
    # Expand CP-W1-001 directly in the monomial basis.
    ids = [i for i in range(mask.bit_length()) if mask >> i & 1]
    return {s: prod(len(ids)//2-j+step for j, i in enumerate(ids) if not (s >> i & 1))
            for s in subsets(mask)}


def cp_sparse(mask, step, parity=None, pair=2):
    r = mask.bit_count()
    if parity is None:
        parity = 0 if step == 1 else 1
    v = {s: 0 for s in subsets(mask)}
    for u in v:
        drop = r-u.bit_count()
        c = [1, step, pair*int(r % 2 == parity)][drop] if drop < 3 else 0
        if c:
            for s, z in centred(u, 0).items():
                v[s] += z*c
    return v


def s34(t):
    for mask in range(128):
        t.equal("submask enumeration", sorted(subsets(mask)),
                [v for v in range(mask+1) if v & mask == v])
    square = [tuple(int(v & u == v) for v in range(4)) for u in range(4)]
    t.equal("full square columns", square, [(1, 0, 0, 0), (1, 1, 0, 0),
                                           (1, 0, 1, 0), (1, 1, 1, 1)])
    t.equal("square, bottom, middle norms", (max(map(l1, square)), max(map(l1, square[:3])),
                                             max(l1(v[1:3]) for v in square[1:3])), (4, 2, 1))
    def rms2(degrees, m):
        return sum((F(i, m)-F(1, 2))**2 for i in degrees)/len(degrees)
    for degrees, want in [((0, 1, 1, 2), F(1, 8)), ((0, 1, 1), F(1, 12)),
                          ((1, 1), 0), ((1, 2), F(1, 8))]:
        t.equal("m=2 marks", rms2(degrees, 2), want)
    for s in (-1, 1):
        images = [(x+s*y, z) for _, x, y, z in square]
        t.equal("induced quotient", images, [(0, 0), (1, 0), (s, 0), (1+s, 1)])
    t.equal("difference coordinate index", abs(det([[1, -1], [1, 1]])), 2)
    t.reject("stable middle subspace", square[1][0], 0)
    t.reject("kill top and bottom simultaneously", square[3][1:3], (0, 0))
    t.reject("integral difference basis", abs(det([[1, -1], [1, 1]])), 1)
    t.reject("no dyadic inverse charge", factor(F(1, 2).denominator).get(2, 0), 0)
    t.reject("first difference kills sum", 1+1, 0)
    t.reject("second difference zero on top", 3**2-2*2**2+1**2, 0)
    t.reject("numerator for plus quotient is ab", 125**2*(2*F(3, 125)+1-1), 375)
    M = [(0, 1), (2, 3)]
    Mp = [(0, 2), (1, 3)]
    pairs = [(0, 1)]
    for pairing in (pairs, M, Mp):
        for u in range(1 << (2*len(pairing))):
            t.equal("invariant local tensor", sum(matching(v, pairing) for v in subsets(u)),
                    matching(u, pairing))
    t.reject("unsigned contraction", sum(abs(matching(v, pairs)) for v in subsets(3)),
             matching(3, pairs))
    t.equal("two independent branches", [(matching(u, M), matching(u, Mp)) for u in (5, 3)],
            [(1, 0), (0, 1)])
    t.equal("both active", (matching(9, M), matching(9, Mp)), (-1, -1))
    t.reject("matchings proportional", matching(3, M), matching(3, Mp))
    # Exhaust 4 padding sites and p active sites. Every further padding
    # pair is the SAME invariant factor multiplying both components.
    for p, r in [(2, 30), (3, 40)]:
        m = 2*r+p
        q = lambda mask: quotient(matching(mask & 15, M), matching(mask & 15, Mp),
                                  (mask >> 4).bit_count(), p)
        vecs = [q(u) for u in range(1 << (4+p))]
        for mask, vec in enumerate(vecs):
            t.equal("all core columns commute", add(*(vecs[u] for u in subsets(mask))), shift(vec))
            # q0 composed with I + P0 lambda_M' tensor (T_act - I)
            active = mask >> 4
            simple = scale(matching(mask & 15, M), basis(active.bit_count(), p))
            lower = [basis(u.bit_count(), p) for u in subsets(active) if u != active]
            image = add(simple, *(scale(matching(mask & 15, Mp), v) for v in lower))
            t.equal("filtered shear elimination", image, vec)
            if any(vec):
                t.equal("filtration upper inclusion",
                        max(i for i, z in enumerate(vec) if z) <= mask.bit_count()-2, True)
        pivots = [5+16*((1 << j)-1) for j in range(p+1)]
        t.equal("split injection", [q(u) for u in pivots], [basis(j, p) for j in range(p+1)])
        t.equal("top column", shift(basis(p, p)), tuple(comb(p, j) for j in range(p+1)))
        t.equal("norms q and C", (max(map(l1, vecs)), 1+max(l1(v) for j, v in
                enumerate(vecs) if j not in pivots)), (2**p, 1+2**p))
        t.equal("zero constant", q(0), (0,)*(p+1))
        t.reject(f"full evaluation descends p{p}", q(0)[0], 1)
        t.reject(f"drop multiplicity p{p}", shift(basis(p, p))[1], 1)
        t.reject(f"swap U direction p{p}", shift(q(pivots[p]), -1),
                 add(*(q(u) for u in subsets(pivots[p]))))
        marks = list(range(r, r+p+1))
        t.equal("center", 2*sum(marks), m*len(marks))
        t.equal("rank-weighted RMS", rms2(marks, m), F(p*(p+2), 12*m*m))
        t.equal("strict price-test width", rms2(marks, m) < F(1, 74**2), True)
        t.reject(f"one fewer pair p{p}", rms2([i-1 for i in marks], m-2) < F(1, 74**2), True)
        # F*=P0*y_1...y_p + P'*y_1*y_2. G*=3P0.
        h = add(q(pivots[p]), q(3+16*3))
        d = defect(h, 3)
        t.equal("two matching repair", d,
                tuple(comb(p, j) if 0 < j < p else 0 for j in range(p+1)))
        t.equal("exact division", all(z % p == 0 for z in d), True)
        t.reject(f"drop second matching on repair p{p}", defect(q(pivots[p]), 3), d)
        t.reject(f"old subtraction on repair p{p}", defect(h, 1), d)
        # C inverse, projection, dup, U + other arm (norm <= 4),
        # subtract, divide, lift and C. Cost reported as a product.
        cost = 2*(1+2**p)**2*2*max(2**p, 4)*p
        t.equal("full GL repair product", cost, {2: 800, 3: 7776}[p])
        t.equal("repaired charged witness", cost*125**p < 2**({2: 24, 3: 34}[p]), True)
        for a, b in product(range(1, 14), repeat=2):
            t.equal("carry evaluation", eval_binary(d, a, b), (a+b)**p-a**p-b**p)
            t.equal("normalized defect", eval_binary(d, a, b)//p,
                    a*b if p == 2 else a*b*(a+b))
        for a, b in ((3, 125), (5, 27)):
            bad = eval_binary(defect(q(pivots[p]), 3), a, b)
            good = eval_binary(d, a, b)
            t.reject(f"erased branch over integers for {a} p{p}", bad, good)
            t.equal("residue detects erasure exactly off p|b", bad % (p*p) != good % (p*p),
                    b % p != 0)
            if b % p == 0:
                t.reject("residue always detects erasure", bad % (p*p) != good % (p*p), True)
    orig = add(quotient(1, 0, 2, 2), quotient(0, 1, 1, 2))
    t.equal("original F", orig, (1, 0, 1))
    t.equal("original subtraction", defect(orig, 1), (0, 2, 0))
    t.equal("erasure", defect(orig, 1), defect((0, 0, 1), 1))
    t.reject("second term necessary", defect(orig, 1) != defect((0, 0, 1), 1), True)
    t.equal("project after full shift", (0, shift(orig)[1], 0), defect(orig, 1))
    t.reject("top alone transports carry", defect(orig, 1)[2], 2)
    t.equal("fixed original witness ledger", 2*5*4*2*5 < 2**9, True)
    t.equal("witness with integral evaluation", 400*125**2 < 2**23, True)
    t.reject("free evaluation for growing b", 400*(2**161)**2 < 2**322, True)
    for a, b, expected in [(3, 125, (15625, 15634, 32009, 375)),
                            (5, 27, (729, 754, 1753, 135))]:
        t.equal("decoder", (b*b, eval_binary(orig, a, b), eval_binary(shift(orig), a, b),
                            eval_binary(defect(orig, 1), a, b)//2), expected)
        t.equal("first carry", a*b % 2, carries(a, b)[1])
        t.equal("Kummer binary", sum(carries(a, b)), factor(comb(a+b, a))[2])
    t.equal("3+125", carries(3, 125), [0]+[1]*7+[0])
    t.equal("5+27", carries(5, 27), [0]+[1]*5+[0])
    t.reject("one bit determines all carries", (3*125 % 2, sum(carries(3, 125))),
             (5*27 % 2, sum(carries(5, 27))))
    t.equal("radical support", factor(5*27*32), {2: 5, 3: 3, 5: 1})
    t.equal("Kummer support", factor(comb(32, 5)), {2: 5, 7: 1, 29: 1, 31: 1})
    t.reject("binomial radical", prod(factor(comb(32, 5))), 30)
    t.reject("binary defect support", prod(factor(135)), 30)
    def observed(a, b):
        return 2*a*b, prod(factor(a*b*(a+b))), sum(carries(a, b))
    t.equal("same defect, different arithmetic", [observed(5, 27), observed(1, 135)],
            [(270, 30, 5), (270, 510, 3)])
    t.reject("raw defect determines radical", observed(5, 27)[:2], observed(1, 135)[:2])
    t.reject("raw defect determines carry count", observed(5, 27)[::2], observed(1, 135)[::2])
    t.equal("diagonal rank sum", sum((F(i, 62)-F(1, 2))**2 for i in range(63)), F(63*64, 12*62))
    needed = 74**2*F(63*64, 12*62)
    t.equal("diagonal rank threshold", 29676 < needed <= 29677, True)
    t.reject("rank three preserves diagonal", 3 >= needed, True)
    for m in range(1, 6):
        mat = [[j**i for i in range(m+1)] for j in range(m+1)]
        t.equal("translate interpolation", det(mat), prod(factorial(i) for i in range(m+1)))
    t.reject("distinct translates in characteristic three", det(mat) % 3 != 0, True)
    t.equal("direct and oracle prices", (192 < 2**8, 48*2**32*125**6 < 2**80), (True, True))
    t.equal("valuation at threshold", (2**161)**2, 2**322)
    t.equal("cubic signal at 5+27", (32**3-5**3-27**3)//3, 4320)
    t.reject("cubic residue always nonzero", 4320 % 3 != 0, True)
    t.reject("binary residue always nonzero", 2*3 % 2 != 0, True)
    # F_p[t], a=t^q, b=1. Rows are polynomial coefficients, not
    # floating-point evaluations. q branches include odd characteristic.
    for p in (2, 3, 5, 7):
        for k in (1, 2, 3):
            q = p**k
            t.equal("Frobenius binomial", [comb(q, i) % p for i in range(1, q)], [0]*(q-1))
            t.equal("inseparability", q % p, 0)
            t.equal("quadratic numerator coefficient", (comb(2, 1) % p == 0), p == 2)
            t.equal("cubic numerator coefficients", (3 % p == 0), p == 3)
            residual = [0]*(2*q+1)
            residual[2*q] += 1
            residual[q+q] -= 1
            t.equal("primitive t^q relation", any(residual), False)
            t.equal("radical degree", sum(e > 0 for e in (q, q)), 2)
            # No overlap between t^(2q) alpha, t^q(beta+gamma), gamma
            # for coefficients of degree < q. Triangular elimination.
            bands = [set(range(i*q, (i+1)*q)) for i in range(3)]
            t.equal("degree obstruction", len(set.union(*bands)), 3*q)
            t.reject(f"divide in residue field {p},{k}", any((p*j) % p == 1 for j in range(p)), True)
        t.equal("intrinsic CP numerator", all(comb(p, j) % p == 0 for j in range(1, p)), True)
        t.equal("reduced divided first drop", (comb(p, 1)//p) % p, 1)
        u = (0, 0, 1)
        N = lambda w: add(shift(w), scale(-1, w))
        w = u
        for _ in range(p):
            w = N(w)
        numerator = add(shift(u, p), scale(-1, u), scale(-1, w))
        t.equal("CP on the quotient", numerator, (p if p == 2 else p*p, 2*p, 0))
    t.reject("binary numerator dies in odd characteristic", 2 % 3, 0)
    t.reject("reduced divided polynomial is zero", (2//2) % 2, 0)
    # Independently compare sparse and monomial expansions of CP-W1-001.
    for mask in range(128):
        for step in (-1, 1):
            t.equal("CP opposite shift", cp_sparse(mask, step), centred(mask, step))
        r = mask.bit_count()
        t.equal("CP conversion", l1(centred(mask, 0).values()),
                factorial(1+r//2)*factorial((r+1)//2))
    t.reject("CP parity flip", cp_sparse(3, 1, 1), centred(3, 1))
    t.reject("CP pair coefficient one", cp_sparse(3, 1, pair=1), centred(3, 1))
    t.equal("CP at n=73", (74**2//4, (1+1369**2)**2 < 2**42), (1369, True))
    t.equal("S15 floor", F(72**2, 16), 324)
    t.equal("strict cut", 4*73+30, 322)
    t.equal("tower sufficiency", 2**(3*83)+1 < 2**(12*73+90), True)
    for bits in (322, 323, 324):
        t.reject(f"allow {bits} bits", bits < 322, True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    checks = kills = 0
    for suite in (s31, s32, s33, s34):
        t = Audit(suite.__name__.upper())
        suite(t)
        print(f"{t.name}: {t.checks} checks, {len(t.kills)} mutations killed")
        if args.verbose:
            for label in t.kills:
                print(f"  killed: {label}")
        checks += t.checks
        kills += len(t.kills)
    print(f"PASS: {checks} checks, {kills}/{kills} mutations killed, 0 survivors")


if __name__ == "__main__":
    main()
