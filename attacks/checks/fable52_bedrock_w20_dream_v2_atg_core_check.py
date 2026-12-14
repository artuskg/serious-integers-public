#!/usr/bin/env python3
"""Verifier for the Dream v2 report (ATG core dissection and a common-theory candidate).

Standard library only.  Deterministic.  Run:  python3 -B <this file>

Sections
  A  Row 18 on circuit frames: the literal leftHandSide against the closed form (Lemma L1)
  B  Binomial points: every circuit frame contains a radical inequality (Lemma L2)
  C  Diagonal families: the normals are needed (Lemma L3)
  D  Value distributions do not see the sign of a multiplicity (Lemma S)
  E  The alternating group on five letters: permutation data, monomial cone, first signed pattern
  F  Scale: matrix rank is multiplicative, tensor rank is not (Strassen's seven products)
  G  Function-field calibration of the four-term bound and the integer family t = 2^k
  H  Census of four-term equations in {2,3}-units inside a box (numeric)
  I  The soft-max defect of a rank-two diagonal (numeric)
  J  Tower levels: Row 02, the abc content of Row 18 and the comparator multiplier
  K  Frobenius families over F_p(t) and carries over Z (Lemma L4)
  L  The quaternion order of discriminant six: Rosati involution and the unit 2 + j (orbit witness)
Each section plants mutated claims.  A mutant survives if the mutated claim passes all its samples.
"""
import cmath
import itertools
import math
import random
import sys
from fractions import Fraction
from math import comb, gcd

CHECKS = 0
FAILED = []
MUTANTS = []          # (name, survived)
NOTES = []


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILED.append(label)


def mutant(name, survived):
    MUTANTS.append((name, bool(survived)))


# ---------------------------------------------------------------- arithmetic helpers
def vp(n, p):
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def abs_p(q, p):
    """p-adic absolute value of a rational number, as a Fraction (zero for zero)."""
    q = Fraction(q)
    if q == 0:
        return Fraction(0)
    v = vp(q.numerator, p) - vp(q.denominator, p)
    return Fraction(p) ** (-v)


def prime_factors(n):
    n = abs(n)
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out.append(n)
    return out


def primes_upto(m):
    return [p for p in range(2, m + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def rank_q(rows):
    """Rank over the rationals by exact elimination."""
    mat = [[Fraction(v) for v in row] for row in rows]
    rk = 0
    ncol = len(mat[0]) if mat else 0
    for col in range(ncol):
        piv = None
        for i in range(rk, len(mat)):
            if mat[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        for i in range(len(mat)):
            if i != rk and mat[i][col] != 0:
                f = mat[i][col] / mat[rk][col]
                mat[i] = [u - f * w for u, w in zip(mat[i], mat[rk])]
        rk += 1
    return rk


# ---------------------------------------------------------------- A: Row 18, literal definition
def circuit_forms(r):
    rows = [tuple(1 if j == i else 0 for j in range(r)) for i in range(r)]
    rows.append(tuple(1 for _ in range(r)))
    return rows


def dotf(l, x):
    return sum(Fraction(a) * Fraction(b) for a, b in zip(l, x))


def lhs_literal(L, T, f_inf, f_fin, x):
    """leftHandSide of EffectiveSubspace.lean for K = Q: one real place of multiplicity one,
    then the places of T.  f_inf and f_fin[p] are the chosen index tuples."""
    n_inf = max(abs(Fraction(c)) for c in x)
    out = Fraction(1)
    for i in f_inf:
        out *= abs(dotf(L[i], x)) / n_inf
    for p in T:
        n_fin = max(abs_p(c, p) for c in x)
        for i in f_fin[p]:
            out *= abs_p(dotf(L[i], x), p) / n_fin
    return out


def frames(L, r):
    """All index sets of size r whose forms are linearly independent."""
    return [S for S in itertools.combinations(range(len(L)), r) if rank_q([L[i] for i in S]) == r]


def min_lhs(L, r, T, x, drop_rule=None):
    """Minimum of the literal left side over all frame choices.  The factors are nonnegative and the
    choices at different places are independent, so the minimum is the product of the local minima."""
    fr = frames(L, r)
    n_inf = max(abs(Fraction(c)) for c in x)
    vals = [dotf(l, x) for l in L]

    def local_inf(S):
        out = Fraction(1)
        for i in S:
            out *= abs(vals[i]) / n_inf
        return out

    if drop_rule == 'smallest':            # planted mutation: drop the smallest value at infinity
        j = min(range(len(L)), key=lambda i: abs(vals[i]))
        total = local_inf(tuple(i for i in range(len(L)) if i != j))
    else:
        total = min(local_inf(S) for S in fr)
    for p in T:
        n_fin = max(abs_p(c, p) for c in x)
        best = None
        for S in fr:
            cur = Fraction(1)
            for i in S:
                cur *= abs_p(vals[i], p) / n_fin
            best = cur if best is None or cur < best else best
        total *= best
    return total


def primitive(x):
    den = 1
    for c in x:
        den = den * Fraction(c).denominator // gcd(den, Fraction(c).denominator)
    ints = [int(Fraction(c) * den) for c in x]
    g = 0
    for c in ints:
        g = gcd(g, abs(c))
    return [c // g for c in ints]


def closed_form(r, T, x, normalise=True, use_T_part=False):
    xi = primitive(x) if normalise else [int(Fraction(c) * math.lcm(*[Fraction(d).denominator for d in x]))
                                         for c in x]
    vals = xi + [sum(xi)]
    Pi = 1
    for v in vals:
        Pi *= abs(v)
    t_part = 1
    for p in T:
        t_part *= p ** vp(Pi, p)
    Pi_free = Pi // t_part
    M = max(abs(v) for v in vals)
    H = max(abs(c) for c in xi)
    num = t_part if use_T_part else Pi_free
    return Fraction(num, M * H ** r), Pi_free, M, H


def section_a():
    rng = random.Random(20261213)
    small_primes = [2, 3, 5, 7, 11, 13]
    samples = []
    for r in (2, 3, 4, 5):
        L = circuit_forms(r)
        ok(len(frames(L, r)) == r + 1, f'A: every {r} of the {r + 1} circuit rows are independent')
        count = 0
        while count < (120 if r < 5 else 60):
            bound = rng.choice([9, 60, 4000])
            xi = [rng.randint(-bound, bound) for _ in range(r)]
            if 0 in xi or sum(xi) == 0:
                continue
            scale = Fraction(rng.randint(1, 12), rng.randint(1, 12)) * rng.choice([1, -1])
            x = [Fraction(c) * scale for c in xi]
            pool = set(rng.sample(small_primes, rng.randint(0, 4)))
            for v in xi + [sum(xi)]:
                pf = prime_factors(v)
                if pf and rng.random() < 0.6:
                    pool.add(rng.choice(pf))
            T = sorted(pool)
            samples.append((r, L, T, x))
            count += 1
    agree_m1 = agree_m2 = agree_m3 = agree_m4 = True
    for r, L, T, x in samples:
        m = min_lhs(L, r, T, x)
        cf, Pi_free, M, H = closed_form(r, T, x)
        ok(m == cf, 'A: minimum of the literal left side equals Pi_free / (M * H^r)')
        for n in (0, 1, 3):
            literal = m ** (n + 1) <= Fraction(1, H ** (r * (n + 1) + 1))
            closed = Pi_free ** (n + 1) * H <= M ** (n + 1)
            ok(literal == closed, 'A: hypothesis hle is the inequality Pi_free <= M * H^(-1/(n+1))')
        # planted mutations
        if Fraction(Pi_free, H ** (r + 1)) != m:
            agree_m1 = False
        if min_lhs(L, r, T, x, drop_rule='smallest') != m:
            agree_m2 = False
        if closed_form(r, T, x, normalise=False)[0] != m:
            agree_m3 = False
        if closed_form(r, T, x, use_T_part=True)[0] != m:
            agree_m4 = False
    mutant('A1 closed form with H^(r+1) in place of M*H^r', agree_m1)
    mutant('A2 drop the smallest value at infinity', agree_m2)
    mutant('A3 no reduction to the primitive point', agree_m3)
    mutant('A4 T-part in place of the prime-to-T part', agree_m4)
    # one fully literal brute force over every pair of frame choices (r = 3, two primes)
    L = circuit_forms(3)
    fr = frames(L, 3)
    x = [Fraction(12), Fraction(-35), Fraction(50)]
    T = [3, 5]
    brute = min(lhs_literal(L, T, S0, {3: S1, 5: S2}, x) for S0 in fr for S1 in fr for S2 in fr)
    ok(brute == min_lhs(L, 3, T, x) == closed_form(3, T, x)[0], 'A: brute force over all 64 frame triples')
    NOTES.append(f'A: {len(samples)} random points in ranks 2..5')


# ---------------------------------------------------------------- B: binomial points
def binom_point(r, a, b):
    m = r - 1
    return [comb(m, k) * a ** k * b ** (m - k) for k in range(m + 1)]


def ilog2(n):
    return n.bit_length() - 1


def single_bound_exponent(n, R, d, t):
    """Exponent of 2 in singleBound n R d t (EffectiveSubspace.lean, lines 50-51)."""
    return (16 * (n + R + 1)) ** (3 * n + 70) * ((d + 1) ** 7 * (t + 1) ** 6 * (ilog2((d + 1) * (t + 1)) + 1) ** 7)


def section_b():
    rng = random.Random(77)
    tested = 0
    for r in (2, 3, 4, 5, 6):
        m = r - 1
        L = circuit_forms(r)
        pairs = []
        while len(pairs) < 14:
            a, b = rng.randint(1, 400), rng.randint(1, 400)
            if gcd(a, b) == 1:
                pairs.append((a, b))
        for a, b in pairs:
            c = a + b
            x = binom_point(r, a, b)
            g = 0
            for v in x:
                g = gcd(g, v)
            ok(g == 1, 'B: the binomial point is primitive')
            ok(sum(x) == c ** m, 'B: the coordinates add up to (a+b)^(r-1)')
            T = sorted(set(prime_factors(a * b * c)) | set(primes_upto(m)))
            cf, Pi_free, M, H = closed_form(r, T, x)
            ok(Pi_free == 1 and M == c ** m, 'B: all r+1 values are T-units and the largest is (a+b)^(r-1)')
            mn = min_lhs(L, r, T, x)
            ok(mn == Fraction(1, c ** m * H ** r), 'B: literal minimum is 1/((a+b)^(r-1) * H^r)')
            ok(mn <= Fraction(1, H ** (r + 1)), 'B: hypothesis hle holds at n = 0')
            ok(c ** m <= (m + 1) * H, 'B: (a+b)^(r-1) <= r * H')
            tested += 1
    # every integer normal has max |y_k| * C(m,k) >= max(a,b)
    found = 0
    bound_ok = True
    naive_ok = True
    for r, Y in ((3, 3), (4, 2)):
        m = r - 1
        for a in range(1, 26):
            for b in range(a, 26):
                if gcd(a, b) != 1:
                    continue
                x = binom_point(r, a, b)
                for y in itertools.product(range(-Y, Y + 1), repeat=r):
                    if any(y) and sum(u * v for u, v in zip(y, x)) == 0:
                        found += 1
                        if max(abs(y[k]) * comb(m, k) for k in range(r)) < max(a, b):
                            bound_ok = False
                        if max(abs(u) for u in y) < max(a, b):
                            naive_ok = False
    ok(found > 0 and bound_ok, 'B: every small integer normal obeys max |y_k| C(m,k) >= max(a,b)')
    x = binom_point(3, 4, 1)          # k-th coordinate C(2,k) 4^k: (1, 8, 16)
    ok(x == [1, 8, 16] and 16 * 1 - 2 * 8 + 0 == 0, 'B: sharpness, normal (16,-2,0)/gcd on the point (1,8,16)')
    y = (0, 2, -1)
    ok(sum(u * v for u, v in zip(y, x)) == 0 and max(abs(y[k]) * comb(2, k) for k in range(3)) == 4,
       'B: the normal (0,2,-1) attains max |y_k| C(2,k) = max(a,b) = 4')
    mutant('B3 normal bound without the binomial factor', naive_ok)
    # planted: non-coprime pair
    g = 0
    for v in binom_point(3, 2, 4):
        g = gcd(g, v)
    mutant('B1 primitive without gcd(a,b) = 1', g == 1)
    # planted: T without the primes up to r-1
    x = binom_point(4, 1, 1)
    T = prime_factors(1 * 1 * 2)
    mutant('B2 T without the primes below r', closed_form(4, T, x)[1] == 1)
    # threshold arithmetic
    E3 = single_bound_exponent(3, 4, 1, 0)
    ok(E3 == 2 ** 567, 'B: singleBound 3 4 1 0 = 2^(2^567)')
    ok(single_bound_exponent(3, 4, 1, 1) == 128 ** 79 * 2 ** 13 * 3 ** 7, 'B: singleBound 3 4 1 1 as in the split case')
    ok(4 ** 3 * (3 + 1) ** 2 == 1024, 'B: normal budget 4^r (r+1)^2 at r = 3')
    for r in (2, 3, 4, 5):
        ok(single_bound_exponent(r, r + 1, 1, 0) == (32 * (r + 1)) ** (3 * r + 70) * 2 ** 14,
           'B: singleBound r (r+1) 1 0 = 2^((32(r+1))^(3r+70) * 2^14)')
    mutant('B4 exponent 2^566 for singleBound 3 4 1 0', E3 == 2 ** 566)
    NOTES.append(f'B: {tested} binomial points in ranks 2..6, {found} small normals examined')


# ---------------------------------------------------------------- C: diagonal families
def section_c():
    L = circuit_forms(3)
    hits = 0
    for k in range(2, 30, 3):
        j = max(1, round(k * math.log(2) / math.log(3)))
        x = [2 ** k, -2 ** k, 3 ** j]
        T = [2, 3]
        cf, Pi_free, M, H = closed_form(3, T, x)
        ok(Pi_free == 1 and cf == Fraction(1, M * H ** 3), 'C: diagonal point, all four values are {2,3}-units')
        ok(min_lhs(L, 3, T, x) == cf, 'C: literal minimum on the diagonal point')
        ok(cf <= Fraction(1, H ** 4), 'C: hle at n = 0 on the diagonal point')
        ok(x[0] + x[1] == 0, 'C: the normal (1,1,0) annihilates the point')
        hits += 1
    for B_toy in (10, 1000):
        k = math.ceil(B_toy * (1 + math.log(6)) / math.log(2)) + 1
        ok(k * math.log(2) > B_toy * (1 + math.log(6)), 'C: the family passes any fixed multiple of 1 + log rad')
    # planted: a generic unit point does not satisfy the hypothesis
    generic_all = True
    for k, j, l in ((5, 3, 2), (9, 6, 4), (14, 9, 6), (20, 13, 9)):
        x = [2 ** k, 3 ** j, 5 ** l]
        cf, Pi_free, M, H = closed_form(3, [2, 3, 5], x)
        if not (Pi_free * H <= M):
            generic_all = False
    mutant('C1 every unit point satisfies hle', generic_all)
    NOTES.append(f'C: {hits} diagonal points')


# ---------------------------------------------------------------- D: value distributions
def lpoly_mul(P, Q):
    out = {}
    for e1, c1 in P.items():
        for e2, c2 in Q.items():
            e = tuple(u + v for u, v in zip(e1, e2))
            out[e] = out.get(e, 0) + c1 * c2
    return {e: c for e, c in out.items() if c != 0}


def moment(P, q, nvar):
    """Constant term of P^q: the q-th moment when the variables are independent uniform phases."""
    cur = {tuple([0] * nvar): 1}
    for _ in range(q):
        cur = lpoly_mul(cur, P)
    return cur.get(tuple([0] * nvar), 0)


def trig(ns, exps, nvar, const=0):
    P = {}
    for n, e in zip(ns, exps):
        for s in (1, -1):
            key = tuple(s * t for t in e)
            P[key] = P.get(key, 0) + n
    if const:
        key = tuple([0] * nvar)
        P[key] = P.get(key, 0) + const
    return P


def section_d():
    unit = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for ns in ((1, 1, 1), (2, 1, 3), (1, 4, 2)):
        base = [moment(trig(ns, unit, 3), q, 3) for q in range(1, 7)]
        for signs in itertools.product((1, -1), repeat=3):
            flipped = tuple(s * n for s, n in zip(signs, ns))
            ok([moment(trig(flipped, unit, 3), q, 3) for q in range(1, 7)] == base,
               'D: moments 1..6 are unchanged by sign flips for independent phases')
        for q in (2, 4, 6):
            formula = 0
            for ks in itertools.product(range(q // 2 + 1), repeat=3):
                if sum(ks) == q // 2:
                    term = math.factorial(q)
                    for k, n in zip(ks, ns):
                        term = term * n ** (2 * k) // (math.factorial(k) ** 2)
                    formula += term
            ok(base[q - 1] == formula, 'D: even moments equal the multinomial formula in the squares')
    # the centre: a constant term is seen by the mean
    ok(moment(trig((1, 2, 1), unit, 3, const=3), 1, 3) == 3 and moment(trig((1, 2, 1), unit, 3, const=-3), 1, 3) == -3,
       'D: the constant (central) term changes the mean')
    # planted: dependent frequencies gamma and 2*gamma
    dep = [(1,), (2,)]
    mutant('D1 sign-insensitivity for dependent frequencies',
           moment(trig((1, 1), dep, 1), 3, 1) == moment(trig((1, -1), dep, 1), 3, 1))
    mutant('D2 the mean does not see the central term',
           moment(trig((1,), [(1,)], 1, const=2), 1, 1) == moment(trig((1,), [(1,)], 1, const=-2), 1, 1))
    NOTES.append('D: three amplitude vectors, all eight sign patterns, moments 1..6')


# ---------------------------------------------------------------- E: the alternating group
def compose(p, q):
    return tuple(p[i] for i in q)


def inverse(p):
    inv = [0] * len(p)
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def is_even(p):
    return sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]) % 2 == 0


def closure(gens, ident):
    S = {ident}
    stack = [ident]
    while stack:
        x = stack.pop()
        for g in gens:
            y = compose(x, g)
            if y not in S:
                S.add(y)
                stack.append(y)
    return frozenset(S)


def section_e():
    ident = tuple(range(5))
    G = [p for p in itertools.permutations(range(5)) if is_even(p)]
    ok(len(G) == 60, 'E: sixty even permutations')
    inv = {g: inverse(g) for g in G}

    def conj(x, g):
        return compose(compose(inv[x], g), x)

    def order(g):
        k, cur = 1, g
        while cur != ident:
            cur = compose(cur, g)
            k += 1
        return k

    g5 = (1, 2, 3, 4, 0)
    cls = []
    seen = set()
    for g in G:
        if g not in seen:
            c = frozenset(conj(x, g) for x in G)
            cls.append(c)
            seen |= c
    by = {}
    for c in cls:
        o = order(next(iter(c)))
        by.setdefault(o, []).append(c)
    ok(sorted((o, len(c)) for o, cs in by.items() for c in cs) == [(1, 1), (2, 15), (3, 20), (5, 12), (5, 12)],
       'E: class sizes 1, 15, 20, 12, 12')
    c5a = [c for c in by[5] if g5 in c][0]
    c5b = [c for c in by[5] if g5 not in c][0]
    ok(compose(g5, g5) in c5b, 'E: the square of a five-cycle lies in the other class')
    classes = [by[1][0], by[2][0], by[3][0], c5a, c5b]
    reps = [next(iter(c)) for c in classes]
    phi, phib = (1 + 5 ** 0.5) / 2, (1 - 5 ** 0.5) / 2
    table = [[1, 1, 1, 1, 1], [3, -1, 0, phi, phib], [3, -1, 0, phib, phi], [4, 0, 1, -1, -1], [5, 1, -1, 0, 0]]
    degs = [1, 3, 3, 4, 5]
    for i in range(5):
        for j in range(5):
            ip = sum(len(c) * table[i][k] * table[j][k] for k, c in enumerate(classes)) / 60
            ok(abs(ip - (1 if i == j else 0)) < 1e-12, 'E: the character table is orthonormal')
    subs = set()
    for g in G:
        for h in G:
            subs.add(closure((g, h), ident))
    ok(len(subs) == 59, 'E: fifty-nine subgroups')
    # permutation characters do not separate the two classes of five-cycles
    ok(all(len(H & c5a) == len(H & c5b) for H in subs), 'E: every permutation character agrees on the two classes')
    mono = set()
    theta_seen = False
    for H in subs:
        Hl = sorted(H)
        D = closure([compose(compose(inv[x], inv[y]), compose(x, y)) for x in Hl for y in Hl], ident)
        cos = {}
        cos_list = []
        for h in Hl:
            key = frozenset(compose(h, d) for d in D)
            if key not in cos:
                cos[key] = len(cos_list)
                cos_list.append(h)
        idx = {h: cos[frozenset(compose(h, d) for d in D)] for h in Hl}
        k = len(cos_list)
        e0 = idx[ident]
        mul = [[idx[compose(cos_list[i], cos_list[j])] for j in range(k)] for i in range(k)]
        others = [i for i in range(k) if i != e0]
        for vals in itertools.product(range(k), repeat=len(others)):
            f = [0] * k
            for i, v in zip(others, vals):
                f[i] = v
            if any(f[mul[i][j]] != (f[i] + f[j]) % k for i in range(k) for j in range(k)):
                continue
            ind = []
            for g in reps:
                s = 0
                for x in G:
                    y = conj(x, g)
                    if y in H:
                        s += cmath.exp(2j * cmath.pi * f[idx[y]] / k)
                ind.append(s / len(H))
            mult = []
            for i in range(5):
                v = sum(len(c) * ind[t] * table[i][t] for t, c in enumerate(classes)) / 60
                ok(abs(v.imag) < 1e-9 and abs(v.real - round(v.real)) < 1e-9 and round(v.real) >= 0,
                   'E: monomial multiplicities are nonnegative integers')
                mult.append(round(v.real))
            ok(sum(m * d for m, d in zip(mult, degs)) == 60 // len(H), 'E: degree of the induced character')
            if all(v == 0 for v in f):
                ok(mult[1] == mult[2], 'E: permutation characters contain the two cubic characters equally')
            elif mult[1] != mult[2]:
                theta_seen = True
            mono.add(tuple(mult))
    ok(theta_seen, 'E: some monomial character separates the two cubic characters')
    expected = {(1, 0, 0, 0, 0), (0, 0, 0, 0, 1), (1, 0, 0, 1, 0), (0, 1, 1, 0, 0),
                (0, 1, 0, 1, 1), (0, 0, 1, 1, 1), (0, 1, 1, 1, 0)}
    ok(expected <= mono, 'E: the seven extremal monomial characters occur')
    best = None
    arg = []
    best0 = None
    arg0 = []
    for n in itertools.product(range(-4, 5), repeat=5):
        if min(n) >= 0:
            continue
        if any(sum(a * b for a, b in zip(n, m)) < 0 for m in mono):
            continue
        r = sum(a * d for a, d in zip(n, degs))
        if best is None or r < best:
            best, arg = r, [n]
        elif r == best:
            arg.append(n)
        if n[0] == 0:
            if best0 is None or r < best0:
                best0, arg0 = r, [n]
            elif r == best0:
                arg0.append(n)
    ok(best == 3 and arg == [(1, 1, 1, -1, 0)],
       'E: the first signed pattern has total order three and is (1, 1, 1, -1, 0)')
    ok(best0 == 4 and sorted(arg0) == [(0, -1, 1, 1, 0), (0, 1, -1, 1, 0)],
       'E: off the zeros of the base zeta the first signed patterns are (0, +-1, -+1, 1, 0) at order four')
    ok(sum(v * v for v in (1, 1, 1, -1, 0)) <= 3 ** 2 and sum(v * v for v in (0, 1, -1, 1, 0)) <= 4 ** 2,
       'E: the quadratic bound excludes neither pattern')
    mutant('E1 monomial characters do not separate the two cubic characters', not theta_seen)
    mutant('E2 a signed pattern exists at total order two', best is not None and best <= 2)
    mutant('E3 a signed pattern without a base zero exists at total order three', best0 is not None and best0 <= 3)
    NOTES.append(f'E: {len(subs)} subgroups, {len(mono)} distinct monomial characters, first signed orders {best} and {best0}')


# ---------------------------------------------------------------- F: scale
def kron(A, B):
    return [[a * b for a in ra for b in rb] for ra in A for rb in B]


def strassen(A, B, drop=None):
    (a11, a12), (a21, a22) = A
    (b11, b12), (b21, b22) = B
    M = [(a11 + a22) * (b11 + b22), (a21 + a22) * b11, a11 * (b12 - b22), a22 * (b21 - b11),
         (a11 + a12) * b22, (a21 - a11) * (b11 + b12), (a12 - a22) * (b21 + b22)]
    if drop is not None:
        M[drop] = 0
    return [[M[0] + M[3] - M[4] + M[6], M[2] + M[4]], [M[1] + M[3], M[0] - M[1] + M[2] + M[5]]]


def matmul2(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def mamu(n, m, p):
    """Matrix multiplication tensor <n,m,p> as a dictionary on index triples."""
    return {(i * m + j, j * p + k, k * n + i): 1 for i in range(n) for j in range(m) for k in range(p)}


def tkron(T1, d1, T2, d2):
    out = {}
    for (x1, y1, z1), c1 in T1.items():
        for (x2, y2, z2), c2 in T2.items():
            out[(x1 * d2[0] + x2, y1 * d2[1] + y2, z1 * d2[2] + z2)] = c1 * c2
    return out, (d1[0] * d2[0], d1[1] * d2[1], d1[2] * d2[2])


def flatten_rank(T, dims, leg):
    rows = {}
    for idx, c in T.items():
        rest = tuple(v for t, v in enumerate(idx) if t != leg)
        rows.setdefault(idx[leg], {})[rest] = c
    cols = sorted({k for r in rows.values() for k in r})
    return rank_q([[r.get(k, 0) for k in cols] for r in rows.values()])


def section_f():
    rng = random.Random(5)
    for _ in range(40):
        ra, rb = rng.randint(1, 3), rng.randint(1, 3)
        A = [[rng.randint(-3, 3) for _ in range(3)] for _ in range(ra)]
        A += [[sum(rng.randint(-2, 2) * v for v in col) for col in zip(*A)] for _ in range(3 - ra)]
        B = [[rng.randint(-3, 3) for _ in range(3)] for _ in range(rb)]
        B += [[sum(rng.randint(-2, 2) * v for v in col) for col in zip(*B)] for _ in range(3 - rb)]
        ok(rank_q(kron(A, B)) == rank_q(A) * rank_q(B), 'F: matrix rank is multiplicative under the Kronecker product')
    basis = [[[1 if (i, j) == (u, v) else 0 for j in range(2)] for i in range(2)] for u in range(2) for v in range(2)]
    ok(all(strassen(A, B) == matmul2(A, B) for A in basis for B in basis), 'F: seven products multiply 2x2 matrices')
    mutant('F1 six products suffice (seventh dropped)',
           all(strassen(A, B, drop=6) == matmul2(A, B) for A in basis for B in basis))
    t1, t2, t3 = mamu(2, 1, 1), mamu(1, 2, 1), mamu(1, 1, 2)
    d1, d2, d3 = (2, 1, 2), (2, 2, 1), (1, 2, 2)
    for T, d in ((t1, d1), (t2, d2), (t3, d3)):
        ok(len(T) == 2 and max(flatten_rank(T, d, leg) for leg in range(3)) == 2, 'F: each factor has rank two')
    P, dP = tkron(t1, d1, t2, d2)
    P, dP = tkron(P, dP, t3, d3)
    relabel = {(x, y, (z % 2) * 2 + z // 2): c for (x, y, z), c in P.items()}
    ok(dP == (4, 4, 4) and relabel == mamu(2, 2, 2), 'F: the product of the three factors is <2,2,2>')
    NOTES.append('F: rank(<2,2,2>) <= 7 < 8 = 2*2*2')


# ---------------------------------------------------------------- G: function-field calibration
def pmul(P, Q):
    out = [0] * (len(P) + len(Q) - 1)
    for i, a in enumerate(P):
        for j, b in enumerate(Q):
            out[i + j] += a * b
    return out


def padd(*Ps):
    n = max(len(P) for P in Ps)
    return [sum(P[i] if i < len(P) else 0 for P in Ps) for i in range(n)]


def section_g():
    t, t1 = [0, 1], [1, 1]
    cube = pmul(pmul(t1, t1), t1)
    terms = [cube, [-c for c in pmul(pmul(t, t), t)], [-3 * c for c in pmul(t, t1)], [-1]]
    ok(all(c == 0 for c in padd(*terms)), 'G: (t+1)^3 - t^3 - 3t(t+1) - 1 = 0')
    max_deg = max(len(P) - 1 for P in terms)
    rad_deg = 2                       # the radical of the product is t(t+1)
    ok(max_deg == 3 == 3 * (rad_deg - 1), 'G: equality in max deg <= 3 (deg rad - 1) for four terms')
    mutant('G1 the four-term bound holds with constant 2', max_deg <= 2 * (rad_deg - 1))
    last = 0.0
    for k in (5, 10, 20, 40, 60, 200):
        tt = 2 ** k
        H = (tt + 1) ** 3
        ok((tt + 1) ** 3 - tt ** 3 - 3 * tt * (tt + 1) - 1 == 0, 'G: the integer family at t = 2^k')
        q = math.log(H) / math.log(6 * (tt + 1))     # rad(abcd) divides 6 (2^k + 1)
        ok(q > last, 'G: the quality lower bound increases along t = 2^k')
        last = q
    ok(last > 2.96, 'G: quality above 2.96 at k = 200')
    NOTES.append(f'G: quality lower bound {last:.4f} at t = 2^200')


# ---------------------------------------------------------------- H: census in a box
def section_h(box=10 ** 9):
    units = sorted(2 ** i * 3 ** j for i in range(40) for j in range(26) if 2 ** i * 3 ** j <= box)
    signed = units + [-u for u in units]
    sums = {}
    for a in range(len(signed)):
        for b in range(a, len(signed)):
            s = signed[a] + signed[b]
            if s != 0:
                sums.setdefault(s, []).append((signed[a], signed[b]))
    sols = set()
    for s, lst in sums.items():
        if s < 0 or -s not in sums:
            continue
        for p, q in lst:
            for u, v in sums[-s]:
                if p + u == 0 or p + v == 0 or q + u == 0 or q + v == 0:
                    continue
                g = gcd(gcd(abs(p), abs(q)), gcd(abs(u), abs(v)))
                if g != 1:
                    continue
                tup = tuple(sorted((p, q, u, v)))
                neg = tuple(sorted((-p, -q, -u, -v)))
                sols.add(min(tup, neg))
    ok(all(sum(sol) == 0 for sol in sols), 'H: every recorded tuple sums to zero')
    ok((-9, 1, 2, 6) in sols or (-6, -2, -1, 9) in sols, 'H: 1 + 2 + 6 = 9 is found')
    heights = sorted((max(abs(v) for v in sol), sol) for sol in sols)
    top = heights[-1]
    NOTES.append(f'H: box {box:.0e}, {len(units)} units, {len(sols)} primitive solutions without vanishing subsum, '
                 f'largest height {top[0]} at {top[1]}, quality {math.log(top[0]) / math.log(6):.3f}')
    return len(sols), top


# ---------------------------------------------------------------- I: soft-max defect
def logcosh(x):
    x = abs(x)
    return x + math.log1p(math.exp(-2 * x)) - math.log(2)


def soft_defect(a, b, lam):
    primes = set(prime_factors(a)) | set(prime_factors(b))
    logs = [math.log(abs(a) / abs(b))] + [(vp(b, p) - vp(a, p)) * math.log(p) for p in primes]
    return sum(lam * logcosh(u / (2 * lam)) for u in logs), logs


def section_i():
    for a, b in ((3, 7), (10, 21), (128, 125), (1, 97)):
        ok(abs(sum(soft_defect(a, b, 1.0)[1])) < 1e-12, 'I: product formula')
        d0, logs = soft_defect(a, b, 1e-3)
        ok(abs(d0 - math.log(max(a, b))) < 1e-2, 'I: small temperature gives the Weil height')
        d1, logs = soft_defect(a, b, 1e3)
        ok(abs(d1 * 8e3 / sum(u * u for u in logs) - 1) < 1e-4, 'I: large temperature gives the quadratic form')
        u, w, lam = math.log(a), math.log(b), 0.7
        soft = lam * math.log(math.exp(u / lam) + math.exp(w / lam)) - (u + w) / 2 - lam * math.log(2)
        ok(abs(soft - lam * logcosh((u - w) / (2 * lam))) < 1e-12, 'I: soft-max minus mean is log cosh')
    ok(soft_defect(1, 1, 0.5)[0] == 0.0 and soft_defect(5, 5, 0.5)[0] == 0.0, 'I: the defect vanishes at +-1')
    mutant('I1 the defect vanishes at 2', soft_defect(2, 1, 0.5)[0] == 0.0)


# ---------------------------------------------------------------- J: tower levels
def section_j():
    """Multipliers K in c <= K * rad^E are compared through exact exponents.
    Row 02 at n:            log2 K = 2^(2^(12n+90)).
    Row 18, rank 3 (L2):    K = sqrt(3) e^(B/2), B = 2^(2^567), so B/2 < log2 K < B.
    Row 18, rank 2 (B46):   log b <= S0 (1 + log rad), S0 = 2^(96^76 * 2^14).
    Comparator EffectiveABC: cutoff = 3^(2^(D^3)), D = 2^(w^50), w = 2^ceil(64000/eta), eta < 1/2."""
    e3 = single_bound_exponent(3, 4, 1, 0)            # log2 B
    e2 = single_bound_exponent(2, 3, 1, 0)            # log2 S0
    ok(e3 == 2 ** 567 and e2 == 96 ** 76 * 2 ** 14, 'J: exponents of the two printed multipliers')
    ok(2 ** 514 < e2 < 2 ** 515, 'J: log2 log2 S0 lies between 514 and 515')
    # Row 02 at n gives the rank-three consequence as soon as 2^(2^(12n+90)) <= B/2
    good3 = [n for n in range(0, 60) if 2 ** (12 * n + 90) <= e3 - 1]
    ok(good3 == list(range(0, 40)), 'J: Row 02 at n <= 39 has a multiplier below sqrt(3) e^(B/2)')
    # Row 02 at n gives the rank-two inequality as soon as 2^(2^(12n+90)) <= S0
    good2 = [n for n in range(0, 60) if 2 ** (12 * n + 90) <= e2]
    ok(good2 == list(range(0, 36)), 'J: Row 02 at n <= 35 has a multiplier below S0')
    ok(all(1 + Fraction(1, n + 1) <= 2 for n in range(0, 60)), 'J: the Row 02 exponent never exceeds 2')
    # the comparator: eta = delta / (1 + 2 delta) < 1/2 for every delta > 0
    w_exp_min = None
    for delta in (Fraction(1, 1000), Fraction(1), Fraction(7, 3), Fraction(10 ** 6), Fraction(10 ** 30)):
        eta = delta / (1 + 2 * delta)
        ok(0 < eta < Fraction(1, 2), 'J: the saving parameter of the comparator is below one half')
        w_exp = math.ceil(Fraction(64000) / eta)       # wittLength = 2^w_exp
        ok(w_exp >= 128001, 'J: the Witt length is at least 2^128001')
        w_exp_min = w_exp if w_exp_min is None else min(w_exp_min, w_exp)
    ok(w_exp_min == 128001, 'J: the bound 128001 is attained for large delta')
    d_exp_min = 50 * 128001                            # digitCount = 2^(w^50) >= 2^(2^d_exp_min)
    ok(d_exp_min == 6400050, 'J: digit count at least 2^(2^6400050)')
    lvl3_comparator = 3 * (1 << d_exp_min)             # log2 log2 heightThreshold >= this integer
    ok(lvl3_comparator > 567 > 514 > 90, 'J: third-level exponents: comparator > rank 3 > rank 2 > Row 02 at n = 0')
    ok(lvl3_comparator.bit_length() == d_exp_min + 2, 'J: the comparator exponent has 6400052 binary digits')
    mutant('J1 Row 02 at n = 40 is below the rank-three multiplier', 2 ** (12 * 40 + 90) <= e3 - 1)
    mutant('J2 Row 02 at n = 36 is below the rank-two multiplier', 2 ** (12 * 36 + 90) <= e2)
    mutant('J3 the comparator threshold is below the rank-three demand', lvl3_comparator <= 567)
    NOTES.append('J: log2 log2 log2 of the multipliers: Row 02 at n=0: 90; Row 18 rank 2: 514.46; '
                 'Row 18 rank 3: 567; comparator: at least 3 * 2^6400050')


# ---------------------------------------------------------------- K: Frobenius families and carries
def pmul_mod(P, Q, p):
    out = [0] * (len(P) + len(Q) - 1)
    for i, a in enumerate(P):
        if a:
            for j, b in enumerate(Q):
                out[i + j] = (out[i + j] + a * b) % p
    return out


def ppow_mod(P, e, p):
    out = [1]
    base = P[:]
    while e:
        if e & 1:
            out = pmul_mod(out, base, p)
        base = pmul_mod(base, base, p)
        e >>= 1
    return out


def carry(a, b, p):
    num = (a + b) ** p - a ** p - b ** p
    assert num % p == 0
    return num // p


def section_k():
    # over F_p[t]: (t + 1)^(p^k) = t^(p^k) + 1, so the point (t^(p^k), 1) has all three circuit values
    # supported on t, t + 1 and infinity, with height p^k
    for p in (2, 3, 5):
        for k in (1, 2, 3):
            q = p ** k
            lhs = ppow_mod([1, 1], q, p)
            rhs = [1] + [0] * (q - 1) + [1]
            ok(lhs == rhs, 'K: additive Frobenius over F_p[t]')
            ok(len(lhs) - 1 == q, 'K: the Frobenius point has height p^k')
    ok(all(any(p ** k > B_toy * 3 for k in range(1, 60)) for p in (2, 3, 5) for B_toy in (10, 10 ** 6)),
       'K: the height passes any fixed multiple of 1 + radical degree (the radical has degree 2)')
    # planted: the same identity over the integers (no reduction modulo p)
    t1 = [1, 1]
    cube = pmul(pmul(t1, t1), t1)
    mutant('K1 additive Frobenius over Z[t]', cube == [1, 0, 0, 1])
    # carries over Z
    rng = random.Random(11)
    pairs = []
    while len(pairs) < 40:
        a, b = rng.randint(1, 300), rng.randint(1, 300)
        if gcd(a, b) == 1:
            pairs.append((a, b))
    fail0 = True
    for a, b in pairs:
        c = a + b
        q2 = a * a + a * b + b * b
        ok(carry(a, b, 2) == a * b, 'K: carry at 2')
        ok(carry(a, b, 3) == a * b * c, 'K: carry at 3')
        ok(carry(a, b, 5) == a * b * c * q2, 'K: carry at 5')
        ok(carry(a, b, 7) == a * b * c * q2 * q2, 'K: carry at 7')
        ok(gcd(q2, 5 * a * b * c) == 1, 'K: a^2 + ab + b^2 is prime to 5ab(a+b)')
        # the carry point at p = 3 is a unit point; at p = 5 the hypothesis fails at n = 0 and holds at n = 1
        x3 = [a ** 3, b ** 3, 3 * carry(a, b, 3)]
        T3 = sorted(set(prime_factors(3 * a * b * c)))
        cf, Pi_free, M, H = closed_form(3, T3, x3)
        ok(Pi_free == 1 and M == c ** 3 and Pi_free * H <= M, 'K: the carry point at 3 satisfies hle at n = 0')
        x5 = [a ** 5, b ** 5, 5 * carry(a, b, 5)]
        T5 = sorted(set(prime_factors(5 * a * b * c)))
        cf, Pi_free, M, H = closed_form(3, T5, x5)
        ok(Pi_free == q2 and M == c ** 5, 'K: the carry point at 5 has free part a^2 + ab + b^2')
        ok(Pi_free ** 2 * H <= M ** 2, 'K: the carry point at 5 satisfies hle at n = 1')
        if max(a, b) >= 6:
            ok(Pi_free * H > M, 'K: the carry point at 5 violates hle at n = 0 when max(a,b) >= 6')
            if Pi_free * H <= M:
                fail0 = False
    mutant('K2 the carry point at 5 is a unit point', all(
        closed_form(3, sorted(set(prime_factors(5 * a * b * (a + b)))), [a ** 5, b ** 5, 5 * carry(a, b, 5)])[1] == 1
        for a, b in pairs if max(a, b) >= 6))
    mutant('K3 the carry vanishes for some coprime pair', any(carry(a, b, 3) == 0 for a, b in pairs))
    NOTES.append(f'K: additive Frobenius checked for p = 2, 3, 5 and k <= 3; {len(pairs)} coprime pairs for the carries')


# ---------------------------------------------------------------- section L
QA, QB = -1, 3          # the quaternion algebra with i^2 = -1, j^2 = 3, k = ij


def qmul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (a1 * a2 + QA * b1 * b2 + QB * c1 * c2 - QA * QB * d1 * d2,
            a1 * b2 + b1 * a2 - QB * c1 * d2 + QB * d1 * c2,
            a1 * c2 + c1 * a2 + QA * b1 * d2 - QA * d1 * b2,
            a1 * d2 + d1 * a2 + b1 * c2 - c1 * b2)


def qconj(x):
    return (x[0], -x[1], -x[2], -x[3])


def qnrd(x):
    return qmul(x, qconj(x))[0]


def qtup(*v):
    return tuple(Fraction(c) for c in v)


Q_ONE = qtup(1, 0, 0, 0)
Q_MU = qtup(0, 3, 1, 0)                       # mu = 3i + j, mu^2 = -6
Q_MU_INV = tuple(-c / 6 for c in Q_MU)


def qdag(x):
    """Rosati involution x -> mu^(-1) conj(x) mu."""
    return qmul(qmul(Q_MU_INV, qconj(x)), Q_MU)


def det_q(rows):
    mat = [[Fraction(v) for v in row] for row in rows]
    n = len(mat)
    d = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if mat[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            mat[c], mat[piv] = mat[piv], mat[c]
            d = -d
        d *= mat[c][c]
        for r in range(c + 1, n):
            f = mat[r][c] / mat[c][c]
            mat[r] = [a - f * b for a, b in zip(mat[r], mat[c])]
    return d


def section_l():
    qi, qj, qk = qtup(0, 1, 0, 0), qtup(0, 0, 1, 0), qtup(0, 0, 0, 1)
    ok(qmul(qi, qi) == qtup(-1, 0, 0, 0) and qmul(qj, qj) == qtup(3, 0, 0, 0), 'L: i^2 = -1 and j^2 = 3')
    ok(qmul(qi, qj) == qk and qmul(qj, qi) == qtup(0, 0, 0, -1), 'L: ij = k = -ji')
    ok(qmul(Q_MU, Q_MU) == qtup(-6, 0, 0, 0) and qmul(Q_MU, Q_MU_INV) == Q_ONE, 'L: mu^2 = -6')
    rng = random.Random(23)
    samples = [tuple(Fraction(rng.randint(-6, 6)) for _ in range(4)) for _ in range(120)]
    mult_ok = True
    for x, y, z in zip(samples[0::3], samples[1::3], samples[2::3]):
        ok(qmul(qmul(x, y), z) == qmul(x, qmul(y, z)), 'L: associativity')
        ok(qdag(qdag(x)) == x, 'L: the involution has order two')
        ok(qdag(qmul(x, y)) == qmul(qdag(y), qdag(x)), 'L: the involution reverses products')
        if qdag(qmul(x, y)) != qmul(qdag(x), qdag(y)):
            mult_ok = False
        if any(x):
            ok(2 * qmul(x, qdag(x))[0] > 0, 'L: the involution is positive')
    mutant('L1 the involution preserves the order of products', mult_ok)
    # the maximal order Z + Zi + Zj + Z(1+i+j+k)/2 of reduced discriminant six
    half = Fraction(1, 2)
    basis = [Q_ONE, qi, qj, (half, half, half, half)]

    def in_order(x):
        a, b, c, d = x
        return all(Fraction(t).denominator == 1 for t in (a - d, b - d, c - d, 2 * d))

    ok(all(in_order(qmul(a, b)) for a in basis for b in basis), 'L: the lattice is closed under products')
    ok(all(in_order(qdag(a)) for a in basis), 'L: the order is stable under the involution')
    gram = [[2 * qmul(a, b)[0] for b in basis] for a in basis]
    ok(det_q(gram) == -36, 'L: the trace form has determinant -36, reduced discriminant six')
    # the unit u = 2 + j
    u, u_inv = qtup(2, 0, 1, 0), qtup(2, 0, -1, 0)
    ok(in_order(u) and qnrd(u) == 1 and qmul(u, u_inv) == Q_ONE, 'L: 2 + j is a unit of reduced norm one')
    ok(qdag(u) == qtup(2, 3, 2, 0), 'L: the involution sends 2 + j to 2 + 3i + 2j')
    ok(qmul(u, qdag(u)) == qtup(10, 6, 6, -3), 'L: (2 + j)(2 + j)^dagger = 10 + 6i + 6j - 3k')
    ok(qmul(u_inv, qdag(u_inv)) == qtup(10, -6, -6, -3), 'L: (2 - j)(2 - j)^dagger = 10 - 6i - 6j - 3k')
    ok(qmul(u, qdag(u))[0] == 10 * Q_ONE[0], 'L: at the centre the unit 2 + j multiplies the height by ten')
    mutant('L2 the unit 2 + j preserves the height at the centre', qmul(u, qdag(u)) == Q_ONE)
    # the cyclic orbit of the centre: the form keeps reduced norm one while the height grows
    heights = []
    for sign, gen in ((1, u), (-1, u_inv)):
        power = Q_ONE
        for k in range(1, 9):
            power = qmul(power, gen)
            form = qmul(power, qdag(power))
            ok(qnrd(form) == 1 and qdag(form) == form, 'L: the height form keeps reduced norm one along the orbit')
            heights.append((sign * k, form[0]))
    up = [h for k, h in heights if k > 0]
    down = [h for k, h in heights if k < 0]
    ok(up == down, 'L: the two directions of the orbit give the same heights')
    ok(up[:4] == [10, 145, 2026, 28225], 'L: heights 10, 145, 2026, 28225 along the orbit')
    ok(all(b > 13 * a for a, b in zip(up, up[1:])), 'L: the height grows by a factor above 13 at every step')
    mutant('L3 the orbit of the centre stays within height ten', max(up) <= 10)
    # all units in a box: the centre is its own orbit minimum
    box = 5
    units = []
    for t in itertools.product(range(-box, box + 1), repeat=4):
        x = tuple(sum(t[i] * basis[i][j] for i in range(4)) for j in range(4))
        if qnrd(x) == 1:
            units.append(x)
    vals = sorted((qmul(x, qdag(x))[0], x) for x in units)
    minus_one = tuple(-c for c in Q_ONE)
    ok(len(units) >= 100, 'L: at least one hundred units in the box')
    ok([v for v, _ in vals[:2]] == [1, 1] and {x for _, x in vals[:2]} == {Q_ONE, minus_one},
       'L: only 1 and -1 fix the centre')
    ok(vals[2][0] == 2, 'L: every other unit at least doubles the height at the centre')
    NOTES.append(f'L: {len(units)} units in the box; heights along the orbit of 2 + j: '
                 + ', '.join(str(h) for h in up[:5]))


def main():
    section_a()
    section_b()
    section_c()
    section_d()
    section_e()
    section_f()
    section_g()
    count, top = section_h()
    section_i()
    section_j()
    section_k()
    section_l()
    survivors = [name for name, s in MUTANTS if s]
    for line in NOTES:
        print(line)
    print(f'checks: {CHECKS}  failed: {len(FAILED)}')
    print(f'mutations: {len(MUTANTS)} planted, {len(MUTANTS) - len(survivors)} killed, {len(survivors)} surviving')
    for label in FAILED[:20]:
        print('FAILED:', label)
    for name in survivors:
        print('SURVIVOR:', name)
    good = not FAILED and not survivors
    print('RESULT:', 'PASS' if good else 'FAIL')
    return 0 if good else 1


if __name__ == '__main__':
    sys.exit(main())
