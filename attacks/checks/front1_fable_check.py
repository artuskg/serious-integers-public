#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
front1_fable_check.py  --  Stage-B Wave 1, Front 1 (agent fable-b1)
Two-prime ghost-cluster determinant: exact certificates.

Report:  attacks/wave-01/front1_fable.md

Run (Python 3 standard library only; no SymPy, NumPy or lattice library is needed):

    python3 attacks/checks/front1_fable_check.py            # everything, a few seconds
    python3 attacks/checks/front1_fable_check.py --quick    # coarser sub-division in the dual-certificate check

Sections and what they certify:
    A   the baseline of the attack brief (norms, benchmark H, forced factor)
    B   the lattice description of the admissible polynomials
    C   G* at k = 6: admissible, 12604 < sup < 12605 < 3^9               (report section 2)
    D   the same conclusion from a coefficient sum only
    E   the reciprocal reduction to [-2, 2]
    F   admissible polynomials for k = 7 ... 24, sup brackets by Sturm     (report section 3)
    G   closed-form lower bound (Theorem A)                                (report section 4.1)
    G2  dual certificate rho* >= 0.3856 (Theorem B)                        (report section 4.2)
    H   Theorem W, T01 - T04 / T06 fixtures                                (report section 5)
    I   exact form of Theorem W, cleaning lemma, horizontal-only example   (report sections 4.4, 5)

Every assertion in sections A-F, H and I1-I5 is exact (Python integers and fractions.Fraction).
Floating point appears only (i) in printed decimal renderings of exactly certified quantities,
(ii) in sections G and G2, which evaluate closed formulas and verify the dual certificate with explicit
margins, and (iii) in the ledger I6.  The report tags these accordingly.

Conventions: polynomials are integer lists, lowest degree first.
"""
import sys
import math
import time
from fractions import Fraction
from math import gcd

T0 = time.time()
QUICK = "--quick" in sys.argv

# ---------------------------------------------------------------------------------------------
# 0. Exact polynomial toolkit
# ---------------------------------------------------------------------------------------------


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def padd(a, b):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def pscale(a, c):
    return trim([c * x for x in a])


def psub(a, b):
    return padd(a, pscale(b, -1))


def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return trim(out)


def ppow(a, n):
    r = [1]
    for _ in range(n):
        r = pmul(r, a)
    return r


def pprod(factors):
    """factors: iterable of (poly, exponent)."""
    r = [1]
    for f, e in factors:
        r = pmul(r, ppow(f, e))
    return r


def peval(p, x):
    v = 0
    for c in reversed(p):
        v = v * x + c
    return v


def deg(p):
    p = trim(p)
    return len(p) - 1 if any(p) else -1


def content(p):
    g = 0
    for c in p:
        g = gcd(g, abs(c))
    return g


def rev(p):
    """T^deg(p) * p(1/T) (after stripping the power of T dividing p)."""
    p = trim(p)
    while len(p) > 1 and p[0] == 0:
        p = p[1:]
    return trim(p[::-1])


def divmod_monic(a, b):
    """a = q*b + r for monic b (exact integer division)."""
    assert b[-1] == 1
    a = list(a)
    db = len(b) - 1
    if len(a) - 1 < db:
        return [0], trim(a)
    q = [0] * (len(a) - db)
    for i in range(len(a) - 1, db - 1, -1):
        c = a[i]
        if c:
            q[i - db] = c
            for j in range(db + 1):
                a[i - db + j] -= c * b[j]
    return trim(q), trim(a[:db] if db else [0])


def vp(n, p):
    n = abs(int(n))
    assert n != 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def l1(p):
    return sum(abs(c) for c in p)


def bareiss_det(M):
    """Exact determinant of an integer matrix (fraction-free elimination)."""
    M = [row[:] for row in M]
    n = len(M)
    sign, prev = 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for i in range(k + 1, n):
                if M[i][k]:
                    M[k], M[i] = M[i], M[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[-1][-1]


def res_monic(f, g):
    """Res(f, g) for monic f: the norm of g in Z[T]/(f) = det of multiplication by g."""
    n = len(f) - 1
    _, r = divmod_monic(g, f)
    cols = []
    cur = r + [0] * (n - len(r))
    for _ in range(n):
        cols.append(cur[:])
        _, cur = divmod_monic([0] + cur, f)      # multiply by T, reduce
        cur = cur + [0] * (n - len(cur))
    return bareiss_det([[cols[j][i] for j in range(n)] for i in range(n)])


# --- the golden-ratio order O = Z[alpha], alpha^2 = alpha + 1 ---------------------------------

def zmul(x, y):
    a, b = x
    c, d = y
    return (a * c + b * d, a * d + b * c + b * d)


def znorm(x):
    a, b = x
    return a * a + a * b - b * b


def zpow(x, n):
    r = (1, 0)
    for _ in range(n):
        r = zmul(r, x)
    return r


ALPHA = (0, 1)
BETA = zpow(ALPHA, 6)
assert BETA == (5, 8)


def eval_O(p, x):
    v = (0, 0)
    for c in reversed(p):
        v = zmul(v, x)
        v = (v[0] + c, v[1])
    return v


F1, F2, F3, F6 = [-1, -1, 1], [1, -3, 1], [-1, -4, 1], [1, -18, 1]
PHI, TM1, TP1 = [1, 0, 1], [-1, 1], [1, 1]
PHI12 = [1, 0, -1, 0, 1]
H = pmul(ppow(PHI, 3), [-1, 0, 1])


def Delta(G):
    """Delta(G) = det_Z(x G(beta) : O -> O) = N(G(beta)) = Res(f6, G); computed three ways."""
    d1 = znorm(eval_O(G, BETA))
    _, r = divmod_monic(G, F6)
    r = r + [0] * (2 - len(r))
    A, B = r
    d2 = A * A + 18 * A * B + B * B           # N(A + B*beta), beta + beta' = 18, beta*beta' = 1
    d3 = res_monic(F6, G)
    assert d1 == d2 == d3
    return d1


def in_leg(G, f, p, m):
    """The wiki's membership test for (p, f)^m, f monic: repeated division by f."""
    value = list(G)
    for i in range(m):
        value, remainder = divmod_monic(value, f)
        if any(c % p ** (m - i) for c in remainder):
            return False
    return True


def f6_digits(G):
    digs, a = [], list(G)
    while any(a):
        a, r = divmod_monic(a, F6)
        digs.append(r + [0] * (2 - len(r)))
    return digs


def in_6f6_power(G, m):
    """Digit criterion of the report, section 1.1: G in (6, f6)^m  iff  6^(m-j) | r_j for j < m."""
    for j, r in enumerate(f6_digits(G)):
        if j < m and any(c % 6 ** (m - j) for c in r):
            return False
    return True


# --- circle modulus as a polynomial in x = T + 1/T ---------------------------------------------

def palindromic_to_x(P):
    """P self-reciprocal of even degree 2d  ->  g with P(T) = T^d g(T + 1/T)."""
    P = trim(P)
    assert P == P[::-1] and (len(P) - 1) % 2 == 0
    d = (len(P) - 1) // 2
    work = P[:]
    g = [0] * (d + 1)
    for j in range(d, -1, -1):
        a = work[d + j]
        g[j] = a
        if a:
            pw = ppow(PHI, j)                 # T^(d-j) * (T^2+1)^j has top coefficient at T^(d+j)
            for i, w in enumerate(pw):
                work[d - j + i] -= a * w
    assert not any(work)
    return trim(g)


def circle_square(G):
    """p with |G(e^{it})|^2 = p(2 cos t)."""
    G = trim(G)
    while len(G) > 1 and G[0] == 0:
        G = G[1:]
    return palindromic_to_x(pmul(G, G[::-1]))


# --- Sturm sequences (exact) ---------------------------------------------------------------------

def pderiv(p):
    return trim([i * c for i, c in enumerate(p)][1:] or [0])


def _neg_prem_primitive(a, b):
    """A positive multiple of -(a mod b), made primitive (integer polynomials)."""
    a, b = list(a), list(b)
    db = len(b) - 1
    lb = b[-1]
    sgn = 1
    while len(a) - 1 >= db and any(a):
        la = a[-1]
        sh = len(a) - 1 - db
        a = [lb * x for x in a]               # multiply a by lb  (sign tracked)
        if lb < 0:
            sgn = -sgn
        for j in range(db + 1):
            a[sh + j] -= la * b[j]
        a = trim(a)
        assert len(a) - 1 < sh + db or not any(a)
    if not any(a):
        return [0]
    r = [-sgn * x for x in a]
    c = content(r)
    return [x // c for x in r]


def sturm_chain(p):
    chain = [trim(p), pderiv(p)]
    while deg(chain[-1]) > 0:
        r = _neg_prem_primitive(chain[-2], chain[-1])
        if not any(r):
            break
        chain.append(r)
    return chain


def _sign(v):
    return (v > 0) - (v < 0)


def _variations(chain, x):
    signs = [s for s in (_sign(peval(q, x)) for q in chain) if s]
    return sum(1 for i in range(len(signs) - 1) if signs[i] != signs[i + 1])


def count_roots(p, a, b):
    """Number of distinct real roots of p in the open interval (a, b); requires p(a) p(b) != 0."""
    a, b = Fraction(a), Fraction(b)
    assert peval(p, a) != 0 and peval(p, b) != 0
    ch = sturm_chain(p)
    return _variations(ch, a) - _variations(ch, b)


def certify_sup_below(G, B):
    """Exact proof that max_{|T|=1} |G(T)| < B  (B a positive integer or Fraction)."""
    p = circle_square(G)
    q = psub([Fraction(B) ** 2], p)
    den = 1
    for c in q:
        den = den * Fraction(c).denominator // gcd(den, Fraction(c).denominator)
    q = [int(Fraction(c) * den) for c in q]
    ok = peval(q, 0) > 0 and peval(q, -2) > 0 and peval(q, 2) > 0 and count_roots(q, -2, 2) == 0
    return ok


def certify_sup_above(G, B):
    """Exact proof that max_{|T|=1} |G(T)| > B: exhibits a sign change of B^2 - p on [-2, 2]."""
    p = circle_square(G)
    q = psub([Fraction(B) ** 2], p)
    den = 1
    for c in q:
        den = den * Fraction(c).denominator // gcd(den, Fraction(c).denominator)
    q = [int(Fraction(c) * den) for c in q]
    return peval(q, 0) > 0 and count_roots(q, -2, 2) > 0


def lucas(n):
    a, b = 2, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def admissible(G, k):
    """All conditions of Attack #1 at level k, exactly.  Returns (deg, v2, v3, Delta)."""
    G = trim(G)
    m = 3 * k
    assert content(G) == 1, "not primitive"
    assert deg(G) <= 8 * k, "degree budget"
    assert in_leg(G, F3, 2, m) and in_leg(G, F2, 3, m), "ideal membership (wiki test)"
    assert in_leg(G, PHI, 2, m) and in_leg(G, PHI, 3, m), "ideal membership ((p, phi) form)"
    assert in_6f6_power(G, m), "digit criterion"
    D = Delta(G)
    assert D != 0, "determinant vanishes"
    v2, v3 = vp(D, 2), vp(D, 3)
    assert v2 >= 12 * k and v3 >= 12 * k, "valuation budget"
    # archimedean estimate of the brief, exactly: |Delta| <= ||G||_1^2 * beta^deg, with beta^n > L_{6n} - 1
    assert abs(D) <= l1(G) ** 2 * (lucas(6 * deg(G)) - 1)
    return deg(G), v2, v3, D


def say(msg):
    print(msg)
    sys.stdout.flush()


def section(title):
    say("\n== %s  [t = %.1fs]" % (title, time.time() - T0))


# =============================================================================================
# A. Baseline of the attack brief (wiki/pages/11, Attack #1), reproduced without SymPy
# =============================================================================================
section("A. wiki baseline")
assert [Delta(g) for g in (F1, F2, F3, pmul(pmul(F1, F2), F3))] == [-319, 225, -304, 21819600]
assert Delta(F6) == 0
assert znorm(eval_O(F1, zpow(ALPHA, 11))) == -39204          # CRT value N f1(alpha^11)
for m in range(1, 7):
    g = ppow(PHI, m)
    assert in_leg(g, F3, 2, m) and in_leg(g, F2, 3, m) and Delta(g) == 324 ** m and l1(g) == 2 ** m
assert in_leg(H, F3, 2, 3) and in_leg(H, F2, 3, 3)
assert Delta(H) == -320 * 324 ** 3 == -5 * 2 ** 12 * 3 ** 12
pH = circle_square(H)                                          # |H|^2 = x^6 (4 - x^2),  x = T + 1/T
assert pH == [0, 0, 0, 0, 0, 0, 4, 0, -1]
# 27 - x^6(4 - x^2) = (x^2 - 3)^2 (x^4 + 2x^2 + 3) >= 0: the benchmark supremum is exactly sqrt(27)
assert psub([27], pH) == pmul(ppow([-3, 0, 1], 2), [3, 0, 2, 0, 1])
assert psub(ppow(PHI, 2), [0, 0, 3]) == PHI12                 # Phi12 = phi^2 - 3 T^2
assert res_monic(PHI12, PHI) == 9 and Delta(PHI12) == 321 ** 2
assert admissible(H, 1)[1:3] == (12, 12)
say("   norms -319, 225, -304, 21819600, 0; CRT value -39204; H in both legs, Delta(H) = -5*2^12*3^12; sup|H| = sqrt(27): OK")

# =============================================================================================
# B. The lattice of admissible polynomials (report section 1)
# =============================================================================================
section("B. lattice description")


def basis_M(m, D):
    """Basis of M_m(D) = {G in (6,f6)^m, deg <= D, G(beta) in 6^(2m) O}  (report, section 1.1)."""
    assert D >= 2 * m and m >= 3          # m >= 3 guarantees 6^m | 6^(2m)/8
    N = 6 ** (2 * m)
    rows = [[N], [-5 * (N // 8), N // 8]]
    fp = [1]
    for j in range(1, m):
        fp = pmul(fp, F6)
        s = 6 ** (m - j)
        rows.append(pscale(fp, s))
        rows.append([0] + pscale(fp, s))
    fp = pmul(fp, F6)
    for i in range(D - 2 * m + 1):
        rows.append([0] * i + fp)
    assert len(rows) == D + 1
    return rows


class LCG:
    """Tiny deterministic generator (no dependence on the random module's implementation)."""

    def __init__(self, seed):
        self.s = seed

    def next(self, lo, hi):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) % 2 ** 64
        return lo + (self.s >> 33) % (hi - lo + 1)


rng = LCG(20261209)
for m, D in ((3, 8), (4, 11), (5, 13), (6, 16)):
    rows = basis_M(m, D)
    # the basis is triangular in the f6-adic coordinates T^e f6^j: covolume 6^(m^2+3m)/8
    tri = 6 ** (2 * m) * (6 ** (2 * m) // 8)
    for j in range(1, m):
        tri *= 6 ** (2 * (m - j))
    assert tri * 8 == 6 ** (m * m + 3 * m)
    for trial in range(40):
        G = [0]
        for r in rows:
            G = padd(G, pscale(r, rng.next(-3, 3)))
        if not any(G):
            continue
        # membership: the wiki test agrees with the digit criterion, and the valuation criterion holds
        assert in_leg(G, F3, 2, m) and in_leg(G, F2, 3, m) and in_6f6_power(G, m)
        d = Delta(G)
        assert d == 0 or (vp(d, 2) >= 4 * m and vp(d, 3) >= 4 * m)
        # canonical torsion lifts of the two legs (report section 5.3): forced divisibility of the values
        assert peval(G, 1) % 2 ** m == 0 and peval(G, -1) % 2 ** m == 0          # T = +-1
        assert res_monic(PHI, G) % 6 ** (2 * m) == 0                             # T = i     (norm from Q(i))
        assert res_monic(PHI12, G) % 3 ** (2 * m) == 0                           # T = zeta_12
        assert res_monic([1, 0, 0, 0, 1], G) % 2 ** (2 * m) == 0                 # T = zeta_8
        assert res_monic([1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1], G) % 3 ** (2 * m) == 0   # T = zeta_36
    # negative controls: perturbing one digit below the required divisibility leaves the lattice
    for trial in range(40):
        G = [0]
        for r in rows:
            G = padd(G, pscale(r, rng.next(-3, 3)))
        j = rng.next(0, m - 1)
        bump = pscale(ppow(F6, j), 6 ** (m - j) // (2 if trial % 2 else 3))
        G2 = padd(G, bump)
        assert in_6f6_power(G2, m) is False
        assert (in_leg(G2, F3, 2, m) and in_leg(G2, F2, 3, m)) is False
    # the valuation condition on the 0-th digit: r0 in Z 6^(2m) + Z (6^(2m)/8)(T-5), and nothing more
    N = 6 ** (2 * m)
    for trial in range(60):
        a, b = rng.next(-40, 40), rng.next(-40, 40)
        r0 = [a * (N // 16) * 2 - 5 * b * (N // 8), b * (N // 8)] if trial % 3 else [a * N // 4, b * N // 8]
        A, B = r0
        d = A * A + 18 * A * B + B * B
        ok_val = d == 0 or (vp(d, 2) >= 4 * m and vp(d, 3) >= 4 * m)
        in_lat = (B % (N // 8) == 0) and ((A + 5 * B) % N == 0)
        assert ok_val == in_lat or d == 0
say("   digit criterion == wiki in_leg test; valuation criterion; covolume 6^(m^2+3m)/8; torsion-lift divisibilities: OK")

# =============================================================================================
# C. The k = 6 certificate G*  (report section 2)
# =============================================================================================
section("C. certificate G* at k = 6")
Q12 = [38, 18, -118, -3, 210, -9, -241, 9, 209, -3, -117, 0, 39]
GSTAR = pprod([(PHI, 13), (TM1, 3), (TP1, 3), (PHI12, 1), (Q12, 1)])
dG, v2, v3, DG = admissible(GSTAR, 6)
assert dG == 48 and DG == -(2 ** 76) * 3 ** 72 * 5 ** 3 * 107 ** 2 and (v2, v3) == (76, 72)
assert Delta(Q12) == 2 ** 32 * 3 ** 18 and Delta(PHI) == 2 ** 2 * 3 ** 4
assert Delta([-1, 0, 1]) == -(2 ** 6) * 5 and Delta(PHI12) == 3 ** 2 * 107 ** 2
assert l1(GSTAR) == 23610
assert certify_sup_below(GSTAR, 12605) and certify_sup_above(GSTAR, 12604)
assert 12605 < 3 ** 9
# the reversal of G* is admissible with the same supremum
assert admissible(rev(GSTAR), 6)[1:3] == (76, 72) and circle_square(rev(GSTAR)) == circle_square(GSTAR)
say("   deg 48, primitive, in I2^18 and I3^18, Delta = -2^76 3^72 5^3 107^2, 12604 < sup|G*| < 12605 < 3^9 = 19683")
say("   rate  log(12605)/18 = %.6f  <  0.5*log 3 = %.6f" % (math.log(12605) / 18, 0.5 * math.log(3)))

# =============================================================================================
# D. A certificate with no real-root counting at all: ||(G*)^2||_1 < 3^18
# =============================================================================================
section("D. pure coefficient-sum certificate")
G2 = pmul(GSTAR, GSTAR)
assert admissible(G2, 12)[0] == 96
assert l1(G2) < 3 ** 18
say("   ||(G*)^2||_1 = %d < 3^18 = %d;  rate %.6f < %.6f" % (l1(G2), 3 ** 18, math.log(l1(G2)) / 36, 0.5 * math.log(3)))
# submultiplicativity: ||(G*)^(2j) H^r||_1 <= ||(G*)^2||_1^j ||H||_1^r  with ||H||_1 = 6
assert l1(H) == 6

# =============================================================================================
# E. Reciprocal reduction  (report section 1.3)
# =============================================================================================
section("E. reciprocal reduction")
P = pmul(GSTAR, rev(GSTAR))                   # level m = 36, self-reciprocal, degree 96
g = palindromic_to_x(P)
assert g == circle_square(GSTAR) and deg(g) == 48
assert all(g[j] % 6 ** (36 - j) == 0 for j in range(36))
g18 = peval(g, 18)
assert g18 != 0 and g18 % 6 ** 72 == 0 and Delta(P) == g18 ** 2
assert content(g) == 1
# the same dictionary for the benchmark: g = x^m (x^2-4)^(m/6) up to sign, at level m = 6
gH = palindromic_to_x(pmul(H, H))
assert gH == pmul(ppow([0, 1], 6), [-4, 0, 1]) and peval(gH, 18) % 6 ** 12 == 0
say("   G* G*rev = T^48 g(T+1/T): 6^(36-j) | c_j, 6^72 | g(18), Delta = g(18)^2: OK")

# =============================================================================================
# F. Larger levels: exact certificates for k = 7 ... 24 (report section 3)
# =============================================================================================
section("F. certified levels k >= 7")
# Each entry: (k, (a, b1, b2, c), lo, hi, Q) with  G = phi^a (T-1)^b1 (T+1)^b2 Phi12^c Q  and  lo < sup|G| < hi.
# The cofactors Q were found by lattice search (fplll); nothing about the search is trusted: every line below
# is re-proved here in exact integer arithmetic (membership, determinant, valuations, Sturm bound).
LEVELS = [
    (7, (16, 4, 4, 1), 49592, 49593,
     [37, 36, -118, -21, 210, 9, -243, 27, 209, -21, -117, 18, 38]),
    (8, (18, 4, 3, 1), 161375, 161376,
     [49, 101, -102, -393, 120, 854, -30, -1233, -58, 1342, 133, -1053, -88, 601, 35, -209, 13, 46]),
    (9, (20, 5, 4, 1), 555207, 555208,
     [38, 43, 10, -35, -330, -191, 1001, 836, -1678, -1576, 2055, 2084, -1817, -1946, 1201, 1366, -531, -632,
      163, 195]),
    (10, (22, 6, 4, 2), 1417553, 1417554,
     [93, 219, -336, -977, 516, 2142, -591, -3435, 234, 3950, 234, -3435, -591, 2142, 516, -977, -336, 219, 93]),
    (11, (25, 5, 5, 2), 4690112, 4690113,
     [96, -21, -685, 40, 2138, -65, -4357, 51, 6508, -25, -7424, -25, 6508, 51, -4357, -65, 2138, 40, -685, -21,
      96]),
    (12, (28, 6, 6, 2), 16499671, 16499672,
     [93, 35, -717, -89, 2224, 136, -4503, -108, 6603, 41, -7414, 53, 6387, -111, -4233, 130, 2062, -83, -663,
      32, 93]),
    (13, (28, 6, 6, 2), 54512389, 54512390,
     [1365, 227, -8562, -757, 30422, 1687, -75862, -2881, 146232, 4197, -227969, -4590, 294990, 3498, -320580,
      -627, 294048, -2685, -226815, 4964, 145554, -4993, -75892, 3592, 30905, -1723, -8928, 507, 1444]),
    (14, (31, 6, 6, 3), 194836935, 194836936,
     [-3302, 261, 18502, -1270, -57644, 3101, 125968, -4949, -213306, 5522, 291851, -3944, -330452, 506, 312425,
      3217, -246713, -5392, 160662, 5320, -84286, -3629, 33837, 1626, -9337, -369, 1283]),
    (15, (33, 7, 7, 3), 601933750, 601933751,
     [2019, 313, -10836, -1176, 35036, 2572, -81469, -4009, 149544, 4718, -225018, -3867, 285765, 1512, -309168,
      1473, 286467, -3867, -225720, 4747, 149724, -4032, -81235, 2572, 34802, -1168, -10746, 308, 2019]),
    (16, (36, 8, 8, 3), 1923968662, 1923968663,
     [1980, 1001, -10353, -6006, 33534, 20179, -78609, -48201, 146285, 89165, -222973, -132918, 286164, 163158,
      -311475, -166188, 289293, 140106, -227826, -96505, 150987, 52833, -81894, -21725, 35196, 5982, -10918,
      -817, 2081]),
    (18, (40, 8, 8, 3), 16817208284, 16817208285,
     [4780, -4491, -41767, 26013, 196597, -83724, -640970, 188260, 1603124, -324550, -3242726, 441157, 5474386,
      -470599, -7864494, 365971, 9730389, -139108, -10436548, -138177, 9725273, 365637, -7857896, -470994,
      5470375, 441895, -3242626, -325051, 1605247, 188326, -642980, -83521, 197532, 25846, -41961, -4426, 4777]),
    (20, (44, 8, 8, 4), 180045722144, 180045722145,
     [-37129, -3950, 300246, 23678, -1308262, -81579, 4003102, 202592, -9542233, -392981, 18671671, 611713,
      -30918229, -767076, 44138458, 751214, -54941826, -508580, 59996507, 87816, -57592387, 366848, 48512142,
      -692781, -35650727, 795317, 22612283, -690377, -12161297, 475258, 5386484, -259974, -1867013, 109730,
      456021, -33590, -56961, 6629, -4210, -675, 2080]),
    (24, (52, 11, 11, 4), 22442414930851, 22442414930852,
     [63433, -420109, -634150, 4291883, 3348608, -23321072, -12199333, 88512038, 34097368, -261419309,
      -77184203, 635762149, 145889142, -1317144134, -234083813, 2376522601, 320689078, -3790848473, -372779783,
      5401586458, 357919565, -6924471399, -260995683, 8023214848, 96047714, -8424572723, 95445850, 8023304145,
      -260698380, -6924586311, 358033508, 5401653626, -373167510, -3790841339, 321097669, 2376469441,
      -234322623, -1317092509, 145923990, 635738698, -77097824, -261421338, 33994167, 88523084, -12134088,
      -23329591, 3323699, 4295333, -629107, -420845, 63458]),
]


def x_to_palindromic(g):
    """T^d g(T + 1/T) for g of degree d  (inverse of palindromic_to_x)."""
    d = deg(g)
    out = [0]
    for j, c in enumerate(g):
        if c:
            out = padd(out, pscale(pmul([0] * (d - j) + [1], ppow(PHI, j)), c))
    return trim(out)


RATES = {6: math.log(12605) / 18}
VALS = {6: (76, 72)}                                            # (v2, v3) of Delta, per level
BEST_K, BEST_RATE = 6, RATES[6]
say("    k  deg  (a, b1, b2, c)   deg Q   v2    v3   12k    certified bracket for sup|G|         rate <=")
for k, ex, lo, hi, q in LEVELS:
    Gk = pprod([(PHI, ex[0]), (TM1, ex[1]), (TP1, ex[2]), (PHI12, ex[3]), (q, 1)])
    dk, v2k, v3k, Dk = admissible(Gk, k)
    assert dk == 8 * k and hi == lo + 1
    assert certify_sup_below(Gk, hi) and certify_sup_above(Gk, lo)
    assert Fraction(hi) ** 2 < Fraction(27) ** k                 # hi < 27^(k/2): beats the benchmark H^k
    RATES[k] = math.log(hi) / (3 * k)
    VALS[k] = (v2k, v3k)
    if RATES[k] < BEST_RATE:
        BEST_K, BEST_RATE = k, RATES[k]
    say("   %2d  %3d  %-15s  %3d   %4d  %4d  %4d   %d < sup < %d   %.6f" % (
        k, dk, ex, deg(q), v2k, v3k, 12 * k, lo, hi, RATES[k]))
say("   best certified level: k = %d, rate %.6f  (benchmark %.6f)" % (BEST_K, BEST_RATE, 0.5 * math.log(3)))
assert BEST_K == 24 and BEST_RATE < 0.42698

# independent cross-check: the k = 10 optimum is the polynomial of front1_astra.md, rebuilt from its x-form
#   g = X^22 (X-2)^3 (X+2)^2 Z^2 [A(Z) + X B(Z)],  Z = X^2 - 3
Z = [-3, 0, 1]
AZ = [108, -27, -351, -101, 219]
BZ = [54, -18, -156, -57, 93]


def compose_Z(coeffs):
    out, zp = [0], [1]
    for c in coeffs:
        out = padd(out, pscale(zp, c))
        zp = pmul(zp, Z)
    return out


g10 = pprod([([0, 1], 22), ([-2, 1], 3), ([2, 1], 2), (Z, 2), (padd(compose_Z(AZ), pmul([0, 1], compose_Z(BZ))), 1)])
G10 = x_to_palindromic(g10)
mine = [L for L in LEVELS if L[0] == 10][0]
G10_mine = pprod([(PHI, mine[1][0]), (TM1, mine[1][1]), (TP1, mine[1][2]), (PHI12, mine[1][3]), (mine[4], 1)])
assert deg(G10) == 80 and l1(G10) == 2939632
assert G10 == G10_mine or G10 == pscale(G10_mine, -1) or G10 == rev(G10_mine) or G10 == pscale(rev(G10_mine), -1)
assert Delta(G10) == 2 ** 120 * 3 ** 120 * 5 ** 4 * 107 ** 4
say("   k = 10: the lattice-search optimum coincides with the degree-80 polynomial of front1_astra.md (found independently)")

# =============================================================================================
# G. Closed-form lower bound (report section 4)  --  numerical evaluation and validation
# =============================================================================================
section("G. closed-form lower bound (floating point: evaluation + quadrature validation)")
LOG6 = math.log(6.0)
LOGBETA = math.log(9 + math.sqrt(80.0))


def kappa(r):
    return math.log(2.0 / math.sqrt(4 - r * r))          # -log cap(E_r),  E_r = [-2,-r] U [r,2]


def gam(r):
    return 0.5 * math.log((2 + r) / (2 - r))             # g_{E_r}(0, infinity)


def gam0(r):
    return math.log(4 * r / math.sqrt(4 - r * r))        # lim_{z->0} g_{E_r}(z, 0) + log|z|


def floor_bound(delta, r, y):
    """B(r,y) = y log 6 - delta[(1-y) kappa + y gamma], valid when slack >= 0."""
    slack = (1 - y) * gam(r) + y * gam0(r) - y * LOG6
    return y * LOG6 - delta * ((1 - y) * kappa(r) + y * gam(r)), slack


def best_floor(delta, steps=4000):
    best = (-1.0, None, None)
    for i in range(1, steps):
        r = 2.0 * i / steps
        g, g0, k = gam(r), gam0(r), kappa(r)
        ymax = 1.0 if g0 >= LOG6 else min(1.0, g / (g + LOG6 - g0))
        y = ymax if LOG6 - delta * (g - k) > 0 else 0.0
        y = max(0.0, y - 1e-9)
        b, slack = floor_bound(delta, r, y)
        if slack >= 0 and b > best[0]:
            best = (b, r, y)
    return best


R_STAR, Y_STAR = 1.26, 0.5465                              # the parameters quoted in the report
B_STAR, SLACK = floor_bound(4.0 / 3.0, R_STAR, Y_STAR)
assert SLACK > 1e-4 and B_STAR > 0.2860
say("   delta = 4/3 (degree 8k): r = %.2f, y = %.4f:  constraint slack %.5f >= 0,  rho* >= %.6f" % (R_STAR, Y_STAR, SLACK, B_STAR))
say("   degree budget c (deg <= c k):   closed-form floor    product-formula floor 2 log 6 - (c/6) log beta")
for c in (6, 7, 8, 9, 10, 12, 16, 24):
    b, r, y = best_floor(c / 6.0)
    say("      c = %2d                         %.4f               %8.4f" % (c, b, 2 * LOG6 - c / 6.0 * LOGBETA))
    assert b > 0
assert abs(best_floor(4.0 / 3.0)[0] - 0.2863) < 2e-4 and abs(best_floor(1.5)[0] - 0.2173) < 2e-4


# --- validation of the two potentials by quadrature ---------------------------------------------
def csqrt_out(u):
    """u + sqrt(u^2-1) with the branch of modulus >= 1 (conformal map to the exterior of the disc)."""
    import cmath
    s = cmath.sqrt(u * u - 1)
    a, b = u + s, u - s
    return a if abs(a) >= abs(b) else b


def potentials_closed(z, r):
    """(U^omega(z), U^{bal delta_0}(z)) from the closed formulas used in the proof."""
    z = complex(z)
    a, b = r * r, 4.0
    u = (2 * z * z - a - b) / (b - a)
    Phi = csqrt_out(u)
    ginf = 0.5 * math.log(abs(Phi))
    Phi0 = -(2 + r) / (2 - r)
    Uw = -kappa(r) + ginf
    if abs(z) < 1e-14:
        Ub = gam0(r) - gam(r)
    else:
        g0 = 0.5 * math.log(abs((1 - Phi0 * Phi) / (Phi - Phi0)))
        Ub = math.log(abs(z)) - gam(r) + g0
    return Uw, Ub


def potentials_quad(z, r, N=120000):
    z2 = complex(z) ** 2
    A, Bc = (4 + r * r) / 2.0, (4 - r * r) / 2.0
    sw = sb = 0.0
    for j in range(N):
        w = A + Bc * math.cos((j + 0.5) * math.pi / N)
        lg = math.log(abs(z2 - w))
        sw += lg
        sb += lg / w
    return sw / (2 * N), r * sb / N


for z, tol in ((0, 1e-6), (0.5, 1e-6), (0.9, 1e-6), (3.0, 1e-6), (18.0, 1e-6), (0.3 + 0.7j, 1e-6), (2.5j, 1e-6), (1.6, 2e-3), (-1.9, 2e-3)):
    c1, c2 = potentials_closed(z, R_STAR)
    q1, q2 = potentials_quad(z, R_STAR)
    assert abs(c1 - q1) < tol and abs(c2 - q2) < tol, (z, c1, q1, c2, q2)
# on the support both potentials are "flat": U^omega = -kappa and U^bal = log|x| - gamma
for xx in (1.3, 1.5, 1.99):
    c1, c2 = potentials_closed(xx, R_STAR)
    assert abs(c1 + kappa(R_STAR)) < 1e-12 and abs(c2 - (math.log(xx) - gam(R_STAR))) < 1e-12
say("   potentials of omega_{E_r} and of the balayage of delta_0: closed forms agree with quadrature at 9 test points")

# =============================================================================================
# G2. A verified dual certificate for the lower bound (report section 4.2)
# =============================================================================================
section("G2. dual certificate: rho* >= 0.385 (floating point with explicit margins)")
# The certificate is a probability density sigma on [-2,2], constant on N cells, five multipliers y_c and eta.
# It was produced by a linear programme; nothing about that programme is trusted here.  The verifier below
# recomputes every quantity entering the weak-duality argument of report section 4.2 and lower-bounds
#     Psi(t) = U^sigma(t) + eta - sum_c y_c log|Q_c(t)|
# on ALL of [-2,2] (not on a grid): on each sub-interval free of cell edges and of roots of the Q_c, Psi is a
# sum of convex and concave elementary terms; the concave part is bounded below by its chord and the convex
# part by its tangent at the midpoint.  Whatever is missing is added to eta before the bound is evaluated.
LP_CERT = {
    "N": 320, "scale": 1000000000, "eta": 0.599393987,
    # [kind, polynomial, version, s2, s3, multiplier]
    "y": [['crit', 'x', 1, 1, 1, 0.165096251], ['crit', 'x-2', 2, 1, 0, 0.036647832], ['crit', 'x+2', 2, 1, 0, 0.089091433], ['crit', 'x2-3', 1, 0, 1, 0.286545404], ['pt18', 'pt18', 2, 1, 1, 0.136073575]],
    # cell index -> weight * scale (cells [-2 + 4i/N, -2 + 4(i+1)/N]); all other cells have weight 0
    "weights": {
        1: 50372824, 2: 20389226, 3: 13176616, 4: 10238151, 5: 8805882, 6: 8075623, 7: 7831427, 8: 7850801, 9:
        8212386, 10: 8932241, 11: 10160438, 12: 12204729, 13: 15840790, 14: 23556475, 15: 50648296, 27: 48671778, 28:
        22285710, 29: 14628044, 30: 10902369, 31: 8691234, 32: 7233784, 33: 6208251, 34: 5453470, 35: 4879384, 36:
        4431659, 37: 4075597, 38: 3788039, 39: 3552979, 40: 3359030, 41: 3197902, 42: 3063436, 43: 2950986, 44:
        2856999, 45: 2778728, 46: 2714047, 47: 2661280, 48: 2619169, 49: 2586645, 50: 2563146, 51: 2547727, 52:
        2541090, 53: 2541354, 54: 2549113, 55: 2565269, 56: 2589548, 57: 2622699, 58: 2665402, 59: 2718790, 60:
        2784346, 61: 2864127, 62: 2960951, 63: 3078769, 64: 3223244, 65: 3402788, 66: 3630465, 67: 3927843, 68:
        4333591, 69: 4925739, 70: 5892817, 71: 7854402, 72: 14768888, 247: 14854482, 248: 7900805, 249: 5928247, 250:
        4955800, 251: 4360363, 252: 3952334, 253: 3653247, 254: 3424213, 255: 3243543, 256: 3098097, 257: 2979418,
        258: 2881806, 259: 2801288, 260: 2735026, 261: 2680954, 262: 2637564, 263: 2603743, 264: 2578732, 265:
        2561937, 266: 2553229, 267: 2552510, 268: 2558130, 269: 2572757, 270: 2595297, 271: 2626847, 272: 2667890,
        273: 2719514, 274: 2782955, 275: 2859880, 276: 2952401, 277: 3063248, 278: 3195952, 279: 3355140, 280:
        3546938, 281: 3779602, 282: 4064473, 283: 4417497, 284: 4861750, 285: 5431813, 286: 6181845, 287: 7201618,
        288: 8651803, 289: 10853174, 290: 14564208, 291: 22194559, 292: 48490922, 304: 50223987, 305: 23250700, 306:
        15534743, 307: 11869241, 308: 9776727, 309: 8481837, 310: 7669875, 311: 7182421, 312: 6980724, 313: 7008508,
        314: 7325473, 315: 8107508, 316: 9764102, 317: 13830769, 318: 30427301
    },
}

LOGP = {2: math.log(2.0), 3: math.log(3.0)}
# critical polynomials in x = T + 1/T:  name -> (coefficients, o2, o3, kappa2, kappa3, v2(Q(18)), v3(Q(18)), real roots)
CRIT = {
    "x": ([0, 1], 1, 1, 1, 1, 1, 2, [0.0]),
    "x-2": ([-2, 1], 1, 0, 1, 0, 4, 0, [2.0]),
    "x+2": ([2, 1], 1, 0, 1, 0, 2, 0, [-2.0]),
    "x2-3": ([-3, 0, 1], 0, 1, 0, 1, 0, 1, [math.sqrt(3.0), -math.sqrt(3.0)]),
}
# exact sanity of the arithmetic data: orders in (p, x), values at 18, and the resultants between them
for nm, (qc, o2, o3, k2, k3, w2, w3, rts) in CRIT.items():
    v18 = peval(qc, 18)
    assert (vp(v18, 2), vp(v18, 3)) == (w2, w3)
    assert (qc[0] % 2 == 0) == (o2 == 1) and (qc[0] % 3 == 0) == (o3 == 1)      # Q in (p, x)  iff  p | Q(0)
    assert all(abs(peval(qc, t)) < 1e-12 for t in rts)
assert abs(res_monic([-3, 0, 1], [0, 1])) == 3 and abs(res_monic([-3, 0, 1], [-2, 1])) == 1
assert abs(res_monic([0, 1], [-3, 0, 1])) == 3 and abs(res_monic([-2, 1], [2, 1])) == 4


def Fxlogx(s):
    return 0.0 if s == 0 else s * math.log(abs(s))


def verify_dual_certificate(cert, delta, sub=32):
    N, scale = cert["N"], cert["scale"]
    w = [cert["weights"].get(i, 0) for i in range(N)]
    assert sum(w) == scale and min(w) >= 0                       # sigma is a probability measure (exact)
    h = 4.0 / N
    edges = [-2.0 + h * j for j in range(N + 1)]
    rho = [x / scale / h for x in w]
    jumps = [(edges[j], (rho[j - 1] if j >= 1 else 0.0) - (rho[j] if j < N else 0.0)) for j in range(N + 1)]
    jumps = [(e, d) for e, d in jumps if d != 0.0]

    def U(t):                                                    # logarithmic potential of sigma, closed form
        return -1.0 + sum(d * Fxlogx(e - t) for e, d in jumps)

    ents = cert["y"]
    assert all(e[5] > 0 for e in ents)
    # (i) coefficient of log|leading coefficient|:  1 - sum_c y_c deg(Q_c) >= 0
    lam = sum(e[5] * (1 if e[0] == "pt18" else len(CRIT[e[1]][0]) - 1) for e in ents)
    assert lam <= 1.0
    # value of the certificate before the eta-correction
    const = 0.0
    for kind, name, ver, s2, s3, y in ents:
        if kind == "pt18":
            const += y * 2 * (s2 * LOGP[2] + s3 * LOGP[3])
        else:
            k2, k3 = CRIT[name][3], CRIT[name][4]
            const += y * (s2 * k2 * LOGP[2] + s3 * k3 * LOGP[3])
    need = 0.0
    # (ii) coefficient of each critical exponent e_Q' must be >= 0
    for qn, (qc, qo2, qo3, qk2, qk3, qw2, qw3, qroots) in CRIT.items():
        nq = len(qc) - 1
        val = sum(U(th) for th in qroots)                        # int log|Q'| d sigma
        for kind, name, ver, s2, s3, y in ents:
            if kind == "pt18":
                coef = math.log(abs(peval(qc, 18))) if ver == 1 else s2 * qw2 * LOGP[2] + s3 * qw3 * LOGP[3]
            else:
                c, o2, o3, k2, k3 = CRIT[name][:5]
                if ver == 1:
                    coef = (s2 * k2 * o2 * LOGP[2] + s3 * k3 * o3 * LOGP[3]) if name == qn else math.log(abs(res_monic(c, qc)))
                else:
                    coef = s2 * k2 * qo2 * LOGP[2] + s3 * k3 * qo3 * LOGP[3]
            val -= y * coef
        need = max(need, -(val + cert["eta"] * nq) / nq)
    # (iii) Psi >= 0 on the whole interval [-2, 2]
    logs = []
    for kind, name, ver, s2, s3, y in ents:
        for th in ([18.0] if kind == "pt18" else CRIT[name][7]):
            logs.append((th, y))
    breaks = sorted(set(edges + [th for th, _ in logs if -2.0 <= th <= 2.0]))
    psimin = float("inf")
    for a, b in zip(breaks[:-1], breaks[1:]):
        for i in range(sub):
            t0 = a + (b - a) * i / sub
            t1 = a + (b - a) * (i + 1) / sub
            tm = 0.5 * (t0 + t1)
            C0 = C1 = Vm = dVm = 0.0
            for e, d in jumps:
                assert not (t0 < e < t1)
                if (d > 0) == (e >= t1):                         # d * F(e - t) is convex on [t0, t1]
                    Vm += d * Fxlogx(e - tm)
                    dVm -= d * (math.log(abs(e - tm)) + 1.0)
                else:                                            # ... concave on [t0, t1]
                    C0 += d * Fxlogx(e - t0)
                    C1 += d * Fxlogx(e - t1)
            for th, y in logs:                                   # -y log|t - theta| is convex away from theta
                Vm -= y * math.log(abs(tm - th))
                dVm -= y / (tm - th)
            psimin = min(psimin, C0 + Vm + dVm * (t0 - tm) - 1.0, C1 + Vm + dVm * (t1 - tm) - 1.0)
    need = max(need, -(psimin + cert["eta"]))
    eta = cert["eta"] + max(need, 0.0) + 1e-9                    # 1e-9: margin for floating-point rounding
    return const - eta * delta, eta - cert["eta"], lam


LP_BOUND, ETA_SHIFT, LAM = verify_dual_certificate(LP_CERT, 4.0 / 3.0, sub=(8 if QUICK else 32))
assert LP_BOUND > 0.3849
say("   N = %d cells, %d non-zero; sum_c y_c deg Q_c = %.7f <= 1; eta raised by %.2e" % (LP_CERT["N"], len(LP_CERT["weights"]), LAM, ETA_SHIFT))
say("   certified:  rho* >= %.6f   (every admissible G at level k has max|G| >= exp(3k * %.4f))" % (LP_BOUND, LP_BOUND))

# =============================================================================================
# H. Part 2: Lambda-thickening, horizontal length, T01-T04/T06 fixtures  (report section 5)
# =============================================================================================
section("H. Lambda-thickening / horizontal-length checks")

# --- H1. B10 root lemma: n/gcd(n,j) divides C(n,j), so t^n - mu^n lies in sum_{d|n} d (t-mu)^(n/d) --------
for n in range(1, 121):
    for j in range(1, n + 1):
        assert math.comb(n, j) % (n // gcd(n, j)) == 0
# Kummer: v_p C(n, p^i) = v_p(n) - i exactly, for 0 <= i <= v_p(n)   (the vertices of the polygon)
for p in (2, 3, 5, 7):
    for n in range(1, 400):
        a = vp(n, p)
        for i in range(a + 1):
            assert vp(math.comb(n, p ** i), p) == a - i


def polygon(p, a, s, e=1):
    """Lambda_a(s) = min_{0<=i<=a} ((a-i) e + p^i s): value of the thickening (u)^<p^a> at a point with
    v(u) = s, v(p) = e.  Returns (value, number of minimisers)."""
    vals = [(a - i) * e + p ** i * s for i in range(a + 1)]
    mn = min(vals)
    return mn, vals.count(mn)


# --- H2. Theorem W over Z (e = 1): v_p(t^n - mu^n) >= polygon, with equality when the minimiser is unique --
cases = ties = 0
for p in (2, 3, 5, 7):
    for a in range(0, 4):
        for n1 in (1, 2, 3, 5, 7, 11):
            if n1 % p == 0:
                continue
            n = p ** a * n1
            for s in range(1, 5):
                for mu in (1, 2, 3, 4, 5, 6, 8, 9, 10, 11):
                    if mu % p == 0:
                        continue
                    for c in (1, 2, 3, 4, 5, 6, 7, 8, 9):
                        if c % p == 0:
                            continue
                        t = mu + c * p ** s
                        val = vp(t ** n - mu ** n, p)
                        pol, nmin = polygon(p, a, s)
                        assert val >= pol
                        if nmin == 1:
                            assert val == pol == a + s          # lifting the exponent
                        else:
                            assert p == 2 and s == 1 and a >= 1  # the only ties over Z
                            ties += 1
                        cases += 1
# T02: v_p((1+p^s)^p - 1) = s + 1 for odd p, s >= 1 and for p = 2, s >= 2; the single exception is (2,1)
for p in (3, 5, 7, 11, 13):
    for s in range(1, 7):
        assert vp((1 + p ** s) ** p - 1, p) == s + 1 < p * s
for s in range(2, 12):
    assert vp((1 + 2 ** s) ** 2 - 1, 2) == s + 1
assert vp((1 + 2) ** 2 - 1, 2) == 3 and polygon(2, 1, 1) == (2, 2)
assert vp((1 + 3) ** 3 - 1, 3) == 2                             # the fixture p = 3, s = 1: 2, not 3


# --- H3. Theorem W in ramified rings: Z[i] at pi = 1+i (e = 2), Z[omega] at pi = 1-omega (e = 2) ----------
def gmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def emul(x, y):                                                 # omega^2 = -1 - omega
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def powr(x, n, mul):
    r = (1, 0)
    for _ in range(n):
        r = mul(r, x)
    return r


def v_gauss(x):
    return vp(x[0] ** 2 + x[1] ** 2, 2)


def v_eis(x):
    return vp(x[0] ** 2 - x[0] * x[1] + x[1] ** 2, 3)


ram_cases = ram_mult = 0
for (p, mul, val, pi) in ((2, gmul, v_gauss, (1, 1)), (3, emul, v_eis, (1, -1))):
    units = [(1, 0), (0, 1), (2, 1), (1, 2), (3, 2), (2, 3), (1, 4), (4, 1), (-1, 3), (5, 2)]
    units = [u for u in units if val(u) == 0]
    for a in range(0, 4):
        for n1 in (1, 5, 7):
            n = p ** a * n1
            for s in range(1, 7):
                for mu in units:
                    for c in units[:5]:
                        u = mul(powr(pi, s, mul), c)
                        t = (mu[0] + u[0], mu[1] + u[1])
                        assert val(u) == s
                        tn, mn = powr(t, n, mul), powr(mu, n, mul)
                        d = (tn[0] - mn[0], tn[1] - mn[1])
                        pol, nmin = polygon(p, a, s, e=2)
                        if d == (0, 0):
                            assert nmin >= 2                    # exact cancellation only at a tie (t = zeta*mu)
                            continue
                        assert val(d) >= pol
                        if nmin == 1:
                            assert val(d) == pol
                            if pol != a * 2 + s:
                                ram_mult += 1                   # genuinely non-additive (multiplicative) regime
                        ram_cases += 1
assert ram_mult > 0
# e.g. Z[i], v(t - mu) = 1, n = 2: the value is 2 = 2*v(t-mu), not v(t-mu) + v(2) = 3
assert polygon(2, 1, 1, e=2) == (2, 1)


# --- H4. the polygon is the orbit count: Lambda_a(s) = sum_{zeta in mu_{p^a}} min(s, v(zeta - 1)) ----------
def phi_pp(p, j):
    return 1 if j == 0 else p ** (j - 1) * (p - 1)


for p in (2, 3, 5):
    for a in range(0, 5):
        for e in (1, 2, 3, 4, 6, 12, 1000):
            for num in range(1, 60):
                sv = Fraction(num, 7)
                lhs = min((a - i) * e + p ** i * sv for i in range(a + 1))
                rhs = sv + sum(phi_pp(p, j) * min(sv, Fraction(e, phi_pp(p, j))) for j in range(1, a + 1))
                assert lhs == rhs
# characteristic-p limit (e = infinity): slope p^a, i.e. Frobenius multiplies the horizontal order
assert polygon(3, 2, 5, e=10 ** 9)[0] == 9 * 5


# --- H5. T03, Mahler: over F_p[w], w = 1/T, A_m = sum_{j<=m} w^(q^j) satisfies A^q - A + w = w^(q^(m+1)) ----
def pmul_mod(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return out


for (p, q, mmax) in ((3, 3, 3), (2, 4, 2), (5, 5, 2), (3, 9, 1)):
    for m in range(mmax + 1):
        A = [0] * (q ** m + 1)
        for j in range(m + 1):
            A[q ** j] = 1
        Aq = [1]
        for _ in range(q):
            Aq = pmul_mod(Aq, A, p)
        lhs = [(x - (A[i] if i < len(A) else 0)) % p for i, x in enumerate(Aq)]
        lhs[1] = (lhs[1] + 1) % p
        expect = [0] * len(lhs)
        expect[q ** (m + 1)] = 1
        assert lhs == expect                                    # error order q^(m+1) at denominator degree q^m
    # the same trap in polygon form: in characteristic p the difference of q-th powers is the q-th power
    t, mu = [1, 1, 0, 1], [1, 1]                                # t - mu = w^3, order 3
    tq, muq = [1], [1]
    for _ in range(q):
        tq, muq = pmul_mod(tq, t, p), pmul_mod(muq, mu, p)
    d = [(x - (muq[i] if i < len(muq) else 0)) % p for i, x in enumerate(tq)]
    assert next(i for i, x in enumerate(d) if x) == 3 * q       # horizontal order multiplied by q

# --- H6. vertical torsion vs horizontal value (T02): the two numbers B10 keeps apart ----------------------
def g_N(N, j):
    """generator of the u^j-coefficient ideal of J_N = (d u^(N/d) : d | N)."""
    g = 0
    for d in range(1, N + 1):
        if N % d == 0 and N // d <= j:
            g = gcd(g, d)
    return g


assert [g_N(6, j) for j in range(1, 7)] == [6, 3, 1, 1, 1, 1]
assert g_N(6, 1) * g_N(6, 2) == 18                             # torsion of Z[u]/J_6
assert 6 * gcd(6, g_N(6, 1)) * gcd(6, g_N(6, 2)) == 108        # size of (Z/6)[u]/J_6
for p in (2, 3, 5, 7):
    tors = 1
    for j in range(1, p):
        tors *= g_N(p, j)
    assert tors == p ** (p - 1)                                # log #tors Z[u]/(u^p, pu) = (p-1) log p

# --- H7. T01 fixtures on the single evaluation at beta = alpha^6 -------------------------------------------
def order_mod(p):
    x, k = ALPHA, 1
    while (x[0] % p, x[1] % p) != (1, 0):
        x, k = zmul(x, ALPHA), k + 1
    return k


assert (order_mod(2), order_mod(3)) == (3, 8) and 11 % 3 == 2 and 11 % 8 == 3
# t^6 - 1 = (t^3 - 1)^2 mod 2 and (t^2 - 1)^3 mod 3: three double roots at 2, two triple roots at 3
t6 = [-1, 0, 0, 0, 0, 0, 1]
assert all(c % 2 == 0 for c in psub(t6, ppow([-1, 0, 0, 1], 2)))
assert all(c % 3 == 0 for c in psub(t6, ppow([-1, 0, 1], 3)))
# horizontal lengths of the two ghost legs at the point beta (values in O, both primes inert):
assert vp(znorm(eval_O(F3, BETA)), 2) == 4 and vp(znorm(eval_O(F2, BETA)), 3) == 2
assert vp(znorm(eval_O(F1, BETA)), 2) == 0 and vp(znorm(eval_O(F1, BETA)), 3) == 0     # serial value -319
# parallel (prime-by-prime) Frobenius values: N f1(alpha^2) = -4, N f1(alpha^3) = -9
assert znorm(eval_O(F1, zpow(ALPHA, 2))) == -4 and znorm(eval_O(F1, zpow(ALPHA, 3))) == -9
# the legs seen from beta: beta = 1 mod 2 (so I2 = (2,(T-1)^2) is a thickened point) and phi(beta) = 18 beta
assert (BETA[0] % 2, BETA[1] % 2) == (1, 0) and eval_O(PHI, BETA) == zmul((18, 0), BETA)
assert all(c % 2 == 0 for c in psub(PHI, ppow(TM1, 2))) and all(c % 2 == 0 for c in psub(F3, ppow(TM1, 2)))
assert all(c % 3 == 0 for c in psub(F2, PHI))

# --- H8. T04/T06 bookkeeping in exact integers -------------------------------------------------------------
# (i) the demanded finite gain is below the degree cost at c = 8:  6^12 < beta^8   (12 log 6 < 8 log beta)
assert 6 ** 12 < lucas(48) - 1
# (ii) ... and above it at c = 7:  6^12 > beta^7; the threshold c* = 12 log 6 / log beta lies in (7, 8)
assert 6 ** 12 > lucas(42)
C_STAR = 12 * LOG6 / LOGBETA
assert 7.44 < C_STAR < 7.45
# (iii) vertical (torsion) length of the two thickened legs versus the horizontal budget, at k = 2 (m = 6):
#       #(Z[T]_{<=16}/M_6(16)) = 6^54/8  exceeds  ||H^2||_1^2 * beta^16, so "length = log #torsion" cannot sit
#       on the left of a slope inequality whose right side is deg * log(beta) + 2 log||s||.
H2 = pmul(H, H)
assert 6 ** 54 // 8 > l1(H2) ** 2 * lucas(96)
#       while the horizontal length obeys it (product formula), with equality of valuations 12k at k = 2:
D2 = Delta(H2)
assert 2 ** vp(D2, 2) * 3 ** vp(D2, 3) <= abs(D2) <= l1(H2) ** 2 * (lucas(96) - 1) and vp(D2, 2) == vp(D2, 3) == 24
# (iv) Minkowski's average slope of M_m(8m/3) is (3/8) log 6 per unit m, above the benchmark (1/2) log 3
assert 6 ** 3 > 3 ** 4                                          # (3/8) log 6 > (1/2) log 3
say("   Theorem W: %d integer cases (%d ties, all at p=2,s=1), %d ramified cases (%d with a non-additive value)" % (cases, ties, ram_cases, ram_mult))
say("   T02 (s+1, exception (2,1)), T03 (Mahler identity; char-p slope q), torsion 18 / 108, T01 fixtures, budgets: OK")
say("   threshold degree budget c* = 12 log 6 / log beta = %.4f" % C_STAR)

# =============================================================================================
# I. Part 2, continued: exact form of Theorem W, the test point, cleaning lemma, horizontal conditions
#    (report sections 4.4, 5.1 - 5.3)
# =============================================================================================
section("I. exact Theorem W, test-point ledger, cleaning lemma, horizontal-only certificate")


def lam(p, a, s, e=1):
    """Lambda_a(s) = min_i ((a-i) e + p^i s)."""
    return min((a - i) * e + p ** i * s for i in range(a + 1))


# --- I1. exact form: v(t^n - mu^n) = Lambda_a(s*), s* = max_{zeta in mu_{p^a}} v(t - zeta mu)  (no exceptions)
exactZ = 0
for p in (2, 3, 5, 7):
    for a in range(0, 4 if p <= 3 else 3):
        for n1 in (1, 5, 7):
            if n1 % p == 0:
                continue
            n = p ** a * n1
            for mu in range(1, 14):
                if mu % p == 0:
                    continue
                for t in range(1, 44):
                    if t % p == 0 or t == mu or (t - mu) % p:
                        continue
                    sstar = vp(t - mu, p)
                    if p == 2 and a >= 1:                       # the orbit point -mu is rational
                        sstar = max(sstar, vp(t + mu, 2))
                    assert vp(t ** n - mu ** n, p) == lam(p, a, sstar)
                    exactZ += 1
# ramified: Z[i] (p = 2, e = 2, mu_4 inside) and Z[omega] (p = 3, e = 2, mu_3 inside); ties included
exactR = 0
ORB_G = {0: [(1, 0)], 1: [(1, 0), (-1, 0)], 2: [(1, 0), (-1, 0), (0, 1), (0, -1)], 3: [(1, 0), (-1, 0), (0, 1), (0, -1)]}
ORB_E = {0: [(1, 0)], 1: [(1, 0), (0, 1), (-1, -1)], 2: [(1, 0), (0, 1), (-1, -1)]}
for (p, mul, val, pi, ORB) in ((2, gmul, v_gauss, (1, 1), ORB_G), (3, emul, v_eis, (1, -1), ORB_E)):
    units = [u for u in [(1, 0), (0, 1), (2, 1), (1, 2), (3, 2), (2, 3), (1, 4), (4, 1), (-1, 3), (5, 2)] if val(u) == 0]
    for a in sorted(ORB):
        for n1 in (1, 5):
            n = p ** a * n1
            for s in range(1, 6):
                for mu in units[:6]:
                    for c in units[:4]:
                        u = mul(powr(pi, s, mul), c)
                        t = (mu[0] + u[0], mu[1] + u[1])
                        diffs = []
                        for z in ORB[a]:
                            zm = mul(z, mu)
                            diffs.append((t[0] - zm[0], t[1] - zm[1]))
                        if (0, 0) in diffs:
                            continue                            # t on the orbit: t^n = mu^n
                        sstar = max(val(d) for d in diffs)
                        tn, mn = powr(t, n, mul), powr(mu, n, mul)
                        assert val((tn[0] - mn[0], tn[1] - mn[1])) == lam(p, a, sstar, e=2)
                        exactR += 1
# the universal ceiling: the gain of the n-th power map at p never exceeds v(n)   (Lambda_a(s) <= s + a e)
for p in (2, 3, 5):
    for a in range(5):
        for e in (1, 2, 5):
            for s in range(1, 40):
                assert lam(p, a, Fraction(s, 6), e) <= Fraction(s, 6) + a * e


# --- I2. the test point beta = alpha^6 in O = Z[alpha] (2 and 3 inert) --------------------------------------
def vO(x, p):
    v = vp(znorm(x), p)
    assert v % 2 == 0
    return v // 2


def sigma(x):                                                   # the conjugation alpha -> 1 - alpha
    return (x[0] + x[1], -x[1])


def zsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


ONE = (1, 0)
# conjugation is a Frobenius lift at both primes, with unit defect:  alpha^p - sigma(alpha) = p * alpha
assert zsub(zpow(ALPHA, 2), sigma(ALPHA)) == (0, 2) and zsub(zpow(ALPHA, 3), sigma(ALPHA)) == (0, 3)
# distances to the torsion (Teichmueller) points:  s = 1 for alpha, and s + v_p(6) = 2 for beta = alpha^6
assert vO(zsub(zpow(ALPHA, 3), ONE), 2) == 1 and vO(zsub(zpow(ALPHA, 8), ONE), 3) == 1
assert vO(zsub(BETA, ONE), 2) == 2 and vO((BETA[0] + 1, BETA[1]), 2) == 1
assert vO(eval_O(PHI, BETA), 2) == 1 and vO(eval_O(PHI, BETA), 3) == 2 and vO(eval_O(PHI12, BETA), 3) == 1
for nn in range(1, 11):                                         # lifting the exponent on O, both primes
    assert vO(zsub(zpow(ALPHA, 3 * nn), ONE), 2) == 1 + vp(nn, 2)
    assert vO(zsub(zpow(ALPHA, 8 * nn), ONE), 3) == 1 + vp(nn, 3)
# CRT exponent 11: N f1(alpha^11) = -(2 * 3^2 * 11)^2, i.e. valuations (1, 2), again by lifting the exponent
v11 = eval_O(F1, zpow(ALPHA, 11))
assert znorm(v11) == -39204 == -(2 * 9 * 11) ** 2 and (vO(v11, 2), vO(v11, 3)) == (1, 2)
# valuation bookkeeping of every certified polynomial: v2 = a + 2 b1 + b2 + v2(Q), v3 = 2a + c + v3(Q)  (in O)
for k, ex, lo, hi, q in [(6, (13, 3, 3, 1), 12604, 12605, Q12)] + LEVELS:
    Gk = pprod([(PHI, ex[0]), (TM1, ex[1]), (TP1, ex[2]), (PHI12, ex[3]), (q, 1)])
    dq, dg = Delta(q), Delta(Gk)
    assert vp(dg, 2) == 2 * (ex[0] + 2 * ex[1] + ex[2]) + vp(dq, 2)
    assert vp(dg, 3) == 2 * (2 * ex[0] + ex[3]) + vp(dq, 3)
# membership alone gives only half of the demanded valuation: phi^m is in both legs to order m, v2(Delta) = 2m
for m in (3, 6, 9):
    assert in_leg(ppow(PHI, m), PHI, 2, m) and vp(Delta(ppow(PHI, m)), 2) == 2 * m < 4 * m


# --- I3. the 2-leg order is the monomial valuation w(2) = 1, w(T+1) = 1/2;  w(f6) = w(phi) = 1 --------------
def w2(G):
    shifted, pw = [0], [1]
    for c in G:                                                 # G(u - 1), u = T + 1
        shifted = padd(shifted, pscale(pw, c))
        pw = pmul(pw, [-1, 1])
    return min(Fraction(vp(c, 2)) + Fraction(i, 2) for i, c in enumerate(shifted) if c)


assert w2(F6) == 1 and w2(PHI) == 1 and w2(TM1) == w2(TP1) == Fraction(1, 2) and w2([-1, 0, 1]) == 1 == w2([2])
rng2 = LCG(57)
for trial in range(200):
    A = [rng2.next(-8, 8) * 2 ** rng2.next(0, 3) for _ in range(rng2.next(1, 7))]
    Bp = [rng2.next(-8, 8) * 2 ** rng2.next(0, 3) for _ in range(rng2.next(1, 7))]
    if not any(A) or not any(Bp):
        continue
    assert w2(pmul(A, Bp)) == w2(A) + w2(Bp)                    # a valuation
    for s in range(0, 6):
        assert in_leg(A, PHI, 2, s) == (w2(A) >= s)             # (2, phi)^s = {w >= s}


# --- I4. cleaning lemma (report 4.4): any non-zero G in (6,phi)^M yields a primitive one, non-zero at beta ---
def clean(G, M):
    j = 0
    while True:
        qq, rr = divmod_monic(G, F6)
        if any(rr):
            break
        G, j = qq, j + 1
    G = pmul(G, ppow(PHI, j))
    d = content(G)
    e2, e3 = vp(d, 2), vp(d, 3)
    e = min(max(e2, e3), M)
    return pmul([c // d for c in G], ppow(PHI, e)), j, d, e


for M in (3, 4, 5):
    rowsM = [[6 ** M], [0, 6 ** M]] + basis_M(M, 2 * M + 4)[2:]  # the ideal lattice (6,f6)^M, no condition at beta
    for trial in range(30):
        G = [0]
        for r in rowsM:
            G = padd(G, pscale(r, rng2.next(-2, 2)))
        if not any(G):
            continue
        G = pscale(pmul(G, ppow(F6, rng2.next(0, 2))), 2 ** rng2.next(0, 3) * 3 ** rng2.next(0, 3) * (5 if trial % 7 == 0 else 1))
        assert in_6f6_power(G, M)
        Gc, j, d, e = clean(G, M)
        assert content(Gc) == 1 and in_6f6_power(Gc, M) and Delta(Gc) != 0
        assert vp(Delta(Gc), 2) >= 2 * M and vp(Delta(Gc), 3) >= 2 * M
        assert deg(Gc) <= deg(G) + 2 * M
        # Gc * f6^j * d = G * phi^(j+e)  with  2^j <= 16^j  and  2^e <= d : the circle supremum does not grow
        assert pscale(pmul(Gc, ppow(F6, j)), d) == pmul(G, ppow(PHI, j + e)) and 2 ** e <= d

# --- I5. horizontal conditions alone are free at c = 8 (report 5.3) ------------------------------------------
HORIZ20 = [
    2, 1, 1, 0, -3, -2, -7, 2, 6, 1, 1, -3, -1, -5, -3, 6, -7, 7, 6, -6, -6, 5, -8, 9, 8, -1, 6, 6, -5, -7, 1, -6,
    3, -1, -5, 8, -3, 3, -3, -6, 0, 2, -2, 9, 0, -8, -2, 0, 3, 5, 2, 0, -2, 2, 8, 0, -3, -1, -4, -3, 1, 2, 0, -4, 0,
    -1, 0, 4, -5, -8, -8, -6, -6, 7, -5, -2, -6, -3, 8, 1, 5, 5, -5, 7, 3, -6, -4, 2, 6, 4, 8, -7, 6, 1, 6, 0, -3, 5,
    -2, -8, -8, -8, -3, -3, 1, -2, -5, -2, -1, 4, 0, -3, -3, 0, 0, -9, -1, 0, 4, 3, -3, 1, -3, 4, -2, 3, 7, -3, 4, 0,
    -3, -1, -5, -1, -2, 2, 0, 3, 2, 2, 2, 7, -1, -4, 4, -3, 0, -5, 0, -3, -2, -1, 3, -4, 1, 1, -3, -2, -1, 0, 2]
dH = Delta(HORIZ20)
assert deg(HORIZ20) == 160 and content(HORIZ20) == 1 and dH != 0
assert vp(dH, 2) == 240 and vp(dH, 3) == 240                    # both valuations 12k at k = 20, degree 8k
assert l1(HORIZ20) == 556 and max(abs(c) for c in HORIZ20) == 9
assert abs(dH) <= l1(HORIZ20) ** 2 * (lucas(960) - 1)
for p in (2, 3):                                                # ... but only order 1 at each leg (not 60)
    assert in_leg(HORIZ20, PHI, p, 1) and not in_leg(HORIZ20, PHI, p, 2)
FLOOR20 = math.exp(60 * LP_BOUND)                               # Theorem B at k = 20 for order 60 at both legs
assert FLOOR20 > 1.0e10 > l1(HORIZ20)
# the pigeonhole behind the general statement: 17^(8k-3) > 6^(12k) for k >= 8, and digits 0..16 are injective at beta
for k in range(8, 200):
    assert 17 ** (8 * k - 3) > 6 ** (12 * k)
assert 17 ** (8 * 7 - 3) < 6 ** (12 * 7) and 80 > 64            # beta = 9 + sqrt(80) > 17, so 16/(beta-1) < 1
# --- I6. the ledger: share theta of the archimedean budget 2 log||G|| + deg G log beta paid back by 2 and 3 ----
LOGALPHA = LOGBETA / 6
theta = {
    "cluster (f2 f3)^m at alpha^6": math.log(144) / (2 * math.log(20) + 4 * LOGBETA),
    "parallel f1^m at alpha^2, alpha^3": math.log(36) / (4 * math.log(math.sqrt(5)) + 10 * LOGALPHA),
    "benchmark H^k": 12 * LOG6 / (6 * 0.5 * math.log(3) + 8 * LOGBETA),
    "G_24 (section F)": (VALS[24][0] * math.log(2) + VALS[24][1] * math.log(3)) / (24 * (6 * RATES[24] + 8 * LOGBETA)),
    "horizontal only (I5)": 240 * LOG6 / (2 * math.log(l1(HORIZ20)) + 160 * LOGBETA),
}
assert peval(pmul(F2, F3), -1) == 20 and l1(pmul(F2, F3)) == 22  # sup|f2 f3| on the circle is 20 (at T = -1)
assert certify_sup_below(pmul(F2, F3), Fraction(2001, 100)) and certify_sup_below(F1, Fraction(2237, 1000))
vals = list(theta.values())
# the same share on every certified level (actual valuations), and its ceiling when the valuations are exactly 12k
TH = {k: (VALS[k][0] * math.log(2) + VALS[k][1] * math.log(3)) / (k * (6 * RATES[k] + 8 * LOGBETA)) for k in RATES}
assert len(TH) == 14 and all(0.82 < th < 0.841 for th in TH.values())
assert 12 * LOG6 / (6 * LP_BOUND + 8 * LOGBETA) < 0.85
assert vals == sorted(vals) and vals[-1] < 1
say("   exact Theorem W: %d integer and %d ramified cases with s* (ties included); gain of the n-th power <= v(n)" % (exactZ, exactR))
say("   test point: s = 1 at alpha, 2 at beta for both legs; cleaning lemma; (2,phi)^s = {w >= s}: OK")
say("   horizontal conditions only, k = 20: deg 160, ||q||_1 = %d, v2 = v3 = 240, Delta != 0, order 1 at each leg" % l1(HORIZ20))
say("       versus order 60 at each leg: max|G| >= %.3g (Theorem B), best known %.3g (section F)" % (FLOOR20, 180045722145))
for name, th in theta.items():
    say("   theta  %-36s %.4f" % (name, th))
say("   theta on the 14 certified levels: %.4f ... %.4f; ceiling at exact valuations 12k: %.4f" % (
    min(TH.values()), max(TH.values()), 12 * LOG6 / (6 * LP_BOUND + 8 * LOGBETA)))
say("\nALL CHECKS PASSED  [%.1fs]" % (time.time() - T0))
