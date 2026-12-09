#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Exact checks for attacks/wave-01/front2_fable.md (Stage-B Wave 1B, Front 2).

Run from the repository root (SymPy is not in the system Python here):

    uv run --with sympy python3 -B attacks/checks/front2_fable_check.py
    uv run --with sympy python3 -B attacks/checks/front2_fable_check.py --deep
    uv run --with sympy python3 -B attacks/checks/front2_fable_check.py --deep --balanced
    uv run --with sympy python3 -B attacks/checks/front2_fable_check.py --blocks AB

Blocks
  A  audit identities for the Wave 1A reports (Astra, Carbon)
  B  budget identity and closure of geometric comparisons
  C  Frey curves, Kodaira-Spencer, Faltings heights
  D  modular symbols for Gamma_0(N): exact modular degrees of Frey newforms
  E  Hecke-carrier tests: level lowering, multiplicity one, Hecke discriminant

--deep adds the levels 1995, 2046, 2730 (y_20, y_32, y_64; about one minute in all).
--balanced adds three more members of the balanced family a = p^n, b = 6p^n+1, c = 7p^n+1
at levels 8305, 5790 and 10961 (genus 909, 1157 and 930; about 100 s each).

Everything in A, B, D, E is exact integer / rational arithmetic.  Block C and the
L-value column of block D use floating point and say so.
"""
import math
import sys
import time
from fractions import Fraction
from math import gcd, log, pi, sqrt

import sympy as sp
from sympy import factorint, primerange

DEEP = "--deep" in sys.argv
BAL = "--balanced" in sys.argv
BLOCKS = "ABCDE"
if "--blocks" in sys.argv:
    BLOCKS = sys.argv[sys.argv.index("--blocks") + 1].upper()

T0 = time.time()
COUNTS = {}


def ok(name, n=1):
    COUNTS[name] = COUNTS.get(name, 0) + n


def rad(n):
    n = abs(n)
    return math.prod(factorint(n).keys()) if n > 1 else 1


def vp(n, p):
    n = abs(n)
    k = 0
    while n and n % p == 0:
        n //= p
        k += 1
    return k


def primitive_triples(cmax):
    for c in range(3, cmax + 1):
        for a in range(1, c):
            if gcd(a, c) == 1:
                yield a, c - a, c


def balanced(p, n):
    a = p ** n
    return a, 6 * a + 1, 7 * a + 1


def y_N(N):
    return N * N - 1, 1, N * N


# ---------------------------------------------------------------------------
# Block A.  Audit of the Wave 1A identities
# ---------------------------------------------------------------------------
def block_A():
    # --- Astra Theorem 1: phi^* omega and the index two ---------------------
    T = sp.symbols("T")
    x = 1 - T ** -2
    pull = sp.diff(x, T) / (x * (1 - x))
    assert sp.simplify(pull - 2 * T / (T ** 2 - 1)) == 0
    for N in range(2, 802, 2):
        RN = rad(N * (N * N - 1))
        val = Fraction(RN, N * N) * Fraction(2 * N, N * N - 1) * Fraction(N * (N * N - 1), RN)
        assert val == 2
        ok("A1 Theta_N(j_N)(k_N)=2")
    ok("A1 pullback 2T/(T^2-1)")

    # --- Astra Theorem 3: the weight-four functional ------------------------
    s = sp.symbols("s")
    ell = 72 * ((1 - s) ** 4 + s ** 4) + 84 * 4 * ((1 - s) ** 3 * s + (1 - s) * s ** 3) + 89 * 6 * (1 - s) ** 2 * s ** 2
    assert sp.expand(ell - 6 * (s + 2) * (s + 1) * (s - 2) * (s - 3)) == 0
    cm = {-2: -1, -1: 5, 0: -10, 1: 10, 2: -5, 3: 1}
    vals = {m: ell.subs(s, m) for m in cm}
    assert [vals[m] for m in (-2, -1, 2, 3)] == [0, 0, 0, 0] and vals[0] == vals[1] == 72
    assert cm[0] * vals[0] == -720 and cm[1] * vals[1] == 720
    ok("A2 ell(v(s)^4)=6(s+2)(s+1)(s-2)(s-3), tau_*S=720(w_j-w_i)")
    # flat fixed functionals on Sym^4 U: 12 edge conditions of rank 11, solution space of dimension 4
    monos = [(i, j, 4 - i - j) for i in range(5) for j in range(5 - i)]
    rows = []
    for (u, v) in ((0, 1), (1, 2), (2, 0)):
        for m in (-2, -1, 2, 3):
            row = []
            for mono in monos:
                # coefficient of e^mono in ((1-m) e_u + m e_v)^4
                if sum(mono[t] for t in range(3) if t not in (u, v)) != 0:
                    row.append(0)
                else:
                    k = mono[v]
                    row.append(math.comb(4, k) * (1 - m) ** (4 - k) * m ** k)
            rows.append(row)
    M = sp.Matrix(rows)
    assert M.rank() == 11 and len(monos) - M.rank() == 4
    ok("A2 flat-functional space has dimension 4 (rank 11 of 15)")

    # --- Astra Theorem 4: equality model and its corrected scalar -----------
    def line_budget(src_norm, tgt_norm, m):
        """Map of metrized lines sending the source generator to m * (target generator).

        Returns (exp(deg J), exp(budget), exp(depth waste)) as exact rationals.
        """
        m = Fraction(m)
        real = abs(m) * tgt_norm / src_norm
        budget = (1 / tgt_norm) * m.denominator * max(real, 1)
        waste = abs(m.numerator) * max(1 / real, 1)
        return 1 / src_norm, budget, waste

    for (a, b, c) in [balanced(p, n) for p in (3, 5, 7, 11, 13) for n in range(1, 9)] + [y_N(N) for N in range(2, 60, 2)]:
        R = rad(a * b * c)
        # source (R/a) Z e with ||e|| = a/c ; target the line R Z with the usual absolute value
        src = Fraction(R, a) * Fraction(a, c)
        # P(e) = abc : generator (R/a) e -> R b c = (bc) * R
        degJ, bud, waste = line_budget(src, Fraction(R), b * c)
        assert degJ == Fraction(c, R) and bud == Fraction(c, R) * b * c and waste == b * c
        assert bud == degJ * waste
        # corrected P'(e) = a : generator -> R, unit norms at every finite place
        degJ, bud, waste = line_budget(src, Fraction(R), 1)
        assert bud == Fraction(c, R) and waste == 1
        ok("A4 Theorem-4 equality model: budget = Delta + log(bc); corrected scalar: budget = Delta")

    # --- Carbon Theorem 2A: the three retractions agree only on im L --------
    a, b, u, v = sp.symbols("a b u v")
    b1, b2, binf = u / a, v / b, (a * u + b * v) / (a ** 2 + b ** 2)
    assert sp.simplify(b1 - b2 - (b * u - a * v) / (a * b)) == 0
    assert sp.simplify(binf - b1 - b * (a * v - b * u) / (a * (a ** 2 + b ** 2))) == 0
    assert sp.simplify(binf - b2 - a * (b * u - a * v) / (b * (a ** 2 + b ** 2))) == 0
    ok("A5 beta_xi - beta_xi' is a nonzero multiple of (bu - av)")
    # all retractions of (F_m, F_{m+1}): r0 + t (F_{m+1}, -F_m); a global z off the line fixes t
    F = [0, 1]
    while len(F) < 40:
        F.append(F[-1] + F[-2])
    for m in range(3, 30):
        A_, B_ = F[m], F[m + 1]
        r0 = ((-1) ** m * F[m - 1], (-1) ** (m + 1) * F[m - 2])
        assert r0[0] * A_ + r0[1] * B_ == 1
        z = (1, 0)                                   # a completion vector off the line
        vals = {t: (r0[0] + t * B_) * z[0] + (r0[1] - t * A_) * z[1] for t in range(-3, 4)}
        assert len(set(vals.values())) == len(vals)  # beta_t(z) determines t
        ok("A5 retraction family is rigid on a completion vector")

    # --- Carbon Theorem 1: the wild part of the radical is O(sqrt h) --------
    worst = 0.0
    for (a_, b_, c_) in primitive_triples(400):
        f = factorint(a_ * b_ * c_)
        wild = [p for p, e in f.items() if e % p == 0]
        if wild:
            lw = sum(log(p) for p in wild)
            assert sum(p * log(p) for p in wild) <= 3 * log(c_) + 1e-9
            bound = sqrt(6 * log(4) * log(c_))
            assert lw <= bound
            worst = max(worst, lw / bound)
        ok("A6 log R^wild <= sqrt(6 log4 h)")
    # the Chebyshev input theta(x) < x log 4
    th = 0.0
    for p in primerange(2, 20000):
        th += log(p)
        assert th < p * log(4)
    ok("A6 theta(x) < x log 4 for x < 20000")
    COUNTS["A6 worst ratio logRwild/bound (float)"] = round(worst, 4)

    # --- Carbon Theorem 6C: Q_{wedge^2} is the subobject F_1 ---------------
    r, s_, k = sp.symbols("r s kappa")
    U = sp.Matrix([[1, r, k], [0, 1, s_], [0, 0, 1]])
    basis2 = [(0, 1), (0, 2), (1, 2)]

    def wedge2(M_):
        return sp.Matrix(3, 3, lambda i, j: M_[basis2[i][0], basis2[j][0]] * M_[basis2[i][1], basis2[j][1]]
                         - M_[basis2[i][0], basis2[j][1]] * M_[basis2[i][1], basis2[j][0]])

    W2 = wedge2(U)
    assert sp.simplify(W2 - sp.Matrix([[1, s_, r * s_ - k], [0, 1, r], [0, 0, 1]])) == sp.zeros(3, 3)
    Qmat = W2[1:, 1:]                          # action on wedge^2 V / (e1 ^ e2)
    assert Qmat == U[:2, :2]                   # identical to the action on F_1 = <e1, e2>
    assert s_ not in Qmat.free_symbols and k not in Qmat.free_symbols
    # the top quotient V/F_2 = <e2, e3> keeps s and loses r, kappa
    assert U[1:, 1:] == sp.Matrix([[1, s_], [0, 1]])
    # group law and the triple curvature: kappa_tot = sum kappa_i - r1 s1 - r1 s2 - r2 s2
    r1, r2, s1, s2, k1, k2, k3 = sp.symbols("r1 r2 s1 s2 k1 k2 k3")
    mk = lambda rr, ss, kk: sp.Matrix([[1, rr, kk], [0, 1, ss], [0, 0, 1]])
    Hm = mk(-r1 - r2, -s1 - s2, k3) * mk(r2, s2, k2) * mk(r1, s1, k1)
    assert sp.expand(Hm[0, 2] - (k1 + k2 + k3 - r1 * s1 - r1 * s2 - r2 * s2)) == 0
    assert Hm[0, 1] == 0 and Hm[1, 2] == 0
    ok("A7 Q_wedge2 = F_1 (keeps r, drops s and kappa); V/F_2 keeps s")


# ---------------------------------------------------------------------------
# Block B.  Budget identity and the closure of geometric comparisons
# ---------------------------------------------------------------------------
def exp_budget_direct(a, c, R, Ay, By, w, d):
    """exp(w * Bud) for u: J^{(x)w} -> y^*O(d) given by the rational section A/B of O(d-w).

    u(j^w) = R^w (A_y/B_y) t^d ; target lattice Z t^d with ||t^d|| = c^{-d}.
    """
    val = Fraction(R ** w * Ay, By)
    finite = Fraction(abs(val.denominator))                       # prod_p max(1, |val|_p)
    real = Fraction(abs(Ay) * c ** max(w - d, 0), abs(By) * c ** max(d - w, 0))
    real = max(real, Fraction(1))
    deg = Fraction(c) ** d
    return deg * finite * real


def block_B():
    # degree identity for a map of metrized lines: deg J = deg L + sum_v log||u||_v
    # (exponentiated, with J = Z j, ||j|| = nj ; L = Z l, ||l|| = nl ; u(j) = m l)
    import random
    rng = random.Random(20261209)
    for _ in range(2000):
        nj = Fraction(rng.randint(1, 999), rng.randint(1, 999))
        nl = Fraction(rng.randint(1, 999), rng.randint(1, 999))
        m = Fraction(rng.randint(1, 9999), rng.randint(1, 9999))
        finite = Fraction(m.denominator, m.numerator)             # prod_p |m|_p
        real = m * nl / nj
        assert (1 / nj) == (1 / nl) * finite * real               # exp(deg J) = exp(deg L) prod ||u||_v
        # budget identity: exp(deg L) * prod max(1,||u||_v) = exp(deg J) * prod max(1, 1/||u||_v)
        plus = Fraction(m.denominator) * max(real, 1)
        minus = Fraction(m.numerator) * max(1 / real, 1)
        assert (1 / nl) * plus == (1 / nj) * minus
        ok("B1 budget identity on random metrized lines")

    triples = list(primitive_triples(60))
    triples += [balanced(p, n) for p in (3, 5, 7, 11, 13) for n in range(1, 7)]
    triples += [y_N(N) for N in range(2, 130, 2)]
    for (a, b, c) in triples:
        R = rad(a * b * c)
        f = factorint(a * b * c)
        cusp = {p: (0 if a % p == 0 else (1 if b % p == 0 else 2)) for p in f}
        # (i) the residue comparison J_y -> y^*Omega^1 : B = X Z (Z - X), w = 1, d = -2
        e = exp_budget_direct(a, c, R, 1, a * b * c, 1, -2)
        assert e == Fraction(c, R)
        ok("B2 phi_res has budget exactly Delta(y)")
        # (ii) cusp-supported monomials X^-m0 (Z-X)^-m1 Z^-minf on J^{(x)w}
        for w in (1, 2, 3, 4):
            for m0 in range(0, 5):
                for m1 in range(0, 5):
                    for mi in range(0, 5):
                        mm = (m0, m1, mi)
                        d = w - sum(mm)
                        e = exp_budget_direct(a, c, R, 1, a ** m0 * b ** m1 * c ** mi, w, d)
                        waste = math.prod(p ** max(0, w - mm[cusp[p]] * f[p]) for p in f)
                        assert e == Fraction(c, R) ** w * waste
                        if min(mm) >= w:
                            assert waste == 1
                        ok("B2 cusp monomial budget = w*Delta + sum (w - m v_p)^+ log p")
        # (iii) Carbon's u_can (w = 3, m = (1,1,1), d = 0)
        e = exp_budget_direct(a, c, R, 1, a * b * c, 3, 0)
        T3 = math.prod(p ** max(0, f[p] - 3) for p in f)
        assert e == Fraction(T3 * c * c, a * b)                    # Carbon's formula
        assert e == Fraction(c, R) ** 3 * math.prod(p ** max(0, 3 - f[p]) for p in f)
        ok("B2 u_can cost: Carbon's formula = 3*Delta + sum (3 - v_p)^+ log p")
        # (iv) Astra Theorem 2 (d = 0) for a few moving poles
        for (r_, s_) in ((7, -1), (1, 1), (2, 3), (5, -2)):
            By = r_ * a + s_ * c
            if By:
                e = exp_budget_direct(a, c, R, 1, By, 1, 0)
                assert e == Fraction(max(abs(By), c), gcd(abs(By), R))
                ok("B2 Astra Theorem 2 exact cost (d = 0)")


# ---------------------------------------------------------------------------
# Block C.  Frey curves, Kodaira-Spencer, Faltings heights
# ---------------------------------------------------------------------------
def w_invariants(a1, a2, a3, a4, a6):
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return c4, c6, disc


def frey(a, b, c):
    """(A, B, C) with A + B = C, {|A|,|B|,|C|} = {a,b,c}, A = -1 mod 4, 16 | B; None if 16 does not divide abc."""
    cands = [(a, b, c), (b, a, c), (-a, c, b), (c, -a, b), (-b, c, a), (c, -b, a),
             (-c, a, -b), (a, -c, -b), (-c, b, -a), (b, -c, -a), (-a, -b, -c), (-b, -a, -c)]
    good = [(A, B, C) for (A, B, C) in cands if A + B == C and B % 16 == 0 and A % 4 == 3]
    return good[0] if good else None


def frey_minimal(A, B):
    return (1, (B - A - 1) // 4, 0, -(A * B) // 16, 0)


def frey_conductor(A, B):
    C = A + B
    dmin = (A * B * C) ** 2 // 256
    return math.prod(factorint(dmin).keys()) if dmin > 1 else 1, dmin


def agm(x, y):
    for _ in range(80):
        if abs(x - y) <= 1e-16 * abs(x):
            break
        x, y = (x + y) / 2, sqrt(x * y)
    return x


def frey_log_area(a, b, c):
    """log of the covolume of the period lattice of dx/y on y^2 = x(x-A)(x+B); = -2 h_F for the Neron model."""
    return log(4 * pi * pi) - log(c) - log(agm(1.0, sqrt(a / c))) - log(agm(1.0, sqrt(b / c)))


def block_C():
    A, B, X, Y = sp.symbols("A B X Y")
    c4, c6, disc = w_invariants(0, B - A, 0, -A * B, 0)
    assert sp.expand(c4 - 16 * (A * A + A * B + B * B)) == 0
    assert sp.expand(disc - 16 * A * A * B * B * (A + B) ** 2) == 0
    # x = 4X, y = 8Y + 4X gives Y^2 + XY = X^3 + ((B-A-1)/4) X^2 - (AB/16) X
    lhs = (8 * Y + 4 * X) ** 2 - (4 * X) * (4 * X - A) * (4 * X + B)
    rhs = 64 * (Y ** 2 + X * Y - X ** 3 - sp.Rational(1, 4) * (B - A - 1) * X ** 2 + sp.Rational(1, 16) * A * B * X)
    assert sp.expand(lhs - rhs) == 0
    c4m, c6m, discm = w_invariants(1, (B - A - 1) / 4, 0, -A * B / 16, 0)
    assert sp.expand(c4m - (A * A + A * B + B * B)) == 0
    assert sp.expand(discm - A * A * B * B * (A + B) ** 2 / 256) == 0
    assert sp.expand(c4m ** 3 - c6m ** 2 - 1728 * discm) == 0
    ok("C1 Frey model: c4 = A^2+AB+B^2, Delta_min = (ABC)^2/2^8")

    # semistability and conductor on all admissible triples with c <= 300
    n = 0
    for (a, b, c) in primitive_triples(300):
        fr = frey(a, b, c)
        if fr is None:
            assert (a * b * c) % 16 != 0
            continue
        A_, B_, C_ = fr
        mm = frey_minimal(A_, B_)
        c4_, c6_, d_ = w_invariants(*mm)
        assert d_ == (A_ * B_ * C_) ** 2 // 256 and d_ != 0
        assert gcd(c4_, d_) == 1                                    # semistable everywhere
        N_, _ = frey_conductor(A_, B_)
        R = rad(a * b * c)
        assert N_ == (R if vp(a * b * c, 2) >= 5 else R // 2)
        for p, e in factorint(d_).items():
            assert e == 2 * vp(a * b * c, p) - (8 if p == 2 else 0)  # Kodaira type I_e
        n += 1
        ok("C2 Frey curve semistable, N = rad(abc) or rad(abc)/2, fibres I_{2 v_p}")
    assert n > 1000

    # Kodaira-Spencer on the Legendre family: Picard-Fuchs and Abel's formula
    lam = sp.symbols("lam")
    order = 40
    coeff = [sp.Rational(1)]
    for k in range(order):
        coeff.append(coeff[-1] * sp.Rational(2 * k + 1, 2 * k + 2) ** 2)   # ((1/2)_k / k!)^2
    Fser = sum(coeff[k] * lam ** k for k in range(order + 1))
    pf = sp.expand(lam * (1 - lam) * sp.diff(Fser, lam, 2) + (1 - 2 * lam) * sp.diff(Fser, lam) - Fser / 4)
    assert all(pf.coeff(lam, k) == 0 for k in range(order - 1))
    Wr = 1 / (lam * (1 - lam))
    assert sp.simplify(sp.diff(Wr, lam) + (1 - 2 * lam) / (lam * (1 - lam)) * Wr) == 0
    ok("C3 Picard-Fuchs and Wronskian C/(lam(1-lam)): omega^2 = dlam/(lam(1-lam)) up to a constant")

    # Faltings heights on the two fixtures (floating point)
    # classical bound pi/(pi + 2 log(1/x)) <= AGM(1,x) <= 1
    for k in range(1, 4000):
        xx = math.exp(-k / 40.0)
        g_ = agm(1.0, xx)
        assert pi / (pi + 2 * log(1 / xx)) <= g_ * (1 + 1e-12) and g_ <= 1 + 1e-12
    ok("C4 AGM(1,x) in [pi/(pi+2 log(1/x)), 1] on a grid (float)")
    worst = 0.0
    fixtures = [y_N(N) for N in range(2, 2050, 2)] + [balanced(p, n) for p in (3, 5, 7, 11, 13) for n in range(1, 25)]
    fixtures += list(primitive_triples(120))
    for (a, b, c) in fixtures:
        h = log(c)
        th = -(log(agm(1.0, sqrt(a / c))) + log(agm(1.0, sqrt(b / c))))   # theta(y) >= 0
        two_hF = -frey_log_area(a, b, c)
        assert abs(two_hF - (h - log(4 * pi * pi) - th)) < 1e-9
        assert -1e-12 <= th <= 2 * log(1 + h / pi) + 1e-12
        worst = max(worst, th / (2 * log(1 + h / pi)))
        ok("C4 0 <= theta(y) <= 2 log(1 + h/pi) (float)")
    COUNTS["C4 worst theta/(2 log(1+h/pi)) (float)"] = round(worst, 4)

    # the elementary divisor bound behind the Tamagawa clause of the released sharp Szpiro statement
    for k in (1, 2, 3, 4):
        for n_ in range(1, 20001):
            assert sp.divisor_count(n_) ** k <= (2 * k) ** (k * 2 ** k) * n_
        ok("C5 d(n) <= (2k)^(2^k) n^(1/k) for n <= 20000")


# ---------------------------------------------------------------------------
# Block D.  Modular symbols for Gamma_0(N)
# ---------------------------------------------------------------------------
def egcd(a, b):
    """(g, x, y) with x a + y b = g = gcd(a, b) >= 0."""
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    if a < 0:
        a, x0, y0 = -a, -x0, -y0
    return a, x0, y0


def psi(N):
    r = N
    for p in factorint(N):
        r = r // p * (p + 1)
    return r


def genus_X0(N):
    nu2 = sum(1 for x in range(N) if (x * x + 1) % N == 0)
    nu3 = sum(1 for x in range(N) if (x * x + x + 1) % N == 0)
    cusps = sum(sp.totient(gcd(d, N // d)) for d in range(1, N + 1) if N % d == 0)
    g12 = 12 + psi(N) - 3 * nu2 - 4 * nu3 - 6 * cusps
    assert g12 % 12 == 0
    return g12 // 12, int(cusps)


class ModSym:
    """Integral modular symbols H_1(X_0(N), cusps; Z) and H_1(X_0(N); Z) via Manin symbols.

    Manin symbol (c:d) = {g(0), g(oo)} for g in SL_2(Z) with bottom row (c, d).
    Relations x + xS = 0, x + xT + xT^2 = 0 with (c:d)S = (d:-c), (c:d)T = (c+d:-c).
    The quotient is taken modulo torsion by integral elimination with unit pivots.
    """

    def __init__(self, N):
        self.N = N
        self._ncache = {}
        self._stab = {}
        pts = set()
        for g in range(1, N + 1):
            if N % g:
                continue
            for d in range(N):
                if gcd(gcd(g, d), N) == 1:
                    pts.add(self.norm(g, d))
        self.pts = sorted(pts)
        self.idx = {p: i for i, p in enumerate(self.pts)}
        assert len(self.pts) == psi(N)
        self._relations()
        self._boundary()
        self._mscache = {}

    # -- P^1(Z/N) ----------------------------------------------------------
    def norm(self, c, d):
        N = self.N
        c %= N
        d %= N
        key = (c, d)
        r = self._ncache.get(key)
        if r is not None:
            return r
        if c == 0:
            r = (0, 1)
        else:
            g = gcd(c, N)
            M = N // g
            u = pow(c // g, -1, M) if M > 1 else 1
            while gcd(u, N) != 1:
                u += M
            d1 = (u * d) % N
            if gcd(g, M) == 1:
                k = ((1 - d1) * pow(M, -1, g)) % g if g > 1 else 0
                d2 = (d1 + M * k) % N
            else:
                st = self._stab.get(g)
                if st is None:
                    st = [t for t in range(1, N + 1) if gcd(t, N) == 1 and (t - 1) % M == 0]
                    self._stab[g] = st
                d2 = min((t * d1) % N for t in st)
            r = (g, d2)
        self._ncache[key] = r
        return r

    def lift(self, i):
        """SL_2(Z) matrix (a, b, c, d) whose bottom row reduces to the i-th Manin symbol."""
        c, d = self.pts[i]
        if c == 0:
            return (1, 0, 0, 1)
        while gcd(c, d) != 1:
            d += self.N
        g, x, y = egcd(d, c)          # x d + y c = 1
        return (x, -y, c, d)

    # -- relations ---------------------------------------------------------
    def _relations(self):
        n = len(self.pts)
        gen_of = [None] * n
        self.gen_sym = []
        for i, (c, d) in enumerate(self.pts):
            if gen_of[i] is not None:
                continue
            j = self.idx[self.norm(d, -c)]
            if j == i:
                gen_of[i] = (0, None)
            else:
                gen_of[i] = (1, len(self.gen_sym))
                gen_of[j] = (-1, len(self.gen_sym))
                self.gen_sym.append(i)
        rels = []
        seen = [False] * n
        for i, (c, d) in enumerate(self.pts):
            if seen[i]:
                continue
            j = self.idx[self.norm(c + d, -c)]
            c2, d2 = self.pts[j]
            k = self.idx[self.norm(c2 + d2, -c2)]
            seen[i] = seen[j] = seen[k] = True
            rel = {}
            for t in ({i} if i == j else (i, j, k)):
                sgn, g = gen_of[t]
                if sgn:
                    rel[g] = rel.get(g, 0) + sgn
            rel = {g: a for g, a in rel.items() if a}
            if rel:
                rels.append(rel)
        expr = {}
        users = {}
        self.newdef = {}
        ngen = [len(self.gen_sym)]

        def reduce(rel):
            out = {}
            for g, a in rel.items():
                e = expr.get(g)
                if e is None:
                    out[g] = out.get(g, 0) + a
                else:
                    for h, b in e.items():
                        out[h] = out.get(h, 0) + a * b
            return {g: a for g, a in out.items() if a}

        def eliminate(g, e):
            expr[g] = e
            for h in e:
                users.setdefault(h, set()).add(g)
            for u in users.pop(g, ()):
                eu = expr[u]
                a = eu.pop(g)
                for h, b in e.items():
                    v = eu.get(h, 0) + a * b
                    if v:
                        eu[h] = v
                        users.setdefault(h, set()).add(u)
                    elif h in eu:
                        del eu[h]
                        users[h].discard(u)

        rels.sort(key=len)
        for rel in rels:
            while True:
                r = reduce(rel)
                if not r:
                    break
                cg = 0
                for a in r.values():
                    cg = gcd(cg, a)
                if cg > 1:
                    r = {g: a // cg for g, a in r.items()}
                units = [g for g, a in r.items() if abs(a) == 1]
                if units:
                    g = min(units, key=lambda t: len(users.get(t, ())))
                    a = r[g]
                    eliminate(g, {h: -a * b for h, b in r.items() if h != g})
                    break
                items = sorted(r.items(), key=lambda t: abs(t[1]))
                (gi, ai), (gj, aj) = items[0], items[1]
                q = aj // ai
                gp = ngen[0]
                ngen[0] += 1
                self.newdef[gp] = (gi, q, gj)                 # gp = gi + q gj
                eliminate(gi, {gp: 1, gj: -q})
                rel = r
        free = [g for g in range(ngen[0]) if g not in expr]
        self.free = free
        self.fidx = {g: t for t, g in enumerate(free)}
        self.expr = expr
        self.gen_of = gen_of
        self.rank = len(free)

    def symvec(self, i):
        sgn, g = self.gen_of[i]
        if not sgn:
            return {}
        e = self.expr.get(g)
        if e is None:
            return {g: sgn}
        return {h: sgn * b for h, b in e.items()}

    # -- cusps and the boundary map -----------------------------------------
    def cusp(self, p, q):
        if q == 0:
            p, q = 1, 0
        else:
            g = gcd(p, q)
            p //= g
            q //= g
            if q < 0:
                p, q = -p, -q
        key = (p, q)
        r = self._ccache.get(key)
        if r is not None:
            return r
        N = self.N
        s1 = pow(p, -1, q) if q > 1 else 1
        for t, (p2, q2, s2) in enumerate(self._creps):
            if (s1 * q2 - s2 * q) % gcd(q * q2, N) == 0:
                self._ccache[key] = t
                return t
        self._creps.append((p, q, s1))
        self._ccache[key] = len(self._creps) - 1
        return len(self._creps) - 1

    def _gen_boundary(self, g):
        if g in self.newdef:
            gi, q, gj = self.newdef[g]
            out = dict(self._gen_boundary(gi))
            for cc, v in self._gen_boundary(gj).items():
                out[cc] = out.get(cc, 0) + q * v
            return {cc: v for cc, v in out.items() if v}
        a, b, c, d = self.lift(self.gen_sym[g])
        hi, lo = self.cusp(a, c), self.cusp(b, d)
        return {} if hi == lo else {hi: 1, lo: -1}

    def _boundary(self):
        self._ccache = {}
        self._creps = []
        bd = {g: self._gen_boundary(g) for g in self.free}
        g_, ncusps = genus_X0(self.N)
        # make sure every cusp class has been met (all symbols, not only free generators)
        for i in range(len(self.pts)):
            a, b, c, d = self.lift(i)
            self.cusp(a, c)
            self.cusp(b, d)
        assert len(self._creps) == ncusps, (len(self._creps), ncusps)
        self.genus = g_
        self.ncusps = ncusps
        assert self.rank == 2 * g_ + ncusps - 1, (self.rank, g_, ncusps)
        # spanning tree on the cusps made of free generators with boundary [x] - [y]
        parent = list(range(ncusps))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        tree = []
        adj = {t: [] for t in range(ncusps)}
        for g in self.free:
            b_ = bd[g]
            if len(b_) == 2 and sorted(b_.values()) == [-1, 1]:
                (x, vx), (y, vy) = b_.items()
                if find(x) != find(y):
                    parent[find(x)] = find(y)
                    tree.append(g)
                    hi = x if vx == 1 else y
                    lo = y if vx == 1 else x
                    adj[hi].append((lo, g, 1))        # d g = [hi] - [lo]
                    adj[lo].append((hi, g, -1))
        assert len(tree) == ncusps - 1
        self.tree = set(tree)
        order, par = [0], {0: None}
        for x in order:
            for (y, g, sgn) in adj[x]:
                if y not in par:
                    par[y] = (x, g, -sgn)             # sign * d g = [y] - [x]
                    order.append(y)
        self._order, self._par = order, par
        self.hgens = [g for g in self.free if g not in self.tree]
        self.hidx = {g: t for t, g in enumerate(self.hgens)}
        assert len(self.hgens) == 2 * g_
        self.treecomb = {}
        for g in self.hgens:
            D = dict(bd[g])
            comb = {}
            for x in reversed(self._order[1:]):
                wgt = D.get(x, 0)
                if wgt:
                    px, e, sgn = self._par[x]
                    comb[e] = comb.get(e, 0) + wgt * sgn
                    D[px] = D.get(px, 0) + wgt
                    D[x] = 0
            assert not any(D.values())
            self.treecomb[g] = comb
        self.bd = bd

    # -- modular symbols {alpha, beta} --------------------------------------
    def _zero_to(self, p, q):
        """{0, p/q} as a sparse vector over the free generators."""
        if q != 0:
            g = gcd(p, q)
            p //= g
            q //= g
            if q < 0:
                p, q = -p, -q
        else:
            p = 1
        key = (p, q)
        r = self._mscache.get(key)
        if r is not None:
            return r
        P, Qc = [0, 1], [1, 0]
        a, b = p, q
        while b:
            t = a // b
            P.append(t * P[-1] + P[-2])
            Qc.append(t * Qc[-1] + Qc[-2])
            a, b = b, a - t * b
        out = {}
        for j in range(1, len(P)):
            k = j - 2
            sgn = 1 if (k - 1) % 2 == 0 else -1
            i = self.idx[self.norm(sgn * Qc[j], Qc[j - 1])]
            for h, v in self.symvec(i).items():
                out[h] = out.get(h, 0) + v
        out = {h: v for h, v in out.items() if v}
        self._mscache[key] = out
        return out

    def ms(self, p1, q1, p2, q2, out=None, coef=1):
        """coef * {p1/q1, p2/q2} added into out."""
        if out is None:
            out = {}
        for h, v in self._zero_to(p2, q2).items():
            out[h] = out.get(h, 0) + coef * v
        for h, v in self._zero_to(p1, q1).items():
            out[h] = out.get(h, 0) - coef * v
        return out

    def _on_gen(self, g, f, memo):
        r = memo.get(g)
        if r is not None:
            return r
        if g in self.newdef:
            gi, q, gj = self.newdef[g]
            out = dict(self._on_gen(gi, f, memo))
            for h, v in self._on_gen(gj, f, memo).items():
                out[h] = out.get(h, 0) + q * v
        else:
            out = f(self.lift(self.gen_sym[g]))
        out = {h: v for h, v in out.items() if v}
        memo[g] = out
        return out

    def operator(self, f):
        """Matrix on H = H_1(X_0(N); Z) (basis hgens) of the operator given on {b/d, a/c} by f."""
        memo = {}
        cols = []
        for g in self.hgens:
            v = dict(self._on_gen(g, f, memo))
            for e, t in self.treecomb[g].items():
                for h, x in self._on_gen(e, f, memo).items():
                    v[h] = v.get(h, 0) - t * x
            col = {}
            for h, x in v.items():
                if x and h in self.hidx:
                    col[self.hidx[h]] = x
            cols.append(col)
        return cols

    def hecke(self, l):
        assert self.N % l != 0

        def f(m):
            a, b, c, d = m
            out = {}
            self.ms(l * b, d, l * a, c, out)
            for r in range(l):
                self.ms(b + r * d, l * d, a + r * c, l * c, out)
            return out

        return self.operator(f)

    def hecke_bad(self, p):
        assert self.N % p == 0

        def f(m):
            a, b, c, d = m
            out = {}
            for r in range(p):
                self.ms(b + r * d, p * d, a + r * c, p * c, out)
            return out

        return self.operator(f)

    def atkin_lehner(self, Qp):
        N = self.N
        M = N // Qp
        assert gcd(Qp, M) == 1
        g, x, y = egcd(Qp, M)          # x Qp + y M = 1 ; W = [[Qp x, -y], [N, Qp]], det = Qp
        W = (Qp * x, -y, N, Qp)
        assert W[0] * W[3] - W[1] * W[2] == Qp

        def f(m):
            a, b, c, d = m
            return self.ms(W[0] * b + W[1] * d, W[2] * b + W[3] * d, W[0] * a + W[1] * c, W[2] * a + W[3] * c)

        return self.operator(f)


# -- sparse linear algebra ---------------------------------------------------
PRIME = 2 ** 127 - 1


def mat_vec(cols, v):
    out = {}
    for j, x in v.items():
        if x:
            for i, a in cols[j].items():
                out[i] = out.get(i, 0) + a * x
    return {i: x for i, x in out.items() if x}


def transpose(cols, n):
    rows = [dict() for _ in range(n)]
    for j, col in enumerate(cols):
        for i, a in col.items():
            rows[i][j] = a
    return rows


def vec_comb(vs, cs):
    out = {}
    for v, c in zip(vs, cs):
        if c:
            for i, x in v.items():
                out[i] = out.get(i, 0) + c * x
    return {i: x for i, x in out.items() if x}


def independent_subset(vectors, want=None, P=PRIME):
    """Indices of vectors independent modulo P (hence over Q), scanning in order; stops at `want`."""
    basis = {}
    chosen = []
    for t, v in enumerate(vectors):
        w = {k: x % P for k, x in v.items() if x % P}
        while w:
            piv = min(w)
            b = basis.get(piv)
            if b is None:
                inv = pow(w[piv], -1, P)
                basis[piv] = {k: (x * inv) % P for k, x in w.items()}
                chosen.append(t)
                break
            f = w[piv]
            for k, x in b.items():
                yv = (w.get(k, 0) - f * x) % P
                if yv:
                    w[k] = yv
                else:
                    w.pop(k, None)
        if want is not None and len(chosen) == want:
            break
    return chosen


def ratrec(a, P=PRIME):
    a %= P
    bound = math.isqrt(P // 2)
    r0, r1, s0, s1 = P, a, 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        s0, s1 = s1, s0 - q * s1
    if s1 == 0 or abs(s1) > bound:
        raise ArithmeticError("rational reconstruction failed")
    return Fraction(r1, s1)


def null_combinations(vectors, P=PRIME):
    """All x (rational) with sum x_t vectors[t] = 0.  Returns (rank mod P, list of exact null vectors).

    The rank modulo P bounds the rational rank from below, so the nullity is bounded from above;
    every returned null vector is verified exactly, which bounds it from below.
    """
    basis = {}
    nulls = []
    for t, v in enumerate(vectors):
        w = {k: x % P for k, x in v.items() if x % P}
        comb = {t: 1}
        while w:
            piv = min(w)
            b = basis.get(piv)
            if b is None:
                inv = pow(w[piv], -1, P)
                basis[piv] = ({k: (x * inv) % P for k, x in w.items()},
                              {k: (x * inv) % P for k, x in comb.items()})
                break
            f = w[piv]
            bw, bc = b
            for k, x in bw.items():
                yv = (w.get(k, 0) - f * x) % P
                if yv:
                    w[k] = yv
                else:
                    w.pop(k, None)
            for k, x in bc.items():
                yv = (comb.get(k, 0) - f * x) % P
                if yv:
                    comb[k] = yv
                else:
                    comb.pop(k, None)
        else:
            nulls.append(comb)
    rank = len(basis)
    # reduce the null vectors among themselves, then lift to Q
    red = []
    for comb in nulls:
        comb = dict(comb)
        for (piv, other) in red:
            f = comb.get(piv, 0)
            if f:
                for k, x in other.items():
                    yv = (comb.get(k, 0) - f * x) % P
                    if yv:
                        comb[k] = yv
                    else:
                        comb.pop(k, None)
        piv = max(comb)
        inv = pow(comb[piv], -1, P)
        comb = {k: (x * inv) % P for k, x in comb.items()}
        new_red = []
        for (p2, other) in red:
            f = other.get(piv, 0)
            if f:
                other = dict(other)
                for k, x in comb.items():
                    yv = (other.get(k, 0) - f * x) % P
                    if yv:
                        other[k] = yv
                    else:
                        other.pop(k, None)
            new_red.append((p2, other))
        red = new_red + [(piv, comb)]
    exact = []
    for (_, comb) in red:
        xs = {k: ratrec(x, P) for k, x in comb.items()}
        den = 1
        for x in xs.values():
            den = den * x.denominator // gcd(den, x.denominator)
        xi = {k: int(x * den) for k, x in xs.items()}
        chk = vec_comb([vectors[k] for k in xi], list(xi.values()))
        if chk:
            raise ArithmeticError("null vector failed exact verification")
        exact.append(xi)
    return rank, exact


def content(v):
    g = 0
    for x in v.values():
        g = gcd(g, x)
    return g


def saturate2(v1, v2):
    """Saturate the rank-two lattice Z v1 + Z v2 in Z^n.  Returns (b1, b2, index)."""
    g = content(v1)
    v1 = {k: x // g for k, x in v1.items()}
    idx = g
    # integer functional u with u . v1 = 1
    keys = list(v1)
    coef = {keys[0]: 1}
    cur = v1[keys[0]]
    for k in keys[1:]:
        if abs(cur) == 1:
            break
        g2, x, y = egcd(cur, v1[k])
        coef = {kk: vv * x for kk, vv in coef.items()}
        coef[k] = y
        cur = g2
    sgn = 1 if cur > 0 else -1
    assert abs(cur) == 1
    t = sgn * sum(cf * v2.get(k, 0) for k, cf in coef.items())
    w = dict(v2)
    for k, x in v1.items():
        w[k] = w.get(k, 0) - t * x
    w = {k: x for k, x in w.items() if x}
    g = content(w)
    w = {k: x // g for k, x in w.items()}
    return v1, w, idx * g


def ap_weierstrass(coeffs, p):
    """a_p = p + 1 - #E~(F_p), counting points on the given (p-minimal) model; valid at bad primes too."""
    a1, a2, a3, a4, a6 = [t % p for t in coeffs]
    cnt = 1
    if p == 2:
        for x in range(2):
            for y in range(2):
                if (y * y + a1 * x * y + a3 * y - x ** 3 - a2 * x * x - a4 * x - a6) % 2 == 0:
                    cnt += 1
        return p + 1 - cnt
    sq = [0] * p
    for t in range(1, p):
        sq[t * t % p] = 1
    for x in range(p):
        # (2y + a1 x + a3)^2 = 4x^3 + b2 x^2 + 2 b4 x + b6
        rhs = (4 * x ** 3 + (a1 * a1 + 4 * a2) * x * x + 2 * (2 * a4 + a1 * a3) * x + a3 * a3 + 4 * a6) % p
        cnt += 1 if rhs == 0 else (2 if sq[rhs] else 0)
    return p + 1 - cnt


_MS = {}


def modsym(N):
    if N not in _MS:
        _MS[N] = ModSym(N)
    return _MS[N]


def eigen_data(N, coeffs, extra_primes=3):
    """Exact data of the newform of level N attached to the curve with the given minimal model.

    Returns dict with: degree (modular degree), B (saturated basis of H[I_f]), dims, primes used.
    Rigorous given Manin's presentation: the eigenspace dimension is certified to be exactly two.
    """
    MS = modsym(N)
    n = 2 * MS.genus
    fac = factorint(N)
    assert all(e == 1 for e in fac.values()), "squarefree levels only"
    ALs = []
    signs = []
    for q in fac:
        aq = ap_weierstrass(coeffs, q)
        assert aq in (1, -1)
        ALs.append(MS.atkin_lehner(q))
        signs.append(-aq)
    ident = [{j: 1} for j in range(n)]
    for cols in ALs:                               # W_q is an involution of H
        for j in range(0, n, max(1, n // 7)):
            assert mat_vec(cols, mat_vec(cols, ident[j])) == ident[j]
    for i1 in range(len(ALs)):                     # and the W_q commute
        for i2 in range(i1):
            for j in range(0, n, max(1, n // 5)):
                assert mat_vec(ALs[i1], mat_vec(ALs[i2], ident[j])) == mat_vec(ALs[i2], mat_vec(ALs[i1], ident[j]))

    def project(cols_list, v):
        # v -> prod_q (1 + w_q W_q) v ; the product is 2^omega times the projector onto the w-eigenspace
        for cols, eps in zip(cols_list, signs):
            w = {k: eps * x for k, x in mat_vec(cols, v).items()}
            for k, x in v.items():
                w[k] = w.get(k, 0) + x
            v = {k: x for k, x in w.items() if x}
        return v

    out = {}
    for side in ("right", "left"):
        ops = ALs if side == "right" else [transpose(c, n) for c in ALs]
        images = []
        trace = 0
        for j in range(n):
            w = project(ops, ident[j])
            trace += w.get(j, 0)
            images.append(w)
        dimV, rem = divmod(trace, 2 ** len(fac))
        assert rem == 0
        sel = independent_subset(images, want=dimV)
        assert len(sel) == dimV                     # exact: trace of the projector = its rank
        U = [images[t] for t in sel]
        used = []
        stacked = [dict() for _ in U]
        l = 2
        null = None
        while True:
            l = sp.nextprime(l) if used or l != 2 else 2
            if N % l == 0 or l == 2:
                l = sp.nextprime(l)
                while N % l == 0:
                    l = sp.nextprime(l)
            al = ap_weierstrass(coeffs, l)
            Tl = MS.hecke(l)
            if side == "left":
                Tl = transpose(Tl, n)
            off = len(used) * n
            for t, u in enumerate(U):
                w = mat_vec(Tl, u)
                for k, x in u.items():
                    w[k] = w.get(k, 0) - al * x
                for k, x in w.items():
                    if x:
                        stacked[t][off + k] = x
            used.append((l, al))
            rank, null = null_combinations(stacked)
            if dimV - rank == 2 and len(null) == 2:
                break
            assert dimV - rank >= 2 and len(used) < 12, "eigenspace of dimension < 2: wrong level or curve"
        vecs = [vec_comb(U, [nv.get(t, 0) for t in range(len(U))]) for nv in null]
        out[side] = (vecs, used, dimV)
    (b1, b2), usedR, dimR = out["right"]
    b1, b2, _ = saturate2(b1, b2)
    (p1, p2), usedL, dimL = out["left"]
    q1, q2, g2 = saturate2(p1, p2)

    def dot(u, v):
        return sum(x * v.get(k, 0) for k, x in u.items())

    det = abs(dot(p1, b1) * dot(p2, b2) - dot(p1, b2) * dot(p2, b1))
    msq, rem = divmod(det, g2)
    assert rem == 0 and msq > 0
    m = math.isqrt(msq)
    assert m * m == msq, "modular degree: index is not a perfect square"
    # With the saturated dual basis, Psi(H) = Z^2 and Psi(H[I_f]) = M Z^2, M = (q_i(b_j)).
    # The cokernel is (Z/m)^2, so the idempotent e_f has denominator exactly m on H.
    ent = [dot(q1, b1), dot(q1, b2), dot(q2, b1), dot(q2, b2)]
    assert abs(ent[0] * ent[3] - ent[1] * ent[2]) == m * m
    assert gcd(gcd(ent[0], ent[1]), gcd(ent[2], ent[3])) == m
    return {"degree": m, "B": (b1, b2), "dimV": dimR, "primes": usedR, "genus": MS.genus, "n": n}


def sym2_L_euler(coeffs, N, X):
    """Truncated Euler product for the primitive L(Sym^2 E, 2), squarefree N (float)."""
    val = 1.0
    for p in primerange(2, X):
        if N % p == 0:
            val /= (1 - 1.0 / (p * p))
        else:
            ap = ap_weierstrass(coeffs, p)
            val /= (1 - (ap * ap - 2 * p) / (p * p) + 1.0 / (p * p)) * (1 - 1.0 / p)
    return val


REGRESSION = [
    # (label, N, minimal model, modular degree forced by geometry)
    ("11a", 11, (0, -1, 1, -10, -20), 1),
    ("14a", 14, (1, 0, 1, 4, -6), 1),
    ("15a", 15, (1, 1, 1, -10, -10), 1),
    ("17a", 17, (1, -1, 1, -1, -14), 1),
    ("19a", 19, (0, 1, 1, -9, -15), 1),
    ("21a", 21, (1, 0, 0, -4, -1), 1),
    ("37a", 37, (0, 0, 1, -1, 0), 2),
    ("37b", 37, (0, 1, 1, -23, -50), 2),
]

FREY_TRIPLES = [
    (1, 15, 16), (1, 80, 81), (1, 48, 49), (7, 9, 16), (3, 125, 128), (5, 27, 32),
    (1, 63, 64), (32, 49, 81), (13, 243, 256), (1, 512, 513), (343, 169, 512),
    (1, 224, 225), (1, 2400, 2401), (49, 576, 625), (81, 175, 256), (1, 624, 625),
    (9, 55, 64), (25, 704, 729), (1, 143, 144), (1, 255, 256), (243, 1805, 2048),
    (1, 783, 784), (1, 575, 576),
]
DEEP_TRIPLES = [(1, 399, 400), (1, 1023, 1024), (1, 4095, 4096)]
# balanced family (p^n, 6p^n+1, 7p^n+1) with 16 | abc: p^n = 25 (level 8305), 32 (level 5790), 16 (level 10961)
BALANCED_DEEP = [(25, 151, 176), (32, 193, 225), (16, 97, 113)]


def block_D():
    rows = []
    for (label, N, coeffs, expect) in REGRESSION:
        d = eigen_data(N, coeffs)
        assert d["degree"] == expect, (label, d["degree"])
        ok("D1 regression: modular degree of %s" % label)
    triples = FREY_TRIPLES + (DEEP_TRIPLES if DEEP else []) + (BALANCED_DEEP if BAL else [])
    for (a, b, c) in BALANCED_DEEP + [(9, 55, 64)]:
        assert (a, b, c) == balanced(a, 1) and a + b == c and (a * b * c) % 16 == 0
    print("\n  Frey newforms: exact modular degrees (block D)")
    print("  %-18s %5s %4s %-16s %8s %9s %7s %7s %8s" %
          ("(a,b,c)", "N", "g", "m_f", "Delta", "lm-2lN", "theta", "L-est", "ratio"))
    for (a, b, c) in triples:
        a, b = min(a, b), max(a, b)
        A, B, C = frey(a, b, c)
        coeffs = frey_minimal(A, B)
        N, dmin = frey_conductor(A, B)
        t1 = time.time()
        d = eigen_data(N, coeffs)
        m = d["degree"]
        R = rad(a * b * c)
        Delta = log(c / R)
        th = -(log(agm(1.0, sqrt(a / c))) + log(agm(1.0, sqrt(b / c))))
        area = math.exp(frey_log_area(a, b, c))
        lam = 2 * pi * m * area / N                 # = L(Sym^2 f, 2) * Area(E)/Area(E_opt)
        Lest = sym2_L_euler(coeffs, N, 3000)
        rows.append(((a, b, c), N, d["genus"], m, Delta, log(m) - 2 * log(N), th, Lest, lam / Lest, dmin, d))
        print("  %-18s %5d %4d %-16s %8.3f %9.3f %7.3f %7.3f %8.3f   [%.1fs]" %
              (str((a, b, c)), N, d["genus"], sp.factorint(m) if m > 1 else 1, Delta,
               log(m) - 2 * log(N), th, Lest, lam / Lest, time.time() - t1))
        ok("D2 Frey newform: eigenspace of rank exactly 2, modular degree a perfect-square index")
    return rows


def block_E(rows):
    # (i) bridge identity (floating point, L(Sym^2 f, 2) from a truncated Euler product):
    #       Delta(y) = log m_f - 2 log N + log(8 pi^3) - log L(Sym^2 f, 2) + theta(y) - log kappa - log(R/N),
    #     kappa = Area(E_y)/Area(E_opt) a rational of small height, R/N in {1, 2}.
    cands = [Fraction(n_, d_) for n_ in (1, 2, 3, 4, 6, 8, 9, 12, 16, 32) for d_ in (1, 2, 3, 4, 6, 8, 9, 12, 16, 32)]
    print("\n  Bridge identity (block E): residual of Delta(y) against the right-hand side")
    for (tr, N, g, m, Delta, lm, th, Lest, ratio, dmin, d) in rows:
        kappa = min(cands, key=lambda q: abs(log(ratio) - log(float(q))))
        assert abs(log(ratio) - log(float(kappa))) < 0.04, (tr, ratio)
        R = rad(tr[0] * tr[1] * tr[2])
        assert R % N == 0 and R // N in (1, 2)
        rhs = log(m) - 2 * log(N) + log(8 * pi ** 3) - log(Lest) + th - log(float(kappa)) - log(R // N)
        print("   %-18s kappa = %-5s residual = %+.4f" % (str(tr), kappa, Delta - rhs))
        assert abs(Delta - rhs) < 0.04, (tr, Delta, rhs)
        ok("E1 bridge identity for Delta(y) holds to 0.04 (float; exact m_f, Euler product to 3000)")
        # saturated comparison u_sat (generator to generator): finite norms 1, real norm
        #   4 pi^2 (N/R) e^theta m_f / kappa.  If it is >= 1 the budget of u_sat is exactly Delta(y).
        real_norm = 4 * pi ** 2 * N / R * math.exp(th) * m / float(kappa)
        assert real_norm >= 1, (tr, real_norm)
        ok("E1 saturated Frey-Hecke comparison has real norm >= 1, so its budget is exactly Delta(y) (float)")
    # (i') anchor with no fitted parameter.  The Frey curve of (7, 9, 16) is the curve 21a1 = [1,0,0,-4,-1]
    #      (same c4, c6, discriminant), X_0(21) has genus one, so E_y = E_opt, m_f = 1 and kappa = 1 exactly.
    #      Then 2 pi Area(E_y)/N must equal L(Sym^2 f, 2): this fixes the normalisation of Shimura's formula
    #      and of the AGM area formula together.
    for (tr, N, g, m, Delta, lm, th, Lest, ratio, dmin, d) in rows:
        if tr == (7, 9, 16):
            A, B, C = frey(7, 9, 16)
            assert w_invariants(*frey_minimal(A, B)) == w_invariants(1, 0, 0, -4, -1) == (193, 575, 3969)
            assert N == 21 and g == 1 and m == 1 and abs(ratio - 1) < 0.01, (N, g, m, ratio)
            ok("E1 anchor: Frey curve of (7,9,16) is 21a1 = X_0(21); 2 pi Area/N = L(Sym^2 f,2) to 1% (float)")
    # (ii) level lowering: an odd prime l >= 5 dividing ord_p(Delta_min) for some p | N divides m_f
    print("\n  Level lowering (block E): primes l >= 5 with l | ord_p(Delta_min), p | N")
    for (tr, N, g, m, Delta, lm, th, Lest, ratio, dmin, d) in rows:
        f = factorint(dmin)
        for p, e in f.items():
            for l in factorint(e):
                if l >= 5 and len(factorint(N)) >= 2:
                    # the lowered level N/p must carry cusp forms
                    if genus_X0(N // p)[0] > 0:
                        print("   %-18s N=%d  p=%d  ord_p=%d  l=%d  m_f mod l = %d" % (str(tr), N, p, e, l, m % l))
                        assert m % l == 0
                        ok("E2 level-lowering prime divides the modular degree")
    # (ii') the modular degree is an invariant of the newform: triples whose Frey curves have the same
    #       level and the same a_p for all p < 600 (far beyond the primes that cut out the rank-2
    #       eigenspace) must give the same m_f
    classes = {}
    for (tr, N, g, m, Delta, lm, th, Lest, ratio, dmin, d) in rows:
        A, B, C = frey(tr[0], tr[1], tr[2])
        co = frey_minimal(A, B)
        key = (N, tuple(ap_weierstrass(co, p) for p in primerange(2, 600) if N % p))
        classes.setdefault(key, []).append((tr, m))
    print("\n  Triples sharing one Frey newform (block E)")
    for (N, _), members in sorted(classes.items()):
        if len(members) > 1:
            assert len({m for (_, m) in members}) == 1, members
            print("   N=%d  m_f=%d  %s" % (N, members[0][1], [t for (t, _) in members]))
            ok("E5 triples with one newform (equal a_p for p < 600) have one modular degree")
    print("   %d triples, %d distinct newforms" % (len(rows), len(classes)))
    # (iii) multiplicity one: the Hecke orbit of the Frey class has rank 2 inside rank 2g
    for (tr, N, g, m, Delta, lm, th, Lest, ratio, dmin, d) in rows:
        assert d["n"] == 2 * g
        ok("E3 f-isotypic part has rank 2 of 2g; the idempotent e_f has denominator exactly m_f on H")


def hecke_discriminant(N):
    """disc of the Z-algebra generated by T_n (n <= Sturm bound) on H_1(X_0(N); Z), via the trace form on S_2."""
    MS = modsym(N)
    n = 2 * MS.genus
    g = MS.genus
    bound = psi(N) // 6 + 1
    dense = {}

    def to_dense(cols):
        M_ = [[0] * n for _ in range(n)]
        for j, col in enumerate(cols):
            for i, a in col.items():
                M_[i][j] = a
        return sp.Matrix(M_)

    Tp = {}
    for p in primerange(2, bound + 1):
        Tp[p] = to_dense(MS.hecke(p) if N % p else MS.hecke_bad(p))
    I = sp.eye(n)
    Tn = {1: I}
    for m_ in range(2, bound + 1):
        f = factorint(m_)
        if len(f) == 1:
            (p, e), = f.items()
            if e == 1:
                Tn[m_] = Tp[p]
            elif N % p == 0:
                Tn[m_] = Tn[p ** (e - 1)] * Tp[p]
            else:
                Tn[m_] = Tn[p ** (e - 1)] * Tp[p] - p * Tn[p ** (e - 2)]
        else:
            p = min(f)
            q = p ** f[p]
            Tn[m_] = Tn[q] * Tn[m_ // q]
    # Z-span of T_1..T_bound: row-reduce the flattened matrices over Z
    flat = sp.Matrix([list(Tn[m_]) for m_ in range(1, bound + 1)])
    from sympy.polys.matrices import DomainMatrix
    from sympy.polys.domains import ZZ
    from sympy.polys.matrices.normalforms import hermite_normal_form
    H = hermite_normal_form(DomainMatrix.from_Matrix(flat).convert_to(ZZ).transpose()).to_Matrix().T
    basis = [H.row(i) for i in range(H.rows) if any(H.row(i))]
    assert len(basis) == g, (len(basis), g)
    mats = [sp.Matrix(n, n, list(b)) for b in basis]
    gram = sp.Matrix(g, g, lambda i, j: (mats[i] * mats[j]).trace() / 2)
    return abs(gram.det())


def block_E2(rows):
    print("\n  Hecke discriminants on small levels (block E)")
    done = set()
    for (tr, N, g, m, Delta, lm, th, Lest, ratio, dmin, d) in rows:
        if N in done or g > 12 or g < 2:
            continue
        done.add(N)
        D = hecke_discriminant(N)
        ms_here = sorted({r[3] for r in rows if r[1] == N})
        for mm in ms_here:
            assert D % (mm * mm) == 0, (N, D, mm)
        print("   N=%d g=%d  disc(T) = %s   m_f^2 | disc(T) for m_f in %s" % (N, g, sp.factorint(D), ms_here))
        ok("E4 m_f^2 divides disc(T_N)")


def main():
    rows = None
    if "A" in BLOCKS:
        block_A()
    if "B" in BLOCKS:
        block_B()
    if "C" in BLOCKS:
        block_C()
    if "D" in BLOCKS:
        rows = block_D()
    if "E" in BLOCKS and rows is not None:
        block_E(rows)
        block_E2(rows)
    print()
    for k in sorted(COUNTS):
        print("  %-78s %s" % (k, COUNTS[k]))
    print("\nALL CHECKS PASSED (blocks %s%s%s) in %.1fs" %
          (BLOCKS, ", deep" if DEEP else "", ", balanced" if BAL else "", time.time() - T0))


if __name__ == "__main__":
    main()
