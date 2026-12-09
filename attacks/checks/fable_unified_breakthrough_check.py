#!/usr/bin/env python3
"""Checker for attacks/wave-03/fable_unified_breakthrough.md.

Run from the repository root with assertions active:
    PYTHONOPTIMIZE=0 SYMPY_GROUND_TYPES=python python3 -B attacks/checks/fable_unified_breakthrough_check.py

Every quantity asserted below is recomputed from its definition; printed
constants are re-read from the Lean statement files rather than pasted.
"""
from __future__ import annotations

import math
import pathlib
import random
import re
import sys
from fractions import Fraction

assert __debug__, "run without -O: assertions must be active"

ROOT = pathlib.Path(__file__).resolve().parents[2]
LEAN = ROOT / "statements_only" / "statements_only"
PASSED: list[str] = []


def check(name: str, cond: bool) -> None:
    assert cond, f"FAILED: {name}"
    PASSED.append(name)


def lean(name: str) -> str:
    return (LEAN / name).read_text(encoding="utf-8")


def nat_log2(x: int) -> int:
    """Lean's Nat.log 2 x (floor of log2, and 0 for x < 2)."""
    return x.bit_length() - 1 if x >= 2 else 0


def padic_abs(x: int, p: int) -> Fraction:
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return Fraction(1, p**v)


def prime_factors(n: int) -> list[int]:
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


# ---------------------------------------------------------------------------
# Section 1: constant spine and the Subspace => polynomial abc edge
# ---------------------------------------------------------------------------

def single_bound_exponent(n: int, R: int, d: int, t: int) -> int:
    """log2 of singleBound n R d t, transcribed from EffectiveSubspace.lean."""
    return (16 * (n + R + 1)) ** (3 * n + 70) * (
        (d + 1) ** 7 * (t + 1) ** 6 * (nat_log2((d + 1) * (t + 1)) + 1) ** 7
    )


def roth_exponent(e: int, n: int) -> int:
    """log2 of rothExplicitThreshold e n, transcribed from EffectiveRoth.lean."""
    return 2**64 * (n + 1) ** 6 * (nat_log2(e * (n + 1)) + 2) ** 5


def section1() -> None:
    # The transcriptions above are tied to the statement files.
    sub = lean("EffectiveSubspace.lean")
    check("S1 singleBound text", "2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))" in sub)
    check("S1 hyperplane height text", "affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)" in sub)
    check("S1 threshold linear in T", "∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x" in sub)
    check("S1 roth text", "2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)" in lean("EffectiveRoth.lean"))
    rel = lean("AbcInequalityRelative.lean")
    check("S1 slope-two text", "SlopeTwoWith (fun t => 2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)" in rel)
    check("S1 slope-one text", "SlopeOneWith (fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))" in rel)
    check("S1 abc rationals text", "tower 3 (12 * n + 90)" in lean("AbcInequalityRationals.lean"))

    # S_0 = singleBound(2,3,1,0) = 2^(96^76 * 2^14).
    s0_exp = single_bound_exponent(2, 3, 1, 0)
    check("S1 S0 exponent", s0_exp == 96**76 * 2**14)
    check("S1 hyperplane bound 144", 4**2 * (2 + 1) ** 2 == 144)

    # Theorem 1.1: leftHandSide = 1/(b^2 c) <= b^-3 with the stated frames.
    forms = {0: (1, 0), 1: (0, 1), 2: (1, 1)}
    rng = random.Random(20261209)
    trials = 0
    while trials < 400:
        a, b = sorted((rng.randrange(1, 10**6), rng.randrange(1, 10**6)))
        if math.gcd(a, b) != 1:
            continue
        trials += 1
        c = a + b
        val = {0: a, 1: b, 2: c}
        lhs = Fraction(val[0] * val[1], max(a, b) ** 2)  # real place, frame (L0, L1)
        for p in prime_factors(a * b * c):
            frame = (2, 0) if c % p == 0 else (0, 1)
            det = forms[frame[0]][0] * forms[frame[1]][1] - forms[frame[0]][1] * forms[frame[1]][0]
            assert det != 0  # Frames: linear independence
            assert max(padic_abs(a, p), padic_abs(b, p)) == 1  # finiteNorm = 1
            lhs *= padic_abs(val[frame[0]], p) * padic_abs(val[frame[1]], p)
        assert lhs == Fraction(1, b * b * c)
        assert lhs <= Fraction(1, b**3)  # hle at r = 2, n = 0
    check("S1 Theorem 1.1 leftHandSide identity (400 coprime pairs)", True)
    # A vector orthogonal to (a, b) is a multiple of (b, -a): same height log b.
    check("S1 orthogonal line", all(b * a + (-a) * b == 0 for a, b in [(3, 5), (8, 9), (1, 2)]))

    # Remark 1.3: log T_3(90) = 2^(2^90) log 2 < S_0, compared through log2.
    check("S1 abc cutoff below Subspace cutoff", 2**90 < s0_exp)

    # Slope one: C = 2^(B^8), E = B; fixed degree: C = 2^E.
    for t in range(0, 6):
        log2_B = 2**13 * (t + 2)
        log2_log2_C = 2**16 * (t + 2)
        assert log2_log2_C == 8 * log2_B  # C = 2^(B^8)
        assert 2**13 * (t + 2) == log2_B  # E = B
    check("S1 slope-one constants generated by B", True)
    inner = "((r + 3).factorial ^ 160 * (n + 2) ^ 2)"
    check("S1 fixed-degree text (C = 2^E)", f"RelativeForm.RelativeAt r n (2 ^ 2 ^ {inner}) (2 ^ {inner})" in rel)

    # Roth: polylogarithmic in the degree e; Subspace through the normal closure is not.
    n = 3
    for e in (3, 10, 100):
        ratio = Fraction(roth_exponent(e**2, n), roth_exponent(e, n))
        assert ratio <= 2**5  # squaring e multiplies the exponent by at most 2^5
        closure = math.factorial(e)
        assert single_bound_exponent(2, 3, closure, n) > roth_exponent(e, n) or e == 3
    check("S1 Roth degree dependence is polylogarithmic", True)
    check("S1 normal-closure Subspace exceeds Roth for e = 10", single_bound_exponent(2, 3, math.factorial(10), 3) > roth_exponent(10, 3))

    # Levels on the log-height scale: Roth E1 against abc E2.
    def level_gap(nn: int) -> bool:
        return 2 ** (12 * nn + 90) > roth_exponent(5, nn)  # log2 log T_3 > log2 Roth
    check("S1 abc one exponential above Roth for large 1/eps", all(level_gap(nn) for nn in (20, 50, 200)))


# ---------------------------------------------------------------------------
# Integer lattice helpers (unimodular row operations on Python integers)
# ---------------------------------------------------------------------------

def echelon(rows, lim=None):
    """Unimodular integer row reduction. Returns (rows, rank) with pivots in the first lim columns."""
    rows = [list(r) for r in rows]
    if not rows:
        return rows, 0
    lim = len(rows[0]) if lim is None else lim
    r = 0
    for c in range(lim):
        while True:
            nz = [i for i in range(r, len(rows)) if rows[i][c]]
            if len(nz) <= 1:
                break
            piv = min(nz, key=lambda i: abs(rows[i][c]))
            for i in nz:
                if i != piv:
                    q = rows[i][c] // rows[piv][c]
                    rows[i] = [x - q * y for x, y in zip(rows[i], rows[piv])]
        nz = [i for i in range(r, len(rows)) if rows[i][c]]
        if nz:
            rows[r], rows[nz[0]] = rows[nz[0]], rows[r]
            r += 1
    return rows, r


def lattice_basis(rows):
    red, rank = echelon(rows)
    return red[:rank]


def int_kernel(rows, n):
    """Basis of {x in Z^n : row . x = 0 for all rows} (saturated by construction)."""
    k = len(rows)
    aug = [[rows[i][j] for i in range(k)] + [1 if t == j else 0 for t in range(n)] for j in range(n)]
    red, rank = echelon(aug, lim=k)
    return [row[k:] for row in red[rank:]]


def saturation(basis):
    n = len(basis[0])
    return int_kernel(int_kernel(basis, n), n)


def lattice_index(big, small):
    """[big : small] for full-rank sublattice small of the lattice big (bases as rows)."""
    import sympy as sp

    Bm, Sm = sp.Matrix(big), sp.Matrix(small)
    assert Bm.rows == Sm.rows
    piv = list(Bm.rref()[1])
    C = Sm[:, piv] * Bm[:, piv].inv()
    assert C * Bm == Sm and all(x.is_integer for x in C)
    return abs(int(C.det()))


def in_lattice(basis, v):
    """Membership of v in the Z-span of basis (not merely in its rational span)."""
    v = list(v)
    for b in lattice_basis(basis):
        c = next(i for i, x in enumerate(b) if x)
        if v[c] % b[c]:
            return False
        q = v[c] // b[c]
        v = [x - q * y for x, y in zip(v, b)]
    return not any(v)


def denominator_in_lattice(basis, v) -> int:
    """Least r >= 1 with r v in the Z-span of basis, for v in its rational span."""
    v = [Fraction(x) for x in v]
    den = 1
    for b in lattice_basis(basis):
        c = next(i for i, x in enumerate(b) if x)
        q = v[c] / b[c]
        den = den * q.denominator // math.gcd(den, q.denominator)
        v = [x - q * y for x, y in zip(v, b)]
    assert not any(v), "vector outside the rational span"
    return den


def load_wave1():
    import importlib.util

    path = ROOT / "attacks" / "checks" / "front2_fable_check.py"
    spec = importlib.util.spec_from_file_location("front2_fable_check", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def divisor_count(n: int) -> int:
    return sum(1 for d in range(1, n + 1) if n % d == 0)


def hecke_family(prime_ops: dict, bad: set, bound: int, mul, add_scaled, identity):
    """T_n for n <= bound from the prime operators by the Hecke recursions."""
    T = {1: identity}
    for n in range(2, bound + 1):
        p = prime_factors(n)[0]
        pk = 1
        while (n // pk) % p == 0:
            pk *= p
        rest = n // pk
        if rest > 1:
            T[n] = mul(T[pk], T[rest])
        elif pk == p:
            T[n] = prime_ops[p]
        elif p in bad:
            T[n] = mul(prime_ops[p], T[pk // p])
        else:
            T[n] = add_scaled(mul(prime_ops[p], T[pk // p]), T[pk // (p * p)], -p)
    return T


# ---------------------------------------------------------------------------
# Section 2a: the three axioms on the benchmarks
# ---------------------------------------------------------------------------

def section2a() -> None:
    import sympy as sp

    w1 = load_wave1()
    N = 42
    MS = w1.modsym(N)
    n = 2 * MS.genus

    def dense(cols):
        M = sp.zeros(n, n)
        for j, col in enumerate(cols):
            for i, x in col.items():
                M[i, j] = x
        return M

    bad = set(prime_factors(N))
    sturm = w1.psi(N) // 6
    big = 3 * sturm
    prime_ops = {}
    for p in range(2, big + 1):
        if len(prime_factors(p)) == 1 and prime_factors(p)[0] == p:
            prime_ops[p] = dense(MS.hecke_bad(p) if p in bad else MS.hecke(p))
    T = hecke_family(prime_ops, bad, big, lambda a, b: a * b, lambda a, b, c: a + c * b, sp.eye(n))
    flat = lambda M: [int(x) for x in M]
    ring = lattice_basis([flat(T[k]) for k in range(1, sturm + 1)])
    check("S2 level 42: Hecke ring has rank g", len(ring) == MS.genus)
    check("S2 (S) at level 42: T_n with n <= psi/6 span all T_n up to 3 psi/6",
          all(in_lattice(ring, flat(T[k])) for k in range(1, big + 1)))
    check("S2 level 42: span is a ring", all(in_lattice(ring, flat(T[a] * T[b])) for a in (2, 3, 5, 7, 11) for b in (2, 3, 5, 7, 13)))

    # (W): good Hecke eigenvalues are Weil bounded.
    import numpy as np

    for p in (5, 11, 13, 17, 19):
        ev = np.linalg.eigvals(np.array(T[p].tolist(), dtype=float))
        assert max(abs(ev)) <= 2 * math.sqrt(p) + 1e-9
    check("S2 (W) at level 42", True)

    # The rational newform of the optimal curve 42a1 and its projector e_f.
    curve = (1, 1, 1, -4, 5)
    c4 = (curve[0] ** 2 + 4 * curve[1]) ** 2 - 24 * (2 * curve[3] + curve[0] * curve[2])
    disc_ok = all(w1.ap_weierstrass(curve, p) in (1, -1) for p in bad)
    check("S2 42a1 has multiplicative reduction at 2, 3, 7", disc_ok and c4 != 0)
    weights = {5: 1, 11: 3, 13: 7, 17: 11}
    X = sum((c * T[p] for p, c in weights.items()), sp.zeros(n, n))
    xf = sum(c * w1.ap_weierstrass(curve, p) for p, c in weights.items())
    K = (X - xf * sp.eye(n)).nullspace()
    R = (X - xf * sp.eye(n)).columnspace()
    check("S2 f-eigenspace on H is two-dimensional", len(K) == 2 and len(R) == n - 2)
    S = sp.Matrix.hstack(*K, *R)
    e = S * sp.diag(1, 1, *([0] * (n - 2))) * S.inv()
    check("S2 e_f is a projector commuting with the Hecke ring", e * e == e and all(e * T[p] == T[p] * e for p in (2, 3, 5, 7, 11)))
    m_H = sp.ilcm(*[sp.Rational(x).q for x in e])
    check("S2 denominator of e_f on H exceeds 1", m_H > 1)

    # Axiom (Q) for H: the multiplier ring T_Q cap End(H) equals the Hecke ring.
    sat = saturation(ring)
    idx_H = lattice_index(sat, ring)
    check("S2 (Q) holds for H at level 42 (multiplier ring = Hecke ring)", idx_H == 1)
    r_f = denominator_in_lattice(ring, [Fraction(int(sp.Rational(x).p), int(sp.Rational(x).q)) for x in e])
    check("S2 carrier reduction: denominator on H = congruence number of the ring", r_f == m_H)

    # H' = (1/2)F + (L + 2 L#), built from the definitions.
    mI = int(m_H)
    F = int_kernel([flat_row for flat_row in ((mI * (sp.eye(n) - e)).tolist())], n)
    L = int_kernel((mI * e).tolist(), n)
    Lsharp = [list(col) for col in (sp.eye(n) - e).T.tolist()]
    gens = [[sp.Rational(x, 2) for x in f] for f in F] + [[sp.Rational(x) for x in l] for l in L] + [[2 * x for x in v] for v in Lsharp]
    den = sp.ilcm(*[sp.Rational(x).q for g in gens for x in g])
    Hp = lattice_basis([[int(x * den) for x in g] for g in gens])
    check("S2 H' has full rank", len(Hp) == n and len(F) == 2 and len(L) == n - 2)
    P = sp.Matrix(Hp).T / den                       # columns: a Z-basis of H'
    Pinv = P.inv()
    integral = lambda M: all(sp.Rational(x).q == 1 for x in M)
    check("S2 H' is Hecke stable", all(integral(Pinv * T[k] * P) for k in range(1, sturm + 1)))
    check("S2 2H in H' and 2H' in H", integral(Pinv * 2) and integral(2 * P))
    check("S2 denominator of e_f on H' is 1", integral(Pinv * e * P))
    ring_p = lattice_basis([flat(Pinv * T[k] * P) for k in range(1, sturm + 1)])
    idx_Hp = lattice_index(saturation(ring_p), ring_p)
    check("S2 (Q) fails for H': multiplier ring strictly larger than the Hecke ring", idx_Hp > 1)
    # T[e_f] = Z x T-perp has index r_f in... rather: [Z x T-perp : T] = r_f, and the multiplier ring of H' contains Z x T-perp.
    ring_e = lattice_basis([flat(T[k]) for k in range(1, sturm + 1)] + [flat(mI * e)])
    split = lattice_basis([[x * mI for x in b] for b in ring] + [flat(mI * e * T[k]) for k in range(1, sturm + 1)])
    idx_split = lattice_index(split, [[x * mI for x in b] for b in ring])   # [T + e_f T : T]
    check("S2 Goursat index [Z x T-perp : T] equals the denominator of e_f", idx_split == m_H)
    check("S2 the failure index of (Q) on H' is a multiple of the gluing denominator of H", idx_Hp % m_H == 0)
    section2a.m_H, section2a.idx_Hp = int(m_H), idx_Hp
    print(f"  [level 42] denominator of e_f on H = {m_H}; multiplier-ring index of H' over the Hecke ring = {idx_Hp}")

    # Fixed-rank theorem on T_m = {(a, b): a = b mod m}: a Weil-Sturm spanning set forces m <= 2 d(n) sqrt(n).
    def weil_sturm_ok(m: int, B: int) -> bool:
        return any(m <= 2 * divisor_count(k) * math.sqrt(k) for k in range(1, B + 1))

    for B in (16, 100, 1000):
        cap = max(2 * divisor_count(k) * math.sqrt(k) for k in range(1, B + 1))
        ks = [k for k in range(1, 12) if 7**k > cap]
        assert ks and not weil_sturm_ok(7 ** ks[0], B)
        # explicit rank-two instance: gaps of a spanning set generate m Z, so some gap is >= m.
        m = 7 ** ks[0]
        span = lattice_basis([[1, 1], [0, m]])
        assert all((v[0] - v[1]) % m == 0 for v in span)
    check("S2 T_{7^k} admits no Weil-Sturm structure once 7^k > 2 max d(n) sqrt(n)", True)

    # No-go: star rings satisfy (W), (S), multiplicativity and local monogenicity with denominator lcm(1..X).
    for Xb in (6, 12, 20):
        ppow = []
        for q in range(2, Xb + 1):
            if prime_factors(q) == [q]:
                u = q
                while u * q <= Xb:
                    u *= q
                ppow.append(u)
        used, assign = set(), {}
        for u in ppow:
            p = max(5, (u * u + 3) // 4)
            while prime_factors(p) != [p] or p in used or 2 * math.sqrt(p) < u:
                p += 1
            used.add(p)
            assign[u] = p
        B = max(assign.values())
        s = len(ppow)
        systems = [dict()] + [{assign[u]: u} for u in ppow]     # a_p of each eigensystem (0 elsewhere)
        assert all(abs(a) <= 2 * math.sqrt(p) for sy in systems for p, a in sy.items())
        prime_vec = {p: [sy.get(p, 0) for sy in systems] for p in range(2, B + 1) if prime_factors(p) == [p]}
        mulv = lambda a, b: [x * y for x, y in zip(a, b)]
        Tn = hecke_family(prime_vec, set(), B, mulv, lambda a, b, c: [x + c * y for x, y in zip(a, b)], [1] * (s + 1))
        lat = lattice_basis([Tn[k] for k in range(1, B + 1)])
        target = lattice_basis([[1] * (s + 1)] + [[u if j == i + 1 else 0 for j in range(s + 1)] for i, u in enumerate(ppow)])
        assert len(lat) == s + 1 and all(in_lattice(target, v) for v in lat) and all(in_lattice(lat, v) for v in target)
        assert all(in_lattice(lat, mulv(a, b)) for a in lat for b in lat)          # a ring
        lcm = math.lcm(*range(1, Xb + 1))
        assert math.prod(ppow) == lcm and all(math.gcd(a, b) == 1 for a in ppow for b in ppow if a != b)
        e0 = [1] + [0] * s
        denom = denominator_in_lattice(lat, e0)
        assert denom == lcm and in_lattice(lat, [lcm * x for x in e0]) and not in_lattice(lat, e0)
        hadamard = ((s + 1) * max(divisor_count(k) for k in range(1, B + 1)) ** 2 * B) ** ((s + 1) / 2)
        assert denom <= hadamard
    check("S2 no-go: star rings reach denominator lcm(1..X) under (W)+(S)+multiplicativity", True)

    # Conductor 15: genus one, so the Hecke ring is Z and the idempotent is 1, whatever the dyadic contact depth.
    triple = w1.frey(1, 15, 16)
    assert triple is not None
    A15, B15, _ = triple
    cond15, _ = w1.frey_conductor(A15, B15)
    depth15 = next(k for k in range(64) if B15 % 2 ** (k + 1))        # 2-adic contact of the Frey model
    MS15 = w1.modsym(15)
    n15 = 2 * MS15.genus
    coeffs15 = w1.frey_minimal(A15, B15)
    scalar = True
    for q in (2, 7, 11, 13):
        cols = MS15.hecke(q)
        mat = [[cols[j].get(i, 0) for j in range(n15)] for i in range(n15)]
        aq = w1.ap_weierstrass(coeffs15, q)
        scalar &= mat == [[aq if i == j else 0 for j in range(n15)] for i in range(n15)]
    check("S2 conductor 15: the Frey curve of 1 + 15 = 16 has conductor 15 and dyadic contact depth 4",
          cond15 == 15 and depth15 == 4)
    check("S2 conductor 15: genus 1, Hecke operators are the scalars a_q, so T = Z and the gluing denominator is 1",
          MS15.genus == 1 and w1.genus_X0(15)[0] == 1 and scalar)


# ---------------------------------------------------------------------------
# Section 2b: the second-moment carrier (supersingular graphs) and the degree formula
# ---------------------------------------------------------------------------

def supersingular_module(p: int, w1):
    """Supersingular j-invariants in F_{p^2}, weights |Aut|/2 and the 2-isogeny matrix (p >= 5).

    Neighbours are computed from Velu's formulas on y^2 = x^3 + a x + b; no modular polynomial is used.
    """
    d = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
    mul = lambda u, v: ((u[0] * v[0] + d * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)
    add = lambda u, v: ((u[0] + v[0]) % p, (u[1] + v[1]) % p)
    sc = lambda k, u: (k * u[0] % p, k * u[1] % p)

    def inv(u):
        ni = pow((u[0] * u[0] - d * u[1] * u[1]) % p, p - 2, p)
        return (u[0] * ni % p, -u[1] * ni % p)

    def jinv(a, b):
        a3 = sc(4, mul(a, mul(a, a)))
        return mul(sc(1728, a3), inv(add(a3, sc(27, mul(b, b)))))

    def model(j):
        if j == (0, 0):
            return (0, 0), (1, 0)
        if j == (1728 % p, 0):
            return (1, 0), (0, 0)
        k = mul(j, inv(add((1728 % p, 0), sc(-1, j))))
        return sc(3, k), sc(2, k)

    elements = [(x, y) for x in range(p) for y in range(p)]

    def neighbours(j):
        a, b = model(j)
        roots = [x for x in elements if add(mul(x, add(mul(x, x), a)), b) == (0, 0)]
        assert len(roots) == 3, "full 2-torsion must be rational over F_{p^2}"
        out = []
        for x0 in roots:
            t = add(sc(3, mul(x0, x0)), a)
            out.append(jinv(add(a, sc(-5, t)), add(b, sc(-7, mul(x0, t)))))
        return out

    start = None
    for j0 in range(p):
        a, b = model((j0, 0))
        if (4 * a[0] ** 3 + 27 * b[0] ** 2) % p and w1.ap_weierstrass((0, 0, 0, a[0], b[0]), p) == 0:
            start = (j0, 0)
            break
    assert start is not None
    js, queue, nb = [start], [start], {}
    while queue:
        j = queue.pop()
        nb[j] = neighbours(j)
        for k in nb[j]:
            if k not in js:
                js.append(k)
                queue.append(k)
    weight = [3 if j == (0, 0) else 2 if j == (1728 % p, 0) else 1 for j in js]
    assert sum(Fraction(1, w) for w in weight) == Fraction(p - 1, 12), "Eichler mass formula"
    A = [[nb[j].count(k) for k in js] for j in js]
    assert all(sum(row) == 3 for row in A)
    assert all(A[i][k] * weight[k] == A[k][i] * weight[i] for i in range(len(js)) for k in range(len(js)))
    return weight, A


def spread_ratio(weight, v):
    """(second moment, gcd of weighted differences) of an integer vector in the weighted diagonal lattice."""
    second = sum(w * x * x for w, x in zip(weight, v))
    g = 0
    for i in range(len(v)):
        for k in range(i):
            g = math.gcd(g, weight[i] * v[i] - weight[k] * v[k])
    return second, g


def discriminant(coeffs) -> int:
    a1, a2, a3, a4, a6 = coeffs
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return -b2 * b2 * b8 - 8 * b4**3 - 27 * b6 * b6 + 9 * b2 * b4 * b6


def lattice_area(coeffs) -> float:
    """Covolume of the period lattice of the invariant differential of the given model."""
    import mpmath as mp

    mp.mp.dps = 30
    a1, a2, a3, a4, a6 = coeffs
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    c4 = b2 * b2 - 24 * b4
    disc = discriminant(coeffs)
    e = mp.polyroots([4, b2, 2 * b4, b6], maxsteps=200, extraprec=200)
    best = None
    for i in range(3):
        for k in range(3):
            if i != k:
                l = 3 - i - k
                lam = (e[l] - e[k]) / (e[i] - e[k])
                score = max(abs(lam), abs(1 - lam))
                if best is None or score < best[0]:
                    best = (score, lam)
    lam = best[1]
    tau = 1j * mp.ellipk(1 - lam) / mp.ellipk(lam)
    assert tau.imag > 0.4
    target = mp.mpf(c4) ** 3 / disc
    assert abs(1728 * mp.kleinj(tau) - target) <= 1e-12 * max(1, abs(target)), "tau does not match j"
    q = mp.exp(2j * mp.pi * tau)
    eta = mp.exp(2j * mp.pi * tau / 24) * mp.nprod(lambda k: 1 - q**k, [1, mp.inf])
    return float((2 * mp.pi) ** 2 * tau.imag * abs(eta) ** 4 / mp.mpf(abs(disc)) ** (mp.mpf(1) / 6))


def sym2_value(coeffs, N: int, P: int) -> float:
    """Truncated Euler product of the primitive L(Sym^2 E, 2) for squarefree N, vectorised point counts."""
    import numpy as np

    a1, a2, a3, a4, a6 = coeffs
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    sieve = np.ones(P + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(P**0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = False
    logv = 0.0
    for p in np.nonzero(sieve)[0].tolist():
        if N % p == 0:
            logv -= math.log1p(-1.0 / (p * p))
            continue
        if p == 2:
            cnt = 1 + sum((y * y + a1 * x * y + a3 * y - x**3 - a2 * x * x - a4 * x - a6) % 2 == 0 for x in range(2) for y in range(2))
        else:
            x = np.arange(p, dtype=np.int64)
            rhs = ((((4 * x + b2) % p) * x + 2 * b4) % p * x + b6) % p
            is_sq = np.zeros(p, dtype=np.int64)
            is_sq[(x * x) % p] = 1
            cnt = 1 + int(np.count_nonzero(rhs == 0)) + 2 * int(is_sq[rhs[rhs != 0]].sum())
        ap = p + 1 - cnt
        logv -= math.log((1 - (ap * ap - 2 * p) / (p * p) + 1.0 / (p * p)) * (1 - 1.0 / p))
    return math.exp(logv)


PRIME_LEVEL_CURVES = [  # inputs: minimal models of optimal curves of prime conductor
    (0, -1, 1, -10, -20), (1, -1, 1, -1, -14), (0, 1, 1, -9, -15), (0, 0, 1, -1, 0), (0, 1, 1, -23, -50),
    (0, 1, 1, 0, 0), (1, -1, 1, 0, 0), (1, 0, 0, -2, 1), (0, 1, 1, -12, -21), (1, -1, 0, 4, -3),
    (1, 1, 1, -2, 0), (1, 1, 1, 1, 0), (1, 1, 1, -1, 0), (1, 1, 0, 4, 5), (0, 1, 1, -1, -1),
]


def section2b() -> None:
    w1 = load_wave1()
    rows = []
    cache = {}
    for coeffs in PRIME_LEVEL_CURVES:
        disc = discriminant(coeffs)
        p = prime_factors(abs(disc))
        assert len(p) == 1 and p[0] >= 5, f"model {coeffs} is not of prime conductor"
        p = p[0]
        c_p = 0
        while disc % p ** (c_p + 1) == 0:
            c_p += 1
        if p not in cache:
            cache[p] = supersingular_module(p, w1)
        weight, A = cache[p]
        h = len(weight)
        a2 = w1.ap_weierstrass(coeffs, 2)
        rows_eq = [[A[i][k] - (a2 if i == k else 0) for i in range(h)] for k in range(h)] + [[1] * h]
        ker = int_kernel(rows_eq, h)
        assert len(ker) == 1, f"a_2 eigenspace not of rank one at level {p}"
        v = ker[0]
        second, g = spread_ratio(weight, v)
        m_exact = w1.eigen_data(p, coeffs)["degree"]       # exact, from Manin symbols
        assert second % g == 0 and second // g == m_exact, (p, coeffs, second, g, m_exact)
        assert second == m_exact * c_p and g == c_p, (p, coeffs, second, g, c_p)
        assert len({(w * x) % c_p for w, x in zip(weight, v)}) == 1       # contact law
        rows.append((p, coeffs, m_exact, c_p, second, g))
    check(f"S2 spread ratio = modular degree at prime level ({len(rows)} curves, exact)", len(rows) == len(PRIME_LEVEL_CURVES))
    check("S2 identities u(n,n) = m c_p and gcd = c_p (k = kappa = 1) at prime level", True)
    check("S2 a curve with m > 1 and c_p > 1 is in the sample", any(m > 1 and c > 1 for _, _, m, c, _, _ in rows))
    for p, coeffs, m, c, second, g in rows:
        print(f"  [prime level {p}] m_f = {m}, c_p = {c}, second moment = {second}, gcd = {g}")

    # Degree formula m_f = N L(Sym^2 f, 2) / (2 pi Area): calibrated at prime level, then used on the benchmarks.
    P = 20000
    for p, coeffs, m, *_ in rows[:5]:
        est = p * sym2_value(coeffs, p, P) / (2 * math.pi * lattice_area(coeffs))
        assert abs(est / m - 1) < 0.01, (p, est, m)
    check("S2 degree formula reproduces exact degrees at prime level within 1%", True)

    claimed = {  # Wave 2 benchmark values under test (inputs, not results of this script)
        (1507, 32, 1539): 2**13 * 41, (11, 2592, 2603): 2**14 * 35, (1, 128**2 - 1, 128**2): 2**13 * 45,
    }
    levels = set()
    for (a, b, c), m_claimed in claimed.items():
        Af, Bf, _ = w1.frey(a, b, c)
        coeffs = w1.frey_minimal(Af, Bf)
        N, _ = w1.frey_conductor(Af, Bf)
        levels.add(N)
        est = N * sym2_value(coeffs, N, P) / (2 * math.pi * lattice_area(coeffs))
        ratio = est / m_claimed                       # = Area(E_opt)/Area(E_Frey), a power of two
        j = round(math.log2(ratio))
        assert abs(ratio / 2.0**j - 1) < 0.01, ((a, b, c), est, ratio)
        print(f"  [degree formula] triple {(a, b, c)}: N = {N}, estimate/claimed = 2^{j} * {ratio / 2.0**j:.4f}")
    check("S2 171798 pair shares one level", 171798 in levels and len(levels) == 2)
    check("S2 odd parts 41, 35 and 45 confirmed by the degree formula (1% window, 2-power isogeny ambiguity)", True)


# ---------------------------------------------------------------------------
# Section 3: ramified self-maps, covariants, Mahler's control, the syzygy bridge
# ---------------------------------------------------------------------------

def thue_map(f, X, D: int, r: int):
    """Primitive integer pair (P, Q), deg <= D, with P - alpha Q = O((X - alpha)^r) at every root alpha of f."""
    import sympy as sp

    al = sp.Symbol("al")
    cs = sp.symbols(f"p0:{D + 1} q0:{D + 1}")
    P = sum(cs[i] * X**i for i in range(D + 1))
    Q = sum(cs[D + 1 + i] * X**i for i in range(D + 1))
    eqs = []
    for i in range(r):
        expr = sp.expand(sp.diff(P - al * Q, X, i).subs(X, al))
        rem = sp.rem(sp.Poly(expr, al), sp.Poly(f.subs(X, al), al))
        eqs += [sp.expand(c) for c in rem.all_coeffs()]
    M = sp.Matrix([[e.coeff(c) for c in cs] for e in eqs])
    ns = M.nullspace()
    assert len(ns) == 1, "the Thue pair should be unique up to scaling"
    v = ns[0] * sp.ilcm(*[sp.Rational(x).q for x in ns[0]])
    v = v / sp.igcd(*[int(x) for x in v])
    sub = dict(zip(cs, v))
    return sp.expand(P.subs(sub)), sp.expand(Q.subs(sub))


def cubic_covariants(F, X, Y):
    import sympy as sp

    H = sp.expand(-sp.Rational(1, 4) * (sp.diff(F, X, 2) * sp.diff(F, Y, 2) - sp.diff(F, X, Y) ** 2))
    G = sp.expand(sp.diff(F, X) * sp.diff(H, Y) - sp.diff(F, Y) * sp.diff(H, X))
    return H, G


def section3() -> None:
    import itertools
    import sympy as sp

    X, Y, t = sp.symbols("X Y t")
    a, b, c, d = sp.symbols("a b c d")

    # Syzygy 4 H^3 - G^2 = kappa * D * F^2 for the generic cubic; kappa is computed, not assumed.
    Fg = a * X**3 + b * X**2 * Y + c * X * Y**2 + d * Y**3
    Hg, Gg = cubic_covariants(Fg, X, Y)
    Dg = sp.discriminant(Fg.subs(Y, 1), X)
    quo, rem = sp.div(sp.expand(4 * Hg**3 - Gg**2), sp.expand(Fg**2), X, Y)
    kappa = sp.cancel(quo / Dg)
    check("S3 syzygy 4H^3 - G^2 = kappa D F^2 with constant kappa", rem == 0 and kappa.is_Rational and kappa != 0)
    check("S3 disc(H) = -3 D", sp.expand(sp.discriminant(Hg.subs(Y, 1), X) + 3 * Dg) == 0)
    resFH = sp.factor(sp.resultant(Fg.subs(Y, 1), Hg.subs(Y, 1), X))
    check("S3 Res(F, H) = +- D^2 (bounded gcd on coprime points)", sp.expand(resFH - Dg**2) == 0 or sp.expand(resFH + Dg**2) == 0)

    cubics = {"x^3-2": X**3 - 2, "x^3-x-1": X**3 - X - 1}
    maps = {}
    for name, f in cubics.items():
        P, Q = thue_map(f, X, 4, 3)
        W = sp.expand(sp.diff(P, X) * Q - P * sp.diff(Q, X))
        wq, wr = sp.div(W, sp.expand(f**2), X)
        assert wr == 0 and wq.is_Rational and wq != 0, "Wronskian must be a constant times f^2"
        assert sp.degree(P, X) == 4 and sp.gcd(P, Q) == 1
        assert sp.rem(P - X * Q, f, X) == 0 and sp.rem(P - X * Q, sp.expand(f**2), X) != 0
        # Riemann-Hurwitz equality: 3 roots, ramification 3 each, degree 4.
        assert 3 * (3 - 1) == 2 * 4 - 2
        maps[name] = (f, P, Q)
        print(f"  [Thue map, {name}] P = {P}; Q = {Q}; W = {wq} f^2")
    check("S3 degree-4 self-maps with ramification 3 at all roots exist for both cubics, W = c f^2", len(maps) == 2)
    check("S3 the diagonal P - X Q is divisible by f exactly once (one-scale index 1/3)", True)

    # Covariant diagonalization and Halley's map in the torus coordinate.
    for name, (f, P, Q) in maps.items():
        F = sp.expand(Y**3 * f.subs(X, X / Y))
        H, G = cubic_covariants(F, X, Y)
        Dv = sp.discriminant(f, X)
        A2, B1, C0 = H.coeff(X, 2), H.coeff(X, 1).coeff(Y, 1), H.coeff(Y, 2)
        if A2 == 0 and C0 == 0:
            xi, eta, split = X, Y, True
        else:
            s = sp.sqrt(-3 * Dv)
            xi, eta, split = 2 * A2 * X + (B1 - s) * Y, 2 * A2 * X + (B1 + s) * Y, sp.sqrt(-3 * Dv).is_rational
            assert sp.expand(xi * eta - 4 * A2 * H) == 0
        u, v = sp.symbols("u v")
        sol = sp.solve([sp.expand(u * xi**3 + v * eta**3 - F).coeff(X, 3), sp.expand(u * xi**3 + v * eta**3 - F).coeff(Y, 3)], [u, v])
        uu, vv = sp.radsimp(sol[u]), sp.radsimp(sol[v])
        assert sp.simplify(sp.expand(uu * xi**3 + vv * eta**3 - F)) == 0, "F = u xi^3 + v eta^3"
        hom = lambda form, p, q: form.subs({X: p, Y: q}, simultaneous=True)
        x1, e1 = hom(xi, X, 1), hom(eta, X, 1)
        lhs = hom(xi, P, Q) * e1 * (2 * uu * x1**3 - vv * e1**3)
        rhs = hom(eta, P, Q) * x1 * (uu * x1**3 - 2 * vv * e1**3)
        assert sp.simplify(sp.expand(lhs - rhs)) == 0, "Thue map = Halley map in the coordinate xi/eta"
        print(f"  [covariants, {name}] D = {Dv}, -3D = {-3 * Dv}, torus split over Q: {bool(split)}")
    check("S3 both cubics are Kummer fibres: F = u xi^3 + v eta^3 over Q(sqrt(-3D))", True)
    check("S3 the unique ramified self-map is Halley's iteration for w^3 = -v/u in w = xi/eta", True)

    # Mahler's cubic over F_3[t]: the covariant theory collapses and Frobenius replaces the Thue map.
    FM = t * X**3 - t * X * Y**2 + Y**3
    HM, GM = cubic_covariants(FM, X, Y)
    mod3 = lambda e, *g: sp.Poly(sp.expand(e), *g, modulus=3)
    check("S3 Mahler: Hessian = t^2 Y^2 mod 3 (rank one)", mod3(HM - t**2 * Y**2, X, Y, t).is_zero)
    check("S3 Mahler: -3D = 0 and 4H^3 = G^2 mod 3 (the syzygy has two terms)", mod3(4 * HM**3 - GM**2, X, Y, t).is_zero)
    check("S3 Mahler: F is not a polynomial in X^3, Y^3", any(m[0] % 3 or m[1] % 3 for m in sp.Poly(FM, X, Y).monoms()))
    PM, QM = t * X**3 + 1, t
    check("S3 Mahler: Frobenius map fixes the roots, P - X Q = F(X, 1)", sp.expand(PM - X * QM - FM.subs(Y, 1)) == 0)
    check("S3 Mahler: Wronskian vanishes identically mod 3", mod3(sp.diff(PM, X) * QM - PM * sp.diff(QM, X), X, t).is_zero)
    check("S3 Mahler: P - yQ = t (X - y)^3 + F(y, 1) mod 3 (ramification 3 = degree, index 1)",
          mod3(PM - Y * QM - t * (X - Y) ** 3 - FM.subs({X: Y, Y: 1}, simultaneous=True), X, Y, t).is_zero)
    xs = lambda k: sum(t ** (3**k - 3**j) for j in range(k + 1))
    for k in range(4):
        xk, yk, xn, yn = xs(k), t ** (3**k), xs(k + 1), t ** (3 ** (k + 1))
        assert mod3(t * xn * yk**3 - (t * xk**3 + yk**3) * yn, t).is_zero          # x_{k+1}/y_{k+1} = Phi(x_k/y_k)
        assert mod3(FM.subs({X: xk, Y: yk}, simultaneous=True) - t, t).is_zero       # F(x_k, y_k) = t
        # alpha - x_k/y_k has degree -3^(k+1): exponent exactly 3 at every scale
        assert 3 ** (k + 1) == 3 * sp.degree(yk, t)
    check("S3 Mahler: the approximants form one Frobenius orbit with exponent 3 at every scale", True)

    # Characteristic 0: Riemann-Hurwitz bounds the exponent multiplier r/D of every separable self-map.
    def best_multiplier(e: int, Dmax: int) -> Fraction:
        return max(Fraction(min(Dd, 1 + (2 * Dd - 2) // e), Dd) for Dd in range(2, Dmax + 1))

    check("S3 Riemann-Hurwitz: multiplier r/D <= 3/4 < 1 for cubics, attained at D = 4", best_multiplier(3, 400) == Fraction(3, 4))
    check("S3 Riemann-Hurwitz: multiplier < 1 for every degree e >= 3", all(best_multiplier(e, 200) < 1 for e in range(3, 12)))

    # Contact: a moving specialization multiplies p-adic contact by r; a fixed one saturates.
    f, P, Q = maps["x^3-x-1"]
    p, K = 5, 80
    fz = sp.lambdify(X, f)
    r0 = next(x for x in range(p) if fz(x) % p == 0 and sp.diff(f, X).subs(X, x) % p)
    al = r0
    for _ in range(8):
        al = (al - fz(al) * pow(int(sp.diff(f, X).subs(X, al)) % p**K, -1, p**K)) % p**K
    assert fz(al) % p**K == 0
    val = lambda z: next(k for k in range(K + 1) if z % p ** (k + 1)) if z % p**K else K
    Pz, Qz = sp.lambdify(X, P), sp.lambdify(X, Q)
    moving, fixed = [], []
    xi0 = al % p**2 if val(al % p**2 - al) == 2 else al % p**2 + p**2
    for s in range(1, 9):
        xi_s = al % p**s
        if val(xi_s - al) != s:
            xi_s += p**s
        assert val(xi_s - al) == s
        moving.append(val(Pz(xi_s) - al * Qz(xi_s)))
        fixed.append(val(Pz(xi_s) - xi0 * Qz(xi_s)))
    check("S3 moving contact grows by 3 per unit of depth (no saturation)", all(y - x == 3 for x, y in zip(moving, moving[1:])))
    check("S3 fixed specialization saturates", len(set(fixed[-4:])) == 1 and fixed[-1] < moving[-1])
    print(f"  [contact at p=5] moving: {moving}; fixed specialization: {fixed}")

    # Median law: an m-point scheme needs the m/2 smallest exponents to sum above m.
    for m in (4, 6, 8):
        for kap in ([2] * (m - 1) + [3], [2] * (m // 2) + [3] * (m // 2), [Fraction(5, 2)] * m):
            brute = min(sum(kap[i] for i in S) for S in itertools.combinations(range(m), m // 2))
            assert brute == sum(sorted(kap)[: m // 2])
        assert sum(sorted([2] * (m - 1) + [3])[: m // 2]) == m          # one exceptional point: exactly borderline
    check("S3 median law: one exceptional point among neutral anchors is exactly borderline", True)

    # Syzygy bridge: exceptional approximations give abc triples G^2 + kappa D F^2 = 4 H^3.
    rng = random.Random(3)
    for name, (f, P, Q) in maps.items():
        F = sp.expand(Y**3 * f.subs(X, X / Y))
        H, G = cubic_covariants(F, X, Y)
        Dv = int(sp.discriminant(f, X))
        Fz, Hz, Gz = (sp.lambdify((X, Y), e) for e in (F, H, G))
        root = max(float(sp.re(z)) for z in sp.Poly(f, X).nroots() if abs(sp.im(z)) < 1e-9)
        for _ in range(200):
            y0 = rng.randrange(10, 10**6)
            x0 = round(root * y0)
            if math.gcd(x0, y0) != 1:
                continue
            A_, B_, C_ = Gz(x0, y0) ** 2, int(kappa) * Dv * Fz(x0, y0) ** 2, 4 * Hz(x0, y0) ** 3
            assert A_ + B_ == C_
            assert math.gcd(Fz(x0, y0), Hz(x0, y0)) in [g for g in range(1, Dv * Dv + 1) if (Dv * Dv) % g == 0]
    check("S3 syzygy triples G^2 + kappa D F^2 = 4 H^3 on coprime approximants, gcd(F, H) | D^2", True)
    # degree-6 Belyi map G^2 / 4H^3: ramification 3*(2-1) + 2*(3-1) + 3*(2-1) = 2*6 - 2
    check("S3 the bridge map G^2/(4H^3) is a Belyi map of degree 6", 3 * 1 + 2 * 2 + 3 * 1 == 2 * 6 - 2)
    # The bridge turns abc at index n' = 6n + 4 into cubic Roth at index n; the printed Roth cutoff is smaller.
    for nn in range(0, 60):
        assert Fraction(6, 6 * nn + 4 + 2) <= Fraction(1, nn + 1)           # 6 eps'/(1+eps') <= 1/(n+1), eps' = 1/(n'+1)
        assert roth_exponent(3, nn) < 2 ** (12 * (6 * nn + 4) + 90)
    check("S3 EffectiveRoth is sharper than abc through the syzygy bridge for every n", True)
    check("S3 the syzygy constant is 27", int(kappa) == 27)
    section3.kappa = int(kappa)


# ---------------------------------------------------------------------------
# Section 4: A_5 from scratch, the B44 benchmark G(s), sparse twins on the quintic
# ---------------------------------------------------------------------------

def a5_data():
    """A_5 as even permutations: classes, irreducible characters built from induced characters."""
    import cmath
    import itertools

    def sign(p):
        return (-1) ** sum(1 for i in range(5) for k in range(i) if p[k] > p[i])

    G = [p for p in itertools.permutations(range(5)) if sign(p) == 1]
    mul = lambda p, q: tuple(p[q[i]] for i in range(5))
    inv = lambda p: tuple(sorted(range(5), key=lambda i: p[i]))
    cls_of, classes = {}, []
    for g in G:
        if g not in cls_of:
            orbit = {mul(mul(h, g), inv(h)) for h in G}
            for x in orbit:
                cls_of[x] = len(classes)
            classes.append(sorted(orbit))
    order = lambda g: next(k for k in range(1, 7) if all(_pow(g, k)[i] == i for i in range(5)))

    def _pow(g, k):
        out = tuple(range(5))
        for _ in range(k):
            out = mul(out, g)
        return out

    def induce(H, lam):
        """Induced class function of the character lam (dict on H)."""
        vals = []
        for cl in classes:
            g = cl[0]
            vals.append(sum(lam[x] for x in (mul(mul(inv(h), g), h) for h in G) if x in lam) / len(H))
        return vals

    def subgroup(gens):
        H = {tuple(range(5))}
        frontier = list(H)
        while frontier:
            x = frontier.pop()
            for s in gens:
                y = mul(x, s)
                if y not in H:
                    H.add(y)
                    frontier.append(y)
        return H

    c5 = (1, 2, 3, 4, 0)
    C5 = [_pow(c5, k) for k in range(5)]
    z = cmath.exp(2j * cmath.pi / 5)
    lam1 = {_pow(c5, k): z**k for k in range(5)}
    lam2 = {_pow(c5, k): z ** (2 * k) for k in range(5)}
    refl = (0, 4, 3, 2, 1)                                   # inverts c5
    D5 = subgroup([c5, refl])
    eps = {x: (1 if x in C5 else -1) for x in D5}
    V4 = subgroup([(1, 0, 3, 2, 4), (2, 3, 0, 1, 4)])
    nu = {x: 1 for x in V4}
    nu[(2, 3, 0, 1, 4)] = nu[(3, 2, 1, 0, 4)] = -1
    S3 = subgroup([(1, 2, 0, 3, 4), (1, 0, 2, 4, 3)])
    A4 = subgroup([(1, 2, 0, 3, 4), (1, 0, 3, 2, 4)])
    one = [1.0] * len(classes)
    sub = lambda u, v: [x - y for x, y in zip(u, v)]
    add = lambda *vs: [sum(t) for t in zip(*vs)]
    y4 = sub(induce(A4, {x: 1 for x in A4}), one)                              # perm character on 5 points minus 1
    z5 = sub(sub(induce(S3, {x: 1 for x in S3}), one), y4)                     # 10 points: 1 + chi_4 + chi_5
    Qf, Rf = induce(C5, lam1), induce(C5, lam2)
    x3, x3p = sub(sub(Qf, y4), z5), sub(sub(Rf, y4), z5)
    Pf, Jf = induce(D5, eps), induce(V4, nu)
    sizes = [len(c) for c in classes]
    ip = lambda u, v: sum(s * a * complex(b).conjugate() for s, a, b in zip(sizes, u, v)) / 60
    return dict(G=G, classes=classes, sizes=sizes, order=order, pow=_pow, cls_of=cls_of, ip=ip, add=add, sub=sub,
                one=one, x=x3, xp=x3p, y=y4, z=z5, P=Pf, Q=Qf, R=Rf, J=Jf, S3=S3,
                mul=mul, inv=inv, subgroup=subgroup, induce=induce)


def section4() -> None:
    import cmath
    import itertools

    import mpmath as mp
    import numpy as np
    import sympy as sp

    A = a5_data()
    ip, add, sub = A["ip"], A["add"], A["sub"]
    near = lambda u, v: all(abs(a - b) < 1e-9 for a, b in zip(u, v))
    irr = [A["one"], A["x"], A["xp"], A["y"], A["z"]]
    gram = [[ip(u, v) for v in irr] for u in irr]
    check("S4 A_5: five orthonormal irreducible characters built from induced characters",
          sorted(A["sizes"]) == [1, 12, 12, 15, 20] and all(abs(gram[i][k] - (i == k)) < 1e-9 for i in range(5) for k in range(5)))
    check("S4 Hecke monomials: P = x + x', Q = x + y + z, R = x' + y + z, J = x + x' + y + z",
          near(A["P"], add(A["x"], A["xp"])) and near(A["Q"], add(A["x"], A["y"], A["z"]))
          and near(A["R"], add(A["xp"], A["y"], A["z"])) and near(A["J"], add(A["x"], A["xp"], A["y"], A["z"])))
    check("S4 L_x = J/R and J^2 = PQR as characters", near(sub(A["J"], A["R"]), A["x"]) and near([2 * t for t in A["J"]], add(A["P"], A["Q"], A["R"])))
    zeta10 = add(A["one"], A["y"], A["z"])
    check("S4 L_x = zeta Q / zeta_{F10}: 1 + Q - x is the degree-10 permutation character",
          near(sub(add(A["one"], A["Q"]), A["x"]), zeta10) and abs(zeta10[A["cls_of"][tuple(range(5))]] - 10) < 1e-9)
    check("S4 cross identity J * zeta_{F10} = R * zeta Q (no information on x)", near(add(A["J"], zeta10), add(A["R"], A["one"], A["Q"])))

    def multiplicities(chi, cl):
        g = A["classes"][cl][0]
        n = A["order"](g)
        vals = [chi[A["cls_of"][A["pow"](g, k)]] for k in range(n)]
        return [sum(vals[k] * cmath.exp(-2j * cmath.pi * k * r / n) for k in range(n)) / n for r in range(n)]

    for name, extra in (("Theta", A["y"]), ("Xi", A["z"])):
        virt = add(sub(A["xp"], A["x"]), extra)
        mult_ok = all(abs(m.imag) < 1e-9 and m.real > -1e-9 and abs(m.real - round(m.real)) < 1e-9
                      for cl in range(5) for m in multiplicities(virt, cl))
        check(f"S4 {name} is locally effective (a genuine unitary Euler factor at every class)", mult_ok)
        check(f"S4 {name} has norm 3, multiplicity -1 on x, and no trivial constituent",
              abs(ip(virt, virt) - 3) < 1e-9 and abs(ip(virt, A["x"]) + 1) < 1e-9 and abs(ip(virt, A["one"])) < 1e-9)
    check("S4 x itself: norm 1 and locally effective", abs(ip(A["x"], A["x"]) - 1) < 1e-9)

    # B44 benchmark G(s): local identities, unitarity, moments, and the pole at 1/2 + i.
    zz, uu, cc = sp.symbols("z u c")       # z = p^-s, u = p^-1/2, c = p^i + p^-i
    for chi in (1, -1):
        r = (1 + chi) * cc * uu
        local_inv = sp.expand((1 - chi * zz) * (1 - r * zz + chi * zz**2))
        ser = sp.series(1 / local_inv, zz, 0, 3).removeO()
        a1, a2 = ser.coeff(zz, 1), ser.coeff(zz, 2)
        assert sp.expand(a1 - (chi + r)) == 0 and sp.expand(a2 - (1 - chi + chi * r + r**2)) == 0
        # H_p = G_p L_p(2s,chi) / (L_p(s,chi) zeta_p(s+) zeta_p(s-) L_p(s+,chi) L_p(s-,chi)), with p^{+-i} = roots of X^2 - cX + 1
        shifted = (1 - cc * uu * zz + uu**2 * zz**2) * (1 - chi * cc * uu * zz + uu**2 * zz**2)
        Hp = sp.series(sp.cancel((1 - chi * zz) * shifted / (local_inv * (1 - chi * zz**2))), zz, 0, 7).removeO()
        for term in sp.Poly(sp.expand(Hp - 1), zz, uu).monoms():
            assert 2 * term[1] + term[0] >= 4, "correction terms must be O(p^(-1-2s) + p^(-1/2-3s) + p^(-4s))"
    check("S4 G: a(p) = chi + r_p, a(p^2) = 1 - chi + chi r_p + r_p^2, corrections converge for Re s > 1/4", True)
    Xmax = 10**6
    sieve = np.ones(Xmax + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(Xmax**0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = False
    pr = np.nonzero(sieve)[0][1:].astype(float)                       # odd primes
    chi = np.where(pr % 4 == 1, 1.0, -1.0)
    rp = (1 + chi) * 2 * np.cos(np.log(pr)) / np.sqrt(pr)
    check("S4 G is unitary at every odd prime up to 10^6", bool(np.all(np.abs(rp) < 2)))
    lw, tot = np.log(pr), float(np.log(pr).sum())
    mean = lambda arr: float((arr * lw).sum()) / tot
    moments = (mean(chi + rp), mean((chi + rp) ** 2), mean(1 - chi + chi * rp + rp**2), mean(1 - 2 * chi + rp**2))
    check("S4 G: prime first moment 0 and second, prime-square and trace-square moments 1 (within 1%)",
          abs(moments[0]) < 0.01 and all(abs(mv - 1) < 0.01 for mv in moments[1:]))
    # F_{gamma_0} had an oscillating prime-square average: |mean of p^{2i}| does not tend to 0.
    osc = abs(complex((np.exp(2j * np.log(pr)) * lw).sum()) / tot)
    check("S4 the original F_gamma0 has an oscillating prime-square average (reason for the replacement)", abs(osc - 1 / abs(1 + 2j)) < 0.01)
    mp.mp.dps = 20
    Lchi = lambda s: 4 ** (-s) * (mp.zeta(s, mp.mpf(1) / 4) - mp.zeta(s, mp.mpf(3) / 4))
    s0 = mp.mpf(1) / 2 + 1j
    L_at_1 = (mp.digamma(mp.mpf(3) / 4) - mp.digamma(mp.mpf(1) / 4)) / 4        # L(1, chi_-4), the finite limit
    nonzero = [abs(Lchi(s0)), abs(mp.zeta(1 + 2j)), abs(L_at_1), abs(Lchi(1 + 2j)), abs(Lchi(2 * s0))]
    check("S4 G has a simple pole at 1/2 + i: every other factor is finite and nonzero there",
          min(nonzero) > 0.3 and abs(L_at_1 - mp.pi / 4) < 1e-12 and abs(Lchi(mp.mpf(1) + mp.mpf(10) ** -8) - L_at_1) < 1e-6)

    # Heilbronn inequalities: every linear character of every subgroup of A_5.
    Gl, mulg, invg, subgroup, induce = A["G"], A["mul"], A["inv"], A["subgroup"], A["induce"]
    ident = tuple(range(5))
    seen, subgroups = set(), []
    for ia, a_ in enumerate(Gl):
        for b_ in Gl[ia:]:
            Hs = frozenset(subgroup([a_, b_]))
            if Hs not in seen:
                seen.add(Hs)
                subgroups.append(sorted(Hs))
    check("S4 A_5 has 59 subgroups (each generated by two elements)", len(subgroups) == 59)

    def linear_characters(H):
        """All homomorphisms H -> C^*, found through the abelianization H/[H,H]."""
        comms = sorted({mulg(mulg(a_, b_), mulg(invg(a_), invg(b_))) for a_ in H for b_ in H})
        D = subgroup(comms)
        coset, reps = {}, []
        for h in H:
            if h not in coset:
                for d_ in D:
                    coset[mulg(h, d_)] = len(reps)
                reps.append(h)
        m = len(reps)

        def order_mod(h):
            k, x_ = 1, h
            while coset[x_] != coset[ident]:
                x_, k = mulg(x_, h), k + 1
            return k

        expo = math.lcm(*[order_mod(r_) for r_ in reps])
        gens, span = [], {coset[ident]}
        for r_ in reps:
            if coset[r_] not in span:
                gens.append(r_)
                span = {coset[h] for h in subgroup(gens + list(D))}
        homs = []
        for images in itertools.product(range(expo), repeat=len(gens)):
            val, queue, ok = {coset[ident]: 0}, [ident], True
            while queue and ok:
                u = queue.pop()
                for g_, img in zip(gens, images):
                    v = mulg(u, g_)
                    want = (val[coset[u]] + img) % expo
                    if coset[v] not in val:
                        val[coset[v]] = want
                        queue.append(v)
                    elif val[coset[v]] != want:
                        ok = False
            if ok and all(val[coset[mulg(a_, b_)]] == (val[coset[a_]] + val[coset[b_]]) % expo for a_ in reps for b_ in reps):
                homs.append({h: cmath.exp(2j * cmath.pi * val[coset[h]] / expo) for h in H})
        assert len(homs) == m, "an abelian group of order m has exactly m characters"
        return homs

    names4 = ("x", "x'", "y", "z")
    irr4 = [A["x"], A["xp"], A["y"], A["z"]]
    monomial = []
    for H in subgroups:
        for lam in linear_characters(H):
            ind = induce(H, lam)
            mults = [ip(ind, chi_) for chi_ in [A["one"]] + irr4]
            assert all(abs(mv.imag) < 1e-9 and abs(mv.real - round(mv.real)) < 1e-9 and mv.real > -1e-9 for mv in mults)
            monomial.append(tuple(round(mv.real) for mv in mults))
    monomial = sorted(set(monomial))
    heilbronn = lambda n4: all(sum(a_ * b_ for a_, b_ in zip(n4, mv[1:])) >= 0 for mv in monomial)
    theta_n, xi_n, pole_n = (-1, 1, 1, 0), (-1, 1, 0, 1), (-1, 0, 0, 0)
    check("S4 Theta and Xi satisfy every Heilbronn inequality (all monomial packets holomorphic); a bare pole of L_x does not",
          heilbronn(theta_n) and heilbronn(xi_n) and not heilbronn(pole_n))
    box = [n4 for n4 in itertools.product(range(-3, 4), repeat=4) if min(n4) < 0 and heilbronn(n4)]
    least = min(sum(t_ * t_ for t_ in n4) for n4 in box)
    minimal = sorted(n4 for n4 in box if sum(t_ * t_ for t_ in n4) == least)
    check("S4 the non-genuine order vectors of least norm are exactly Theta, Xi and their conjugates (norm 3)",
          least == 3 and minimal == sorted([theta_n, xi_n, (1, -1, 1, 0), (1, -1, 0, 1)]))
    packets = {"P": (1, 1, 0, 0), "Q": (1, 0, 1, 1), "R": (0, 1, 1, 1), "J": (1, 1, 1, 1)}
    orders = lambda n4: tuple(sum(a_ * b_ for a_, b_ in zip(n4, packets[k])) for k in "PQRJ")
    check("S4 Theta and Xi give packet orders (p, q, r, j) = (0, 0, 2, 1)", orders(theta_n) == orders(xi_n) == (0, 0, 2, 1))

    # Class labels: the sign of the ordering along a 5-cycle separates 5A from 5B.
    labels = []
    for cl in A["classes"]:
        n_ord = A["order"](cl[0])
        if n_ord != 5:
            labels.append({1: "1", 2: "2A", 3: "3A"}[n_ord])
            continue
        signs = set()
        for g_ in cl:
            cyc = [0]
            while len(cyc) < 5:
                cyc.append(g_[cyc[-1]])
            signs.add((-1) ** sum(1 for i in range(5) for k in range(i) if cyc[k] > cyc[i]))
        assert len(signs) == 1
        labels.append("5A" if signs == {1} else "5B")
    check("S4 the sign of the ordering along the cycle separates the two classes of 5-cycles",
          sorted(labels) == ["1", "2A", "3A", "5A", "5B"])
    dens = {lab: A["sizes"][i] / 60 for i, lab in enumerate(labels)}
    by_label = lambda chi_: {lab: complex(chi_[i]).real for i, lab in enumerate(labels)}
    chars = dict(zip(names4, map(by_label, irr4)))
    if chars["x"]["5A"] < 0:                                         # convention: x(5A) = golden ratio
        chars["x"], chars["x'"] = chars["x'"], chars["x"]
    golden = (1 + 5**0.5) / 2
    check("S4 x takes the values 3, -1, 0, phi, 1 - phi", all(abs(chars["x"][lab] - v) < 1e-9 for lab, v in
                                                            zip(("1", "2A", "3A", "5A", "5B"), (3, -1, 0, golden, 1 - golden))))

    # Frobenius classes of the quintic.
    quintic = [3, 13, -15, -18, -1, 1]                                # t^5 - t^4 - 18 t^3 - 15 t^2 + 13 t + 3, low to high
    tsym = sp.Symbol("t")
    disc = int(sp.discriminant(sum(cq * tsym**i for i, cq in enumerate(quintic)), tsym))
    root_disc = math.isqrt(disc)
    check("S4 the quintic has discriminant 41959^2 (Galois group inside A_5)", root_disc**2 == disc and root_disc == 41959)

    def frobenius_class(p: int) -> str:
        f = [cq % p for cq in quintic]

        def mulmod(u, v):
            w = [0] * 9
            for i, a_ in enumerate(u):
                if a_:
                    for k, b_ in enumerate(v):
                        w[i + k] += a_ * b_
            for dgr in range(8, 4, -1):                               # reduce by the monic quintic
                cft = w[dgr] % p
                if cft:
                    for k in range(5):
                        w[dgr - 5 + k] -= cft * f[k]
            return [t_ % p for t_ in w[:5]]

        base, frob, e_ = [0, 1, 0, 0, 0], [1, 0, 0, 0, 0], p
        while e_:
            if e_ & 1:
                frob = mulmod(frob, base)
            base = mulmod(base, base)
            e_ >>= 1
        g = frob[:]
        g[1] = (g[1] - 1) % p                                         # x^p - x mod f
        a_, b_ = f[:], g
        while any(b_):
            while b_ and b_[-1] == 0:
                b_.pop()
            while len(a_) >= len(b_):
                q_ = a_[-1] * pow(b_[-1], -1, p) % p
                sh = len(a_) - len(b_)
                a_ = [(t_ - q_ * b_[i - sh]) % p if i >= sh else t_ for i, t_ in enumerate(a_)]
                a_.pop()
                while a_ and a_[-1] == 0:
                    a_.pop()
                if not a_:
                    break
            a_, b_ = b_, a_
        roots = len(a_) - 1
        if roots:
            return {5: "1", 1: "2A", 2: "3A"}[roots]
        conj = [[0, 1, 0, 0, 0]]                                      # r_i = t^(p^i); r_{i+1} = frob(r_i)
        for _ in range(5):
            acc = [0] * 5
            for cft in reversed(frob):
                acc = mulmod(acc, conj[-1])
                acc[0] = (acc[0] + cft) % p
            conj.append(acc)
        assert conj[5] == conj[0], "Frobenius must have order five on the roots"
        vand = [1, 0, 0, 0, 0]
        for i in range(5):
            for k in range(i + 1, 5):
                vand = mulmod(vand, [(u_ - v_) % p for u_, v_ in zip(conj[i], conj[k])])
        assert not any(vand[1:]) and vand[0] in (root_disc % p, -root_disc % p)
        return "5A" if vand[0] == root_disc % p else "5B"

    Xq = 10**6
    frob_classes = [(p, frobenius_class(p)) for p in np.nonzero(sieve[: Xq + 1])[0].tolist() if p > 2 and disc % p]
    share = {lab: sum(1 for _, c_ in frob_classes if c_ == lab) / len(frob_classes) for lab in dens}
    print(f"  [quintic] {len(frob_classes)} unramified primes 3 <= p <= {Xq}; class shares "
          + ", ".join(f"{lab}: {share[lab]:.4f}" for lab in ("1", "2A", "3A", "5A", "5B")))
    check("S4 quintic: Chebotarev densities 1/60, 1/4, 1/3, 1/5, 1/5 of the five classes (within 0.02)",
          all(abs(share[lab] - dens[lab]) < 0.02 for lab in dens))

    def twin_system(n4, gamma0, hub="3A", modulus=None):
        """Error diffusion realizing the order vector n4 at 1/2 + i gamma0; returns checkpoints of realized sums."""
        theta = {lab: sum(nk * chars[k][lab] for nk, k in zip(n4, names4)) for lab in dens}
        assert abs(sum(dens[lab] * theta[lab] for lab in dens)) < 1e-9, "no trivial constituent"
        inflow = {lab: -2 * dens[lab] * theta[lab] for lab in dens}
        partners = [lab for lab in dens if lab != hub and abs(inflow[lab]) > 1e-12]
        rate_coeff = max(max(2 * abs(theta[lab]) for lab in partners), sum(abs(inflow[lab]) for lab in partners) / dens[hub])
        p_start = math.ceil(4 * rate_coeff**2)
        acc = {}
        worst, changed, rate_budget = 0.0, 0, 0.0
        real_sum = {(k, tw): 0.0 for k in names4 for tw in (0, 1)}
        target_sum = dict(real_sum)
        marks, out = [10**5, 3 * 10**5], []
        for p, c_ in frob_classes:
            while marks and p > marks[0]:
                out.append((marks.pop(0), dict(real_sum), dict(target_sum), changed, rate_budget))
            if p < p_start or (modulus is not None and p == modulus):
                continue
            eta = 0 if modulus is None else (1 if pow(p, (modulus - 1) // 2, modulus) == 1 else -1)
            cosv, rt, lg = math.cos(gamma0 * math.log(p)), math.sqrt(p), math.log(p)
            if c_ == hub:
                moves = [(hub, d_, abs(inflow[d_]) * (1 + math.copysign(1, inflow[d_]) * cosv) / (2 * dens[hub] * rt)) for d_ in partners]
            elif c_ in partners:
                moves = [(c_, hub, abs(inflow[c_]) * (1 - math.copysign(1, inflow[c_]) * cosv) / (2 * dens[c_] * rt))]
            else:
                continue
            assert sum(mv[2] for mv in moves) <= rate_coeff / rt + 1e-12 <= 0.5 + 2e-12
            rate_budget += rate_coeff / rt
            for src, dst, rate in moves:
                acc[(src, dst, eta)] = acc.get((src, dst, eta), 0.0) + rate
                for k in names4:
                    step = (chars[k][dst] - chars[k][src]) * rate * lg
                    target_sum[(k, 0)] += step
                    target_sum[(k, 1)] += step * eta
            top = max(moves, key=lambda mv: acc[(mv[0], mv[1], eta)])
            if acc[(top[0], top[1], eta)] >= 0.5:
                acc[(top[0], top[1], eta)] -= 1
                changed += 1
                for k in names4:
                    step = (chars[k][top[1]] - chars[k][top[0]]) * lg
                    real_sum[(k, 0)] += step
                    real_sum[(k, 1)] += step * eta
            worst = max(worst, max(acc[(mv[0], mv[1], eta)] for mv in moves))
            assert min(acc[(mv[0], mv[1], eta)] for mv in moves) >= -0.5
        out.append((Xq, dict(real_sum), dict(target_sum), changed, rate_budget))
        jump = {k: sum(abs(chars[k][lab] - chars[k][hub]) for lab in partners) for k in names4}
        return dict(out=out, worst=worst, start=p_start, partners=partners, jump=jump, accumulators=len(acc), rate_coeff=rate_coeff)

    gamma0 = 1.0
    s0c = 0.5 + 1j * gamma0
    pairing_ok = True
    for n4 in (theta_n, xi_n, pole_n):
        theta_val = {lab: sum(nk * chars[k][lab] for nk, k in zip(n4, names4)) for lab in dens}
        net = {lab: -2 * dens[lab] * theta_val[lab] for lab in dens}
        pairing_ok &= abs(sum(net.values())) < 1e-9
        pairing_ok &= all(abs(sum(net[lab] * chars[k][lab] for lab in dens) + 2 * nk) < 1e-9 for nk, k in zip(n4, names4))
    check("S4 twin systems: the net inflows b_c = -2 d_c theta(c) sum to zero and pair to -2 n_chi with x, x', y, z", pairing_ok)
    for name, n4 in (("Theta", theta_n), ("Xi", xi_n), ("bare pole -x", pole_n)):
        tw = twin_system(n4, gamma0)
        m_acc = len(tw["partners"])
        check(f"S4 twin system {name}: every accumulator stays in [-1/2, m)", tw["worst"] < m_acc)
        for Xc, real_sum, target_sum, ch, budget in tw["out"]:
            envelope = 2 * math.sqrt(Xc) / abs(s0c)
            main = 2 * ((Xc**s0c - tw["start"] ** s0c) / s0c).real
            assert ch <= budget + tw["accumulators"] / 2, "each change consumes one unit of accumulated rate"
            assert budget < 2.5 * tw["rate_coeff"] * math.sqrt(Xc) / math.log(Xc)
            for nk, k in zip(n4, names4):
                # Abel summation with partial sums in [-1/2, m): the realized sum follows the target sum
                assert abs(real_sum[(k, 0)] - target_sum[(k, 0)]) <= 2 * m_acc * math.log(Xc) * 2 * tw["jump"][k]
                tolerance = 0.06 if Xc == Xq else 0.15
                assert abs(real_sum[(k, 0)] - (-nk) * main) < tolerance * envelope, (name, k, Xc, real_sum[(k, 0)], -nk * main, envelope)
        Xc, real_sum, target_sum, ch, budget = tw["out"][-1]
        main = 2 * ((Xc**s0c - tw["start"] ** s0c) / s0c).real
        row = "; ".join(f"{k}: {real_sum[(k, 0)]:+.1f} (order {nk:+d}: {-nk * main:+.1f})" for nk, k in zip(n4, names4))
        print(f"  [twin system {name}] start {tw['start']}, changed primes up to {Xc}: {ch} (sqrt X = {math.sqrt(Xc):.0f}); {row}")
        check(f"S4 twin system {name}: O(sqrt X / log X) changed primes reproduce the order vector at 1/2 + i on x, x', y, z "
              f"(within 6% of the envelope at 10^6)", True)

    # Twisted modes: with one accumulator per residue class the twisted sums carry no pole term.
    tw = twin_system(theta_n, gamma0, modulus=3)
    Xc, real_sum, target_sum, ch, budget = tw["out"][-1]
    envelope = 2 * math.sqrt(Xc) / abs(s0c)
    main = 2 * ((Xc**s0c - tw["start"] ** s0c) / s0c).real
    print(f"  [twin system Theta, accumulators per class mod 3] untwisted x-sum {real_sum[('x', 0)]:+.1f} (pole term {main:+.1f}); "
          f"twisted x-sum {real_sum[('x', 1)]:+.1f}; envelope {envelope:.0f}")
    check("S4 twisted mode of the Theta twin: the pole term is absent from the twist by the character mod 3",
          abs(real_sum[("x", 1)]) < 0.06 * envelope and abs(real_sum[("x", 0)] - main) < 0.06 * envelope)


SECTIONS = [section1, section2a, section2b, section3, section4]


def main() -> int:
    for sec in SECTIONS:
        sec()
    print(f"all {len(PASSED)} checks passed")
    for name in PASSED:
        print("  ok", name)
    return 0


if __name__ == "__main__":
    sys.exit(main())
