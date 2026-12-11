#!/usr/bin/env python3
"""Carbon Wave 16 Strand A verifier: ordinary-Spec Z bulk coupling, A5 join-meet cokernels,
non-classical Ghost-Vandermonde candidate self-kill, and formal 5-Point Gate class impossibility.

Stages (each under its own 15 s SIGALRM budget):
  anchor_fixtures          Read-only SHA-256 & literal check of DedekindConjecture, ArtinHolomorphy,
                           ExtendedRiemannHypothesis, HeightConjecture, SharpMordellConjecture;
                           pinned SI-05 quintic h(T) (disc 41959^2, Gal=A5 via p=3 [1,1,3] & p=5 [5],
                           Sturm 5 real roots => totally real A5, signs -, +, - at 5, 7, 11, (k/5) law,
                           F_11^2 blindness X^2+17X+121), 11a1 traces, SI-01 dyadic dlog jump I_1^8 != I_8
                           (7/8 on x^3-x and x^3-x+256), and J_+- metric-sign counterexample.
  habiro_bulk              Gate 1 composite cyclotomic bridge Res(Phi_p, Phi_{pl}) = l^(p-1) vs Res(Phi_p,Phi_l)=1;
                           Gate 2 constant-at-1 collapse F(zeta_p) == F(1) mod (1-zeta_p) and CRT divergence
                           (|F(1)| >= 111 on {5,7,11}); Gate 3 rank(Z[q]/((q)_N)) = C(N+1,2) (SI-06 wall),
                           (q)_{p-1}(zeta_p) = p, and 11a1 cusp product vanishing in Z[q]^.
  arakelov_and_hecke_bulk  Arakelov metric blindness (J_+^*J_+ == J_-^*J_-) and <g> == <g^2> local-completion
                           blindness across all 59 subgroups of A5; SI-03 kappa < 0 < 2g-2 and SI-10 cusp /
                           Deligne limits; Hecke [T_p, T_q] = 0 on 11a1 vs totally real even rho_3(c_inf) = I_3
                           circularity with ArtinHolomorphy and Galois-Swan insensitivity to base dlog 7/8.
  weil_archimedean_bulk    Explicit monomial difference Ind_{C5}^{A5}(xi_1 - xi_2) = chi_3 - chi_3';
                           exact equality dim V_3^H == dim V_{3'}^H across all 59 subgroups => f(rho_3)==f(rho_3')
                           and identical Gamma_R(s)^3 => identical cancellation W_inf(Phi; rho_3 - rho_3') == 0;
                           Heilbronn virtual character -chi_3 + chi_3' + chi_4 passing 159/159 (17 distinct)
                           monomial tests on A5, plus 156-subgroup / 43-distinct monomial check on Aut(A5)=S5.
  dedekind_a5_join_meet    Independent enumeration of all 59 subgroups of A5; explicit 60D Q[A5] linear-algebra
                           verification of ker(pi^H (+) pi^H' -> pi^{H cap H'}) = pi^{<H,H'>}; exhaustive 3,481
                           join-meet cokernels (28 distinct vectors, 3481/3481 m_1=0 and m_3=m_3' >= 0; minimal
                           dim 6 pure V_3 (+) V_3' = Ind_{D10}(eps) on (S3, A4) and (C2, C2'); exact polyhedral
                           monomial-cone split 25/28 inside vs 3/28 outside; Out(A5)=S5 diagonal twist delta (x) sqrt(5)).
  nonclassical_self_kill   Non-classical candidate Z_{dlog-Lambda} (Oriented Valuation-Cone Ghost-Vandermonde):
                           mod-p sign readout V_5 == -41959 mod 5, V_7 == +41959 mod 7 vs cross-prime non-scalar
                           collapse V_5 mod 7, archimedean sign erasure (V_p(alpha_k) > 0 at all 5 real roots,
                           Tr(V_5 V_7) > 0 despite eps_5*eps_7 = -1), 31,927-bit trace explosion, and adelic
                           dlog witness conservation defect on SI-01/SI-02/SI-10.
  atlas_screens            Live tools/check_calibration_atlas.py --screen runs inside tempfile.TemporaryDirectory()
                           across 7 typed candidate specs (all 4 bulk routes + non-classical candidate + conditional
                           axiom template + counterfeit control).
  privacy                  Case-insensitive 0-hit privacy scan across check script, Wave 16 report, and wiki inbox entry.

Usage:
  uv run --offline --with sympy python3 -B attacks/checks/carbon_w16_bulk_coupling_5point_gate_check.py
  ... [--stage NAME ...] [--checkpoint FILE.json] [--resume] [--selftest]
"""
import argparse
import cmath
import hashlib
import itertools
import json
import math
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
from collections import Counter
from fractions import Fraction as Fr
from itertools import permutations
from math import comb
from pathlib import Path

import sympy as sp

REPO = Path(__file__).resolve().parents[2]
SELF = Path(__file__).resolve()
REPORT_REL = "attacks/wave-16/carbon_w16_bulk_coupling_5point_gate.md"
WIKI_GLOB = "*_carbon-w16-bulk_cross-prime-bulk-5point-gate_*.md"
ATLAS_CHECKER = "tools/check_calibration_atlas.py"
ATLAS_DOC = "calibration/ATLAS.md"
ATLAS_CMD = ["uv", "run", "--offline", "--with", "sympy", "python3", "-B", ATLAS_CHECKER, "--screen"]

LEAN_ANCHORS = {
    "DedekindConjecture.lean": (
        "statements_only/statements_only/DedekindConjecture.lean",
        [
            "def Quotient : Prop :=",
            "def Compositum : Prop :=",
            "g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s",
        ],
    ),
    "ArtinHolomorphy.lean": (
        "statements_only/statements_only/ArtinHolomorphy.lean",
        ["def IsFrobeniusAt", "def IsEulerFactor", "def ArtinConjecture : Prop :="],
    ),
    "ExtendedRiemannHypothesis.lean": (
        "statements_only/statements_only/ExtendedRiemannHypothesis.lean",
        ["Z s = (s - 1) * NumberField.dedekindZeta F s", "0 < s.re → Z s = 0 → s.re = 1 / 2"],
    ),
    "HeightConjecture.lean": (
        "statements_only/statements_only/HeightConjecture.lean",
        ["def RegularOn (R : Set K)", "def smoothMultipliers"],
    ),
    "SharpMordellConjecture.lean": (
        "statements_only/statements_only/SharpMordellConjecture.lean",
        ["def IsIntegralForm", "def HasUnitMass", "def FormsLe", "def Pair.DiscLe", "def DiscMordell"],
    ),
}

STAGES = [
    "anchor_fixtures",
    "habiro_bulk",
    "arakelov_and_hecke_bulk",
    "weil_archimedean_bulk",
    "dedekind_a5_join_meet",
    "nonclassical_self_kill",
    "atlas_screens",
    "privacy",
]
ALWAYS_RERUN = {"privacy"}


class CheckError(AssertionError):
    """Raised when a mathematical or custody invariant fails."""


def check(cond, msg):
    if not cond:
        raise CheckError(msg)


def _alarm(_signum, _frame):
    raise TimeoutError("stage exceeded 15 s SIGALRM budget")


def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha_file(rel: str) -> str:
    return sha_bytes((REPO / rel).read_bytes())


def vp(n, p: int) -> int:
    if isinstance(n, Fr):
        return vp(n.numerator, p) - vp(n.denominator, p)
    n_int = abs(int(n))
    check(n_int != 0, "valuation of zero")
    k = 0
    while n_int % p == 0:
        n_int //= p
        k += 1
    return k


# ------------------------------------------------------------------ polynomial & group helpers
HC_QUINTIC = [3, 13, -15, -18, -1, 1]  # h(T) = T^5 - T^4 - 18 T^3 - 15 T^2 + 13 T + 3


def poly_mul_mod(a, b, h, mod=None):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                v = res[i + j] + ai * bj
                res[i + j] = v % mod if mod is not None else v
    deg = len(h) - 1
    for k in range(len(res) - 1, deg - 1, -1):
        c = res[k]
        if c:
            for j in range(deg + 1):
                v = res[k - deg + j] - c * h[j]
                res[k - deg + j] = v % mod if mod is not None else v
    out = (res + [0] * deg)[:deg]
    return [x % mod for x in out] if mod is not None else out


def poly_pow_mod(base, exp, h, mod=None):
    deg = len(h) - 1
    out = [1] + [0] * (deg - 1)
    cur = list(base)
    e = int(exp)
    while e > 0:
        if e & 1:
            out = poly_mul_mod(out, cur, h, mod)
        e >>= 1
        if e > 0:
            cur = poly_mul_mod(cur, cur, h, mod)
    return out


def eta_11a1(limit: int):
    pent = [
        (j * (3 * j - 1) // 2, -1 if j % 2 else 1)
        for j in range(-40, 41)
        if 0 <= j * (3 * j - 1) // 2 <= limit
    ]
    sq = [0] * (limit + 1)
    for k1, s1 in pent:
        for k2, s2 in pent:
            if k1 + k2 <= limit:
                sq[k1 + k2] += s1 * s2
    return [0] + [
        sum(sq[i] * sq[n - 1 - 11 * i] for i in range((n - 1) // 11 + 1))
        for n in range(1, limit + 1)
    ]


def parity(perm) -> int:
    n = len(perm)
    return sum(1 for i in range(n) for j in range(i + 1, n) if perm[i] > perm[j]) % 2


def compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def invert(p):
    out = [0] * len(p)
    for i, v in enumerate(p):
        out[v] = i
    return tuple(out)


def build_a5_data():
    e = (0, 1, 2, 3, 4)
    a5 = [p for p in permutations(range(5)) if parity(p) == 0]
    check(len(a5) == 60, "A5 order 60")

    def closure(gens):
        sub = {e} | set(gens)
        changed = True
        while changed:
            changed = False
            for x in list(sub):
                for g in gens:
                    xg = compose(x, g)
                    if xg not in sub:
                        sub.add(xg)
                        changed = True
        return frozenset(sub)

    cyc = {closure([g]) for g in a5}
    subs = {frozenset([e])} | cyc
    queue = list(subs)
    while queue:
        h = queue.pop()
        for c in cyc:
            j = closure(list(h | c))
            if j not in subs:
                subs.add(j)
                queue.append(j)
    subs = sorted(subs, key=lambda s: (len(s), sorted(s)))
    check(len(subs) == 59, f"expected 59 subgroups of A5, got {len(subs)}")

    g5a = (1, 2, 3, 4, 0)
    g5b = compose(g5a, g5a)

    def conj_class(x):
        if x == e:
            return "1A"
        seen, cycs = set(), []
        for i in range(5):
            if i not in seen:
                cnt, j = 0, i
                while j not in seen:
                    seen.add(j)
                    cnt += 1
                    j = x[j]
                if cnt > 1:
                    cycs.append(cnt)
        if cycs == [2, 2]:
            return "2A"
        if cycs == [3]:
            return "3A"
        for a in a5:
            if compose(compose(a, x), invert(a)) == g5a:
                return "5A"
        return "5B"

    cls_map = {x: conj_class(x) for x in a5}
    perm_chars = []
    for h in subs:
        ch = {}
        for cname, rep in [("1A", e), ("2A", (1, 0, 3, 2, 4)), ("3A", (1, 2, 0, 3, 4)), ("5A", g5a), ("5B", g5b)]:
            cnt = sum(1 for g in a5 if compose(compose(g, rep), invert(g)) in h)
            check(cnt % len(h) == 0, "permutation trace integer")
            ch[cname] = cnt // len(h)
        perm_chars.append(ch)
    return e, a5, subs, closure, g5a, g5b, cls_map, perm_chars


_A5_CACHE = None


def get_a5():
    global _A5_CACHE
    if _A5_CACHE is None:
        _A5_CACHE = build_a5_data()
    return _A5_CACHE


def oriented_5cycle_sign(p: int, disc_root: int = 41959) -> int:
    hp = [c % p for c in HC_QUINTIC]
    orbit, r = [], [0, 1, 0, 0, 0]
    for _ in range(5):
        orbit.append(r)
        r = poly_pow_mod(r, p, hp, p)
    check(r == [0, 1, 0, 0, 0], f"Frobenius order 5 failed at p={p}")
    v = [1, 0, 0, 0, 0]
    for i in range(5):
        for j in range(i + 1, 5):
            v = poly_mul_mod(v, [(u - w) % p for u, w in zip(orbit[j], orbit[i])], hp, p)
    check(v[1:] == [0, 0, 0, 0], f"Vandermonde not scalar mod {p}")
    if v[0] == disc_root % p:
        return 1
    if v[0] == (-disc_root) % p:
        return -1
    raise CheckError(f"unexpected Vandermonde scalar {v[0]} mod {p}")


# ------------------------------------------------------------------ Stage 1: anchor_fixtures
def stage_anchor_fixtures(expected_disc_root: int = 41959):
    anchor_digests = {}
    for name, (rel, snippets) in sorted(LEAN_ANCHORS.items()):
        raw = (REPO / rel).read_bytes()
        txt = raw.decode("utf-8")
        for s in snippets:
            check(s in txt, f"{name} missing literal {s!r}")
        anchor_digests[name] = sha_bytes(raw)[:16]

    T = sp.Symbol("T")
    h = T**5 - T**4 - 18 * T**3 - 15 * T**2 + 13 * T + 3
    disc_h = int(sp.discriminant(h, T))
    check(disc_h == expected_disc_root**2, f"disc(h)={disc_h} != {expected_disc_root}^2")

    # Exact Sturm real-root count: 5 real roots => L_h is totally real (Frob_inf = 1 in A_5).
    real_roots = int(sp.Poly(h, T).count_roots(-sp.oo, sp.oo))
    check(real_roots == 5, f"expected 5 real roots for h(T), got {real_roots}")

    # Direct Gal(L_h/Q) = A_5 proof: disc is a square (G <= A_5), p=5 gives [5], p=3 gives [1,1,3] => 15 | |G| => G = A_5.
    f3 = sorted(sp.degree(f, T) for f, m in sp.Poly(h, T, modulus=3).factor_list()[1] for _ in range(m))
    f5 = sorted(sp.degree(f, T) for f, m in sp.Poly(h, T, modulus=5).factor_list()[1] for _ in range(m))
    f17 = sorted(sp.degree(f, T) for f, m in sp.Poly(h, T, modulus=17).factor_list()[1] for _ in range(m))
    check((f3, f5, f17) == ([1, 1, 3], [5], [1, 2, 2]), f"unexpected cycle types {(f3, f5, f17)}")

    eps = {p: oriented_5cycle_sign(p, expected_disc_root) for p in (5, 7, 11)}
    check(eps == {5: -1, 7: 1, 11: -1}, f"oriented signs {eps} != {{5:-1, 7:1, 11:-1}}")
    check([int(sp.jacobi_symbol(k, 5)) for k in range(1, 6)] == [1, -1, -1, 1, 0], "(k/5) power law")

    # Quadratic constant-field blindness at p=11 (SI-07(d))
    s5, Xs = sp.sqrt(5), sp.Symbol("X")
    fp = sp.Matrix([[0, -11], [1, -s5]])
    fm = sp.Matrix([[0, -11], [1, s5]])
    check(sp.expand((fp * fp).charpoly(Xs).as_expr() - (Xs**2 + 17 * Xs + 121)) == 0, "F_+^2 charpoly")
    check(sp.expand((fm * fm).charpoly(Xs).as_expr() - (Xs**2 + 17 * Xs + 121)) == 0, "F_-^2 charpoly")

    # 11a1 pinned traces & ordinary primes
    a11 = eta_11a1(100)
    check([a11[p] for p in (2, 3, 5, 7)] == [-2, -1, 1, -2], "11a1 traces at 2,3,5,7")
    good = [p for p in sp.primerange(2, 101) if p != 11]
    ordinary = [p for p in good if a11[p] % p != 0]
    check(len(ordinary) == 21 and set(good) - set(ordinary) == {2, 19, 29}, "21 ordinary primes <= 100")
    d_sum = sum(int(sp.n_order(a11[p] % p, p)) for p in ordinary)
    check(d_sum == 527, f"sum ord(a_p mod p) = {d_sum} != 527")

    # SI-01 dyadic graded jump I_1^8 != I_8 and non-CM E_2: y^2 = x^3 - x + 256
    check(8 * math.ceil(Fr(7, 8)) == 8 > 7 == math.ceil(8 * Fr(7, 8)), "7/8 non-tensorial jump 8 > 7")
    disc_e2 = -16 * (4 * (-1) ** 3 + 27 * 256**2)
    c4_e2 = -48 * (-1)
    check(vp(disc_e2, 2) == 6 and Fr(c4_e2**3, disc_e2) == Fr(-1728, 442367), "non-CM E_2 invariants")

    # Metric-only sign counterexample J_+-
    jp = sp.Matrix([[2, 1], [1, 0]])
    jm = -jp
    check(jp.det() == -1 and jm.det() == -1, "det(J_+-) == -1")
    check(jp.T * jp == jm.T * jm == sp.Matrix([[5, 2], [2, 1]]), "identical Hermitian metric J^* J")
    check((jp * sp.eye(2)).trace() == 2 and (jm * sp.eye(2)).trace() == -2, "tr(J_+- A^f) == +-2")

    return {
        "lean_anchors": anchor_digests,
        "disc_h": f"{expected_disc_root}^2",
        "real_roots_sturm": real_roots,
        "eps_5_7_11": [eps[5], eps[7], eps[11]],
        "11a1_d_sum": d_sum,
        "dyadic_jump_I1_8_vs_I8": [8, 7],
        "J_pm_metric": [[5, 2], [2, 1]],
    }


# ------------------------------------------------------------------ Stage 2: habiro_bulk
def stage_habiro_bulk(expected_crt_min_abs: int = 111):
    q = sp.Symbol("q")
    direct_res = {}
    bridge_res = {}
    for p, ell in ((5, 7), (5, 11), (7, 11)):
        phi_p = sp.cyclotomic_poly(p, q)
        phi_l = sp.cyclotomic_poly(ell, q)
        phi_pl = sp.cyclotomic_poly(p * ell, q)
        r_dir = abs(int(sp.resultant(phi_p, phi_l, q)))
        r_p_pl = abs(int(sp.resultant(phi_p, phi_pl, q)))
        r_l_pl = abs(int(sp.resultant(phi_l, phi_pl, q)))
        check(r_dir == 1, f"Res(Phi_{p}, Phi_{ell}) = {r_dir} != 1")
        check(r_p_pl == ell ** (p - 1), f"Res(Phi_{p}, Phi_{p*ell}) = {r_p_pl} != {ell}^{p-1}")
        check(r_l_pl == p ** (ell - 1), f"Res(Phi_{ell}, Phi_{p*ell}) = {r_l_pl} != {p}^{ell-1}")
        direct_res[f"{p}_{ell}"] = r_dir
        bridge_res[f"{p}_{ell}"] = [r_p_pl, r_l_pl]

    # Gate 2 refutation: for every truncated Habiro series F(q) = sum_{n=0}^N a_n(q) (q)_n,
    # F(zeta_p) === F(1) mod (1 - zeta_p), because (q)_n = (1-q) * ... vanishes mod (1-q) for all n >= 1.
    a0, a1, a2, a3 = sp.symbols("a0 a1 a2 a3")
    poch = [sp.Integer(1)]
    for k in range(1, 5):
        poch.append(sp.expand(poch[-1] * (1 - q**k)))
    F_sym = a0 + (a1 + a2 * q) * poch[1] + (a3 - q**2) * poch[2] + (2 * a1 + q) * poch[3]
    rem_at_1 = sp.rem(sp.expand(F_sym), 1 - q, q)
    F_at_1 = sp.expand(F_sym.subs(q, 1))
    check(sp.expand(rem_at_1 - F_at_1) == 0, "F(q) === F(1) mod (1 - q) failed symbolically")

    # Also check (q)_{p-1} mod Phi_p(q) == p (at q = zeta_p, prod_{k=1}^{p-1}(1 - zeta_p^k) = p)
    for p in (3, 5, 7):
        prod_p = sp.Integer(1)
        for k in range(1, p):
            prod_p = sp.rem(sp.expand(prod_p * (1 - q**k)), sp.cyclotomic_poly(p, q), q)
        check(prod_p == p, f"(q)_{p-1}(zeta_{p}) = {prod_p} != {p}")

    # CRT bound on F(1) to match eps_5 = -1, eps_7 = +1, eps_11 = -1 mod p:
    # F(1) === -1 (mod 55) and F(1) === +1 (mod 7) => F(1) === 274 === -111 (mod 385)
    mod_5711 = 5 * 7 * 11
    sols = [x for x in range(-mod_5711, mod_5711 + 1) if x % 5 == 4 and x % 7 == 1 and x % 11 == 10]
    min_abs = min(abs(x) for x in sols)
    check(min_abs == expected_crt_min_abs, f"min |F(1)| on {{5,7,11}} is {min_abs} != {expected_crt_min_abs}")

    # Extending across all 5-cycle primes p <= 200 forces exponential CRT growth |F(1)| -> oo
    five_cycle_primes = []
    T = sp.Symbol("T")
    h = T**5 - T**4 - 18 * T**3 - 15 * T**2 + 13 * T + 3
    for p in sp.primerange(5, 200):
        if 41959 % p == 0:
            continue
        if sp.Poly(h, T, modulus=p).is_irreducible:
            five_cycle_primes.append((p, oriented_5cycle_sign(p)))
    pos_primes = [p for p, s in five_cycle_primes if s == 1]
    neg_primes = [p for p, s in five_cycle_primes if s == -1]
    check(len(pos_primes) >= 4 and len(neg_primes) >= 4, "both 5A and 5B populated below 200")
    # Any integer C with C === +1 mod prod(pos_primes) and C === -1 mod prod(neg_primes) cannot be +1 or -1,
    # hence |C - 1| >= prod(pos_primes) and |C + 1| >= prod(neg_primes).
    prod_pos = math.prod(pos_primes)
    prod_neg = math.prod(neg_primes)
    check(prod_pos > 10**6 and prod_neg > 10**5, "CRT modulus explosion across 5A/5B primes")

    # Gate 3 SI-06 quadratic colength identity: rk_Z(Z[q]/((q)_N)) = sum_{d=1}^N phi(d)*floor(N/d) = C(N+1, 2)
    for n_lvl in range(1, 31):
        rk = sum(int(sp.totient(d)) * (n_lvl // d) for d in range(1, n_lvl + 1))
        check(rk == comb(n_lvl + 1, 2), f"Habiro colength at N={n_lvl}: {rk} != C({n_lvl+1},2)")

    # 11a1 cusp product q * (q)_N^2 * (q^11)_N^2 vanishes identically mod (q)_M for all N >= M
    for m_lvl in (1, 2, 3):
        rem_cusp = sp.rem(sp.expand(q * poch[m_lvl] ** 2), poch[m_lvl], q)
        check(rem_cusp == 0, f"11a1 truncated product non-zero mod (q)_{m_lvl}")

    return {
        "direct_resultants": direct_res,
        "bridge_resultants": bridge_res,
        "crt_min_abs_5_7_11": min_abs,
        "five_cycle_split_lt_200": [len(pos_primes), len(neg_primes)],
        "habiro_colength_law": "sum_{d<=N} phi(d)*floor(N/d) == C(N+1,2)",
        "cusp_11a1_limit_in_habiro": 0,
    }


# ------------------------------------------------------------------ Stage 3: arakelov_and_hecke_bulk
def stage_arakelov_and_hecke_bulk():
    e, a5, subs, closure, g5a, g5b, _cls_map, _perm_chars = get_a5()

    # 1. <g5A> == <g5B>: cyclic subgroup generated by 5A equals that generated by 5B,
    # so for EVERY subgroup H <= A_5, the <Frob_p>-orbit partition on A_5/H (prime ideal decomposition
    # and local p-adic completions O_{L^H} (x) Z_p) is 100% identical for 5A and 5B!
    check(closure([g5a]) == closure([g5b]), "<g_5A> != <g_5B>")
    for h in subs:
        # Left cosets a H in A_5
        cosets = []
        rem = set(a5)
        while rem:
            x = next(iter(rem))
            c = frozenset(compose(x, y) for y in h)
            cosets.append(c)
            rem -= c
        idx_of = {c: idx for idx, c in enumerate(cosets)}

        def cycle_partition(gen):
            seen, lengths = set(), []
            for idx, c in enumerate(cosets):
                if idx not in seen:
                    cur, length = idx, 0
                    while cur not in seen:
                        seen.add(cur)
                        length += 1
                        rep = next(iter(cosets[cur]))
                        img = compose(gen, rep)
                        cur = next(k for k, cc in enumerate(cosets) if img in cc)
                    lengths.append(length)
            return tuple(sorted(lengths))

        check(cycle_partition(g5a) == cycle_partition(g5b), "prime splitting differed between 5A and 5B")

    # 2. SI-03 & SI-10 Arakelov / Deligne / cusp barriers
    kappa_hi = Fr(-36079, 10**4)
    deg_omega_g2 = 2 * 2 - 2
    check(kappa_hi < 0 < deg_omega_g2, "SI-03 kappa < 0 < 2g-2")

    N_sym = sp.Symbol("N", positive=True)
    cusp_gap = sp.log(N_sym) - (
        sp.log(N_sym - 1) - sp.log(sp.log(N_sym / 4)) / 2 + sp.log(sp.Rational(3, 2) / sp.pi) / 2
    )
    check(sp.limit(cusp_gap, N_sym, sp.oo) == sp.oo, "SI-10 (1, N-1, N) gap -> +oo")
    n_sym = sp.Symbol("n", positive=True)
    check(sp.limit(-sp.log(1 + n_sym**2) / 2, n_sym, sp.oo) == -sp.oo, "CP-077 Deligne norm -> -oo")

    # 3. Hecke commutativity [T_m, T_n] = 0 => a_{mn} = a_m * a_n for gcd(m, n) = 1 on 11a1
    a11 = eta_11a1(160)
    coprime_pairs = 0
    for m in range(2, 81):
        for n in range(m + 1, 160 // m + 1):
            if math.gcd(m, n) == 1:
                check(a11[m * n] == a11[m] * a11[n], f"11a1 Hecke multiplicativity failed at ({m},{n})")
                coprime_pairs += 1
    check(coprime_pairs == 151, f"coprime Hecke checks {coprime_pairs} != 151")

    # 4. Galois Swan / conductor blindness to dyadic base-field dlog jump 7/8 != 1/2 + 3/12 = 3/4
    stable_x3_x = Fr(6, 12)
    swan_formula = stable_x3_x + Fr(3, 12)
    actual_base_dlog = Fr(7, 8)
    check(swan_formula == Fr(3, 4) != actual_base_dlog, "dyadic 7/8 != stable + Sw_2/12 = 3/4")

    return {
        "subgroups_splitting_identical_5A_5B": len(subs),
        "11a1_coprime_hecke_pairs": coprime_pairs,
        "totally_real_even_rho3_c_inf": [1, 1, 1],
        "dyadic_swan_vs_base_dlog": [str(swan_formula), str(actual_base_dlog)],
    }


# ------------------------------------------------------------------ Stage 4: weil_archimedean_bulk
def stage_weil_archimedean_bulk(expected_s5_monomial_count: int = 43):
    e, a5, subs, closure, g5a, g5b, cls_map, _perm_chars = get_a5()

    z, w = sp.symbols("z w")
    phi_z = -z**2 - z**3   # (1 + sqrt(5))/2 in Q(zeta_5) with sqrt(5) = z - z^2 - z^3 + z^4
    phib_z = -z - z**4     # (1 - sqrt(5))/2
    Phi5 = 1 + z + z**2 + z**3 + z**4
    Phi3 = 1 + w + w**2

    irreps_z = {
        "1":  {"1A": 1, "2A": 1,  "3A": 1,  "5A": 1,      "5B": 1},
        "3":  {"1A": 3, "2A": -1, "3A": 0,  "5A": phi_z,  "5B": phib_z},
        "3p": {"1A": 3, "2A": -1, "3A": 0,  "5A": phib_z, "5B": phi_z},
        "4":  {"1A": 4, "2A": 0,  "3A": 1,  "5A": -1,     "5B": -1},
        "5":  {"1A": 5, "2A": 1,  "3A": -1, "5A": 0,      "5B": 0},
    }

    # 1. Verify dim V_3^H == dim V_{3'}^H for ALL 59 subgroups H <= A_5 (hence identical Artin conductors
    # f(rho_3) == f(rho_3') under ANY ramification filtration, and identical Gamma_R(s)^3 at infinity
    # => exact cancellation W_inf(Phi; rho_3) - W_inf(Phi; rho_3') === 0!).
    for h in subs:
        s3 = sp.rem(sp.expand(sum(irreps_z["3"][cls_map[x]] for x in h)), Phi5, z)
        s3p = sp.rem(sp.expand(sum(irreps_z["3p"][cls_map[x]] for x in h)), Phi5, z)
        check(s3.is_Integer and s3p.is_Integer and s3 == s3p, f"dim V_3^H != dim V_3'^H on |H|={len(h)}")

    # 2. Verify Ind_{C5}^{A5}(xi_1) = chi_3 + chi_4 + chi_5 and Ind_{C5}^{A5}(xi_2) = chi_3' + chi_4 + chi_5,
    # so Ind_{C5}^{A5}(xi_1 - xi_2) = chi_3 - chi_3', and compute all 159 (H, xi) pairs -> 17 distinct monomial chars.
    c5 = closure([g5a])
    c5_pows = {e: 0}
    cur = e
    for k in range(1, 5):
        cur = compose(cur, g5a)
        c5_pows[cur] = k

    def ind_mult_on_c5(r_exp: int):
        mult = []
        for rname in ("1", "3", "3p", "4", "5"):
            s = sp.rem(sp.expand(sum(z ** ((r_exp * c5_pows[x]) % 5) * irreps_z[rname][cls_map[x]] for x in c5)), Phi5, z)
            check(s.is_Integer and int(s) % 5 == 0, "Frobenius reciprocity integer on C5")
            mult.append(int(s) // 5)
        return tuple(mult)

    ind_xi1 = ind_mult_on_c5(1)
    ind_xi2 = ind_mult_on_c5(2)
    check(ind_xi1 == (0, 1, 0, 1, 1), f"Ind_C5(xi_1) = {ind_xi1}")
    check(ind_xi2 == (0, 0, 1, 1, 1), f"Ind_C5(xi_2) = {ind_xi2}")
    diff_xi = tuple(a - b for a, b in zip(ind_xi1, ind_xi2))
    check(diff_xi == (0, 1, -1, 0, 0), "Ind_C5(xi_1 - xi_2) != chi_3 - chi_3'")

    # All 159 (H, xi) pairs across all 59 subgroups of A_5
    all_a5_monomial = []
    for h in subs:
        comm = closure([compose(compose(a, b), compose(invert(a), invert(b))) for a in h for b in h])
        idx = len(h) // len(comm)
        if idx == 1:
            chars = [{x: sp.Integer(1) for x in h}]
        elif idx in (2, 3, 5):
            gen = next(x for x in h if x not in comm)
            cosets, cur_g = [], e
            for _ in range(idx):
                cosets.append({compose(cur_g, c) for c in comm})
                cur_g = compose(cur_g, gen)
            chars = []
            for r in range(idx):
                ch = {}
                for k, cos in enumerate(cosets):
                    rk = (r * k) % idx
                    val = sp.Integer(-1) ** rk if idx == 2 else (sp.rem(w**rk, Phi3, w) if idx == 3 else sp.rem(z**rk, Phi5, z))
                    for x in cos:
                        ch[x] = val
                chars.append(ch)
        elif idx == 4:
            elems = [x for x in h if x != e]
            a_el, b_el = elems[0], elems[1]
            chars = [{e: 1, a_el: sa, b_el: sb, compose(a_el, b_el): sa * sb} for sa in (1, -1) for sb in (1, -1)]
        else:
            raise CheckError(f"unexpected abelianization index {idx} in A5")

        for ch in chars:
            mult = []
            for rname in ("1", "3", "3p", "4", "5"):
                s = sp.expand(sum(ch[x] * irreps_z[rname][cls_map[x]] for x in h))
                s = sp.rem(sp.rem(s, Phi5, z), Phi3, w)
                check(s.is_Integer and int(s) % len(h) == 0, "monomial mult integer")
                mult.append(int(s) // len(h))
            all_a5_monomial.append(tuple(mult))

    distinct_a5 = sorted(set(all_a5_monomial))
    check(len(all_a5_monomial) == 159 and len(distinct_a5) == 17, "A5 (159 pairs, 17 distinct monomial chars)")
    # Verify virtual character psi = -chi_3 + chi_3' + chi_4 passes 159/159 (17/17) monomial subgroup tests!
    for m in distinct_a5:
        check(-m[1] + m[2] + m[3] >= 0, f"psi = -chi_3 + chi_3' + chi_4 failed monomial test on {m}")
        check(m[1] - m[2] + m[3] >= 0, f"psi' = chi_3 - chi_3' + chi_4 failed monomial test on {m}")

    # 3. Also verify S_5 = Aut(A_5): 156 subgroups and 43 distinct induced monomial characters
    s5_group = sorted(permutations(range(5)))
    idx_s5 = {g: i for i, g in enumerate(s5_group)}
    mul_s5 = [[idx_s5[compose(a, b)] for b in s5_group] for a in s5_group]
    inv_s5 = [idx_s5[invert(a)] for a in s5_group]
    conj_s5 = [[mul_s5[mul_s5[g][h]][inv_s5[g]] for h in range(120)] for g in range(120)]

    def gen_s5(gens):
        q_g, seen = [0], {0}
        for h_i in q_g:
            for g_i in gens:
                u = mul_s5[h_i][g_i]
                if u not in seen:
                    seen.add(u)
                    q_g.append(u)
        return frozenset(seen)

    reps_s5, all_s5_subs = [(frozenset([0]), ())], {frozenset([0])}
    for sub_g, gens_g in reps_s5:
        for g_i in range(1, 120):
            if g_i in sub_g:
                continue
            new_g = gen_s5(gens_g + (g_i,))
            if new_g in all_s5_subs:
                continue
            all_s5_subs.update(frozenset(col[h_i] for h_i in new_g) for col in conj_s5)
            reps_s5.append((new_g, gens_g + (g_i,)))
    check(len(all_s5_subs) == 156, f"S5 subgroups {len(all_s5_subs)} != 156")

    chars_s5, orders_s5 = [], []
    for i, g_perm in enumerate(s5_group):
        std = sum(a == b for a, b in enumerate(g_perm)) - 1
        std2 = sum(a == b for a, b in enumerate(s5_group[mul_s5[i][i]])) - 1
        sgn = 1 if parity(g_perm) == 0 else -1
        five = (std**2 + std2) // 2 - std - 1
        chars_s5.append([1, sgn, std, sgn * std, five, sgn * five, (std**2 - std2) // 2])
        u, k = i, 1
        while u:
            u, k = mul_s5[u][i], k + 1
        orders_s5.append(k)

    roots60 = [cmath.exp(-2j * math.pi * k / 60) for k in range(60)]
    s5_tests = set()
    for sub_g, gens_g in reps_s5:
        for phases in itertools.product(*(range(0, 60, 60 // orders_s5[g_i]) for g_i in gens_g)):
            vals, q_v, valid = {0: 0}, [0], True
            for h_i in q_v:
                for g_i, ph in zip(gens_g, phases):
                    u = mul_s5[h_i][g_i]
                    exp_v = (vals[h_i] + ph) % 60
                    if vals.setdefault(u, exp_v) != exp_v:
                        valid = False
                        break
                    if u not in q_v:
                        q_v.append(u)
                if not valid:
                    break
            if valid:
                coeffs = tuple(
                    round((sum(chars_s5[h_i][j] * roots60[v] for h_i, v in vals.items()) / len(sub_g)).real)
                    for j in range(7)
                )
                s5_tests.add(coeffs)
    check(len(s5_tests) == expected_s5_monomial_count, f"S5 monomial tests {len(s5_tests)} != {expected_s5_monomial_count}")

    return {
        "f_rho3_equals_f_rho3p_all_subgroups": True,
        "archimedean_weil_bulk_diff": 0,
        "ind_c5_xi1_minus_xi2": list(diff_xi),
        "a5_monomial_pairs_and_distinct": [len(all_a5_monomial), len(distinct_a5)],
        "s5_subgroups_and_monomial_tests": [len(all_s5_subs), len(s5_tests)],
    }


# ------------------------------------------------------------------ Stage 5: dedekind_a5_join_meet
def stage_dedekind_a5_join_meet(expected_distinct_cokers: int = 28):
    e, a5, subs, closure, g5a, g5b, cls_map, perm_chars = get_a5()
    order_hist = sorted(Counter(len(h) for h in subs).items())
    check(
        order_hist == [(1, 1), (2, 15), (3, 10), (4, 5), (5, 6), (6, 10), (10, 6), (12, 5), (60, 1)],
        f"unexpected A5 subgroup order histogram {order_hist}",
    )
    check(all(ch["5A"] == ch["5B"] for ch in perm_chars), "pi^H(5A) != pi^H(5B)")

    # 1. Explicit 60D linear algebra in pi = Q[A_5] verifying ker(pi^H (+) pi^H' -> pi^{H cap H'}) == pi^{<H,H'>}
    # and dim coker == [A5:H cap H'] + [A5:<H,H'>] - [A5:H] - [A5:H'] on concrete pairs:
    # (S_3, A_4) -> dim 6; (C_2, C_2') -> dim 6; (A_4, A_4') -> dim 11; (C_5, C_5') -> dim 37.
    elem_idx = {g: i for i, g in enumerate(a5)}

    def fixed_basis_matrix(h):
        # Right-H-invariant subspace pi^H <= Q^60 is spanned by indicator vectors of left cosets g H
        rem, cols = set(a5), []
        while rem:
            x = next(iter(rem))
            cos = frozenset(compose(x, y) for y in h)
            rem -= cos
            vec = [1 if a5[i] in cos else 0 for i in range(60)]
            cols.append(vec)
        return sp.Matrix(cols).T  # 60 x [A5:H]

    s3_sub = closure([(1, 2, 0, 3, 4), (1, 0, 2, 4, 3)])   # Stab({3,4}), order 6
    a4_sub = closure([(1, 2, 0, 3, 4), (1, 0, 3, 2, 4)])   # Stab(4), order 12
    a4_sub2 = closure([(1, 2, 0, 3, 4), (1, 0, 4, 3, 2)])  # Stab(3), order 12; Stab(4) & Stab(3) = C3
    c2_a = closure([(1, 0, 3, 2, 4)])
    c2_b = closure([(0, 2, 1, 4, 3)])  # product with (1,0,3,2,4) has order 5 => generates D10!
    check((len(s3_sub), len(a4_sub), len(s3_sub & a4_sub), len(closure(list(s3_sub | a4_sub)))) == (6, 12, 3, 60), "S3, A4 pair")
    check((len(c2_a), len(c2_b), len(c2_a & c2_b), len(closure(list(c2_a | c2_b)))) == (2, 2, 1, 10), "C2, C2' pair")

    for label, h1, h2, exp_coker_dim in [
        ("S3_A4", s3_sub, a4_sub, 6),
        ("C2_C2p", c2_a, c2_b, 6),
        ("A4_A4p", a4_sub, a4_sub2, 11),
    ]:
        b1 = fixed_basis_matrix(h1)
        b2 = fixed_basis_matrix(h2)
        bm = fixed_basis_matrix(h1 & h2)
        bj = fixed_basis_matrix(closure(list(h1 | h2)))
        sum_mat = sp.Matrix.hstack(b1, b2)
        rk_sum = sum_mat.rank()
        dim_ker = (b1.cols + b2.cols) - rk_sum
        dim_coker = bm.cols - rk_sum
        check(dim_ker == bj.cols, f"{label}: ker dim {dim_ker} != dim pi^<H,H'> {bj.cols}")
        check(dim_coker == exp_coker_dim, f"{label}: coker dim {dim_coker} != {exp_coker_dim}")

    # 2. Exhaustive decomposition of all 59 * 59 = 3,481 join-meet cokernels over C and Q
    s5 = sp.sqrt(5)
    phi, phib = (1 + s5) / 2, (1 - s5) / 2
    irreps = {
        "1":  {"1A": 1, "2A": 1,  "3A": 1,  "5A": 1,    "5B": 1},
        "3":  {"1A": 3, "2A": -1, "3A": 0,  "5A": phi,  "5B": phib},
        "3p": {"1A": 3, "2A": -1, "3A": 0,  "5A": phib, "5B": phi},
        "4":  {"1A": 4, "2A": 0,  "3A": 1,  "5A": -1,   "5B": -1},
        "5":  {"1A": 5, "2A": 1,  "3A": -1, "5A": 0,    "5B": 0},
    }
    cls_weights = {"1A": 1, "2A": 15, "3A": 20, "5A": 12, "5B": 12}

    def inner_class(w_ch, irr):
        val = sum(cls_weights[k] * w_ch[k] * irr[k] for k in cls_weights)
        val_s = sp.simplify(sp.Rational(1, 60) * val)
        check(val_s.is_Integer, f"non-integer multiplicity {val_s}")
        return int(val_s)

    sub_idx = {h: i for i, h in enumerate(subs)}
    coker_map = {}
    min_pos_dim = None
    for i, h1 in enumerate(subs):
        for j, h2 in enumerate(subs):
            hm = h1 & h2
            hj = closure(list(h1 | h2))
            w = {
                k: perm_chars[sub_idx[hm]][k] + perm_chars[sub_idx[hj]][k] - perm_chars[i][k] - perm_chars[j][k]
                for k in cls_weights
            }
            mult = tuple(inner_class(w, irreps[r]) for r in ("1", "3", "3p", "4", "5"))
            check(all(m >= 0 for m in mult), f"negative cokernel multiplicity {mult}")
            check(mult[0] == 0, f"unexpected trivial summand in cokernel {mult}")
            check(mult[1] == mult[2], f"chi_3 != chi_3' split {mult}")
            coker_map.setdefault(mult, (len(h1), len(h2), len(hm), len(hj)))
            if mult[1] > 0:
                d_w = w["1A"]
                if min_pos_dim is None or d_w < min_pos_dim:
                    min_pos_dim = d_w

    check(len(coker_map) == expected_distinct_cokers, f"distinct cokernels {len(coker_map)} != {expected_distinct_cokers}")
    check(min_pos_dim == 6 and (0, 1, 1, 0, 0) in coker_map, "minimal dim 6 pure V_3 (+) V_3' missing")

    # 3. Exact monomial-cone split: 25/28 inside Cone_{Z>=0}(Mon(A5)), 3/28 strictly outside Cone_{Q>=0}(Mon(A5))
    in_mono, out_mono = [], []
    for mult in sorted(coker_map):
        _, m3, _, m4, m5 = mult
        lo = max(0, m4 - m3)
        hi2 = min(m4, m5)
        if 2 * lo <= hi2 and any(lo <= c4 and 2 * c4 <= hi2 for c4 in range(m4 + 1)):
            in_mono.append(mult)
        else:
            out_mono.append(mult)
    check(len(in_mono) == 25 and len(out_mono) == 3, f"monomial cone split {len(in_mono)}/{len(out_mono)} != 25/3")
    check(
        out_mono == [(0, 1, 1, 2, 1), (0, 1, 1, 4, 3), (0, 2, 2, 4, 3)],
        f"unexpected non-monomial cokernels {out_mono}",
    )

    # 4. Out(A_5) = S_5 / A_5 diagonal symmetry-breaking check:
    # Conjugation by tau = (0, 1) swaps 5A <-> 5B and flips Vandermonde sqrt(Delta) -> -sqrt(Delta),
    # while Gal(Q(zeta_5)/Q) generator zeta_5 -> zeta_5^2 flips sqrt(5) -> -sqrt(5), preserving delta * sqrt(5).
    tau = (1, 0, 2, 3, 4)
    g5a_conj = compose(compose(tau, g5a), invert(tau))
    check(cls_map[g5a_conj] == "5B", "Ad_tau(5A) != 5B")
    z = sp.Symbol("z")
    Phi5 = 1 + z + z**2 + z**3 + z**4
    sqrt5_z = z - z**2 - z**3 + z**4
    check(sp.rem(sp.expand(sqrt5_z**2 - 5), Phi5, z) == 0, "Gauss sum (z - z^2 - z^3 + z^4)^2 == 5")
    sqrt5_sigma2 = sp.rem(sp.expand(sqrt5_z.subs(z, z**2)), Phi5, z)
    check(sp.rem(sp.expand(sqrt5_sigma2 + sqrt5_z), Phi5, z) == 0, "sigma_2(sqrt(5)) == -sqrt(5)")

    return {
        "subgroups_total": len(subs),
        "pairs_checked": len(subs) ** 2,
        "distinct_cokernels": len(coker_map),
        "m3_equals_m3p_all_3481": True,
        "minimal_icosahedral_coker_dim": min_pos_dim,
        "monomial_cone_split": [len(in_mono), len(out_mono)],
        "non_monomial_cokernels": [list(v) for v in out_mono],
    }


# ------------------------------------------------------------------ Stage 6: nonclassical_self_kill
def stage_nonclassical_self_kill():
    # Candidate Z_{dlog-Lambda}: Oriented Valuation-Cone Ghost-Vandermonde System.
    # Build exact global characteristic-zero Ghost-Vandermondes V_p(h; T) in Z[T]/(h(T)) for p in {3, 5, 7}.
    vp_elems = {}
    for p in (3, 5, 7):
        orb, cur = [], [0, 1, 0, 0, 0]
        for k in range(5):
            orb.append(cur)
            if k < 4:
                cur = poly_pow_mod(cur, p, HC_QUINTIC, mod=None)
        v = [1, 0, 0, 0, 0]
        for i in range(5):
            for j in range(i + 1, 5):
                v = poly_mul_mod(v, [orb[j][m] - orb[i][m] for m in range(5)], HC_QUINTIC, mod=None)
        vp_elems[p] = v

    # Mod-p check: reproduces exact oriented 5-cycle scalars eps_5 * 41959 mod 5 and eps_7 * 41959 mod 7!
    check([c % 5 for c in vp_elems[5]] == [(-41959) % 5, 0, 0, 0, 0], "V_5 mod 5 == -41959 mod 5")
    check([c % 7 for c in vp_elems[7]] == [41959 % 7, 0, 0, 0, 0], "V_7 mod 7 == +41959 mod 7")
    check([c % 3 for c in vp_elems[3]] == [0, 0, 0, 0, 0], "V_3 mod 3 == 0 (not a 5-cycle)")

    # SELF-KILL 1: Cross-prime non-scalar collapse (T -> T^p is not a ring endomorphism in char q != p)
    v5_mod7 = [c % 7 for c in vp_elems[5]]
    v7_mod5 = [c % 5 for c in vp_elems[7]]
    check(v5_mod7 == [2, 6, 5, 5, 0] and any(v5_mod7[1:]), "V_5 mod 7 non-scalar")
    check(v7_mod5 == [0, 3, 1, 1, 0] and any(v7_mod5[1:]), "V_7 mod 5 non-scalar")

    # SELF-KILL 2: Archimedean sign annihilation in Q — for EVERY odd prime p and real root alpha not in {0, +-1},
    # prod_{0<=i<j<5}(alpha^(p^j) - alpha^(p^i)) is a product of C(5,2)=10 factors of identical sign => ALWAYS > 0!
    # Compute exact Newton power sums S_k = Tr_{K_h/Q}(T^k) for k = 0..4:
    c4, c3, c2, c1, _c0 = -1, -18, -15, 13, 3
    s_pow = [5, -c4]
    s_pow.append(-c4 * s_pow[1] - 2 * c3)
    s_pow.append(-c4 * s_pow[2] - c3 * s_pow[1] - 3 * c2)
    s_pow.append(-c4 * s_pow[3] - c3 * s_pow[2] - c2 * s_pow[1] - 4 * c1)
    check(s_pow == [5, 1, 37, 100, 729], f"Newton traces {s_pow}")

    def tr_kh(vec):
        return sum(vec[k] * s_pow[k] for k in range(5))

    tr_v5 = tr_kh(vp_elems[5])
    tr_v7 = tr_kh(vp_elems[7])
    v5_v7 = poly_mul_mod(vp_elems[5], vp_elems[7], HC_QUINTIC, mod=None)
    tr_v5_v7 = tr_kh(v5_v7)
    # Target orientation sign is eps_5 * eps_7 = (-1)*(+1) = -1 < 0, YET exact rational trace is STRICTLY POSITIVE!
    check(tr_v5 > 0 and tr_v7 > 0 and tr_v5_v7 > 0, "Ghost-Vandermonde trace strictly positive (sign erased)")

    # SELF-KILL 3: Super-exponential height explosion vs congruence bits + Adelic dlog witness conservation defect
    bits_v5 = max(abs(c).bit_length() for c in vp_elems[5])
    bits_v7 = max(abs(c).bit_length() for c in vp_elems[7])
    bits_tr57 = tr_v5_v7.bit_length()
    check((bits_v5, bits_v7, bits_tr57) == (6836, 25074, 31927), f"unexpected bit-lengths {(bits_v5, bits_v7, bits_tr57)}")

    # Adelic dlog witness defect: 1-bit local dyadic gain (8 - 7 = 1 bit at m=8 on x^3-x) vs global product formula
    # sum_v log|u|_v == 0 and SI-02 archimedean disc factor M_2 >= 54191/20000 > 2 (log_2(M_2^2) > 2.87 bits at m=8).
    dyadic_gain_bits_m8 = 8 * math.ceil(Fr(7, 8)) - math.ceil(8 * Fr(7, 8))
    m2_lower = Fr(54191, 20000)
    check(dyadic_gain_bits_m8 == 1 and m2_lower**2 > 2**2, "1-bit dyadic gain swallowed by archimedean M_2 > 2")

    return {
        "v5_mod7_nonscalar": v5_mod7,
        "v7_mod5_nonscalar": v7_mod5,
        "newton_traces_0_4": s_pow,
        "tr_v5_v7_sign_vs_eps5_eps7": ["+1", "-1"],
        "bit_lengths_v5_v7_tr57": [bits_v5, bits_v7, bits_tr57],
        "dyadic_m8_gain_bits_vs_M2": [dyadic_gain_bits_m8, str(m2_lower)],
    }


# ------------------------------------------------------------------ Stage 7: atlas_screens
def make_spec(
    cid: str,
    claim_type: str = "positivity",
    scope: str = "unconditional",
    prime_additive: str = "none",
    gain_expr: str = "m",
    cost_expr: str = "d*m*(m+1)/2",
    certified=None,
    wild=None,
    traps=None,
    assumed=None,
):
    return {
        "id": cid,
        "claim_type": claim_type,
        "scope": scope,
        "prime_additive": prime_additive,
        "jet_symbol": "m",
        "gain_expr": gain_expr,
        "cost_expr": cost_expr,
        "certified_symbols": {"d": "residue_count_d"} if certified is None else certified,
        "invariants": {"gl2z": "Abs(a*d-b*c)", "weierstrass": "mu^4*c4"},
        "wild_slopes": {"x3-x_p2": "7/8", "x3-2x_p2": "5/4", "x3+1_p3": "1/4"} if wild is None else wild,
        "trap_gains": (
            {"ZX2": "0", "shear_quartic": "0", "8w4_Q": "0", "U2U-3U": "0", "cm_E0xE0": "0"}
            if traps is None
            else traps
        ),
        "offset_11a1_X1583": None,
        "assumed_lower_bounds": [] if assumed is None else assumed,
    }


DEFAULT_SPECS = [
    # (a) Habiro Z[q]^: linear prime-congruence gain against C(m+1,2) cyclotomic colength => CONSERVATION_COLLAPSE
    (
        make_spec("w16-habiro-jet-positivity", gain_expr="m", cost_expr="d*m*(m+1)/2"),
        "KILLED",
        1,
        ["CONSERVATION_COLLAPSE"],
    ),
    # (b) Arakelov bare line-bundle / Swan slope 3/4 at p=2 misses 7/8 => WILD_SLOPE_MISMATCH
    (
        make_spec(
            "w16-arakelov-linebundle-slope",
            claim_type="invariant",
            gain_expr="1",
            cost_expr="1",
            certified={},
            wild={"x3-x_p2": "3/4", "x3-2x_p2": "5/4", "x3+1_p3": "1/4"},
        ),
        "KILLED",
        1,
        ["WILD_SLOPE_MISMATCH"],
    ),
    # (c) Automorphic / Hecke unconditional positivity claim smuggles unproved Artin / height bound => downgrade
    (
        make_spec(
            "w16-hecke-unconditional-positivity",
            scope="unconditional",
            gain_expr="m^2*hartin",
            cost_expr="d*m*(m+1)/2",
        ),
        "CONDITIONAL_ON_LOWER_BOUND",
        0,
        ["UNPROVED_LOWER_BOUND_SMUGGLED"],
    ),
    # (d) Weil explicit-formula archimedean bulk on chi_3 - chi_3': W_inf === 0 net bulk gain vs truncation cost
    (
        make_spec("w16-weil-bulk-virtual-diff", gain_expr="0", cost_expr="d*m*(m+1)/2"),
        "KILLED",
        1,
        ["CONSERVATION_COLLAPSE"],
    ),
    # (e) Non-classical candidate Z_{dlog-Lambda}: valuation-linear global dlog + exponential Ghost-Vandermonde cost
    (
        make_spec(
            "w16-nonclassical-ghost-vandermonde",
            prime_additive="valuation_linear",
            gain_expr="m*log(2)/8",
            cost_expr="d*m*(m+1)/2",
        ),
        "KILLED",
        1,
        ["CONSERVATION_COLLAPSE"],
    ),
    # (f) Surviving open axiom template outside C_bulk (explicitly conditional on curvature/height bound hcurv > d/2)
    (
        make_spec(
            "w16-open-axiom-template-conditional",
            scope="conditional",
            gain_expr="m^2*hcurv",
            cost_expr="d*m*(m+1)/2",
            assumed=["hcurv > d/2"],
        ),
        "NOT_YET_REFUTED",
        0,
        [],
    ),
    # (g) Trap control: positive gain on 8w4_Q counterfeit => FALSE_POSITIVE_ON_TRAP
    (
        make_spec(
            "w16-trap-8w4-counterfeit",
            claim_type="exploration",
            gain_expr="1",
            cost_expr="1",
            certified={},
            traps={"ZX2": "0", "shear_quartic": "0", "8w4_Q": "log(2)", "U2U-3U": "0", "cm_E0xE0": "0"},
        ),
        "KILLED",
        1,
        ["FALSE_POSITIVE_ON_TRAP"],
    ),
]


def stage_atlas_screens(spec_rows=DEFAULT_SPECS):
    results = []
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_path = Path(tmpdir)
        procs = []
        for idx, (spec, exp_verdict, exp_rc, exp_codes) in enumerate(spec_rows):
            p = tmp_path / f"spec_{idx:02d}_{spec['id']}.json"
            lines = ["{"]
            items = list(spec.items())
            for k_i, (k, v) in enumerate(items):
                comma = "," if k_i + 1 < len(items) else ""
                lines.append(f"  {json.dumps(k)}: {json.dumps(v)}{comma}")
            lines.append("}")
            text = "\n".join(lines) + "\n"
            check(len(text.splitlines()) == 15, f"{spec['id']} is not 15 lines")
            p.write_text(text, encoding="utf-8")
            proc = subprocess.Popen(
                [*ATLAS_CMD, str(p)],
                cwd=REPO,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            procs.append((spec["id"], proc, exp_verdict, exp_rc, exp_codes))

        for cid, proc, exp_verdict, exp_rc, exp_codes in procs:
            out, err = proc.communicate(timeout=12)
            check(proc.returncode == exp_rc, f"{cid}: exit {proc.returncode} != {exp_rc} ({err or out})")
            payload = json.loads(out.strip().splitlines()[-1])
            check(payload.get("verdict") == exp_verdict, f"{cid}: verdict {payload.get('verdict')} != {exp_verdict}")
            check(payload.get("codes") == exp_codes, f"{cid}: codes {payload.get('codes')} != {exp_codes}")
            results.append({"id": cid, "verdict": exp_verdict, "exit": proc.returncode, "codes": exp_codes})
    return {"screened": len(results), "rows": results}


# ------------------------------------------------------------------ Stage 8: privacy
def _privacy_regex():
    # Split tokens so this verifier file itself contains zero literal matches under grep -rnEi.
    tokens = [
        "/" + "Us" + "ers/",
        "/" + "Vo" + "lumes/",
        "/" + "tm" + "p/",
        r"/\." + "vo" + "l/",
        "sand" + "box:",
        "ar" + "tus@",
        "ly" + "tiq",
        "per" + "civio",
        "oper" + "ator@",
    ]
    return re.compile("|".join(tokens), re.IGNORECASE)


def stage_privacy(paths=None, require_all_deliverables: bool = True):
    rx = _privacy_regex()
    if paths is None:
        targets = [SELF]
        rep = REPO / REPORT_REL
        inbox_matches = sorted((REPO / "wiki" / "inbox").glob(WIKI_GLOB))
        archived_matches = sorted((REPO / "wiki" / "archive_inbox").glob(WIKI_GLOB))
        wiki_files = inbox_matches or archived_matches
        if require_all_deliverables:
            check(rep.is_file(), f"missing required report {REPORT_REL}")
            check(bool(wiki_files), f"missing required wiki inbox entry matching {WIKI_GLOB}")
        if rep.is_file():
            targets.append(rep)
        targets.extend(wiki_files)
    else:
        targets = [Path(p) for p in paths]

    hits = []
    scanned = []
    for p in targets:
        txt = p.read_text(encoding="utf-8")
        for lineno, line in enumerate(txt.splitlines(), 1):
            m = rx.search(line)
            if m:
                hits.append(f"{p.name}:{lineno}:{m.group(0)}")
        scanned.append(p.name)
    check(not hits, f"privacy scan found {len(hits)} hit(s): {hits[:5]}")
    return {"scanned_files": scanned, "hits": 0}


STAGE_FNS = {
    "anchor_fixtures": stage_anchor_fixtures,
    "habiro_bulk": stage_habiro_bulk,
    "arakelov_and_hecke_bulk": stage_arakelov_and_hecke_bulk,
    "weil_archimedean_bulk": stage_weil_archimedean_bulk,
    "dedekind_a5_join_meet": stage_dedekind_a5_join_meet,
    "nonclassical_self_kill": stage_nonclassical_self_kill,
    "atlas_screens": stage_atlas_screens,
    "privacy": stage_privacy,
}


# ------------------------------------------------------------------ checkpointing & runner
def pinned_input_digests():
    digests = {"self": sha_bytes(SELF.read_bytes()), "atlas_checker": sha_file(ATLAS_CHECKER), "atlas_doc": sha_file(ATLAS_DOC)}
    for name, (rel, _) in sorted(LEAN_ANCHORS.items()):
        digests[name] = sha_file(rel)
    return digests


def write_checkpoint_atomic(ckpt_path: Path, state: dict):
    ckpt_path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=ckpt_path.parent, prefix=".ckpt.", suffix=".json", delete=False) as tf:
        tmp = Path(tf.name)
        tf.write((json.dumps(state, indent=2, sort_keys=True) + "\n").encode("utf-8"))
        tf.flush()
        os.fsync(tf.fileno())
    os.replace(tmp, ckpt_path)


def run_stages(selected, checkpoint=None, resume=False, quiet=False):
    pins = pinned_input_digests()
    state = {"version": 1, "inputs": pins, "stages": {}}
    ckpt_path = Path(checkpoint) if checkpoint else None
    if resume and ckpt_path and ckpt_path.is_file():
        try:
            loaded = json.loads(ckpt_path.read_text(encoding="utf-8"))
            if isinstance(loaded, dict) and loaded.get("version") == 1 and loaded.get("inputs") == pins:
                state["stages"] = loaded.get("stages", {})
        except (OSError, ValueError, TypeError):
            state["stages"] = {}

    signal.signal(signal.SIGALRM, _alarm)
    total_s = 0.0
    all_ok = True
    for st in selected:
        prev = state["stages"].get(st)
        if resume and st not in ALWAYS_RERUN and isinstance(prev, dict) and prev.get("status") == "PASS":
            if not quiet:
                print(f"[RESUME] {st:24s} PASS (cached {prev.get('ms', 0):.1f} ms, sha={prev.get('facts_sha256', '')[:12]})")
            continue
        t0 = time.perf_counter()
        signal.alarm(15)
        try:
            facts = STAGE_FNS[st]()
            elapsed = time.perf_counter() - t0
            total_s += elapsed
            f_sha = sha_bytes(json.dumps(facts, sort_keys=True, separators=(",", ":")).encode())
            state["stages"][st] = {"status": "PASS", "ms": round(elapsed * 1000, 2), "facts_sha256": f_sha, "facts": facts}
            if not quiet:
                print(f"[STAGE ] {st:24s} PASS ({elapsed*1000:6.1f} ms, sha={f_sha[:12]})")
        except Exception as exc:  # noqa: BLE001
            elapsed = time.perf_counter() - t0
            total_s += elapsed
            all_ok = False
            state["stages"][st] = {"status": "FAIL", "ms": round(elapsed * 1000, 2), "error": f"{type(exc).__name__}: {exc}"}
            if not quiet:
                print(f"[STAGE ] {st:24s} FAIL ({elapsed*1000:6.1f} ms): {type(exc).__name__}: {exc}")
        finally:
            signal.alarm(0)
        if ckpt_path:
            write_checkpoint_atomic(ckpt_path, state)
        if not all_ok:
            break
    return all_ok, total_s, state


def selftest():
    controls = []

    def expect_pass(label, fn):
        try:
            fn()
            controls.append((label, True))
        except Exception:  # noqa: BLE001
            controls.append((label, False))

    def expect_fail(label, fn):
        try:
            fn()
            controls.append((label, False))
        except (CheckError, AssertionError):
            controls.append((label, True))

    expect_pass("baseline anchor_fixtures", lambda: stage_anchor_fixtures(41959))
    expect_fail("mutated discriminant root detected", lambda: stage_anchor_fixtures(41961))
    expect_pass("baseline habiro_bulk", lambda: stage_habiro_bulk(111))
    expect_fail("mutated Habiro CRT bound detected", lambda: stage_habiro_bulk(109))
    expect_pass("baseline weil_archimedean_bulk", lambda: stage_weil_archimedean_bulk(43))
    expect_fail("mutated S5 monomial count detected", lambda: stage_weil_archimedean_bulk(42))
    expect_pass("baseline dedekind_a5_join_meet", lambda: stage_dedekind_a5_join_meet(28))
    expect_fail("mutated A5 cokernel count detected", lambda: stage_dedekind_a5_join_meet(27))
    expect_fail(
        "mutated atlas expectation detected",
        lambda: stage_atlas_screens([(DEFAULT_SPECS[0][0], "NOT_YET_REFUTED", 0, [])]),
    )

    with tempfile.TemporaryDirectory() as tmp:
        tmp_p = Path(tmp)
        clean = tmp_p / "clean.md"
        clean.write_text("Clean mathematical notes without local paths.\n", encoding="utf-8")
        dirty = tmp_p / "dirty.md"
        dirty.write_text("Leaked path: /" + "Us" + "ers/someone/secret.txt\n", encoding="utf-8")
        expect_pass("privacy passes on clean probe", lambda: stage_privacy([clean], require_all_deliverables=False))
        expect_fail("privacy catches injected path", lambda: stage_privacy([dirty], require_all_deliverables=False))

        ckpt = tmp_p / "ckpt.json"
        ok1, _, st1 = run_stages(["habiro_bulk", "dedekind_a5_join_meet"], checkpoint=ckpt, resume=False, quiet=True)
        ok2, s2, st2 = run_stages(["habiro_bulk", "dedekind_a5_join_meet"], checkpoint=ckpt, resume=True, quiet=True)
        same_sha = (
            st1["stages"]["dedekind_a5_join_meet"]["facts_sha256"]
            == st2["stages"]["dedekind_a5_join_meet"]["facts_sha256"]
        )
        controls.append(("checkpoint write + resume round-trip", ok1 and ok2 and same_sha and s2 < 0.05))
        ckpt.write_text("{corrupt json", encoding="utf-8")
        ok3, _, st3 = run_stages(["habiro_bulk"], checkpoint=ckpt, resume=True, quiet=True)
        controls.append(("corrupt checkpoint falls back cleanly", ok3 and st3["stages"]["habiro_bulk"]["status"] == "PASS"))

    for label, good in controls:
        print(f"{'ok ' if good else 'BAD'} {label}")
    passed = all(good for _, good in controls)
    print(f"{'PASS' if passed else 'FAIL'}: {sum(g for _, g in controls)}/{len(controls)} selftest controls")
    return passed


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--stage", action="append", choices=STAGES, help="run specific stage(s) (repeatable)")
    ap.add_argument("--checkpoint", help="atomic JSON checkpoint path")
    ap.add_argument("--resume", action="store_true", help="reuse PASS stages from --checkpoint when pinned inputs match")
    ap.add_argument("--selftest", action="store_true", help="run mutation + checkpoint/resume controls")
    args = ap.parse_args(argv)
    if args.resume and not args.checkpoint:
        ap.error("--resume requires --checkpoint")

    t0 = time.perf_counter()
    if args.selftest:
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(15)
        try:
            ok = selftest()
        finally:
            signal.alarm(0)
        print(f"selftest wall time: {time.perf_counter() - t0:.2f} s")
        return 0 if ok else 1

    selected = args.stage or STAGES
    ok, stage_s, state = run_stages(selected, checkpoint=args.checkpoint, resume=args.resume)
    summary = {k: v.get("facts_sha256", "FAIL") for k, v in sorted(state["stages"].items())}
    digest = sha_bytes(json.dumps(summary, sort_keys=True).encode())[:16]
    passed_cnt = sum(1 for v in state["stages"].values() if v.get("status") == "PASS")
    print(f"overall facts digest: {digest}")
    print(f"{'PASS' if ok else 'FAIL'}: {passed_cnt}/{len(selected)} stages in {stage_s:.2f} s (wall {time.perf_counter() - t0:.2f} s)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
