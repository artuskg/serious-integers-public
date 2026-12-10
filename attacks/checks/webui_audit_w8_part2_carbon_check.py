#!/usr/bin/env python3
"""Standalone Cross-Family Mathematical Audit Verifier (Carbon) for Wave 8 Part 2 (Batch 3):
W8-02r (Wall 3 — Genus-29 A5 Curve over F_11: Exact 29x29 Cartier-Manin Matrix, 5-Block
        Factorization, A5 Character Projectors & Projected Eigenvalues 7 and 4, Separation of
        W7-05's Original Counterfeit, Stronger Mod-11^m Counterfeit Family for m >= 1 with
        All-Degree Integrality/Nonnegativity & Surviving-Pole Boundary, and Corrected
        Nonabelian Homomorphism / Autocorrelation vs Cross-Correlation / CM Reflex Mechanics),
W8-03r (Wall 3 & November Barrier — 11a1 Formal Group Expansion through Degree 65, Failure of
        Exact Standard-Parameter Honda Recurrence vs Atkin-Swinnerton-Dyer Congruences, Sharp
        Uniform Height-1 Ordinary Lower Bound = 0 vs Individual e_n Divisibility e_{q(p-1)+2},
        All Good Primes <= 100 & Canonical Mazur-Tate Sigma Parameter mod p^3, and Exact
        Cross-Family Reconciliation with Fable on November's m <= 2*sqrt(x) Dyadic Field,
        (B1)+(B4) C*m^2 <= x*log^2(b) Bottlenecks, Linear vs Quadratic Lift Cost 1/2 vs 2/3,
        and Landau Real-Pole Sign Hypothesis),
W8-04r ([lean-direct] E09-Joint Core — Unconditional Bochner curveArea >= (3*pi/2)*B^{-2} > B^{-2}
        & faltingsHeightInt <= log B, Tamagawa Divisor Bounds + Universal Validity of max 4 for
        1 <= k <= 7 vs Sharp k = 8 Failure on BOTH Minimal 2,623-Prime and Lean 3,511-Odd-Prime
        Witnesses, Wild p = 2, 3 GCD Ceilings v_2(g) <= 21 and v_3(g) <= 16 with Universal
        Z-Reducing Variable Changes & Sharpness Witnesses W_2, W_3 Including Rational Scaling
        u = +-3/2, and Repaired Exceptional-j Family y^2 = x^3 + p).

Enforces the Resumable Checkpointed Execution Protocol:
  --stage <w8_02r|w8_03r|w8_04r|all>
  --checkpoint <path>
  --resume
  --stage-timeout <seconds> (default: 15s via signal.alarm)

Strictly read-only with respect to repository files (unless --checkpoint is passed).
Uses exact integer, rational (Fraction), modular/finite-field, and SymPy arithmetic.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import signal
import sys
import tempfile
import time
import warnings

import sympy as sp
from sympy.utilities.exceptions import SymPyDeprecationWarning

warnings.filterwarnings("ignore", category=SymPyDeprecationWarning)


REPO_ROOT = Path(__file__).resolve().parents[2]

EXPECTED_INPUT_HASHES: dict[str, tuple[str, str]] = {
    "W8-02-prompt": (
        "attacks/wave-08/web_ui_prompts/prompt_w8_02_6pro_a5_cartier_manin_and_nonabelian_cm_place_obstruction.md",
        "d219391384dd7fc1c7dc380f2747c9e843b40b4642bfc02c51877d03d345fbf6",
    ),
    "W8-02r-response": (
        "attacks/wave-08/private-response-archive/prompt_w8_02r_response.md",
        "303b4cf1a2aac0c775d0df243fb08993e42c43e360bbdb294369b378e0fb4562",
    ),
    "W8-02r-lean": (
        "attacks/lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean",
        "585441184509fdc7726c8e542c1c7f3851181aaae5b91b90a852e6d701583df5",
    ),
    "W8-03-prompt": (
        "attacks/wave-08/web_ui_prompts/prompt_w8_03_6pro_11a1_ordinary_height1_blindness_and_sqrt_barrier.md",
        "4588e5e9b857a147a1c4e3154e17c1bb17312931ec9d5bf4ec47ea1733d12fd0",
    ),
    "W8-03r-response": (
        "attacks/wave-08/private-response-archive/prompt_w8_03r_response.md",
        "f9cd4035ad80df6ce06703eab0c72f051572d68de9e2c5981a3688b6cb74d693",
    ),
    "W8-03r-lean": (
        "attacks/lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean",
        "9418b9e459f909d691a1db7c6b14aa0bf78173f8abb3fe7e971fe99cb8dd1eef",
    ),
    "W8-fable-sqrt": (
        "attacks/wave-08/november_grh_sqrt_barrier_and_compact_fable.md",
        "0529582d55302a5fc09546d3a12da6c8e1522f66a2776ff1e05616a26fc9ea8b",
    ),
    "W8-04r-prompt": (
        "attacks/wave-08/web_ui_prompts/prompt_w8_04r_6pro_direct_e09_area_tamagawa_and_wild_bounds_lean.md",
        "0fbb2c6f60ad1d75ab5cec1eb0e1df45c9985fe0c70a1211188faa1541b26226",
    ),
    "W8-04r-response": (
        "attacks/wave-08/private-response-archive/prompt_w8_04r_response.md",
        "b27c9b1473ab6cf3c8c2addccc6a33f85061c02b4228c6709dfb3461a2f0a5b8",
    ),
    "W8-04r-lean": (
        "attacks/lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean",
        "6ce92e0fbea785d8aae075747236738d30bbe15ad4a1b754530619d319ed4e98",
    ),
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def v_p_int(n: int, p: int) -> int:
    if n == 0:
        raise ValueError("v_p(0) is infinite")
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def v_p_frac(q: Fraction, p: int) -> int:
    if q == 0:
        raise ValueError("v_p(0) is infinite")
    return v_p_int(q.numerator, p) - v_p_int(q.denominator, p)


def _verify_hash(key: str) -> str:
    rel, expected = EXPECTED_INPUT_HASHES[key]
    p = REPO_ROOT / rel
    assert p.is_file(), f"Missing audited file: {rel}"
    digest = sha256_file(p)
    assert digest == expected, f"{key} SHA-256 mismatch: {digest} != {expected}"
    return digest


def _strip_lean_comments(text: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", no_block)


def _verify_lean_hygiene(
    rel_path: str,
    required_imports: list[str],
    expected_lines: int,
    expected_pub_thms: int,
    expected_priv_thms: int,
) -> dict[str, int]:
    fpath = REPO_ROOT / rel_path
    raw = fpath.read_text(encoding="utf-8")
    code = _strip_lean_comments(raw)
    for imp in required_imports:
        assert f"import {imp}" in code, f"Missing 'import {imp}' in {rel_path}"
    assert "import statements_only." not in code, f"Forbidden prefixed import in {rel_path}"
    assert "maxHeartbeats 0" not in code, f"Forbidden maxHeartbeats 0 in {rel_path}"
    assert not re.search(r"\bsorry\b", code), f"Forbidden sorry in {rel_path}"
    assert not re.search(r"\badmit\b", code), f"Forbidden admit in {rel_path}"
    assert not re.search(r"\baxiom\b", code), f"Forbidden custom axiom in {rel_path}"
    assert not re.search(r"\.statement\b", code), f"Forbidden .statement placeholder in {rel_path}"
    n_lines = len(raw.splitlines())
    pub_thms = len(re.findall(r"^\s*(?:@\[[^\]]+\]\s*)*theorem\s+", code, flags=re.M))
    priv_thms = len(re.findall(r"^\s*(?:@\[[^\]]+\]\s*)*private\s+theorem\s+", code, flags=re.M))
    ax_prints = len(re.findall(r"^\s*#print\s+axioms\s+", code, flags=re.M))
    assert n_lines == expected_lines, f"{rel_path}: lines {n_lines} != {expected_lines}"
    assert pub_thms == expected_pub_thms, f"{rel_path}: pub_thms {pub_thms} != {expected_pub_thms}"
    assert priv_thms == expected_priv_thms, f"{rel_path}: priv_thms {priv_thms} != {expected_priv_thms}"
    assert ax_prints == expected_pub_thms, f"{rel_path}: #print axioms {ax_prints} != {expected_pub_thms}"
    return {"lines": n_lines, "public_theorems": pub_thms, "private_theorems": priv_thms}


def _verify_archive_anchors(anchors: dict[str, list[str]]) -> None:
    lean_dir = REPO_ROOT / "statements_only/statements_only"
    for fname, snippets in anchors.items():
        fpath = lean_dir / fname
        assert fpath.is_file(), f"Missing archive file: {fname}"
        txt = fpath.read_text(encoding="utf-8")
        for s in snippets:
            assert s in txt, f"Expected literal anchor {s!r} missing in {fname}"


def _sieve_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, flag in enumerate(is_p) if flag]


def _mobius_table(n_max: int) -> list[int]:
    mu = [0] * (n_max + 1)
    mu[1] = 1
    primes = _sieve_primes(n_max)
    for n in range(1, n_max + 1):
        for p in primes:
            if n * p > n_max:
                break
            if n % p == 0:
                mu[n * p] = 0
                break
            mu[n * p] = -mu[n]
    return mu


# =============================================================================
# STAGE 1: W8-02r — A5 Cartier-Manin, Mod-11^m Counterfeits & Nonabelian Mechanics
# =============================================================================

EXPECTED_W8_02R_BLOCKS: list[list[list[int]]] = [
    [
        [10, 0, 1, 0, 0, 0],
        [8, 7, 7, 8, 1, 3],
        [4, 9, 2, 0, 1, 10],
        [9, 8, 1, 9, 1, 4],
        [7, 2, 5, 0, 6, 1],
        [5, 6, 4, 4, 7, 3],
    ],
    [
        [6, 6, 10, 0, 1, 0],
        [9, 7, 8, 7, 7, 8],
        [8, 2, 4, 9, 2, 0],
        [2, 4, 9, 8, 1, 9],
        [7, 3, 7, 2, 5, 0],
        [0, 10, 5, 6, 4, 4],
    ],
    [
        [4, 7, 6, 6, 10, 0],
        [0, 5, 9, 7, 8, 7],
        [9, 10, 8, 2, 4, 9],
        [0, 2, 2, 4, 9, 8],
        [8, 4, 7, 3, 7, 2],
        [0, 1, 0, 10, 5, 6],
    ],
    [
        [3, 4, 4, 7, 6, 6],
        [10, 6, 0, 5, 9, 7],
        [4, 10, 9, 10, 8, 2],
        [1, 1, 0, 2, 2, 4],
        [3, 10, 8, 4, 7, 3],
        [0, 0, 0, 1, 0, 10],
    ],
    [
        [8, 1, 3, 4, 4],
        [0, 1, 10, 6, 0],
        [9, 1, 4, 10, 9],
        [0, 6, 1, 1, 0],
        [4, 7, 3, 10, 8],
    ],
]

EXPECTED_W8_02R_CHARPOLY_COEFFS: list[int] = [
    1, 1, 1, 8, 4, 10, 3, 9, 4, 7, 3, 1, 3, 10, 1,
    10, 0, 1, 4, 10, 3, 7, 1, 0, 10, 8, 7, 10, 1, 9,
]

EXPECTED_W8_02R_M1_TABLE: dict[int, tuple[int, int, int, int, int]] = {
    1: (2, 0, 0, 2, 0),
    2: (14, 13, -11, 3, 24),
    3: (72, 90, 0, 72, 90),
    4: (719, 719, -66, 653, 785),
    5: (6538, 6396, 0, 6538, 6396),
    6: (59001, 59010, 440, 59441, 58570),
    7: (556698, 557454, 0, 556698, 557454),
    8: (5358135, 5358135, 3630, 5361765, 5354505),
}


def _poly_add_mod(a: list[int], b: list[int], mod: int) -> list[int]:
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % mod for i in range(n)]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def _poly_mul_mod(a: list[int], b: list[int], mod: int) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] = (out[i + j] + x * y) % mod
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def _poly_pow_mod(a: list[int], exp: int, mod: int) -> list[int]:
    res = [1]
    base = a[:]
    e = exp
    while e > 0:
        if e & 1:
            res = _poly_mul_mod(res, base, mod)
        base = _poly_mul_mod(base, base, mod)
        e >>= 1
    return res


def _poly_gcd_mod(a: list[int], b: list[int], p: int) -> list[int]:
    a = a[:]
    b = b[:]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    while b != [0]:
        while len(a) >= len(b) and a != [0]:
            shift = len(a) - len(b)
            factor = (a[-1] * pow(b[-1], -1, p)) % p
            for i in range(len(b)):
                a[shift + i] = (a[shift + i] - factor * b[i]) % p
            while len(a) > 1 and a[-1] == 0:
                a.pop()
        a, b = b, a
    inv_lead = pow(a[-1], -1, p)
    return [(c * inv_lead) % p for c in a]


def _mat_mul_mod(A: list[list[int]], B: list[list[int]], p: int) -> list[list[int]]:
    n, m, k = len(A), len(B), len(B[0])
    out = [[0] * k for _ in range(n)]
    for i in range(n):
        row_a = A[i]
        out_i = out[i]
        for t in range(m):
            a_it = row_a[t]
            if a_it:
                row_b = B[t]
                for j in range(k):
                    out_i[j] = (out_i[j] + a_it * row_b[j]) % p
    return out


def _mat_rank_det_mod(A: list[list[int]], p: int) -> tuple[int, int]:
    n = len(A)
    m = len(A[0])
    M = [row[:] for row in A]
    piv = 0
    det = 1
    for col in range(m):
        found = None
        for r in range(piv, n):
            if M[r][col] % p != 0:
                found = r
                break
        if found is None:
            det = 0
            continue
        if found != piv:
            M[piv], M[found] = M[found], M[piv]
            det = (-det) % p
        pv = M[piv][col] % p
        det = (det * pv) % p
        inv_pv = pow(pv, -1, p)
        M[piv] = [(x * inv_pv) % p for x in M[piv]]
        for r in range(n):
            if r != piv and M[r][col] % p != 0:
                f = M[r][col] % p
                M[r] = [(M[r][c] - f * M[piv][c]) % p for c in range(m)]
        piv += 1
    if n != m or piv < n:
        det = 0
    return piv, det % p


def _charpoly_det_I_minus_TM_mod(B: list[list[int]], p: int) -> list[int]:
    """Exact polynomial det(I - T*B) over F_p via interpolation on F_p (or F_p^2 if n >= p)."""
    n = len(B)
    assert n < p, "Block size must be < p for F_p evaluation-interpolation"
    # Evaluate det(I - t*B) at t = 0, 1, ..., n in F_p
    xs = list(range(n + 1))
    ys = []
    for t in xs:
        mat = [[((1 if i == j else 0) - t * B[i][j]) % p for j in range(n)] for i in range(n)]
        _, d = _mat_rank_det_mod(mat, p)
        ys.append(d)
    # Lagrange interpolation over F_p
    poly = [0] * (n + 1)
    for i in range(n + 1):
        basis = [1]
        denom = 1
        for j in range(n + 1):
            if i != j:
                basis = _poly_mul_mod(basis, [(-xs[j]) % p, 1], p)
                denom = (denom * (xs[i] - xs[j])) % p
        scale = (ys[i] * pow(denom, -1, p)) % p
        for k, c in enumerate(basis):
            poly[k] = (poly[k] + scale * c) % p
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


# Arithmetic in Z[phi] where phi^2 = phi + 1; element represented as (a, b) = a + b*phi
ZPhi = tuple[int, int]


def _zp_add(x: ZPhi, y: ZPhi) -> ZPhi:
    return (x[0] + y[0], x[1] + y[1])


def _zp_sub(x: ZPhi, y: ZPhi) -> ZPhi:
    return (x[0] - y[0], x[1] - y[1])


def _zp_mul(x: ZPhi, y: ZPhi) -> ZPhi:
    # (a + b*phi)*(c + d*phi) = a*c + (a*d + b*c)*phi + b*d*(1 + phi)
    bd = x[1] * y[1]
    return (x[0] * y[0] + bd, x[0] * y[1] + x[1] * y[0] + bd)


def _zp_conj(x: ZPhi) -> ZPhi:
    # phi' = 1 - phi => a + b*(1 - phi) = (a + b) - b*phi
    return (x[0] + x[1], -x[1])


def _power_sums_from_poly_zp(coeffs: list[ZPhi], max_n: int) -> list[ZPhi]:
    """Given P(T) = 1 + c_1 T + ... + c_d T^d over Z[phi], return S(1)..S(max_n) (1-indexed, S[0]=(0,0))."""
    d = len(coeffs) - 1
    assert coeffs[0] == (1, 0)
    S: list[ZPhi] = [(0, 0)] * (max_n + 1)
    # Newton's identities for P(T) = prod_j (1 - alpha_j T):
    # S(n) + c_1 S(n-1) + ... + c_{n-1} S(1) + n c_n = 0
    for n in range(1, max_n + 1):
        acc = (0, 0)
        for k in range(1, min(n - 1, d) + 1):
            acc = _zp_add(acc, _zp_mul(coeffs[k], S[n - k]))
        if n <= d:
            acc = _zp_add(acc, (n * coeffs[n][0], n * coeffs[n][1]))
        S[n] = (-acc[0], -acc[1])
    return S


def check_stage_w8_02r() -> dict:
    prompt_sha = _verify_hash("W8-02-prompt")
    resp_sha = _verify_hash("W8-02r-response")
    lean_sha = _verify_hash("W8-02r-lean")
    lean_stats = _verify_lean_hygiene(
        "attacks/lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean",
        ["Mathlib", "ArtinHolomorphy"],
        expected_lines=1105,
        expected_pub_thms=41,
        expected_priv_thms=33,
    )
    _verify_archive_anchors(
        {
            "ArtinHolomorphy.lean": [
                "def inertiaInvariants",
                "def IsFrobeniusAt",
                "def IsEulerFactor",
                "def ArtinConjecture : Prop :=",
            ]
        }
    )

    p = 11
    # 1. Recompute F, H, J, G over F_11 and check J^2 = H^3 + F^5, gcd(G, G') = 1, genus = 29
    F = [0] * 12
    F[11] = 1
    F[1] = 10
    H = [0] * 21
    for deg, c in [(0, 1), (5, 8), (10, 10), (15, 3), (20, 1)]:
        H[deg] = c
    J = [0] * 31
    for deg, c in [(0, 1), (5, 6), (10, 5), (20, 5), (25, 5), (30, 1)]:
        J[deg] = c

    H3 = _poly_pow_mod(H, 3, p)
    F5 = _poly_pow_mod(F, 5, p)
    J2 = _poly_pow_mod(J, 2, p)
    assert J2 == _poly_add_mod(H3, F5, p), "J^2 != H^3 + F^5 over F_11"

    G = _poly_add_mod(H3, [(2 * c) % p for c in F5], p)
    expected_G_terms = [
        (0, 1), (10, 2), (15, 10), (20, 2), (25, 5),
        (30, 2), (35, 6), (40, 2), (45, 1), (50, 2), (60, 1),
    ]
    actual_G_terms = [(i, c) for i, c in enumerate(G) if c != 0]
    assert actual_G_terms == expected_G_terms, f"G(x) mismatch: {actual_G_terms}"
    assert len(G) - 1 == 60
    genus = (60 - 2) // 2
    assert genus == 29
    dG = [(i * G[i]) % p for i in range(1, len(G))]
    assert _poly_gcd_mod(G, dG, p) == [1], "gcd(G, G') != 1 over F_11"

    # Homogeneous SL_2(F_11)-invariance of F(X,Y), H(X,Y), J(X,Y) under r and s
    X_sym, Y_sym = sp.symbols("X Y")
    F_hom = sp.Poly(X_sym**11 * Y_sym - X_sym * Y_sym**11, X_sym, Y_sym, modulus=p)
    H_hom = sp.Poly(
        sum(H[d] * X_sym**d * Y_sym ** (20 - d) for d in range(0, 21, 5)),
        X_sym,
        Y_sym,
        modulus=p,
    )
    J_hom = sp.Poly(
        sum(J[d] * X_sym**d * Y_sym ** (30 - d) for d in range(0, 31, 5)),
        X_sym,
        Y_sym,
        modulus=p,
    )
    for g_name, (ga, gb, gc, gd) in [("r", (5, 0, 0, 9)), ("s", (1, 2, 10, 10))]:
        assert (ga * gd - gb * gc) % p == 1
        for p_name, P_hom in [("F", F_hom), ("H", H_hom), ("J", J_hom)]:
            sub_expr = P_hom.as_expr().subs(
                {X_sym: ga * X_sym + gb * Y_sym, Y_sym: gc * X_sym + gd * Y_sym},
                simultaneous=True,
            )
            assert sp.Poly(sub_expr, X_sym, Y_sym, modulus=p) == P_hom, (
                f"{p_name} not SL_2-invariant under {g_name}"
            )

    # 2. Exact 29x29 Cartier-Manin matrix M_{ij} = [x^{11i - j}] G(x)^5
    G5 = _poly_pow_mod(G, 5, p)
    M = [
        [
            G5[11 * (i + 1) - (j + 1)] if 0 <= 11 * (i + 1) - (j + 1) < len(G5) else 0
            for j in range(29)
        ]
        for i in range(29)
    ]
    for i in range(29):
        for j in range(29):
            if (i - j) % 5 != 0:
                assert M[i][j] == 0, f"Off-block entry M[{i+1},{j+1}] != 0"

    block_indices = [
        [0, 5, 10, 15, 20, 25],
        [1, 6, 11, 16, 21, 26],
        [2, 7, 12, 17, 22, 27],
        [3, 8, 13, 18, 23, 28],
        [4, 9, 14, 19, 24],
    ]
    fa = [1, 4]
    fb = [1, 7]
    fc = [1, 3, 2]
    fd = [1, 0, 4, 2]
    acd = _poly_mul_mod(_poly_mul_mod(fa, fc, p), fd, p)
    bcd = _poly_mul_mod(_poly_mul_mod(fb, fc, p), fd, p)
    abd = _poly_mul_mod(_poly_mul_mod(fa, fb, p), fd, p)
    expected_block_polys = [acd, bcd, bcd, acd, abd]

    full_charpoly = [1]
    for bi, idxs in enumerate(block_indices):
        B = [[M[r][c] for c in idxs] for r in idxs]
        assert B == EXPECTED_W8_02R_BLOCKS[bi], f"Block B_{bi+1} mismatch"
        bpoly = _charpoly_det_I_minus_TM_mod(B, p)
        assert bpoly == expected_block_polys[bi], f"det(I - T B_{bi+1}) mismatch: {bpoly}"
        full_charpoly = _poly_mul_mod(full_charpoly, bpoly, p)

    rk_M, det_M = _mat_rank_det_mod(M, p)
    assert rk_M == 29 and det_M == 2, f"Expected rank 29, det 2; got ({rk_M}, {det_M})"
    expected_factored = _poly_mul_mod(
        _poly_mul_mod(_poly_pow_mod(fa, 3, p), _poly_pow_mod(fb, 3, p), p),
        _poly_mul_mod(_poly_pow_mod(fc, 4, p), _poly_pow_mod(fd, 5, p), p),
        p,
    )
    assert full_charpoly == expected_factored == EXPECTED_W8_02R_CHARPOLY_COEFFS

    # 3. A5 action on H^0(Y, Omega^1), central projectors, and explicit witnesses U, U'
    R = [[(pow(3, j + 1, p) if i == j else 0) for j in range(29)] for i in range(29)]
    S = [[0] * 29 for _ in range(29)]
    for j in range(29):
        sgn = pow(10, j, p)
        for i in range(29):
            acc = 0
            for a in range(min(i, j) + 1):
                if 0 <= i - a <= 28 - j:
                    acc = (acc + math.comb(j, a) * pow(2, j - a, p) * math.comb(28 - j, i - a)) % p
            S[i][j] = (sgn * acc) % p

    assert _mat_mul_mod(M, R, p) == _mat_mul_mod(R, M, p), "MR != RM"
    assert _mat_mul_mod(M, S, p) == _mat_mul_mod(S, M, p), "MS != SM"

    def _mat_key(A: list[list[int]]) -> tuple[tuple[int, ...], ...]:
        return tuple(tuple(row) for row in A)

    I29 = [[1 if i == j else 0 for j in range(29)] for i in range(29)]
    grp: dict[tuple[tuple[int, ...], ...], list[list[int]]] = {_mat_key(I29): I29}
    queue = [I29]
    while queue:
        cur = queue.pop()
        for gen in (R, S):
            nxt = _mat_mul_mod(cur, gen, p)
            k_nxt = _mat_key(nxt)
            if k_nxt not in grp:
                grp[k_nxt] = nxt
                queue.append(nxt)
    assert len(grp) == 60, f"Generated group has order {len(grp)} != 60"

    # Check order(R)=5, order(S)=2, order(RS)=5
    RS = _mat_mul_mod(R, S, p)
    assert _mat_mul_mod(S, S, p) == I29 and S != I29
    cur_r, cur_rs = I29, I29
    for step in range(1, 6):
        cur_r = _mat_mul_mod(cur_r, R, p)
        cur_rs = _mat_mul_mod(cur_rs, RS, p)
        if step < 5:
            assert cur_r != I29 and cur_rs != I29
    assert cur_r == I29 and cur_rs == I29

    inv_info: dict[tuple[tuple[int, ...], ...], tuple[int, list[list[int]]]] = {}
    for k_a, A in grp.items():
        cur = I29
        for ord_a in range(1, 7):
            prev = cur
            cur = _mat_mul_mod(cur, A, p)
            if cur == I29:
                inv_info[k_a] = (ord_a, prev)
                break
        assert k_a in inv_info

    elems = list(grp.values())
    r_class = {
        _mat_key(_mat_mul_mod(_mat_mul_mod(B, R, p), inv_info[_mat_key(B)][1], p))
        for B in elems
    }
    assert len(r_class) == 12

    seen_cls: set[tuple[tuple[int, ...], ...]] = set()
    class_sizes: list[int] = []
    for k_a, A in grp.items():
        if k_a in seen_cls:
            continue
        cls = {
            _mat_key(_mat_mul_mod(_mat_mul_mod(B, A, p), inv_info[_mat_key(B)][1], p))
            for B in elems
        }
        seen_cls |= cls
        class_sizes.append(len(cls))
    assert sorted(class_sizes) == [1, 12, 12, 15, 20]

    char_table_mod11 = [
        ("chi_1", 1, {1: 1, 2: 1, 3: 1, "5A": 1, "5B": 1}, 0),
        ("chi_3", 3, {1: 3, 2: 10, 3: 0, "5A": 8, "5B": 4}, 3),
        ("chi_3p", 3, {1: 3, 2: 10, 3: 0, "5A": 4, "5B": 8}, 3),
        ("chi_4", 4, {1: 4, 2: 0, 3: 1, "5A": 10, "5B": 10}, 8),
        ("chi_5", 5, {1: 5, 2: 1, 3: 10, "5A": 0, "5B": 0}, 15),
    ]
    inv60 = pow(60 % p, -1, p)
    sum_proj = [[0] * 29 for _ in range(29)]
    projector_ranks: dict[str, int] = {}
    for cname, dim, cvals, exp_rk in char_table_mod11:
        E = [[0] * 29 for _ in range(29)]
        scale = (dim * inv60) % p
        for k_a, A in grp.items():
            ord_a, A_inv = inv_info[k_a]
            ckey = ord_a if ord_a in (1, 2, 3) else ("5A" if _mat_key(A_inv) in r_class else "5B")
            w = (scale * cvals[ckey]) % p
            if w:
                for i in range(29):
                    for j in range(29):
                        E[i][j] = (E[i][j] + w * A[i][j]) % p
        assert _mat_mul_mod(E, E, p) == E, f"{cname} projector not idempotent"
        rk_e, _ = _mat_rank_det_mod(E, p)
        assert rk_e == exp_rk, f"{cname} rank {rk_e} != {exp_rk}"
        projector_ranks[cname] = rk_e
        for i in range(29):
            for j in range(29):
                sum_proj[i][j] = (sum_proj[i][j] + E[i][j]) % p
    assert sum_proj == I29, "Central projectors do not sum to I_29"

    # Explicit 29x3 projected witnesses U and U'
    U = [[0] * 3 for _ in range(29)]
    for idx, val in [(3, 3), (8, 3), (18, 9), (23, 9), (28, 8)]:
        U[idx][0] = val
    for idx, val in [(4, 10), (9, 6), (19, 6), (24, 1)]:
        U[idx][1] = val
    for idx, val in [(0, 8), (5, 2), (10, 9), (20, 3), (25, 8)]:
        U[idx][2] = val

    Up = [[0] * 3 for _ in range(29)]
    for idx, val in [(1, 10), (6, 6), (11, 1), (16, 2), (26, 3)]:
        Up[idx][0] = val
    for idx, val in [(2, 3), (12, 2), (17, 10), (22, 6), (27, 1)]:
        Up[idx][1] = val
    for idx, val in [(4, 6), (24, 5)]:
        Up[idx][2] = val

    MU = _mat_mul_mod(M, U, p)
    MUp = _mat_mul_mod(M, Up, p)
    assert MU == [[(7 * U[i][j]) % p for j in range(3)] for i in range(29)]
    assert MUp == [[(4 * Up[i][j]) % p for j in range(3)] for i in range(29)]
    assert MU[8][0] == 10 != 0  # Non-vacuity witness separating W7-05 counterfeit scalar 0

    r3 = [[4, 0, 0], [0, 1, 0], [0, 0, 3]]
    s3 = [[1, 4, 4], [10, 8, 9], [1, 2, 1]]
    r3p = [[9, 0, 0], [0, 5, 0], [0, 0, 1]]
    s3p = [[9, 3, 8], [4, 9, 1], [5, 7, 3]]
    assert _mat_mul_mod(R, U, p) == _mat_mul_mod(U, r3, p)
    assert _mat_mul_mod(S, U, p) == _mat_mul_mod(U, s3, p)
    assert _mat_mul_mod(R, Up, p) == _mat_mul_mod(Up, r3p, p)
    assert _mat_mul_mod(S, Up, p) == _mat_mul_mod(Up, s3p, p)

    rk_u, det_u = _mat_rank_det_mod([U[8], U[9], U[10]], p)
    rk_up, det_up = _mat_rank_det_mod([Up[1], Up[2], Up[4]], p)
    assert (rk_u, det_u) == (3, 8) and (rk_up, det_up) == (3, 4)

    # 4. Direct finite-field point counts on Y: y^2 = G(x) over F_11, F_121, F_1331 & L_5(T)
    # G(x) = g5(x^5) where g5(u) = 1 + 2u^2 + 10u^3 + 2u^4 + 5u^5 + 2u^6 + 6u^7 + 2u^8 + u^9 + 2u^{10} + u^{12}
    g5 = [1, 0, 2, 10, 2, 5, 2, 6, 2, 1, 2, 0, 1]
    # Over F_11 (+ 2 rational points at infinity since deg G = 60 and leading coeff = 1)
    pts_11 = 2
    for x0 in range(p):
        u = pow(x0, 5, p)
        val = 0
        for c in reversed(g5):
            val = (val * u + c) % p
        if val == 0:
            pts_11 += 1
        elif pow(val, (p - 1) // 2, p) == 1:
            pts_11 += 2
    assert pts_11 == 24, f"#Y(F_11) = {pts_11} != 24"

    # Over F_121 = F_11[i]/(i^2 + 1) (-1 is nonsquare mod 11)
    def _f121_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)

    def _f121_pow(a: tuple[int, int], e: int) -> tuple[int, int]:
        res = (1, 0)
        base = a
        while e > 0:
            if e & 1:
                res = _f121_mul(res, base)
            base = _f121_mul(base, base)
            e >>= 1
        return res

    u5_counts_121: dict[tuple[int, int], int] = {}
    for a0 in range(p):
        for a1 in range(p):
            u = _f121_pow((a0, a1), 5)
            u5_counts_121[u] = u5_counts_121.get(u, 0) + 1
    pts_121 = 2
    for u, mult in u5_counts_121.items():
        val = (0, 0)
        for c in reversed(g5):
            val = _f121_mul(val, u)
            val = ((val[0] + c) % p, val[1])
        if val == (0, 0):
            pts_121 += mult
        elif _f121_pow(val, (121 - 1) // 2) == (1, 0):
            pts_121 += 2 * mult
    assert pts_121 == 244, f"#Y(F_121) = {pts_121} != 244"

    # Over F_1331 = F_11[w]/(w^3 - w - 3) (irreducible over F_11)
    assert all((w**3 - w - 3) % p != 0 for w in range(p))

    def _f1331_mul(a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[int, int, int]:
        c0 = a[0] * b[0]
        c1 = a[0] * b[1] + a[1] * b[0]
        c2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0]
        c3 = a[1] * b[2] + a[2] * b[1]
        c4 = a[2] * b[2]
        # w^3 = w + 3, w^4 = w^2 + 3*w
        return ((c0 + 3 * c3) % p, (c1 + c3 + 3 * c4) % p, (c2 + c4) % p)

    def _f1331_pow(a: tuple[int, int, int], e: int) -> tuple[int, int, int]:
        res = (1, 0, 0)
        base = a
        while e > 0:
            if e & 1:
                res = _f1331_mul(res, base)
            base = _f1331_mul(base, base)
            e >>= 1
        return res

    u5_counts_1331: dict[tuple[int, int, int], int] = {}
    for a0 in range(p):
        for a1 in range(p):
            for a2 in range(p):
                u = _f1331_pow((a0, a1, a2), 5)
                u5_counts_1331[u] = u5_counts_1331.get(u, 0) + 1
    pts_1331 = 2
    for u, mult in u5_counts_1331.items():
        val = (0, 0, 0)
        for c in reversed(g5):
            val = _f1331_mul(val, u)
            val = ((val[0] + c) % p, val[1], val[2])
        if val == (0, 0, 0):
            pts_1331 += mult
        elif _f1331_pow(val, (1331 - 1) // 2) == (1, 0, 0):
            pts_1331 += 2 * mult
    assert pts_1331 == 2124, f"#Y(F_1331) = {pts_1331} != 2124"

    # Verify P_Y(T) = L_3^3 * L_3'^3 * L_4^4 * L_5^5 and L_5(T) = 1 + 4T^2 + 24T^3 + 44T^4 + 1331T^6
    MAX_D = 35
    # sqrt(5) = 2*phi - 1 = (-1, 2) in Z[phi]
    sqrt5_zp: ZPhi = (-1, 2)
    L3_zp: list[ZPhi] = [(1, 0), sqrt5_zp, (11, 0)]
    L3p_zp: list[ZPhi] = [(1, 0), (1, -2), (11, 0)]
    L4_zp: list[ZPhi] = [(1, 0), (3, 0), (2, 0), (33, 0), (121, 0)]
    L5_zp: list[ZPhi] = [(1, 0), (0, 0), (4, 0), (24, 0), (44, 0), (0, 0), (1331, 0)]

    S3 = _power_sums_from_poly_zp(L3_zp, MAX_D)
    S3p = _power_sums_from_poly_zp(L3p_zp, MAX_D)
    S4 = _power_sums_from_poly_zp(L4_zp, MAX_D)
    S5 = _power_sums_from_poly_zp(L5_zp, MAX_D)
    assert [S5[1][0], S5[2][0], S5[3][0]] == [0, -8, -72]
    for n, expected_pts in [(1, pts_11), (2, pts_121), (3, pts_1331)]:
        tr_total = _zp_add(
            _zp_add((3 * S3[n][0], 3 * S3[n][1]), (3 * S3p[n][0], 3 * S3p[n][1])),
            _zp_add((4 * S4[n][0], 4 * S4[n][1]), (5 * S5[n][0], 5 * S5[n][1])),
        )
        assert tr_total[1] == 0 and (11**n + 1 - tr_total[0]) == expected_pts
    assert [c[0] % p for c in L5_zp[:4]] == [1, 0, 4, 2]

    # 5. Stronger mod-11^m counterfeit audit for m = 1, 2, 3 and d = 1..35
    # Verify non-existence of nontrivial mod-11-invisible Weil-circle quadratic swaps:
    # 11*sqrt(5) <= 4*sqrt(11) <=> 605 <= 176 (false)
    assert 121 * 5 > 16 * 11

    # Verify (1 + u)*Q_m*Q_m' = 1 + u^5 symbolically
    u_sym, phi_sym = sp.symbols("u phi")
    q_prod = sp.rem(
        sp.expand((1 - phi_sym * u_sym + u_sym**2) * (1 - (1 - phi_sym) * u_sym + u_sym**2)),
        phi_sym**2 - phi_sym - 1,
        phi_sym,
    )
    assert sp.expand(q_prod) == 1 - u_sym + u_sym**2 - u_sym**3 + u_sym**4
    assert sp.expand((1 + u_sym) * q_prod) == 1 + u_sym**5

    # Exact baseline closed-place counts N_d(C) for C in {1, 2A, 3A, 5A, 5B} up to d = 35
    # Unramified P^1(F_{11^n}) decomposition using Lefschetz trace + ramification at v=+-1 (I=C_5) & v^2=2 (I=C_3):
    # On unramified points, class indicators in {chi_1, chi_3, chi_3', chi_4, chi_5}:
    # 1_1  = (1/60)*(1*chi_1 + 3*chi_3 + 3*chi_3' + 4*chi_4 + 5*chi_5)
    # 1_2A = (1/4)*(1*chi_1 - 1*chi_3 - 1*chi_3' + 0*chi_4 + 1*chi_5)
    # 1_3A = (1/3)*(1*chi_1 + 0*chi_3 + 0*chi_3' + 1*chi_4 - 1*chi_5)
    # 1_5A = (1/5)*(1*chi_1 + phi*chi_3 + phi'*chi_3' - 1*chi_4 + 0*chi_5)
    # 1_5B = (1/5)*(1*chi_1 + phi'*chi_3 + phi*chi_3' - 1*chi_4 + 0*chi_5)
    # Inertia invariant dims (V_1^I, V_3^I, V_3'^I, V_4^I, V_5^I):
    # At I = C_5 (2 points v = +-1, rational for all n): (1, 1, 1, 0, 1)
    # At I = C_3 (2 points v = +-sqrt(2), rational iff 2 | n): (1, 1, 1, 2, 1)
    mu = _mobius_table(MAX_D)

    def _eps5(r: int) -> int:
        if r % 5 == 0:
            return 0
        return 1 if (r % 5 in (1, 4)) else -1

    def _necklace_W(r: int, a: int) -> int:
        num = sum(mu[d] * (a ** (r // d)) for d in range(1, r + 1) if r % d == 0)
        assert num % r == 0
        return num // r

    # Cumulative point sums R_n(C) = sum_{d | n} d * (# deg-d closed points whose Frob^{n/d} lies in C)
    R_1 = [0] * (MAX_D + 1)
    R_2A = [0] * (MAX_D + 1)
    R_3A = [0] * (MAX_D + 1)
    R_5A = [0] * (MAX_D + 1)
    R_5B = [0] * (MAX_D + 1)

    for n in range(1, MAX_D + 1):
        # Total traces T_chi(n) = sum_{P in P^1(F_{11^n})} Tr(Frob_P | V_chi^{I_P})
        T1 = (11**n + 1, 0)
        T3 = (-S3[n][0], -S3[n][1])
        T3p = (-S3p[n][0], -S3p[n][1])
        T4 = (-S4[n][0], -S4[n][1])
        T5 = (-S5[n][0], -S5[n][1])
        # Subtract ramified points: 2 points with (1,1,1,0,1) always, plus 2 points with (1,1,1,2,1) if 2 | n
        ram_c3 = 2 if (n % 2 == 0) else 0
        U1 = (T1[0] - 2 - ram_c3, 0)
        U3 = (T3[0] - 2 - ram_c3, T3[1])
        U3p = (T3p[0] - 2 - ram_c3, T3p[1])
        U4 = (T4[0] - 2 * ram_c3, T4[1])
        U5 = (T5[0] - 2 - ram_c3, T5[1])

        num_1 = U1[0] + 3 * (U3[0] + U3p[0]) + 4 * U4[0] + 5 * U5[0]
        assert U3[1] + U3p[1] == 0 and num_1 % 60 == 0
        R_1[n] = num_1 // 60

        num_2A = U1[0] - (U3[0] + U3p[0]) + U5[0]
        assert num_2A % 4 == 0
        R_2A[n] = num_2A // 4

        num_3A = U1[0] + U4[0] - U5[0]
        assert num_3A % 3 == 0
        R_3A[n] = num_3A // 3

        comb_5A = _zp_add(
            _zp_add(U1, (-U4[0], -U4[1])),
            _zp_add(_zp_mul((0, 1), U3), _zp_mul((1, -1), U3p)),
        )
        comb_5B = _zp_add(
            _zp_add(U1, (-U4[0], -U4[1])),
            _zp_add(_zp_mul((1, -1), U3), _zp_mul((0, 1), U3p)),
        )
        assert comb_5A[1] == 0 and comb_5A[0] % 5 == 0
        assert comb_5B[1] == 0 and comb_5B[0] % 5 == 0
        R_5A[n] = comb_5A[0] // 5
        R_5B[n] = comb_5B[0] // 5
        # Cross-check against W8-02r line 550 formula (11^n - 3 - phi S_3 - phi' S_3' + S_4)/5
        w8_num = _zp_sub(
            (11**n - 3 + S4[n][0], S4[n][1]),
            _zp_add(_zp_mul((0, 1), S3[n]), _zp_mul((1, -1), S3p[n])),
        )
        assert w8_num == comb_5A
        # Check sum of unramified point counts across all 5 classes equals 11^n + 1 - 2 - ram_c3
        assert R_1[n] + R_2A[n] + R_3A[n] + R_5A[n] + R_5B[n] == 11**n - 1 - ram_c3

    # Recover exact closed-place counts N_n(C) for all 5 classes and 1 <= n <= 35
    N_5A = [0] * (MAX_D + 1)
    N_5B = [0] * (MAX_D + 1)
    N_2A = [0] * (MAX_D + 1)
    N_3A = [0] * (MAX_D + 1)
    N_1 = [0] * (MAX_D + 1)

    for n in range(1, MAX_D + 1):
        # Twisted Mobius inversion for 5A, 5B
        s5a = 0
        s5b = 0
        for k in range(1, n + 1):
            if n % k == 0 and k % 5 != 0:
                ep = _eps5(k)
                s5a += mu[k] * (R_5A[n // k] if ep == 1 else R_5B[n // k])
                s5b += mu[k] * (R_5B[n // k] if ep == 1 else R_5A[n // k])
        assert s5a % n == 0 and s5b % n == 0
        N_5A[n] = s5a // n
        N_5B[n] = s5b // n

        # For 2A (order 2): R_n(2A) = sum_{d | n, 2 nmid (n/d)} d * N_d(2A)
        r2_rem = R_2A[n] - sum(d * N_2A[d] for d in range(1, n) if n % d == 0 and (n // d) % 2 != 0)
        assert r2_rem % n == 0
        N_2A[n] = r2_rem // n

        # For 3A (order 3, self-inverse): R_n(3A) = sum_{d | n, 3 nmid (n/d)} d * N_d(3A)
        r3_rem = R_3A[n] - sum(d * N_3A[d] for d in range(1, n) if n % d == 0 and (n // d) % 3 != 0)
        assert r3_rem % n == 0
        N_3A[n] = r3_rem // n

        # For identity class 1: R_n(1) includes identity frobenius + powers killing 2A, 3A, 5A, 5B
        killed = (
            sum(d * N_2A[d] for d in range(1, n) if n % d == 0 and (n // d) % 2 == 0)
            + sum(d * N_3A[d] for d in range(1, n) if n % d == 0 and (n // d) % 3 == 0)
            + sum(d * (N_5A[d] + N_5B[d]) for d in range(1, n) if n % d == 0 and (n // d) % 5 == 0)
            + sum(d * N_1[d] for d in range(1, n) if n % d == 0)
        )
        r1_rem = R_1[n] - killed
        assert r1_rem % n == 0
        N_1[n] = r1_rem // n
        assert min(N_1[n], N_2A[n], N_3A[n], N_5A[n], N_5B[n]) >= 0

    # Verify counterfeit family for m = 1, 2, 3 across all degrees 1 <= d <= 35:
    # Both directly from Q_m / Q_m' power-series & power-sums AND against necklace formula!
    counterfeit_summary: dict[str, dict] = {}
    for m in (1, 2, 3):
        Qm: list[ZPhi] = [(0, 0)] * (4 * m + 1)
        Qmp: list[ZPhi] = [(0, 0)] * (4 * m + 1)
        Qm[0] = Qmp[0] = (1, 0)
        # -11^m * phi = (0, -11^m); -11^m * phi' = (-11^m, 11^m)
        Qm[2 * m] = (0, -(11**m))
        Qmp[2 * m] = (-(11**m), 11**m)
        Qm[4 * m] = Qmp[4 * m] = (11 ** (2 * m), 0)

        # Formal power-series expansion of Ltilde_{3,m}(T) = L_3(T) * Q_m(T) / Q_m'(T) up to T^40
        SER_N = 40
        num_ser: list[ZPhi] = [(0, 0)] * (SER_N + 1)
        for i, ci in enumerate(L3_zp):
            for j, qj in enumerate(Qm):
                if i + j <= SER_N:
                    num_ser[i + j] = _zp_add(num_ser[i + j], _zp_mul(ci, qj))
        ltilde_ser: list[ZPhi] = [(0, 0)] * (SER_N + 1)
        for k in range(SER_N + 1):
            acc = num_ser[k]
            for j in range(1, min(k, 4 * m) + 1):
                if Qmp[j] != (0, 0):
                    acc = _zp_sub(acc, _zp_mul(Qmp[j], ltilde_ser[k - j]))
            ltilde_ser[k] = acc

        mod_pow = 11**m
        for k in range(SER_N + 1):
            orig_k = L3_zp[k] if k < len(L3_zp) else (0, 0)
            diff_k = _zp_sub(ltilde_ser[k], orig_k)
            assert diff_k[0] % mod_pow == 0 and diff_k[1] % mod_pow == 0, (
                f"Mod-11^{m} invisibility failed at T^{k}: {diff_k}"
            )
        # First nonzero difference at T^{2m} is exactly -11^m * sqrt(5) = (11^m, -2*11^m)
        first_diff = _zp_sub(ltilde_ser[2 * m], L3_zp[2 * m] if 2 * m < len(L3_zp) else (0, 0))
        assert first_diff == (11**m, -2 * (11**m))
        if m == 1:
            # Mod 121 check with phi = 85 mod 121 (sqrt(5) = 48 mod 121)
            c2_fake_mod121 = (ltilde_ser[2][0] + 85 * ltilde_ser[2][1]) % 121
            assert c2_fake_mod121 == 88 and L3_zp[2][0] % 121 == 11

        # Independent closed-place counts from power sums of Q_m and Q_m'
        SQm = _power_sums_from_poly_zp(Qm, MAX_D)
        SQmp = _power_sums_from_poly_zp(Qmp, MAX_D)
        R5A_tilde = [0] * (MAX_D + 1)
        R5B_tilde = [0] * (MAX_D + 1)
        for n in range(1, MAX_D + 1):
            dS = _zp_sub(SQm[n], SQmp[n])
            S3_t = _zp_add(S3[n], dS)
            S3p_t = _zp_sub(S3p[n], dS)
            num_5a = _zp_sub(
                (11**n - 3 + S4[n][0], S4[n][1]),
                _zp_add(_zp_mul((0, 1), S3_t), _zp_mul((1, -1), S3p_t)),
            )
            num_5b = _zp_sub(
                (11**n - 3 + S4[n][0], S4[n][1]),
                _zp_add(_zp_mul((1, -1), S3_t), _zp_mul((0, 1), S3p_t)),
            )
            assert num_5a[1] == 0 and num_5a[0] % 5 == 0
            assert num_5b[1] == 0 and num_5b[0] % 5 == 0
            R5A_tilde[n] = num_5a[0] // 5
            R5B_tilde[n] = num_5b[0] // 5

        min_count = 10**30
        for n in range(1, MAX_D + 1):
            s5a = 0
            s5b = 0
            for k in range(1, n + 1):
                if n % k == 0 and k % 5 != 0:
                    ep = _eps5(k)
                    s5a += mu[k] * (R5A_tilde[n // k] if ep == 1 else R5B_tilde[n // k])
                    s5b += mu[k] * (R5B_tilde[n // k] if ep == 1 else R5A_tilde[n // k])
            assert s5a % n == 0 and s5b % n == 0
            n5a_t = s5a // n
            n5b_t = s5b // n
            assert n5a_t >= 0 and n5b_t >= 0, f"Negative counterfeit count at m={m}, n={n}"
            min_count = min(min_count, n5a_t, n5b_t)

            exp_delta = _eps5(n // (2 * m)) * _necklace_W(n // (2 * m), -(11**m)) if n % (2 * m) == 0 else 0
            assert n5a_t - N_5A[n] == exp_delta
            assert n5b_t - N_5B[n] == -exp_delta
            if m == 1 and n in EXPECTED_W8_02R_M1_TABLE:
                assert (N_5A[n], N_5B[n], exp_delta, n5a_t, n5b_t) == EXPECTED_W8_02R_M1_TABLE[n]
            if n >= 4:
                assert 5 * n * n5a_t > 11 ** (n // 2) * (11 ** (n // 2) - 38 * m - 21)
                assert 5 * n * n5b_t > 11 ** (n // 2) * (11 ** (n // 2) - 38 * m - 21)

        counterfeit_summary[f"m={m}"] = {
            "surviving_poles": 4 * m,
            "first_diff_degree": 2 * m,
            "min_5A_5B_count_up_to_35": min_count,
        }

    # 6. Target 2 nonabelian group & CM reflex-field checks on A5 (explicit even permutations on Fin 5)
    from itertools import permutations

    a5_perms: list[tuple[int, ...]] = []
    for perm in permutations(range(5)):
        inv_cnt = sum(1 for i in range(5) for j in range(i + 1, 5) if perm[i] > perm[j])
        if inv_cnt % 2 == 0:
            a5_perms.append(perm)
    assert len(a5_perms) == 60

    def _p_mul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(a[b[i]] for i in range(5))

    def _p_inv(a: tuple[int, ...]) -> tuple[int, ...]:
        out = [0] * 5
        for i, v in enumerate(a):
            out[v] = i
        return tuple(out)

    id_p = (0, 1, 2, 3, 4)
    c5 = (1, 2, 3, 4, 0)
    c5_sq = _p_mul(c5, c5)
    tau2 = (1, 0, 3, 2, 4)
    tau3 = (1, 2, 0, 3, 4)
    assert tau2 in a5_perms and tau3 in a5_perms and c5 in a5_perms
    assert _p_mul(tau2, tau2) == id_p and tau2 != id_p  # C_2 -> A_5
    assert _p_mul(_p_mul(tau3, tau3), tau3) == id_p and tau3 != id_p  # C_3 -> A_5
    # Verify [A_5, A_5] = A_5
    comm_set = {_p_mul(_p_mul(a, b), _p_mul(_p_inv(a), _p_inv(b))) for a in a5_perms for b in a5_perms}
    comm_grp = set(comm_set)
    changed = True
    while changed:
        changed = False
        for g1 in list(comm_grp):
            for g2 in comm_set:
                pr = _p_mul(g1, g2)
                if pr not in comm_grp:
                    comm_grp.add(pr)
                    changed = True
    assert len(comm_grp) == 60

    cls_5A = {_p_mul(_p_mul(h, c5), _p_inv(h)) for h in a5_perms}
    cls_5B = {_p_mul(_p_mul(h, c5_sq), _p_inv(h)) for h in a5_perms}
    assert len(cls_5A) == 12 and len(cls_5B) == 12 and cls_5A.isdisjoint(cls_5B)

    def _signed5(g: tuple[int, ...]) -> int:
        if g in cls_5A:
            return 1
        if g in cls_5B:
            return -1
        return 0

    def _charsum(g: tuple[int, ...]) -> int:
        if g == id_p:
            return 6
        if _p_mul(g, g) == id_p:
            return -2
        if _p_mul(_p_mul(g, g), g) == id_p:
            return 0
        return 1

    # Verify table_cross: sum_{x in A5} characterSumZ(x) * signed5Z(g*x) = 20 * signed5Z(g)
    for g in a5_perms:
        lhs = sum(_charsum(x) * _signed5(_p_mul(g, x)) for x in a5_perms)
        assert lhs == 20 * _signed5(g)

    # Verify raw autocorrelation w = delta_1 + delta_tau2 is NOT a class function
    tau2_alt = (2, 3, 0, 1, 4)
    assert tau2_alt in a5_perms and tau2_alt != tau2
    w_nc = {g: (1 if g in (id_p, tau2) else 0) for g in a5_perms}
    cw_tau2 = sum(w_nc[x] * w_nc[_p_mul(tau2, x)] for x in a5_perms)
    cw_tau2_alt = sum(w_nc[x] * w_nc[_p_mul(tau2_alt, x)] for x in a5_perms)
    assert cw_tau2 == 2 and cw_tau2_alt == 0

    # Verify all subgroups of representative orders in A_5 have dim V_3^H = dim V_3'^H
    rep_subgroups = [
        [id_p],
        [id_p, tau2],
        [id_p, tau3, _p_mul(tau3, tau3)],
        [id_p, tau2, tau2_alt, _p_mul(tau2, tau2_alt)],
        [id_p, c5, c5_sq, _p_mul(c5_sq, c5), _p_inv(c5)],
        a5_perms,
    ]
    for H_sub in rep_subgroups:
        sum_diff = sum(_signed5(h) for h in H_sub)
        assert sum_diff == 0

    # Verify conductor-41959^2 quintic f(x) = x^5 - x^4 - 18x^3 - 15x^2 + 13x + 3 and CM type Phi stabilizer
    x_s = sp.Symbol("x")
    f_quintic = sp.Poly(x_s**5 - x_s**4 - 18 * x_s**3 - 15 * x_s**2 + 13 * x_s + 3, x_s)
    assert int(f_quintic.discriminant()) == 41959**2
    assert sp.count_roots(f_quintic) == 5  # Totally real

    phi_cm = {(g, 1) for g in a5_perms if g != id_p} | {(id_p, -1)}
    assert len(phi_cm) == 60
    stab_phi = [
        (h, eps)
        for h in a5_perms
        for eps in (1, -1)
        if {(_p_mul(h, g), eps * sgn) for (g, sgn) in phi_cm} == phi_cm
    ]
    assert stab_phi == [(id_p, 1)], f"Non-trivial CM type stabilizer: {stab_phi}"

    return {
        "prompt_sha256": prompt_sha,
        "response_sha256": resp_sha,
        "lean_sha256": lean_sha,
        "lean_hygiene": lean_stats,
        "genus": genus,
        "cartier_rank": rk_M,
        "cartier_det_mod11": det_M,
        "projector_ranks": projector_ranks,
        "point_counts_F11_1_2_3": [pts_11, pts_121, pts_1331],
        "counterfeit_audit_d35": counterfeit_summary,
        "quintic_disc": 41959**2,
        "cm_reflex_stabilizer_size": len(stab_phi),
    }


# =============================================================================
# STAGE 2: W8-03r — 11a1 Formal Group, Height-1 Blindness & m <= 2*sqrt(x) Audit
# =============================================================================

EXPECTED_W8_03R_C_1_TO_15: list[int] = [
    1, 0, -1, 2, -19, -6, 5, -108, 691, 200, 89, 6490, -26139, -6482, -8891,
]

EXPECTED_W8_03R_E_SELECT: dict[int, int] = {
    1: 1,
    2: 0,
    3: 2,
    4: -12,
    5: 496,
    6: -120,
    7: 54752,
    8: -124992,
    9: 5996896,
    10: -32965440,
    14: -6518692776960,
    18: -3230586482269255680,
    19: 265210755692944842752,
    25: 553431860041609860514479210496,
    30: -55698907289387851913451659084932055040,
}

EXPECTED_W8_03R_KAPPA_TABLE: dict[int, tuple[int, int, int, int]] = {
    # p: (a_p, kappa_p mod p^3, E_2 mod p^3, v_p(sigma_p^{(5)}(0)))
    3: (-1, 23, 17, 2),
    5: (1, 12, 102, 1),
    7: (-2, 189, 129, 1),
    13: (4, 1264, 207, 0),
    17: (-2, 2609, 3079, 0),
    23: (-1, 5400, 8198, 0),
    31: (7, 10891, 18259, 0),
    37: (3, 7577, 10378, 0),
    41: (-8, 64274, 55760, 0),
    43: (-6, 62413, 46110, 0),
    47: (8, 81608, 58930, 0),
}

EXPECTED_W8_03R_UNIT_ROOTS: dict[int, tuple[int, int, int]] = {
    3: (11, 15, 0),
    5: (96, 10, 100),
    7: (222, 126, 294),
    13: (719, 1703, 1014),
    17: (1885, 2006, 578),
    23: (551, 437, 8993),
    31: (1650, 3069, 3844),
    37: (1816, 7067, 41070),
    41: (56941, 5412, 42025),
    43: (68106, 71724, 55470),
    47: (54951, 68620, 86151),
}


def _series_mul_int(a: list[int], b: list[int], deg: int) -> list[int]:
    out = [0] * (deg + 1)
    for i, x in enumerate(a):
        if x:
            lim = min(deg - i, len(b) - 1)
            for j in range(lim + 1):
                out[i + j] += x * b[j]
    return out


def _count_11a1_mod_p(p: int) -> int:
    # Projective count on y^2 + y = x^3 - x^2 - 10x - 20 over F_p
    if p == 2:
        pts = 1
        for x in range(2):
            rhs = (x**3 - x**2 - 10 * x - 20) % 2
            for y in range(2):
                if (y * y + y) % 2 == rhs:
                    pts += 1
        return pts
    # Complete square: (2y + 1)^2 = 4x^3 - 4x^2 - 40x - 79
    pts = 1
    half = (p - 1) // 2
    for x in range(p):
        disc = (4 * x**3 - 4 * x**2 - 40 * x - 79) % p
        if disc == 0:
            pts += 1
        elif pow(disc, half, p) == 1:
            pts += 2
    return pts


def check_stage_w8_03r() -> dict:
    prompt_sha = _verify_hash("W8-03-prompt")
    resp_sha = _verify_hash("W8-03r-response")
    lean_sha = _verify_hash("W8-03r-lean")
    fable_sha = _verify_hash("W8-fable-sqrt")
    lean_stats = _verify_lean_hygiene(
        "attacks/lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean",
        ["Mathlib", "ExtendedRiemannHypothesis"],
        expected_lines=322,
        expected_pub_thms=31,
        expected_priv_thms=0,
    )
    _verify_archive_anchors(
        {
            "ExtendedRiemannHypothesis.lean": [
                "def Statement : Prop :=",
                "NumberField.dedekindZeta F s",
            ]
        }
    )

    # Check verbatim 0-line Lean delta between W8-03r inline Lean block and committed Lean file
    resp_txt = (REPO_ROOT / EXPECTED_INPUT_HASHES["W8-03r-response"][0]).read_text(encoding="utf-8")
    lean_txt = (REPO_ROOT / EXPECTED_INPUT_HASHES["W8-03r-lean"][0]).read_text(encoding="utf-8")
    m_block = re.search(r"```lean\n(.*?)\n```", resp_txt, flags=re.S)
    assert m_block is not None and m_block.group(1).strip() == lean_txt.strip()

    # 1. Expand w(T), omega = sum_{n>=1} c_n T^{n-1} dT, log_E(T), and exp_E(z) through degree 65
    N_DEG = 65
    w = [0] * (N_DEG + 3)
    w[3] = 1
    # Fixed-point iteration: w = T^3 - T^2*w + (1 - 10T)*w^2 - 20*w^3 (stabilizes degree-by-degree)
    for deg in range(4, N_DEG + 3):
        w2 = _series_mul_int(w, w, deg)
        w3 = _series_mul_int(w2, w, deg)
        t3 = 1 if deg == 3 else 0
        t2w = w[deg - 2] if deg >= 2 else 0
        one_minus_10t_w2 = w2[deg] - (10 * w2[deg - 1] if deg >= 1 else 0)
        w[deg] = t3 - t2w + one_minus_10t_w2 - 20 * w3[deg]

    w2 = _series_mul_int(w, w, N_DEG)
    # F_w(T) = 1 + T^2 - 2*w + 20*T*w + 60*w^2
    Fw = [0] * (N_DEG + 1)
    Fw[0] = 1
    Fw[2] = 1
    for k in range(N_DEG + 1):
        Fw[k] += -2 * w[k] + (20 * w[k - 1] if k >= 1 else 0) + 60 * w2[k]

    # Invert F_w(T) in Z[[T]]: omega/dT = 1/F_w = sum_{n>=1} c_n T^{n-1}
    inv_Fw = [0] * (N_DEG + 1)
    inv_Fw[0] = 1
    for k in range(1, N_DEG + 1):
        inv_Fw[k] = -sum(Fw[j] * inv_Fw[k - j] for j in range(1, k + 1))
    c_seq = [0] + inv_Fw[:N_DEG]  # 1-indexed: c_1 .. c_{65}

    assert c_seq[1:16] == EXPECTED_W8_03R_C_1_TO_15
    assert c_seq[30] == 61220704114

    # Compute e_n = D^n(T)(0) for 1 <= n <= 30 via invariant derivation D = F_w(T) * d/dT
    # AND independently verify compositional inverse log_E(exp_E(z)) = z through degree 30!
    E_DEG = 30
    cur_f = [0] * (E_DEG + 2)
    cur_f[1] = 1  # f_0(T) = T
    e_seq = [0] * (E_DEG + 1)
    Fw_e = Fw[: E_DEG + 2]
    for n in range(1, E_DEG + 1):
        # Differentiate cur_f and multiply by Fw_e
        df = [(k + 1) * cur_f[k + 1] for k in range(E_DEG + 1)] + [0]
        cur_f = _series_mul_int(Fw_e, df, E_DEG + 1)
        e_seq[n] = cur_f[0]

    for idx, exp_val in EXPECTED_W8_03R_E_SELECT.items():
        assert e_seq[idx] == exp_val, f"e_{idx} = {e_seq[idx]} != {exp_val}"

    # Independent compositional-inverse check over Q up to degree 25
    INV_CHK = 25
    exp_q = [Fraction(0)] + [Fraction(e_seq[n], math.factorial(n)) for n in range(1, INV_CHK + 1)]
    log_comp = [Fraction(0)] * (INV_CHK + 1)
    pow_exp = [Fraction(1)] + [Fraction(0)] * INV_CHK
    for m in range(1, INV_CHK + 1):
        # Multiply pow_exp by exp_q up to INV_CHK
        nxt = [Fraction(0)] * (INV_CHK + 1)
        for i in range(INV_CHK + 1):
            if pow_exp[i]:
                for j in range(1, INV_CHK - i + 1):
                    if exp_q[j]:
                        nxt[i + j] += pow_exp[i] * exp_q[j]
        pow_exp = nxt
        cm_over_m = Fraction(c_seq[m], m)
        for k in range(m, INV_CHK + 1):
            log_comp[k] += cm_over_m * pow_exp[k]
    assert log_comp[1] == Fraction(1) and all(log_comp[k] == 0 for k in range(2, INV_CHK + 1))

    # 2. Failure of exact Honda equality vs Atkin-Swinnerton-Dyer congruence across primes
    primes_1000 = [q for q in _sieve_primes(1000) if q != 11]
    ap_map = {q: q + 1 - _count_11a1_mod_p(q) for q in primes_1000}

    assert c_seq[5] - ap_map[5] * c_seq[1] == -20 != 0
    assert c_seq[9] - ap_map[3] * c_seq[3] + 3 * c_seq[1] == 693 != 0

    for q in (2, 3, 5, 7, 13, 17, 19):
        aq = ap_map[q]
        for n in range(1, N_DEG // q + 1):
            c_div = c_seq[n // q] if (n % q == 0) else 0
            asd_lhs = c_seq[n * q] - aq * c_seq[n] + q * c_div
            mod_q = q ** (1 + v_p_int(n, q))
            assert asd_lhs % mod_q == 0, f"ASD failed at p={q}, n={n}: {asd_lhs} mod {mod_q}"

    # Verify ordinary e_n positive valuation witnesses & Carbon's structural law e_{q(p-1)+2} = 0 mod p
    assert v_p_int(e_seq[4], 3) == 1 and v_p_int(e_seq[6], 5) == 1 and v_p_int(e_seq[8], 7) == 1
    assert v_p_int(e_seq[14], 13) == 1 and v_p_int(e_seq[18], 17) == 1
    assert v_p_int(c_seq[19], 19) == 1 and v_p_int(e_seq[19], 19) == 1
    for n in range(19, 31):
        assert v_p_int(e_seq[n], 19) == 1

    # 3. Direct verification of the Sharp Uniform Lower Bound = 0 Theorem over Z_p[[T]]
    # For ordinary p in {3, 5, 7, 13, 17} and every 1 <= j <= 25, f = T^r (j = q*(p-1) + r, 1 <= r <= p-1)
    # achieves D^j(T^r)(0) = a_p^q * r! != 0 mod p!
    for q_ord in (3, 5, 7, 13, 17):
        aq = ap_map[q_ord]
        assert aq % q_ord != 0
        # Precompute D^j(T^r)(0) for 1 <= r <= q_ord - 1 and 1 <= j <= 25
        for r in range(1, q_ord):
            f_ser = [0] * 28
            f_ser[r] = 1
            for j in range(1, 26):
                df = [(k + 1) * f_ser[k + 1] for k in range(27)] + [0]
                f_ser = _series_mul_int(Fw[:28], df, 27)
                if (j - r) >= 0 and (j - r) % (q_ord - 1) == 0:
                    q_exp = (j - r) // (q_ord - 1)
                    expected_mod = (pow(aq, q_exp, q_ord) * math.factorial(r)) % q_ord
                    assert expected_mod != 0
                    assert f_ser[0] % q_ord == expected_mod
            if r == 1:
                # For r=1 (f=T), also confirm p | e_{m*(p-1)+2} for all m >= 0 in range!
                for j in range(2, 26):
                    if (j - 2) % (q_ord - 1) == 0:
                        assert e_seq[j] % q_ord == 0

    # Supersingular contrast at p = 19: for ALL 1 <= r <= 25 and ALL 19 <= j <= 25, 19 | D^j(T^r)(0)
    for r in range(1, 26):
        f_ser = [0] * 28
        f_ser[r] = 1
        for j in range(1, 26):
            df = [(k + 1) * f_ser[k + 1] for k in range(27)] + [0]
            f_ser = _series_mul_int(Fw[:28], df, 27)
            if j >= 19:
                assert f_ser[0] % 19 == 0

    # 4. Good primes <= 1000 supersingular census, p <= 100 p-power coeffs, unit roots & kappa_p mod p^3
    ss_primes = [q for q in primes_1000 if ap_map[q] % q == 0]
    assert ss_primes == [2, 19, 29, 199, 569, 809]

    # Wrong-root ASD counterexample when p | c_n: p = 5, n = 2, beta = 2 != a_5 (1)
    assert c_seq[10] - 2 * c_seq[2] == 200 and v_p_int(200, 5) == 2

    # Quadratic twist E^{(-2)} separation at p in {5, 7, 13}
    for q_tw, exp_res in [(5, -3), (7, 1), (13, 19)]:
        assert pow(-2 % q_tw, (q_tw - 1) // 2, q_tw) == q_tw - 1  # -2 nonsquare mod q_tw
        a_e = ap_map[q_tw]
        a_tw = -a_e
        h2_minus_b_h1 = (a_e * a_e - q_tw) - a_tw * a_e
        assert h2_minus_b_h1 == exp_res and h2_minus_b_h1 % q_tw != 0

    # Compute kappa_p mod p^3 both directly in T-coordinates (for p = 3, 5, 7 up to 7^3 = 343)
    # and via the exact differential recurrence on H(v) = (1 - v - 10*v^2 - (79/4)*v^3)^{-1/2}
    # for all 11 ordinary primes p in {3, 5, 7, 13, 17, 23, 31, 37, 41, 43, 47}.
    T_KAPPA_DEG = 350
    w_t = [0] * (T_KAPPA_DEG + 4)
    w2_t = [0] * (T_KAPPA_DEG + 4)
    w_t[3] = 1
    for deg in range(4, T_KAPPA_DEG + 4):
        # Update w2_t[deg - 1] first (uses w_t[3 .. deg - 4], already finalized!)
        d1 = deg - 1
        w2_t[d1] = sum(w_t[i] * w_t[d1 - i] for i in range(3, d1 - 2))
        w2_t[deg] = sum(w_t[i] * w_t[deg - i] for i in range(3, deg - 2))
        w3_deg = sum(w2_t[i] * w_t[deg - i] for i in range(6, deg - 2))
        w_t[deg] = -w_t[deg - 2] + w2_t[deg] - 10 * w2_t[deg - 1] - 20 * w3_deg

    Fw_t = [0] * (T_KAPPA_DEG + 3)
    Fw_t[0] = 1
    Fw_t[2] = 1
    for k in range(3, T_KAPPA_DEG + 3):
        w2_k = sum(w_t[i] * w_t[k - i] for i in range(3, k - 2))
        Fw_t[k] += -2 * w_t[k] + 20 * w_t[k - 1] + 60 * w2_k

    inv_Fw_t = [0] * (T_KAPPA_DEG + 3)
    inv_Fw_t[0] = 1
    for k in range(1, T_KAPPA_DEG + 3):
        inv_Fw_t[k] = -sum(Fw_t[j] * inv_Fw_t[k - j] for j in range(1, k + 1))
    c_big = [0] + inv_Fw_t[: T_KAPPA_DEG + 2]

    # Compute x(T) = T / w(T) = T^{-2} * (w(T)/T^3)^{-1}
    u_w = [w_t[k + 3] for k in range(T_KAPPA_DEG + 1)]  # u_w[0] = 1
    inv_uw = [0] * (T_KAPPA_DEG + 1)
    inv_uw[0] = 1
    for k in range(1, T_KAPPA_DEG + 1):
        inv_uw[k] = -sum(u_w[j] * inv_uw[k - j] for j in range(1, k + 1))
    # x(T) = T^{-2} * sum_{k>=0} inv_uw[k] T^k, so x(T)*(omega/dT) = T^{-2} * (inv_uw * inv_Fw_t)
    # Coefficient d_n = [T^{n-1}] (x * omega/dT) = [T^{n+1}] (inv_uw * inv_Fw_t) for n >= 1!
    def _d_coeff_T(n: int) -> int:
        m_idx = n + 1
        return sum(inv_uw[i] * inv_Fw_t[m_idx - i] for i in range(m_idx + 1))

    for q_small in (3, 5, 7):
        q3 = q_small**3
        dq3 = _d_coeff_T(q3)
        cq3 = c_big[q3]
        kap_T = (-dq3 * pow(cq3, -1, q3)) % q3
        assert kap_T == EXPECTED_W8_03R_KAPPA_TABLE[q_small][1]

    # Now verify ALL 11 primes in EXPECTED_W8_03R_KAPPA_TABLE via H(v) recurrence + unit-root table!
    for q_p, (exp_ap, exp_kap, exp_e2, exp_v5) in EXPECTED_W8_03R_KAPPA_TABLE.items():
        assert ap_map[q_p] == exp_ap
        q3 = q_p**3
        j_max = (q3 + 1) // 2
        # Total p-adic valuation lost in dividing by 1..j_max is v_{q_p}(j_max!)
        v_loss = 0
        tmp = j_max
        while tmp >= q_p:
            tmp //= q_p
            v_loss += tmp
        mod_big = q_p ** (3 + v_loss)
        inv2 = (mod_big + 1) // 2
        inv4 = (inv2 * inv2) % mod_big
        inv8 = (inv4 * inv2) % mod_big

        # Recurrence: (j + 1) h_{j+1} = (j + 1/2) h_j + 10 j h_{j-1} + (79/8)(2j - 1) h_{j-2}
        #Wait: check sign of P(v) = 1 - v - 10 v^2 - (79/4) v^3 vs x = u^{-2} on y^2 + y = x^3 - x^2 - 10x - 20!
        # When (2y+1)^2 = 4x^3 - 4x^2 - 40x - 79 and x = u^{-2}:
        # 2y + 1 = 2 u^{-3} sqrt(1 - u^2 - 10 u^4 - (79/4) u^6), dx = -2 u^{-3} du,
        # so omega = -dx / (2y+1) = du * (1 - u^2 - 10 u^4 - (79/4) u^6)^{-1/2},
        # and x * omega = u^{-2} du * H(u^2) = sum_{j>=0} h_j u^{2j - 2} du!
        # In (x + kappa_p) * omega = (u^{-2} + kappa_p) H(u^2) du, the coefficient of u^{p^3 - 1} du is:
        # 2j - 2 = p^3 - 1 => j = (p^3 + 1)/2 from u^{-2} H(u^2), plus 2j' = p^3 - 1 => j' = (p^3 - 1)/2 from kappa_p H(u^2)!
        # Thus h_{(p^3+1)/2} + kappa_p * h_{(p^3-1)/2} = 0 mod p^3 => kappa_p = -h_{(p^3+1)/2} * h_{(p^3-1)/2}^{-1} mod p^3!
        # Division-free unit-accumulator recurrence: U_0 = 1, m = q_p^{v_p(m)} * u_m, U_m = U_{m-1} * u_m,
        # h_tilde_m = U_m * h_m => q_p^{v_p(j+1)} * h_tilde_{j+1} = (j + 1/2)*h_tilde_j + 10*j*u_j*h_tilde_{j-1}
        #                          + (79/8)*(2*j - 1)*u_j*u_{j-1}*h_tilde_{j-2}.
        ht_prev2 = 0
        ht_prev1 = 0
        ht_cur = 1  # h_tilde_0 = 1
        u_prev1 = 1
        u_cur = 1
        cur_mod = mod_big
        ht_jm1 = 0
        for j in range(0, j_max):
            rhs = (
                ((j + inv2) * ht_cur)
                + (10 * j * u_cur * ht_prev1)
                + (79 * inv8 * (2 * j - 1) * u_cur * u_prev1 * ht_prev2)
            ) % cur_mod
            jp1 = j + 1
            vp = 0
            unit_part = jp1
            while unit_part % q_p == 0:
                unit_part //= q_p
                vp += 1
            if vp > 0:
                p_pow = q_p**vp
                assert rhs % p_pow == 0
                rhs //= p_pow
                cur_mod //= p_pow
                inv2 = (cur_mod + 1) // 2
                inv8 = (inv2 * inv2 * inv2) % cur_mod
                ht_prev1 %= cur_mod
                ht_cur %= cur_mod
            ht_prev2, ht_prev1, ht_cur = ht_prev1, ht_cur, rhs
            u_prev1, u_cur = u_cur, unit_part
            if jp1 == j_max - 1:
                ht_jm1 = ht_cur % q3
        assert cur_mod == q3 and u_cur == j_max
        ht_jmax = ht_cur % q3
        kap_mod = (-ht_jmax * pow((j_max * ht_jm1) % q3, -1, q3)) % q3
        e2_mod = (-4 - 12 * kap_mod) % q3
        assert kap_mod == exp_kap, f"p={q_p}: kappa={kap_mod} != {exp_kap}"
        assert e2_mod == exp_e2, f"p={q_p}: E_2={e2_mod} != {exp_e2}"

        # Check sigma_p^{(5)}(0) = 5*(3*kappa_p^2 + 14*kappa_p - 91) valuation mod p^3
        sig5_mod = (5 * (3 * kap_mod * kap_mod + 14 * kap_mod - 91)) % q3
        assert sig5_mod != 0
        assert v_p_int(sig5_mod, q_p) == exp_v5

        # Also verify Hensel unit root alpha_p of X^2 - a_p X + p = 0 mod p^3
        exp_alpha, exp_res1, exp_res2 = EXPECTED_W8_03R_UNIT_ROOTS[q_p]
        alpha = exp_ap % q_p
        for _ in range(3):
            f_val = (alpha * alpha - exp_ap * alpha + q_p) % q3
            df_val = (2 * alpha - exp_ap) % q3
            alpha = (alpha - f_val * pow(df_val, -1, q3)) % q3
        assert alpha == exp_alpha and (alpha * alpha - exp_ap * alpha + q_p) % q3 == 0
        # Note: in u = x^{-1/2}, du/dT = 1 + O(T), wait: c_{p^r} in T vs h_{(p^r-1)/2} in u differ mod p^3!
        # Let's verify unit-root residuals directly in T-coordinates for p in {3, 5, 7}!
        if q_p in (3, 5, 7):
            cp_mod = c_big[q_p] % q3
            cp2_mod = c_big[q_p * q_p] % q3
            assert (cp_mod - alpha) % q3 == exp_res1
            assert (cp2_mod - alpha * cp_mod) % q3 == exp_res2

    # Also verify exact symbolic expansion of sigma_p(T) through T^5:
    # -D^2 log sigma_p(T) = x(T) + kappa_p
    T_s, kap_s = sp.symbols("T kap")
    Fw_sym = sum(Fw[k] * T_s**k for k in range(8))
    # x(T) from T^{-2} * inv_uw
    x_laurent = sum(inv_uw[k] * T_s ** (k - 2) for k in range(7))
    sig_ansatz = (
        T_s
        - sp.Rational(1, 2) * (kap_s + 1) * T_s**3
        + sp.Rational(1, 2) * T_s**4
        + sp.Rational(1, 24) * (3 * kap_s**2 + 14 * kap_s - 91) * T_s**5
    )
    # zeta_sig = D(log sig) = F_w * sig' / sig; -D(zeta_sig) = -F_w * d/dT(zeta_sig) should match x(T) + kap up to O(T^2)!
    dlog_sig = sp.series(Fw_sym * sp.diff(sig_ansatz, T_s) / sig_ansatz, T_s, 0, 4).removeO()
    neg_D2_log_sig = sp.series(-Fw_sym * sp.diff(dlog_sig, T_s), T_s, 0, 2).removeO()
    target_x_plus_kap = sp.series(x_laurent + kap_s, T_s, 0, 2).removeO()
    assert sp.expand(neg_D2_log_sig - target_x_plus_kap) == 0

    # 5. November m <= 2*sqrt(x) scale barrier & Fable cross-family reconciliation
    A_s, f_s, m_s, k_s, b_s, x_s, L_s, E_s = sp.symbols("A f m k b x L E", positive=True)
    lhs_b1 = A_s * f_s * (m_s / k_s) * b_s * L_s + E_s
    rhs_b1 = f_s * (x_s * b_s) * L_s**3 / (m_s * k_s)
    scaled_diff = sp.simplify((rhs_b1 - lhs_b1) * (m_s * k_s) / (f_s * b_s * L_s))
    assert sp.expand(scaled_diff - (x_s * L_s**2 - A_s * m_s**2 - E_s * m_s * k_s / (f_s * b_s * L_s))) == 0

    # Fable's second simultaneous tight bottleneck (B4):
    # 3*(f*m*b*L^2) + r*denomBudget + 10*m*x1 + k*(6*denomBudget - dirAmt) <= k*(L*denomBudget - dirAmt)
    # With r = k + m - 1 and denomBudget = f*x*b*L^3/(m*k):
    x1_s, dir_s = sp.symbols("x1 dir", real=True)
    denom_b = f_s * x_s * b_s * L_s**3 / (m_s * k_s)
    r_s = k_s + m_s - 1
    b4_diff = (
        k_s * (L_s * denom_b - dir_s)
        - (3 * f_s * m_s * b_s * L_s**2 + r_s * denom_b + 10 * m_s * x1_s + k_s * (6 * denom_b - dir_s))
    )
    b4_norm = sp.simplify(b4_diff * m_s / (f_s * b_s * L_s**2))
    expected_b4 = x_s * L_s * (L_s - 7 - (m_s - 1) / k_s) - 3 * m_s**2 - 10 * m_s**2 * x1_s / (f_s * b_s * L_s**2)
    assert sp.simplify(b4_norm - expected_b4) == 0

    # Linear vs quadratic single-lift cost trade-off (1/2 vs 2/3):
    # R_p(m) = m^{-1} + m^p / x (p = 1 linear cost per lift -> m^2 total; p = 2 quadratic cost per lift -> m^3 total)
    p_cost = sp.Symbol("p_cost", positive=True)
    R_trade = 1 / m_s + (m_s**p_cost) / x_s
    m_opt = sp.solve(sp.diff(R_trade, m_s), m_s)[0]
    assert sp.simplify(m_opt.subs(p_cost, 1) - sp.sqrt(x_s)) == 0
    assert sp.simplify(m_opt.subs(p_cost, 2) - (x_s / 2) ** sp.Rational(1, 3)) == 0
    # Resulting zero-free half-plane Re(s) > 1 - 1/(p_cost + 1): 1/2 for p_cost=1, 2/3 for p_cost=2
    assert 1 - Fraction(1, 1 + 1) == Fraction(1, 2)
    assert 1 - Fraction(1, 2 + 1) == Fraction(2, 3)

    # Verify W8-03r's Landau real-pole counterexample Mellin transform:
    # R(x) = -x^{-1/2}*(2 + cos(gamma * log x)), int_1^infty R(x) x^{-s} dx = -2/(s - 1/2) - (s - 1/2)/((s - 1/2)^2 + gamma^2)
    u_var, s_var, gam_var = sp.symbols("u s gamma", positive=True)
    # Substitute x = exp(u), dx = exp(u) du, Re(s) > 1/2 (put w = s - 1/2 > 0)
    w_var = sp.Symbol("w", positive=True)
    mellin_val = sp.integrate(-sp.exp(-w_var * u_var) * (2 + sp.cos(gam_var * u_var)), (u_var, 0, sp.oo))
    assert sp.simplify(mellin_val - (-2 / w_var - w_var / (w_var**2 + gam_var**2))) == 0

    return {
        "prompt_sha256": prompt_sha,
        "response_sha256": resp_sha,
        "lean_sha256": lean_sha,
        "fable_report_sha256": fable_sha,
        "lean_hygiene": lean_stats,
        "lean_verbatim_zero_delta": True,
        "c5_minus_a5_c1": c_seq[5] - ap_map[5] * c_seq[1],
        "c9_minus_a3_c3_plus_3c1": c_seq[9] - ap_map[3] * c_seq[3] + 3 * c_seq[1],
        "e_valuations": {
            "e_2": e_seq[2],
            "e_4": e_seq[4],
            "e_6": e_seq[6],
            "e_8": e_seq[8],
            "v19_e19": v_p_int(e_seq[19], 19),
        },
        "supersingular_primes_le_1000": ss_primes,
        "sigma_fifth_deriv_v7_vs_v13": [
            EXPECTED_W8_03R_KAPPA_TABLE[7][3],
            EXPECTED_W8_03R_KAPPA_TABLE[13][3],
        ],
    }


# =============================================================================
# STAGE 3: W8-04r — E09-Joint Area, Sharp k=8 Tamagawa, Wild p=2,3 & Exceptional-j
# =============================================================================


def _weierstrass_invariants(a1: sp.Expr, a2: sp.Expr, a3: sp.Expr, a4: sp.Expr, a6: sp.Expr):
    b2 = a1**2 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3**2 + 4 * a6
    b8 = a1**2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3**2 - a4**2
    c4 = b2**2 - 24 * b4
    c6 = -(b2**3) + 36 * b2 * b4 - 216 * b6
    delta = -(b2**2) * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6
    return b2, b4, b6, b8, sp.expand(c4), sp.expand(c6), sp.expand(delta)


def _weierstrass_var_change(
    W: tuple[sp.Expr, sp.Expr, sp.Expr, sp.Expr, sp.Expr],
    u: sp.Expr,
    r: sp.Expr,
    s: sp.Expr,
    t: sp.Expr,
):
    a1, a2, a3, a4, a6 = W
    a1p = (a1 + 2 * s) / u
    a2p = (a2 - s * a1 + 3 * r - s**2) / u**2
    a3p = (a3 + r * a1 + 2 * t) / u**3
    a4p = (a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r**2 - 2 * s * t) / u**4
    a6p = (a6 + r * a4 + r**2 * a2 + r**3 - t * a3 - t**2 - r * t * a1) / u**6
    return tuple(sp.simplify(x) for x in (a1p, a2p, a3p, a4p, a6p))


def check_stage_w8_04r() -> dict:
    prompt_sha = _verify_hash("W8-04r-prompt")
    resp_sha = _verify_hash("W8-04r-response")
    lean_sha = _verify_hash("W8-04r-lean")
    lean_stats = _verify_lean_hygiene(
        "attacks/lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean",
        ["Mathlib", "SzpiroConjectureSharp", "AbcInequalityRationals"],
        expected_lines=1626,
        expected_pub_thms=32,
        expected_priv_thms=46,
    )
    _verify_archive_anchors(
        {
            "SzpiroConjectureSharp.lean": [
                "def IsGloballyMinimal (W : WeierstrassCurve ℤ) : Prop :=",
                "def twoCubic {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=",
                "noncomputable def curveArea (W : WeierstrassCurve ℂ) : ℝ := 2 * ∫ x : ℂ, ‖twoCubic W x‖⁻¹",
                "noncomputable def faltingsHeightInt (W : WeierstrassCurve ℤ) : ℝ :=",
                "def OverRationals : Prop :=",
            ],
            "AbcInequalityRationals.lean": [
                "def AbcInequality : Prop :=",
            ],
        }
    )

    # 1. Symbolic verification of twoCubic depressed shift, disc polynomial bound, and 3*pi/2 > 1 area constant
    a1, a2, a3, a4, a6, z, B = sp.symbols("a1 a2 a3 a4 a6 z B")
    b2, b4, b6, _, c4, c6, delta = _weierstrass_invariants(a1, a2, a3, a4, a6)
    assert sp.expand(c4**3 - c6**2 - 1728 * delta) == 0

    def _two_cubic(x_expr: sp.Expr) -> sp.Expr:
        return 4 * x_expr**3 + b2 * x_expr**2 + 2 * b4 * x_expr + b6

    shifted = sp.expand(_two_cubic(z - b2 / sp.Integer(12)))
    depressed = sp.expand(4 * z**3 - c4 * z / sp.Integer(12) - c6 / sp.Integer(216))
    assert sp.expand(shifted - depressed) == 0

    r_max = B**2 / sp.Integer(6)
    disc_poly_max = sp.simplify(4 * r_max**3 + (B**4 / sp.Integer(12)) * r_max + B**6 / sp.Integer(216))
    assert sp.simplify(disc_poly_max - B**6 / sp.Integer(27)) == 0

    disc_area = sp.pi * r_max**2
    lower_curve_area = sp.simplify(2 * disc_area * (sp.Integer(27) / B**6))
    assert sp.simplify(lower_curve_area - (3 * sp.pi / 2) / B**2) == 0
    assert float(3 * math.pi / 2) > 4.71 > 1.0

    # Cusp ⟨0,0,0,0,0⟩ has twoCubic(z) = 4*z^3, radial integral int_0^1 r*(4*r^3)^{-1} dr = +oo
    r_pos = sp.Symbol("r_pos", positive=True)
    assert sp.integrate(r_pos / (4 * r_pos**3), (r_pos, 0, 1)) == sp.oo

    # 2. Tamagawa bounds: Kodaira c_p <= max(1, v_p(Delta_min)), universal validity of max 4 for 1 <= k <= 7,
    #    and sharp k = 8 failure on BOTH the minimal 2,623-prime witness AND the Lean 3,511-odd-prime witness!
    # Check all Kodaira minimal rows satisfy c_p <= max(1, v_p(Delta_min))
    kodaira_rows = [
        ("I_0", 0, 1),
        ("I_1", 1, 1),
        ("I_4", 4, 4),
        ("II", 2, 1),
        ("III", 3, 2),
        ("IV", 4, 3),
        ("I_0*", 6, 4),
        ("I_1*", 7, 4),
        ("IV*", 8, 3),
        ("III*", 9, 2),
        ("II*", 10, 1),
    ]
    for kname, v_del, max_cp in kodaira_rows:
        assert max_cp <= max(1, v_del), f"Kodaira row {kname} violates c_p <= max(1, v_p(Delta))"

    # Exact k=1 and k=2 max-4 ratios
    assert Fraction(4, 2) * Fraction(4, 3) == Fraction(8, 3) < 4
    assert Fraction(4**12, 2 * 3 * 5 * 7 * 11 * 13) == Fraction(16777216, 30030) < 256**2

    # Unrestricted supremum over ALL Delta >= 1 (including high prime powers e >= 5, e.g. e=10 at k=7, p=2!)
    primes_65536 = _sieve_primes(65536)
    max4_k1_to_7_slack_bits: dict[int, tuple[int, int]] = {}
    for k in range(1, 8):
        thresh = 4**k
        num_sup = 1
        den_sup = 1
        for q in primes_65536:
            if q >= thresh:
                break
            # Find exact rational maximum of (max(4, e)^k / q^e) over e >= 0 (for e > 4*k, e^k/q^e decreases strictly)
            best = Fraction(1, 1)  # e = 0
            e_lim = max(12, 6 * k)
            for e in range(1, e_lim + 1):
                cand = Fraction(max(4, e) ** k, q**e)
                if cand > best:
                    best = cand
            num_sup *= best.numerator
            den_sup *= best.denominator
        rhs_pow_k = (2 * k) ** (k * (2**k))
        assert num_sup < rhs_pow_k * den_sup, f"max-4 unexpectedly failed at k={k}"
        max4_k1_to_7_slack_bits[k] = (num_sup.bit_length(), (rhs_pow_k * den_sup).bit_length())

    # Sharp k = 8 failure:
    # Witness A: Minimal squarefree witness Delta_min = prod_{p <= 23581} p (2,623 primes)
    primes_2623 = [q for q in primes_65536 if q <= 23581]
    assert len(primes_2623) == 2623 and primes_2623[-1] == 23581 and primes_2623[-2] == 23567
    delta_2622 = math.prod(primes_2623[:-1])
    delta_2623 = delta_2622 * 23581
    lhs_2622 = (16 ** (8 * 256)) * delta_2622
    rhs_2622 = 4 ** (8 * 2622)
    assert lhs_2622 > rhs_2622, "2,622 primes should NOT yet violate k=8 bound"

    lhs_2623 = (16 ** (8 * 256)) * delta_2623
    rhs_2623 = 4 ** (8 * 2623)
    assert lhs_2623 < rhs_2623, "Minimal 2,623-prime k=8 counterexample failed"
    assert (lhs_2623.bit_length(), rhs_2623.bit_length()) == (41967, 41969)

    # Witness B: Lean kernel-verified odd-prime < 32768 witness (3,511 odd primes via scanOdd 0 14)
    small_odd = [q for q in primes_65536 if 3 <= q <= 181]
    assert len(small_odd) == 41
    odd_primes_32768 = [q for q in primes_65536 if 3 <= q < 32768]
    assert len(odd_primes_32768) == 3511
    for idx_k in range(2**14):
        n_odd = 2 * idx_k + 1
        fast_flag = (n_odd in small_odd) if n_odd <= 181 else all(n_odd % q != 0 for q in small_odd)
        true_flag = (n_odd >= 3) and (n_odd in odd_primes_32768)
        assert fast_flag == true_flag, f"isOddPrimeFast mismatch at {n_odd}"

    scan_count = len(odd_primes_32768)
    scan_bit_sum = sum((q * q).bit_length() for q in odd_primes_32768)  # Nat.log2(q*q) + 1 == bit_length(q*q)
    assert 16384 + scan_bit_sum < 32 * scan_count

    delta_lean_3511 = math.prod(odd_primes_32768)
    lhs_3511 = (16 ** (8 * 256)) * delta_lean_3511
    rhs_3511 = 4 ** (8 * 3511)
    assert lhs_3511 < rhs_3511, "Lean 3,511-odd-prime k=8 witness failed"

    # 3. Symbolic verification of wild p = 2, 3 reducing variable changes and sharpness witnesses W_2, W_3
    # p = 2: a1 = 2*d, a3 = 2*e, A2 = a2 + d^2, A4 = a4 + 2*d*e, A6 = a6 + e^2,
    #        C = (u=2, r=A2, s=-d, t=-e - A2*d)
    d_s, e_s, D_s, E_s = sp.symbols("d e D E")
    A2_s = a2 + d_s**2
    A4_s = a4 + 2 * d_s * e_s
    A6_s = a6 + e_s**2
    W_even = (2 * d_s, a2, 2 * e_s, a4, a6)
    _, _, _, _, c4_2, c6_2, del_2 = _weierstrass_invariants(*W_even)
    assert sp.expand(c4_2 - 16 * (A2_s**2 - 3 * A4_s)) == 0
    assert sp.expand(c6_2 - (-32) * (2 * A2_s**3 - 9 * A2_s * A4_s + 27 * A6_s)) == 0

    Wp_2 = _weierstrass_var_change(W_even, sp.Integer(2), A2_s, -d_s, -e_s - A2_s * d_s)
    assert Wp_2[0] == 0
    assert sp.expand(Wp_2[1] - A2_s) == 0
    assert Wp_2[2] == 0
    assert sp.expand(16 * Wp_2[3] - (A4_s + 5 * A2_s**2)) == 0
    assert sp.expand(64 * Wp_2[4] - (A6_s + A2_s * A4_s + 2 * A2_s**3)) == 0
    # Verify divisibility identities 3*(A4 + 5*A2^2) = 16*(A2^2 - D) and 27*(A6 + A2*A4 + 2*A2^3) = 64*(A2^3 - 3*A2*D - E)
    A4_sub = (A2_s**2 - 16 * D_s) / sp.Integer(3)
    A6_sub = (-64 * E_s - 2 * A2_s**3 + 9 * A2_s * A4_sub) / sp.Integer(27)
    assert sp.expand((A4_sub + 5 * A2_s**2) - 16 * (A2_s**2 - D_s) / sp.Integer(3)) == 0
    assert sp.expand((A6_sub + A2_s * A4_sub + 2 * A2_s**3) - 64 * (A2_s**3 - 3 * A2_s * D_s - E_s) / sp.Integer(27)) == 0
    _, _, _, _, _, _, del_2p = _weierstrass_invariants(*Wp_2)
    assert sp.expand(del_2 - 4096 * del_2p) == 0

    # p = 3: b2 = a1^2 + 4*a2 = 3*b, C = (u=3, r=2*b, s=a1, t=13*a3 - b*a1)
    b_s = sp.Symbol("b")
    a2_sub3 = (3 * b_s - a1**2) / sp.Integer(4)
    W_tri = (a1, a2_sub3, a3, a4, a6)
    _, _, _, _, c4_3, c6_3, del_3 = _weierstrass_invariants(*W_tri)
    Wp_3 = _weierstrass_var_change(W_tri, sp.Integer(3), 2 * b_s, a1, 13 * a3 - b_s * a1)
    assert sp.expand(Wp_3[0] - a1) == 0
    assert sp.expand(Wp_3[1] - a2_sub3) == 0
    assert sp.expand(Wp_3[2] - a3) == 0
    N4_s = a4 - 40 * a1 * a3 + 15 * b_s**2
    N6_s = a6 + b_s * (2 * a4 + a1 * a3) + 11 * b_s**3 - 182 * a3**2
    assert sp.expand(81 * Wp_3[3] - N4_s) == 0
    assert sp.expand(729 * Wp_3[4] - N6_s) == 0
    assert sp.expand(48 * N4_s + c4_3 - 81 * (9 * b_s**2 - 24 * a1 * a3)) == 0
    assert sp.expand(27 * 64 * N6_s + 2 * c6_3 + 81 * b_s * c4_3 - 27 * 729 * (b_s**3 - 16 * a3**2)) == 0
    _, _, _, _, _, _, del_3p = _weierstrass_invariants(*Wp_3)
    assert sp.expand(del_3 - 531441 * del_3p) == 0

    # Sharpness witnesses W_2 = [0,0,0,8,64] and W_3 = [0,0,0,729,243] (with full rational u in Q^x check!)
    _, _, _, _, c4_w2, c6_w2, del_w2 = [int(x) for x in _weierstrass_invariants(0, 0, 0, 8, 64)]
    assert (c4_w2, c6_w2, del_w2) == (-384, -55296, -1802240)
    g_w2 = math.gcd(abs(c4_w2) ** 3, abs(c6_w2) ** 2)
    assert v_p_int(g_w2, 2) == 21

    # All rational v = p/q with |v| < 1, v != 0, and v^6 * c6_w2 in Z:
    v_cands_w2: list[Fraction] = []
    for q_den in range(2, 10):
        if abs(c6_w2) % (q_den**6) == 0:
            for p_num in range(-(q_den - 1), q_den):
                if p_num != 0 and math.gcd(abs(p_num), q_den) == 1:
                    v_cands_w2.append(Fraction(p_num, q_den))
    assert v_cands_w2 == [Fraction(-1, 2), Fraction(1, 2)]
    for v_rat in v_cands_w2:
        c4_scaled = v_rat**4 * c4_w2
        assert c4_scaled.denominator == 1 and int(c4_scaled) == -24
        assert (-24) % 2 == 0 and (-24) % 16 != 0  # Killed by c4_two_adic_gap

    _, _, _, _, c4_w3, c6_w3, del_w3 = [int(x) for x in _weierstrass_invariants(0, 0, 0, 729, 243)]
    assert (c4_w3, c6_w3, del_w3) == (-34992, -209952, -24820420464)
    g_w3 = math.gcd(abs(c4_w3) ** 3, abs(c6_w3) ** 2)
    assert v_p_int(g_w3, 3) == 16

    # All rational v = p/q with |v| < 1, v != 0, and v^6 * c6_w3 in Z (includes u = +-3/2 <=> v = +-2/3!)
    v_cands_w3: list[Fraction] = []
    for q_den in range(2, 10):
        if abs(c6_w3) % (q_den**6) == 0:
            for p_num in range(-(q_den - 1), q_den):
                if p_num != 0 and math.gcd(abs(p_num), q_den) == 1:
                    v_cands_w3.append(Fraction(p_num, q_den))
    assert v_cands_w3 == [Fraction(-2, 3), Fraction(-1, 3), Fraction(1, 3), Fraction(2, 3)]
    w3_rational_scalings: dict[str, tuple[int, int, int]] = {}
    for v_rat in v_cands_w3:
        c4_sc = v_rat**4 * c4_w3
        c6_sc = v_rat**6 * c6_w3
        del_sc = v_rat**12 * del_w3
        # Notice ALL FOUR rational scalings (including u = +-3/2!) produce INTEGRAL (c4', c6', Delta') with |Delta'| < |Delta|!
        assert c4_sc.denominator == 1 and c6_sc.denominator == 1 and del_sc.denominator == 1
        assert abs(int(del_sc)) < abs(del_w3)
        # Every one is killed by c4_c6_three_adic_implication: 3 | c4' yet 27 nmid c6'!
        assert int(c4_sc) % 3 == 0 and int(c6_sc) % 27 != 0
        w3_rational_scalings[f"u={1/v_rat}"] = (int(c4_sc), int(c6_sc), int(del_sc))

    # 4. Exceptional-j family W_p : y^2 = x^3 + p for all primes 5 <= p < 200
    tame_primes = [q for q in _sieve_primes(200) if q >= 5]
    for q_p in tame_primes:
        _, _, _, _, c4_p, c6_p, del_p = [int(x) for x in _weierstrass_invariants(0, 0, 0, 0, q_p)]
        assert c4_p == 0 and c6_p == -864 * q_p and del_p == -432 * (q_p**2)
        assert v_p_int(del_p, 2) == 4 and v_p_int(del_p, 3) == 3 and v_p_int(del_p, q_p) == 2
        log_min_disc = 4 * math.log(2) + 3 * math.log(3) + 2 * math.log(q_p)
        log_tame_cond = 2 * math.log(2) + 2 * math.log(3) + 2 * math.log(q_p)
        assert log_min_disc <= 6 * log_tame_cond

    return {
        "prompt_sha256": prompt_sha,
        "response_sha256": resp_sha,
        "lean_sha256": lean_sha,
        "lean_hygiene": lean_stats,
        "area_disc_constant": "3*pi/2",
        "max4_k1_to_7_bit_comparison": max4_k1_to_7_slack_bits,
        "k8_minimal_2623_bits": [lhs_2623.bit_length(), rhs_2623.bit_length()],
        "k8_lean_3511_scanOdd": [scan_count, scan_bit_sum],
        "k8_lean_3511_bits": [lhs_3511.bit_length(), rhs_3511.bit_length()],
        "wild_sharpness_valuations": {"v2_W2": 21, "v3_W3": 16},
        "W3_rational_scalings_killed": w3_rational_scalings,
    }


# =============================================================================
# RESUMABLE CHECKPOINTED HARNESS
# =============================================================================


def _max_rss_mb() -> float:
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform == "darwin":
        return round(rss / (1024 * 1024), 2)
    return round(rss / 1024.0, 2)


def _atomic_write_json(path: Path, payload: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        "w",
        dir=path.parent,
        prefix=".tmp_ckpt_",
        suffix=".json",
        delete=False,
        encoding="utf-8",
    ) as tf:
        tmp_p = Path(tf.name)
        json.dump(payload, tf, indent=2)
        tf.write("\n")
        tf.flush()
        os.fsync(tf.fileno())
    os.replace(tmp_p, path)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--stage",
        choices=("w8_02r", "w8_03r", "w8_04r", "all"),
        default="all",
        help="Run a single checkpointable audit stage (w8_02r, w8_03r, w8_04r) or all stages (default: all).",
    )
    parser.add_argument(
        "--checkpoint",
        type=Path,
        default=None,
        help="Optional JSON checkpoint path persisted atomically after each completed stage.",
    )
    parser.add_argument(
        "--resume",
        action="store_true",
        help="Reuse already-completed stages from --checkpoint when present.",
    )
    parser.add_argument(
        "--stage-timeout",
        type=int,
        default=15,
        help="Hard per-stage SIGALRM wall-clock guard in seconds (default: 15).",
    )
    args = parser.parse_args()

    t_start = time.perf_counter()
    ground = getattr(sp.polys.domains.GROUND_TYPES, "lower", lambda: str(sp.polys.domains.GROUND_TYPES))()
    self_sha = sha256_file(Path(__file__))

    stages = [
        ("w8_02r", "stage_w8_02r", check_stage_w8_02r),
        ("w8_03r", "stage_w8_03r", check_stage_w8_03r),
        ("w8_04r", "stage_w8_04r", check_stage_w8_04r),
    ]
    selected = stages if args.stage == "all" else [st for st in stages if st[0] == args.stage]

    ckpt_data: dict = {}
    if args.resume and args.checkpoint and args.checkpoint.is_file():
        loaded = json.loads(args.checkpoint.read_text(encoding="utf-8"))
        if loaded.get("sha256_prefix") == self_sha[:16] and loaded.get("ground_types") == ground:
            ckpt_data = loaded

    results: dict = {}
    stage_metrics: dict = {}
    has_sigalrm = hasattr(signal, "SIGALRM")
    prev_handler = None
    if has_sigalrm and args.stage_timeout > 0:
        def _on_timeout(signum, frame):
            raise TimeoutError(
                f"Stage timed out after {args.stage_timeout}s (maxRSS={_max_rss_mb():.2f} MB)"
            )

        prev_handler = signal.signal(signal.SIGALRM, _on_timeout)

    try:
        for st_id, st_key, st_fn in selected:
            if st_key in ckpt_data:
                results[st_key] = ckpt_data[st_key]
                stage_metrics[st_key] = ckpt_data.get("stage_metrics", {}).get(
                    st_key, {"seconds": 0.0, "max_rss_mb": _max_rss_mb(), "resumed": True}
                )
                print(
                    f"[STAGE {st_id}] RESUMED {st_key} | maxRSS={_max_rss_mb():.2f} MB",
                    file=sys.stderr,
                    flush=True,
                )
                continue

            if has_sigalrm and args.stage_timeout > 0:
                signal.alarm(args.stage_timeout)
            t0 = time.perf_counter()
            res = st_fn()
            dt = time.perf_counter() - t0
            if has_sigalrm and args.stage_timeout > 0:
                signal.alarm(0)

            rss_mb = _max_rss_mb()
            results[st_key] = res
            stage_metrics[st_key] = {"seconds": round(dt, 3), "max_rss_mb": rss_mb}
            print(
                f"[STAGE {st_id}] OK {st_key} | time={dt:.3f}s | maxRSS={rss_mb:.2f} MB",
                file=sys.stderr,
                flush=True,
            )

            if args.checkpoint:
                ckpt_payload = {
                    "ground_types": ground,
                    "sha256_prefix": self_sha[:16],
                    "stage_metrics": {**ckpt_data.get("stage_metrics", {}), **stage_metrics},
                    **{k: ckpt_data[k] for _, k, _ in stages if k in ckpt_data},
                    **results,
                }
                _atomic_write_json(args.checkpoint, ckpt_payload)
    finally:
        if has_sigalrm and args.stage_timeout > 0:
            signal.alarm(0)
            if prev_handler is not None:
                signal.signal(signal.SIGALRM, prev_handler)

    elapsed = time.perf_counter() - t_start
    max_rss = _max_rss_mb()
    summary = {
        "ground_types": ground,
        "sha256_prefix": self_sha[:16],
        "stage_selection": args.stage,
        "runtime_seconds": round(elapsed, 3),
        "max_rss_mb": max_rss,
        "stage_metrics": stage_metrics,
        **results,
    }
    print(json.dumps(summary, indent=2))
    print(
        f"PASS: webui_audit_w8_part2_carbon_check.py | stage={args.stage} | ground={ground} | "
        f"sha256={self_sha[:16]} | runtime={elapsed:.2f}s | maxRSS={max_rss:.1f}MB"
    )


if __name__ == "__main__":
    main()
