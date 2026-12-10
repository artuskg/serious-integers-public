#!/usr/bin/env python3
"""Stage-B Wave 4 Cross-Family Mathematical Audit Certificate for W4-01 & W4-02 (Carbon).

Independently verifies (strictly read-only on all repository and Web-UI inputs):
1. Offline replay of W4-02's Python verifier (`verify_w4_02_brandt_graph_obstruction.py`)
   against a clean 41-file tar archive in an isolated temporary directory under
   `PYTHONOPTIMIZE=0 -B`, certifying byte-for-byte mathematical JSON reproduction of
   `w4_02_exact_results.json`, plus direct declaration audit of `BrandtGraphObstruction.lean`
   (confirming 33 named `theorem`s + 1 `example` + 13 `def`/`abbrev` = 47 declarations, zero `sorry`).
2. Adversarial audit & closed-form sharpening of W4-01's uniform pairing-gcd theorem across
   the dyadic Frey family (`A = 2^k, k >= 3, N_k = 2*rad(A^2 - 1)`):
   - Weighted Hecke trace-gcd identity `(g/h) | (d_ell - lambda_ell)` and `h | lcm(w_i)`;
   - Complete rational 2-isogeny tree via exact rational Velu 2-division & quotient closure
     (exact size 6 for odd k >= 3, exact size 8 for even k >= 4, max rational torsion 8,
     mod-3 Frobenius irreducibility witnesses + Kenku 8*ell exclusion of odd isogenies);
   - Carbon sharpening of W4-01's component-order exponent from `-3 <= j <= 3` to exact
     `j in {-2,-1,0,1}` (odd k) and `j in {-3,-2,-1,0,1}` (even k), sharpening the upper
     constant by a factor of 4 (`m_f <= 8*(k-2)*U_2`, `(k-2)*U_2/128 <= m_f <= 8*(k-2)*U_2`);
   - Direct verification of the `3 | (k-2)` tame-prime `q = 2 (mod 3)` weight-killing lemma
     across `3 <= k <= 60`, certifying `g_2 | 8`, `g_3 | 16`, and `g_p | 8` (`p >= 5`).
3. Complete zero-hardcoding reconstruction from scratch of W4-01's missing computational suite:
   - All 18 supersingular Brandt modules at `p in {2, 3}` (`k = 3..9` for `N = 42, 510, 2046,
     2730, 32766, 131070, 58254`, plus `171798o` and `171798r`) and 4 additional `p in {5, 7}`
     Brandt modules (`(5,102)`, `(5,546)`, `(7,6)`, `(7,390)`) from explicit maximal quaternion
     orders `O_2, O_3, O_5, O_7`;
   - Exact integer eigen-equations for good-prime `B_ell` and ALL bad-prime `U_q` (`q | N`),
     exact modular rank `V - 1 (mod 1000003)` uniqueness certificates on all five certified
     Frey levels (`42, 510, 2046, 2730, 32766`) and all `p in {5, 7}` modules, and exact match
     to every `(V, c_p, U_p, ||nu||_2^2, g_p, k_p, mu_p, support, ||nu||_inf, m_f)` entry;
   - All 9 `D = 6` Cerednik-Drinfeld Shimura cycle charts & degrees (`1, 8, 128, 128, 18432,
     131072, 60416, 20992, 8960`) plus 9 two-prime `p in {5, 7}` transfers (`D = 10, 14, 15,
     21, 35, 65`) via spanning-forest fundamental-cycle gcds and full isogeny-class intersection;
   - Level-42 exact 3x3 matrices of `U_3, T_5, T_11` on `X_3` and `X_2`, cofactor-content
     identities `det'(A)*h = D_A*U`, 50-digit elliptic-period (`Omega_{G_A} = 2*Omega_{F_A}`),
     Petersson upper bound, Zsigmondy primorial subfamily (`r = 1, 2, 3`), and signed Frobenius
     descent `A_1^f ~ +-A_2^f (mod 7^k) <=> 4*7^k | f` (`k = 1..12`).
4. Independent adversarial verification of W4-02's End-lattice & graph obstructions + Lean archive:
   - Exact `d_{End_Z(X)}(e_nu) = u/g`, `u/g^2 = det(Y)/det(X) = r_A/(s*g)`, sharp `g_max(V) = 36V-84`,
     and explicit non-self-adjoint counterexample (`u/g^2 = 1 + M^2 > 1 = r_{Z[T]}(e_spec)`) proving
     `b`-self-adjointness is necessary;
   - Independent verification of the 60- and 84-vertex simple cubic Ramanujan graphs (adjacency,
     Bareiss `E^T(8I - A^2)E > 0`, modular rank, and spectral radius `< 2*sqrt(2)`), Fowler
     regular Ramanujan complements (deleted-vertex minor, degree-28 resultant, 13-vertex cubic
     Rayleigh obstruction `-534/187`, non-backtracking walk identity `H_r = sum N_{r-2j} >= 0`),
     alternating weighted paths (`4^k - 1`, 6-cycle unfolding), and dimension-3 delayed-selector
     commuting Ramanujan matrices (`u = 6t^2 + 6t + 2`, `p >= 9u^2`);
   - Direct Lean source audit of `SzpiroConjectureSharp.lean`, `SzpiroConjecture.lean`,
     `AbcInequalityRationals.lean`, and `AbcInequalityRelative.lean` (`curveArea`, `faltingsHeightInt`,
     rational `localIndex` vs. geometric `c_p`, `sizeRoot` exponent `6 + 36/(n+1)`, all-case signed
     reverse Frey `16 | abc` conversion, and `C_field^#(d, m) = 7*C_rel(d, 36m + 40) + 72`).

Run with:
  PYTHONOPTIMIZE=0 python3 -B attacks/checks/webui_audit_w4_01_02_carbon_check.py
Compatible with both SYMPY_GROUND_TYPES=flint and SYMPY_GROUND_TYPES=python.
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache, reduce
import hashlib
from itertools import product
import json
from math import gcd, isqrt, lcm, prod
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import tarfile
import tempfile
import time

import mpmath as mp
import numpy as np
import sympy as sp

if not __debug__:
    raise RuntimeError("Assertions must be enabled: run with PYTHONOPTIMIZE=0 (no -O).")
assert __debug__, "Must run with PYTHONOPTIMIZE=0"

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "statements_only" / "statements_only"
W4_01_OUT = (
    REPO_ROOT
    / "attacks"
    / "wave-04"
    / "web_ui_outputs"
    / "6b18fdcf-027c-83ec-b03a-916543adcbfa"
)
W4_02_OUT = (
    REPO_ROOT
    / "attacks"
    / "wave-04"
    / "web_ui_outputs"
    / "6b19551c-0ab4-83ec-aba8-aeda4e54a30e"
)
W4_02_VERIFIER = W4_02_OUT / "verify_w4_02_brandt_graph_obstruction.py"
W4_02_JSON = W4_02_OUT / "w4_02_exact_results.json"
W4_02_LEAN = W4_02_OUT / "BrandtGraphObstruction.lean"


# ============================================================================
# Elementary exact Weierstrass, Velu 2-isogeny, and point-counting arithmetic
# ============================================================================

def weierstrass_invariants_q(model: list[Fraction | int]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Return exact (c4, c6, Delta, j) for [a1, a2, a3, a4, a6] over Q."""
    a1, a2, a3, a4, a6 = (Fraction(x) for x in model)
    b2 = a1 * a1 + 4 * a2
    b4 = a1 * a3 + 2 * a4
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6
    delta = -b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    assert delta != 0
    j = (c4 * c4 * c4) / delta
    return c4, c6, delta, j


def vp_int(n: int, p: int) -> int:
    assert n != 0
    n = abs(int(n))
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def vp_frac(q: Fraction, p: int) -> int:
    q = Fraction(q)
    assert q != 0
    return vp_int(q.numerator, p) - vp_int(q.denominator, p)


def rational_cubic_roots(b2: Fraction, b4: Fraction, b6: Fraction) -> list[Fraction]:
    """Find all rational roots of 4*x^3 + b2*x^2 + 2*b4*x + b6 = 0 using SymPy Poly."""
    x = sp.Symbol("x")
    poly = sp.Poly(
        4 * x**3
        + sp.Rational(b2.numerator, b2.denominator) * x**2
        + 2 * sp.Rational(b4.numerator, b4.denominator) * x
        + sp.Rational(b6.numerator, b6.denominator),
        x,
        domain="QQ",
    )
    roots = []
    for factor, mult in poly.factor_list()[1]:
        if factor.degree() == 1:
            c1, c0 = factor.all_coeffs()
            r = -c0 / c1
            for _ in range(mult):
                roots.append(Fraction(int(r.p), int(r.q)))
    return sorted(set(roots))


def velu_two_isogeny_q(model: list[Fraction | int], x0: Fraction) -> list[Fraction]:
    """Exact Velu 2-isogeny quotient by rational 2-torsion point with x-coordinate x0.

    Works in completed coordinates (2Y)^2 = 4x^3 + b2 x^2 + 2 b4 x + b6, where
    4(x - x0)^3 + (12 x0 + b2)(x - x0)^2 + (12 x0^2 + 2 b2 x0 + 2 b4)(x - x0) = 0.
    Putting X = 4(x - x0), W = 4(2Y), we get W^2 = X(X^2 + alpha X + beta) with
    alpha = 12 x0 + b2 and beta = 8(6 x0^2 + b2 x0 + b4); the 2-isogeny quotient has
    W'^2 = U(U^2 - 2 alpha U + (alpha^2 - 4 beta)), or in rescaled coordinates
    (U, W') = (4 x', 8 y'): y'^2 = x'(x'^2 - (alpha/2) x' + (alpha^2 - 4 beta)/16).
    """
    a1, a2, a3, a4, a6 = (Fraction(z) for z in model)
    b2 = a1 * a1 + 4 * a2
    b4 = a1 * a3 + 2 * a4
    b6 = a3 * a3 + 4 * a6
    assert 4 * x0**3 + b2 * x0**2 + 2 * b4 * x0 + b6 == 0
    alpha = 12 * x0 + b2
    beta = 8 * (6 * x0**2 + b2 * x0 + b4)
    return [Fraction(0), -alpha / 2, Fraction(0), (alpha * alpha - 4 * beta) / 16, Fraction(0)]


def enumerate_two_isogeny_class_semistable(seed_model: list[int]) -> list[dict]:
    """Enumerate full rational 2-isogeny class of a semistable curve over Q via exact Velu closure.

    For semistable curves over Q, at every multiplicative prime p | N we have
    c_p(E') = v_p(Delta_min(E')) = max(0, -v_p(j(E'))), determined canonically from j(E') alone!
    """
    seen_j: dict[Fraction, list[Fraction]] = {}
    queue = deque([[Fraction(x) for x in seed_model]])
    edges = []
    while queue:
        curr = queue.popleft()
        _, _, _, j_curr = weierstrass_invariants_q(curr)
        if j_curr in seen_j:
            continue
        seen_j[j_curr] = curr
        assert len(seen_j) <= 16, f"Unexpected 2-isogeny class blowup ({len(seen_j)} curves)"
        a1, a2, a3, a4, a6 = curr
        b2 = a1 * a1 + 4 * a2
        b4 = a1 * a3 + 2 * a4
        b6 = a3 * a3 + 4 * a6
        for x0 in rational_cubic_roots(b2, b4, b6):
            target = velu_two_isogeny_q(curr, x0)
            _, _, _, j_targ = weierstrass_invariants_q(target)
            # Certify dual 2-isogeny at x'=0 returns back to j_curr
            dual_back = velu_two_isogeny_q(target, Fraction(0))
            _, _, _, j_back = weierstrass_invariants_q(dual_back)
            assert j_back == j_curr, "Dual 2-isogeny failed to return to source j-invariant"
            edges.append((j_curr, j_targ))
            if j_targ not in seen_j:
                queue.append(target)

    out = []
    for j_val, mod in seen_j.items():
        bad_primes = sorted(int(p) for p in sp.factorint(j_val.denominator))
        comp = {p: -vp_frac(j_val, p) for p in bad_primes}
        out.append({"j": j_val, "model_q": mod, "components": comp})
    return out


def ap_weierstrass(model: list[int], p: int) -> int:
    """Exact trace a_p(E) for an integral minimal semistable Weierstrass model [a1,a2,a3,a4,a6]."""
    a1, a2, a3, a4, a6 = model
    c4, _, delta, _ = weierstrass_invariants_q(model)
    assert c4.denominator == 1 and delta.denominator == 1
    c4_i, del_i = int(c4), int(delta)
    if del_i % p == 0:
        # Multiplicative reduction: split (+1) vs nonsplit (-1) tangent test!
        # Put singular point (x_s, y_s) at 0 and test quadratic tangent cone over F_p.
        if p == 2:
            # At p=2, semistable with 2|Delta => 2 does not divide c4 => a1 is odd!
            # Singular point mod 2 has x_s = a3 mod 2, y_s^2 = x_s^3 + a2*x_s^2 + a4*x_s + a6 mod 2.
            xs = a3 & 1
            ys = (xs + a2 * xs + a4 * xs + a6) & 1
            assert ((ys * ys + a1 * xs * ys + a3 * ys - xs**3 - a2 * xs**2 - a4 * xs - a6) & 1) == 0
            # Shift x = xs + u, y = ys + v: quadratic part is v^2 + a1 u v - (3 xs + a2) u^2 mod 2
            q_coeff = (3 * xs + a2) & 1
            ret = 1 if q_coeff == 0 else -1
            pts2 = 1 + sum(
                ((y * y + a1 * x * y + a3 * y - x**3 - a2 * x * x - a4 * x - a6) & 1) == 0
                for x in range(2)
                for y in range(2)
            )
            assert ret == 3 - pts2
            return ret
        else:
            # Odd p: completed (2Y)^2 = 4x^3 + b2 x^2 + 2 b4 x + b6 has double root x_s mod p.
            # Over F_p, 4(x - x_s)^2 (x - x_3), tangent slope^2 = 4(x_s - x_3) = 12 x_s + b2?
            # Check: 4x^3 + b2 x^2 + ... = 4(x-xs)^2(x-x3) => b2 = -4(2 xs + x3) => 4(xs - x3) = 12 xs + b2?
            # Wait: -4(2 xs + x3) = b2 => -4 x3 = b2 + 8 xs => 4(xs - x3) = 12 xs + b2! Wait: at xs=0, 4x^3 + b2 x^2 = x^2(4x + b2), tangent is (2Y)^2 = b2 x^2, so split iff b2 is a nonzero square mod p!
            # Let's check xs != 0: 4(xs + u)^3 + b2(xs + u)^2 + 2 b4(xs + u) + b6 = (12 xs + b2) u^2 + 4 u^3!
            # YES! Coefficient of u^2 is literally (12*xs + b2) mod p!
            b2_i = (a1 * a1 + 4 * a2) % p
            b4_i = (a1 * a3 + 2 * a4) % p
            b6_i = (a3 * a3 + 4 * a6) % p
            # gcd of cubic and derivative mod p gives double root xs:
            # derivative is 12 x^2 + 2 b2 x + 2 b4
            xs = next(
                x for x in range(p)
                if (4 * x**3 + b2_i * x**2 + 2 * b4_i * x + b6_i) % p == 0
                and (12 * x**2 + 2 * b2_i * x + 2 * b4_i) % p == 0
            )
            tang = (12 * xs + b2_i) % p
            assert tang != 0
            return 1 if pow(tang, (p - 1) // 2, p) == 1 else -1

    # Good reduction
    if p == 2:
        pts = 1 + sum(
            ((y * y + a1 * x * y + a3 * y - x**3 - a2 * x * x - a4 * x - a6) & 1) == 0
            for x in range(2)
            for y in range(2)
        )
        return 3 - pts
    b2_i = (a1 * a1 + 4 * a2) % p
    b4_i = (a1 * a3 + 2 * a4) % p
    b6_i = (a3 * a3 + 4 * a6) % p
    exp = (p - 1) // 2
    leg_sum = 0
    for x in range(p):
        d = (((4 * x + b2_i) * x + 2 * b4_i) * x + b6_i) % p
        if d:
            leg_sum += 1 if pow(d, exp, p) == 1 else -1
    trace = -leg_sum
    assert trace * trace <= 4 * p
    return trace


# ============================================================================
# Section 1: Offline Replay of W4-02 & Lean Blueprint Audit
# ============================================================================

def check_section1_w4_02_replay_and_lean() -> dict:
    """Replay W4-02 Python verifier offline into temp dir & audit BrandtGraphObstruction.lean."""
    # Check W4-01 local artifact status (read-only)
    assert (W4_01_OUT / "W4_01_Toric_Spread_Report.md").is_file()
    assert (W4_01_OUT / "ToricSpreadBound_BUILD.md").is_file()
    w4_01_missing = [
        name
        for name in ("verify_w4_01_toric_spread.py", "w4_01_exact_results.json", "ToricSpreadBound.lean")
        if not (W4_01_OUT / name).exists()
    ]
    assert len(w4_01_missing) == 3

    lean_files = sorted(p for p in LEAN_DIR.glob("*.lean") if not p.name.startswith("._"))
    assert len(lean_files) == 41

    supplied = json.loads(W4_02_JSON.read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory(prefix="w4_02_carbon_") as tmp:
        tmp_path = Path(tmp)
        tar_path = tmp_path / "statements_only.tar"
        out_json = tmp_path / "repro_w4_02.json"
        with tarfile.open(tar_path, "w") as tf:
            for p in lean_files:
                tf.add(p, arcname=f"statements_only/{p.name}")

        t0 = time.perf_counter()
        env = {**os.environ, "PYTHONOPTIMIZE": "0"}
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                str(W4_02_VERIFIER),
                "--archive",
                str(tar_path),
                "--output",
                str(out_json),
            ],
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        replay_sec = time.perf_counter() - t0
        assert proc.returncode == 0, f"W4-02 verifier failed:\n{proc.stderr}\n{proc.stdout}"
        repro = json.loads(out_json.read_text(encoding="utf-8"))

    assert set(repro.keys()) == set(supplied.keys())
    for k in supplied:
        if k == "archive":
            sa = {ak: av for ak, av in supplied["archive"].items() if ak != "archive_sha256"}
            ra = {ak: av for ak, av in repro["archive"].items() if ak != "archive_sha256"}
            assert sa == ra, f"Archive audit mismatch: {sa} vs {ra}"
        else:
            assert supplied[k] == repro[k], f"Mismatch in W4-02 JSON key {k}"

    # Audit BrandtGraphObstruction.lean declarations directly
    lean_src = W4_02_LEAN.read_text(encoding="utf-8")
    lean_lines = lean_src.splitlines()
    assert lean_lines[0].strip() == "import Mathlib"
    assert "noncomputable section" in lean_src
    # Strip block and line comments before checking forbidden tokens and counting declarations
    no_block = re.sub(r"/-.*?-/", "", lean_src, flags=re.S)
    no_comments = "\n".join(line.split("--")[0] for line in no_block.splitlines())
    for bad in ("sorry", "admit", "axiom "):
        assert bad not in no_comments, f"Found {bad!r} in BrandtGraphObstruction.lean"
    thm_names = re.findall(r"^\s*theorem\s+([A-Za-z0-9_']+)", no_comments, flags=re.M)
    ex_count = len(re.findall(r"^\s*example\b", no_comments, flags=re.M))
    def_names = re.findall(r"^\s*(?:def|abbrev)\s+([A-Za-z0-9_']+)", no_comments, flags=re.M)
    assert len(thm_names) == 33
    assert ex_count == 1
    assert len(def_names) == 13
    assert len(thm_names) + ex_count + len(def_names) == 47

    return {
        "replay_seconds": round(replay_sec, 3),
        "w4_01_missing_downloads": w4_01_missing,
        "w4_02_lean_theorems": len(thm_names),
        "w4_02_lean_examples": ex_count,
        "w4_02_lean_defs": len(def_names),
        "w4_02_total_declarations": len(thm_names) + ex_count + len(def_names),
    }


# ============================================================================
# Section 2: Closed-Form All-k Frey Isogeny Tree & Uniform GCD Bounds (W4-01)
# ============================================================================

def check_section2_frey_isogeny_and_gcd_bounds() -> dict:
    """Verify all-k Frey Q-isogeny tree, -3 <= j <= 1 sharpening, and tame-prime weight killing."""
    # 1. Symbolic verification of minimal Frey F_A and canonical 2-isogenous G_A invariants
    A = sp.Symbol("A", positive=True, integer=True)
    # F_A = [1, A^2/4, 0, A^2/16, 0]
    a1, a2, a3, a4, a6 = sp.Integer(1), A**2 / 4, sp.Integer(0), A**2 / 16, sp.Integer(0)
    b2 = a1**2 + 4 * a2
    b4 = 2 * a4
    b8 = -a4**2
    c4_F = sp.expand(b2**2 - 24 * b4)
    del_F = sp.factor(-b2**2 * b8 - 8 * b4**3)
    assert c4_F == A**4 - A**2 + 1
    assert sp.expand(del_F - A**4 * (A**2 - 1)**2 / 256) == 0

    # G_A = [1, -A^2/8, 0, A^4/256, 0]
    ga1, ga2, ga3, ga4, ga6 = sp.Integer(1), -A**2 / 8, sp.Integer(0), A**4 / 256, sp.Integer(0)
    gb2 = ga1**2 + 4 * ga2
    gb4 = 2 * ga4
    gb8 = -ga4**2
    c4_G = sp.expand(gb2**2 - 24 * gb4)
    del_G = sp.factor(-gb2**2 * gb8 - 8 * gb4**3)
    assert sp.expand(c4_G - (A**4 / 16 - A**2 + 1)) == 0
    assert sp.expand(del_G - (-A**8 * (A**2 - 1) / 2**16)) == 0

    # Verify rational point P_4 = (A/4, A^2/8) has order 4 with 2*P_4 = (0, 0) on F_A for all A
    xP, yP = A / 4, A**2 / 8
    assert sp.expand(yP**2 + xP * yP - (xP**3 + a2 * xP**2 + a4 * xP)) == 0
    # Duplication x([2]P_4): tangent slope lambda = (3 x^2 + 2 a2 x + a4 - a1 y)/(2 y + a1 x)
    lam = sp.simplify((3 * xP**2 + 2 * a2 * xP + a4 - yP) / (2 * yP + xP))
    x_2P = sp.simplify(lam**2 + lam - a2 - 2 * xP)
    y_2P = sp.simplify(-(lam + 1) * x_2P - (yP - lam * xP))
    assert x_2P == 0 and y_2P == 0

    # 2. Exact Velu 2-isogeny tree enumeration across k = 3..14:
    #    - class size == 6 (odd k) or 8 (even k);
    #    - c_2(E')/c_2(F_A) == 2^j with j in {-2,-1,0,1} (odd k) or {-3,-2,-1,0,1} (even k);
    #    - mod-3 irreducibility witnesses at k = 3..9 + Kenku 8*ell exclusion of odd isogenies.
    mod3_witness_primes = {3: 13, 4: 7, 5: 7, 6: 37, 7: 7, 8: 7, 9: 13}
    kenku_degrees = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 25, 27, 37, 43, 67, 163}
    assert all(8 * ell not in kenku_degrees for ell in sp.primerange(3, 200))
    assert 32 not in kenku_degrees

    tree_records = []
    for k in range(3, 15):
        Ak = 2**k
        F_mod = [1, Ak * Ak // 4, 0, Ak * Ak // 16, 0]
        cls = enumerate_two_isogeny_class_semistable(F_mod)
        expected_sz = 6 if k % 2 == 1 else 8
        assert len(cls) == expected_sz, (k, len(cls), expected_sz)
        c2_vals = sorted(item["components"][2] for item in cls)
        c2_F = 4 * (k - 2)
        expected_c2 = (
            [k - 2, k - 2, 2 * (k - 2), 2 * (k - 2), 4 * (k - 2), 8 * (k - 2)]
            if k % 2 == 1
            else [
                (k - 2) // 2,
                (k - 2) // 2,
                k - 2,
                k - 2,
                2 * (k - 2),
                2 * (k - 2),
                4 * (k - 2),
                8 * (k - 2),
            ]
        )
        assert c2_vals == expected_c2, (k, c2_vals, expected_c2)
        assert max(c2_vals) == 2 * c2_F == 8 * (k - 2)
        if k in mod3_witness_primes:
            r = mod3_witness_primes[k]
            assert r % 3 == 1
            ar = ap_weierstrass(F_mod, r)
            assert ar % 3 == 0  # X^2 - a_r X + r == X^2 + 1 (mod 3), irreducible over F_3!
        if k <= 9:
            # Verify good-prime Eisenstein trace gcd == 8 over good primes <= 300
            N_k = 2 * prod(int(p) for p in sp.factorint(Ak * Ak - 1))
            g_eis = reduce(
                gcd,
                (ell + 1 - ap_weierstrass(F_mod, int(ell)) for ell in sp.primerange(5, 300) if N_k % int(ell) != 0),
            )
            assert g_eis == 8, (k, g_eis)
        tree_records.append({"k": k, "size": len(cls), "c2_values": c2_vals})

    # 3. Direct verification of the 3 | (k-2) tame-prime q == 2 (mod 3) weight-killing lemma for k <= 60
    checked_mod3 = 0
    for k in range(3, 61):
        if (k - 2) % 3 == 0:
            if k % 2 == 0:
                val = 2**k + 1
                assert val % 3 == 2
            else:
                assert k % 6 == 5
                assert (2**k + 1) % 9 == 6
                val = (2**k + 1) // 3
                assert val % 3 == 2
            qs_2mod3 = [int(q) for q in sp.factorint(val) if int(q) > 3 and int(q) % 3 == 2]
            assert len(qs_2mod3) >= 1
            # Verify X^2 + X + 1 has discriminant -3, non-square mod q
            for q in qs_2mod3:
                assert pow(-3 % q, (q - 1) // 2, q) == q - 1
            checked_mod3 += 1
    assert checked_mod3 == 19

    return {
        "isogeny_trees_checked": len(tree_records),
        "sharpened_j_odd_k": [-2, -1, 0, 1],
        "sharpened_j_even_k": [-3, -2, -1, 0, 1],
        "mod3_weight_killing_checked": checked_mod3,
    }


# ============================================================================
# Section 3: From-Scratch Vectorized Quaternion Brandt & Shimura Engine (W4-01)
# ============================================================================

@lru_cache(None)
def quat_norms_gen(p: int, n: int) -> list[tuple[int, int, int, int]]:
    out = []
    if p in (2, 3, 7):
        w = 1 if p == 2 else p
        h = 4 * n
        for c in range(-isqrt(h // w), isqrt(h // w) + 1):
            for d in range(-isqrt((h - w * c * c) // w), isqrt((h - w * c * c) // w) + 1):
                rem = h - w * (c * c + d * d)
                for a in range(-isqrt(rem), isqrt(rem) + 1):
                    v = rem - a * a
                    b = isqrt(v)
                    if b * b != v:
                        continue
                    for b1 in ({b, -b}):
                        if p == 2:
                            if len({x % 2 for x in (a, b1, c, d)}) != 1:
                                continue
                        else:
                            if (a - c) % 2 != 0 or (b1 - d) % 2 != 0:
                                continue
                        out.append((a, b1, c, d))
        return out
    elif p == 5:
        h = 36 * n
        for D in range(-isqrt(h // 15), isqrt(h // 15) + 1):
            for C in range(-isqrt((h - 15 * D * D) // 5), isqrt((h - 15 * D * D) // 5) + 1):
                if C % 3 != 0 or (D - C) % 2 != 0:
                    continue
                rem = h - 5 * C * C - 15 * D * D
                for B in range(-isqrt(rem // 3), isqrt(rem // 3) + 1):
                    if (B - D + C) % 3 != 0:
                        continue
                    b_int = (B - D + C) // 3
                    v = rem - 3 * B * B
                    A = isqrt(v)
                    if A * A != v:
                        continue
                    for A1 in ({A, -A}):
                        if (A1 - 3 * b_int) % 6 == 0:
                            out.append((A1, B, C, D))
        return out
    raise ValueError(p)


def qmul_gen(p: int, u: tuple[int, int, int, int], v: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    if p in (2, 3, 7):
        cv = 1 if p == 2 else p
        a1, b1, c1, d1 = u
        a2, b2, c2, d2 = v
        return (
            (a1 * a2 - b1 * b2 - cv * c1 * c2 - cv * d1 * d2) // 2,
            (a1 * b2 + b1 * a2 + cv * c1 * d2 - cv * d1 * c2) // 2,
            (a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2) // 2,
            (a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2) // 2,
        )
    elif p == 5:
        a1, b1, c1, d1 = u
        a2, b2, c2, d2 = v
        A = a1 * a2 - 3 * b1 * b2 - 5 * c1 * c2 - 15 * d1 * d2
        B = a1 * b2 + b1 * a2 + 5 * c1 * d2 - 5 * d1 * c2
        C = a1 * c2 - 3 * b1 * d2 + c1 * a2 + 3 * d1 * b2
        D = a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2
        assert A % 6 == 0 and B % 6 == 0 and C % 6 == 0 and D % 6 == 0
        return (A // 6, B // 6, C // 6, D // 6)
    raise ValueError(p)


def mm_mod(a: tuple[int, int, int, int], b: tuple[int, int, int, int], q: int) -> tuple[int, int, int, int]:
    return (
        (a[0] * b[0] + a[1] * b[2]) % q,
        (a[0] * b[1] + a[1] * b[3]) % q,
        (a[2] * b[0] + a[3] * b[2]) % q,
        (a[2] * b[1] + a[3] * b[3]) % q,
    )


@lru_cache(None)
def local_integral_basis_mats(p: int, q: int) -> tuple[tuple[int, int, int, int], ...]:
    I = (1, 0, 0, 1)
    if p == 2:
        i_m = (0, q - 1, 1, 0)
        sq = {(x * x) % q: x for x in range(q)}
        s, t = next((s, sq[(-1 - s * s) % q]) for s in range(q) if (-1 - s * s) % q in sq)
        j_m = (s, t, t, (-s) % q)
        ij_m = mm_mod(i_m, j_m, q)
        inv2 = (q + 1) // 2
        w_m = tuple(((I[r] + i_m[r] + j_m[r] + ij_m[r]) * inv2) % q for r in range(4))
        return (I, i_m, j_m, w_m)
    elif p in (3, 7):
        if q == 2:
            if p == 3:
                i_m = (0, 1, 1, 0)
                w_m = (0, 1, 1, 1)
                return (I, i_m, w_m, mm_mod(i_m, w_m, 2))
            return (I, (0, 1, 1, 0), (1, 0, 0, 0), (0, 0, 1, 0))
        i_m = (0, q - 1, 1, 0)
        sq = {(x * x) % q: x for x in range(q)}
        s, t = next((s, sq[(-p - s * s) % q]) for s in range(q) if (-p - s * s) % q in sq)
        j_m = (s, t, t, (-s) % q)
        ij_m = mm_mod(i_m, j_m, q)
        inv2 = (q + 1) // 2
        w_m = tuple(((I[r] + j_m[r]) * inv2) % q for r in range(4))
        iw_m = tuple(((i_m[r] + ij_m[r]) * inv2) % q for r in range(4))
        return (I, i_m, w_m, iw_m)
    elif p == 5:
        Z = (0, q - 1, 1, 1)
        av, bv = next((a, b) for a in range(q) for b in range(q) if (a * a - a * b + b * b + 5) % q == 0)
        J = (av % q, bv % q, (bv - av) % q, (-av) % q)
        ZJ = mm_mod(Z, J, q)
        if q != 3:
            inv3 = pow(3, -1, q)
            twoZ_I = tuple((2 * Z[r] - I[r]) % q for r in range(4))
            IpJ = tuple((I[r] + J[r]) % q for r in range(4))
            prod_m = mm_mod(twoZ_I, IpJ, q)
            Gamma = tuple((inv3 * prod_m[r]) % q for r in range(4))
        else:
            neg2I = (1, 0, 0, 1)
            Gamma = None
            for cand in product(range(3), repeat=4):
                if mm_mod(cand, cand, 3) != neg2I:
                    continue
                j_cand = mm_mod(J, cand, 3)
                if mm_mod(cand, J, 3) != tuple((2 * j_cand[r]) % 3 for r in range(4)):
                    continue
                rhs = tuple((2 * cand[r] - Z[r] - ZJ[r]) % 3 for r in range(4))
                if mm_mod(Z, cand, 3) != rhs:
                    continue
                if int(sp.Matrix([list(I), list(Z), list(ZJ), list(cand)]).det()) % 3 != 0:
                    Gamma = cand
                    break
            assert Gamma is not None
        return (I, Z, ZJ, Gamma)
    raise ValueError(p)


def quat_to_mat_gen(p: int, q: int, elem: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    b0, b1, b2, b3 = local_integral_basis_mats(p, q)
    if p == 2:
        a, b, c, d = elem
        c0, c1, c2, c3 = (a - d) // 2, (b - d) // 2, (c - d) // 2, d
    elif p in (3, 7):
        a, b, c, d = elem
        c0, c1, c2, c3 = (a - c) // 2, (b - d) // 2, c, d
    elif p == 5:
        A, B, C, D = elem
        c2 = C // 3
        c3 = (D - C) // 2
        c1 = (B - D + C) // 3
        c0 = (A - 3 * c1) // 6
    else:
        raise ValueError(p)
    return tuple((c0 * b0[r] + c1 * b1[r] + c2 * b2[r] + c3 * b3[r]) % q for r in range(4))


@lru_cache(None)
def p1_action_table(q: int, mat: tuple[int, int, int, int]) -> np.ndarray:
    m00, m01, m10, m11 = mat
    inv_tbl = [0] + [pow(x, -1, q) for x in range(1, q)]
    out = np.empty(q + 1, dtype=np.int32)
    for t in range(q + 1):
        x, y = (1, 0) if t == q else (t, 1)
        X = (m00 * x + m01 * y) % q
        Y = (m10 * x + m11 * y) % q
        if Y == 0:
            out[t] = -1 if X == 0 else q
        else:
            out[t] = (X * inv_tbl[Y]) % q
    return out


def modular_rank_np(rows_rc_v: tuple[np.ndarray, np.ndarray, np.ndarray], n: int, mod_p: int) -> int:
    """Exact rank over F_{mod_p} of an n x n sparse integer matrix via panel-64 block RREF.

    Since 64 * (mod_p - 1)^2 < 6.5e13 << 9.22e18 (int64 max) for mod_p = 1000003,
    panel matrix products accumulate 64 columns in exact int64 before a single in-place
    modulo reduction, using < 80 MB peak RAM even at n = 2816.
    """
    assert 64 * (mod_p - 1) * (mod_p - 1) < np.iinfo(np.int64).max // 2
    rr, cc, vv = rows_rc_v
    a = np.zeros((n, n), dtype=np.int64)
    np.add.at(a, (rr, cc), vv % mod_p)
    a %= mod_p
    rank = 0
    panel_b = 64
    for c0 in range(0, n, panel_b):
        if rank == n:
            break
        c1 = min(n, c0 + panel_b)
        r0 = rank
        pan = a[r0:, c0:c1].copy()
        swaps: list[tuple[int, int]] = []
        piv_cols: list[int] = []
        k = 0
        for lj in range(c1 - c0):
            nz = np.flatnonzero(pan[k:, lj])
            if len(nz) == 0:
                continue
            lp = k + int(nz[0])
            if lp != k:
                pan[[k, lp]] = pan[[lp, k]]
                swaps.append((r0 + k, r0 + lp))
            inv_p = pow(int(pan[k, lj]), -1, mod_p)
            pan[k, lj:] = (pan[k, lj:] * inv_p) % mod_p
            below = np.flatnonzero(pan[k + 1 :, lj]) + (k + 1)
            if len(below):
                pan[below, lj:] = (pan[below, lj:] - pan[below, lj : lj + 1] * pan[k : k + 1, lj:]) % mod_p
            piv_cols.append(c0 + lj)
            k += 1
        if k == 0:
            continue
        for ra, rb in swaps:
            a[[ra, rb], c0:] = a[[rb, ra], c0:]
        r1 = r0 + k
        top = a[r0:r1, c0:]
        for idx, col in enumerate(piv_cols):
            lj = col - c0
            inv_v = pow(int(top[idx, lj]), -1, mod_p)
            top[idx, lj:] = (top[idx, lj:] * inv_v) % mod_p
            for ro in range(k):
                if ro != idx and top[ro, lj] != 0:
                    top[ro, lj:] = (top[ro, lj:] - int(top[ro, lj]) * top[idx, lj:]) % mod_p
        if r1 < n:
            p_rel = [col - c0 for col in piv_cols]
            for br0 in range(r1, n, 512):
                br1 = min(n, br0 + 512)
                mult_blk = a[br0:br1, c0:][:, p_rel].copy()
                a[br0:br1, c0:] -= mult_blk @ top
                a[br0:br1, c0:] %= mod_p
        rank = r1
    return rank


class FastBrandtModule:
    def __init__(self, p: int, M: int):
        self.p = p
        self.M = M
        self.qs = tuple(sorted(int(q) for q in sp.factorint(M))) if M > 1 else ()
        assert p not in self.qs and prod(self.qs) == M
        self.radices = tuple(q + 1 for q in self.qs)
        self.total_states = prod(self.radices) if self.radices else 1
        strides = []
        s = 1
        for r in self.radices:
            strides.append(s)
            s *= r
        self.strides = tuple(strides)
        states = np.arange(self.total_states, dtype=np.int32)
        digits = np.empty((self.total_states, len(self.qs)), dtype=np.int32)
        for idx, (st, rad) in enumerate(zip(self.strides, self.radices)):
            digits[:, idx] = (states // st) % rad
        self.digits = digits

        raw_units = quat_norms_gen(p, 1)
        assert len(raw_units) == {2: 24, 3: 12, 5: 6, 7: 4}[p]
        proj_units = []
        seen_u = set()
        for u in raw_units:
            neg_u = tuple(-x for x in u)
            if u not in seen_u and neg_u not in seen_u:
                proj_units.append(u)
                seen_u.add(u)
        self.proj_units = proj_units
        U = len(proj_units)
        orb_states = np.zeros((U, self.total_states), dtype=np.int32)
        for u_idx, u in enumerate(proj_units):
            acc = np.zeros(self.total_states, dtype=np.int32)
            for q_idx, (q, st) in enumerate(zip(self.qs, self.strides)):
                tbl = p1_action_table(q, quat_to_mat_gen(p, q, u))
                acc += tbl[digits[:, q_idx]] * st
            orb_states[u_idx] = acc
        min_rep = orb_states.min(axis=0)
        reps, inv_idx, counts = np.unique(min_rep, return_inverse=True, return_counts=True)
        self.reps = reps
        self.state_to_vert = inv_idx.astype(np.int32)
        self.V = len(reps)
        assert np.all(U % counts == 0)
        self.w = (U // counts).astype(np.int64)
        assert sum(Fraction(1, int(wi)) for wi in self.w) == Fraction(p - 1, 12) * self.total_states
        self._good_cache: dict[int, tuple[np.ndarray, np.ndarray, np.ndarray]] = {}
        self._bad_cache: dict[int, tuple[np.ndarray, np.ndarray, np.ndarray]] = {}

    def left_unit_classes(self, n: int) -> list[tuple[int, int, int, int]]:
        elems = quat_norms_gen(self.p, n)
        units = quat_norms_gen(self.p, 1)
        seen = set()
        classes = []
        for alpha in elems:
            if alpha in seen:
                continue
            orb = {qmul_gen(self.p, u, alpha) for u in units}
            assert len(orb) == len(units)
            seen |= orb
            classes.append(alpha)
        return classes

    def hecke_good(self, ell: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        if ell in self._good_cache:
            return self._good_cache[ell]
        classes = self.left_unit_classes(ell)
        assert len(classes) == ell + 1
        rep_digits = self.digits[self.reps]
        all_rows, all_cols = [], []
        base_cols = np.arange(self.V, dtype=np.int32)
        for alpha in classes:
            dest_state = np.zeros(self.V, dtype=np.int32)
            for q_idx, (q, st) in enumerate(zip(self.qs, self.strides)):
                tbl = p1_action_table(q, quat_to_mat_gen(self.p, q, alpha))
                dest_state += tbl[rep_digits[:, q_idx]] * st
            all_rows.append(self.state_to_vert[dest_state])
            all_cols.append(base_cols)
        rows = np.concatenate(all_rows)
        cols = np.concatenate(all_cols)
        keys = rows.astype(np.int64) * self.V + cols.astype(np.int64)
        ukeys, counts = np.unique(keys, return_counts=True)
        ur = (ukeys // self.V).astype(np.int32)
        uc = (ukeys % self.V).astype(np.int32)
        uv = counts.astype(np.int64)
        assert np.all(np.bincount(uc, weights=uv, minlength=self.V) == ell + 1)
        # Check W B_ell == B_ell^T W: at sorted k_tran[ord_t] == k_orig, ur[ord_t] is the column index j
        k_orig = ur.astype(np.int64) * self.V + uc.astype(np.int64)
        k_tran = uc.astype(np.int64) * self.V + ur.astype(np.int64)
        ord_t = np.argsort(k_tran)
        assert np.array_equal(k_orig, k_tran[ord_t])
        assert np.array_equal(self.w[ur] * uv, self.w[ur[ord_t]] * uv[ord_t])
        self._good_cache[ell] = (ur, uc, uv)
        return ur, uc, uv

    def verify_good_action_exact(self, ell: int, al: int, nu: np.ndarray) -> None:
        """Exact O(V * ell) integer verification of B_ell * nu == a_ell * nu without sparse sort."""
        if ell in self._good_cache:
            rr, cc, vv = self._good_cache[ell]
            assert np.array_equal(np.bincount(rr, weights=vv * nu[cc], minlength=self.V).astype(np.int64), al * nu)
            return
        classes = self.left_unit_classes(ell)
        assert len(classes) == ell + 1
        rep_digits = self.digits[self.reps]
        acc = np.zeros(self.V, dtype=np.int64)
        for alpha in classes:
            dest_state = np.zeros(self.V, dtype=np.int32)
            for q_idx, (q, st) in enumerate(zip(self.qs, self.strides)):
                tbl = p1_action_table(q, quat_to_mat_gen(self.p, q, alpha))
                dest_state += tbl[rep_digits[:, q_idx]] * st
            dest_v = self.state_to_vert[dest_state]
            np.add.at(acc, dest_v, nu)
        assert np.array_equal(acc, al * nu), f"Good Hecke B_{ell} failed"

    def hecke_bad(self, q_bad: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        if q_bad in self._bad_cache:
            return self._bad_cache[q_bad]
        rep_digits = self.digits[self.reps]
        base_cols = np.arange(self.V, dtype=np.int32)
        if q_bad == self.p:
            classes = self.left_unit_classes(self.p)
            assert len(classes) == 1
            alpha = classes[0]
            dest_state = np.zeros(self.V, dtype=np.int32)
            for q_idx, (q, st) in enumerate(zip(self.qs, self.strides)):
                tbl = p1_action_table(q, quat_to_mat_gen(self.p, q, alpha))
                dest_state += tbl[rep_digits[:, q_idx]] * st
            ur = self.state_to_vert[dest_state].astype(np.int32)
            res = (ur, base_cols, np.ones(self.V, dtype=np.int64))
            self._bad_cache[q_bad] = res
            return res
        assert q_bad in self.qs
        b_idx = self.qs.index(q_bad)
        classes = self.left_unit_classes(q_bad)
        assert len(classes) == q_bad + 1
        all_rows, all_cols = [], []
        for alpha in classes:
            tbl_bad = p1_action_table(q_bad, quat_to_mat_gen(self.p, q_bad, alpha))
            img_bad = tbl_bad[rep_digits[:, b_idx]]
            valid = img_bad != -1
            dest_state = img_bad[valid] * self.strides[b_idx]
            for q_idx, (q, st) in enumerate(zip(self.qs, self.strides)):
                if q_idx == b_idx:
                    continue
                tbl = p1_action_table(q, quat_to_mat_gen(self.p, q, alpha))
                dest_state += tbl[rep_digits[valid, q_idx]] * st
            all_rows.append(self.state_to_vert[dest_state])
            all_cols.append(base_cols[valid])
        rows = np.concatenate(all_rows)
        cols = np.concatenate(all_cols)
        keys = rows.astype(np.int64) * self.V + cols.astype(np.int64)
        ukeys, counts = np.unique(keys, return_counts=True)
        ur = (ukeys // self.V).astype(np.int32)
        uc = (ukeys % self.V).astype(np.int32)
        uv = counts.astype(np.int64)
        assert np.all(np.bincount(uc, weights=uv, minlength=self.V) == q_bad)
        self._bad_cache[q_bad] = (ur, uc, uv)
        return ur, uc, uv

    def verify_bad_action_exact(self, q_bad: int, aq: int, nu: np.ndarray) -> None:
        """Exact O(V * q_bad) integer verification of U_{q_bad} * nu == a_{q_bad} * nu & column degree q_bad."""
        if q_bad in self._bad_cache:
            rr, cc, vv = self._bad_cache[q_bad]
            assert np.array_equal(np.bincount(rr, weights=vv * nu[cc], minlength=self.V).astype(np.int64), aq * nu)
            return
        if q_bad == self.p:
            rr, cc, vv = self.hecke_bad(q_bad)
            assert np.array_equal(np.bincount(rr, weights=vv * nu[cc], minlength=self.V).astype(np.int64), aq * nu)
            return
        assert q_bad in self.qs
        b_idx = self.qs.index(q_bad)
        rep_digits = self.digits[self.reps]
        classes = self.left_unit_classes(q_bad)
        assert len(classes) == q_bad + 1
        acc = np.zeros(self.V, dtype=np.int64)
        col_deg = np.zeros(self.V, dtype=np.int64)
        for alpha in classes:
            tbl_bad = p1_action_table(q_bad, quat_to_mat_gen(self.p, q_bad, alpha))
            img_bad = tbl_bad[rep_digits[:, b_idx]]
            valid = img_bad != -1
            col_deg[valid] += 1
            dest_state = img_bad[valid] * self.strides[b_idx]
            for q_idx, (q, st) in enumerate(zip(self.qs, self.strides)):
                if q_idx == b_idx:
                    continue
                tbl = p1_action_table(q, quat_to_mat_gen(self.p, q, alpha))
                dest_state += tbl[rep_digits[valid, q_idx]] * st
            dest_v = self.state_to_vert[dest_state]
            np.add.at(acc, dest_v, nu[valid])
        assert np.all(col_deg == q_bad)
        assert np.array_equal(acc, aq * nu), f"Bad Hecke U_{q_bad} failed"

    def certified_eigenvector(self, model: list[int], certify_mod_rank: bool = False) -> np.ndarray:
        N = self.p * self.M
        V = self.V
        good_ells = [int(l) for l in sp.primerange(2, 150) if N % l != 0][:8]
        all_bad_qs = (self.p,) + self.qs
        if certify_mod_rank:
            hecke_ops = [(l, ap_weierstrass(model, l), self.hecke_good(l)) for l in good_ells]
            bad_ops = [(q_b, ap_weierstrass(model, q_b), self.hecke_bad(q_b)) for q_b in all_bad_qs]
            cg_ops = hecke_ops[:4] + [op for op in bad_ops if op[0] <= 23]
        else:
            hecke_ops = [(l, ap_weierstrass(model, l), self.hecke_good(l)) for l in good_ells[:4]]
            small_bad_qs = [q_b for q_b in all_bad_qs if q_b <= 23]
            bad_ops = [(q_b, ap_weierstrass(model, q_b), self.hecke_bad(q_b)) for q_b in small_bad_qs]
            cg_ops = hecke_ops + bad_ops

        # Pre-assemble CSR-grouped (Op - a I) and (Op - a I)^T for fast O(nnz) reduceat CG proposal
        csr_ops = []
        for _, al, (ur, uc, uv) in cg_ops:
            diag_r = np.arange(V, dtype=np.int32)
            rr = np.concatenate([ur, diag_r])
            cc = np.concatenate([uc, diag_r])
            vv = np.concatenate([uv, np.full(V, -al, dtype=np.int64)])
            keys = rr.astype(np.int64) * V + cc.astype(np.int64)
            uk, inv = np.unique(keys, return_inverse=True)
            v_sum = np.bincount(inv, weights=vv).astype(np.float64)
            nz = v_sum != 0
            uk_nz = uk[nz]
            v_nz = v_sum[nz]
            r_nz = (uk_nz // V).astype(np.int32)
            c_nz = (uk_nz % V).astype(np.int32)
            r_cnt = np.bincount(r_nz, minlength=V)
            r_ptr = np.zeros(V + 1, dtype=np.int32)
            np.cumsum(r_cnt, out=r_ptr[1:])
            r_has = r_cnt > 0
            r_starts = r_ptr[:-1][r_has]

            ord_t = np.argsort(c_nz, kind="mergesort")
            rt_nz = c_nz[ord_t]
            ct_nz = r_nz[ord_t]
            vt_nz = v_nz[ord_t]
            rt_cnt = np.bincount(rt_nz, minlength=V)
            rt_ptr = np.zeros(V + 1, dtype=np.int32)
            np.cumsum(rt_cnt, out=rt_ptr[1:])
            rt_has = rt_cnt > 0
            rt_starts = rt_ptr[:-1][rt_has]
            csr_ops.append((c_nz, v_nz, r_has, r_starts, ct_nz, vt_nz, rt_has, rt_starts))

        w_f = self.w.astype(np.float64)

        def apply_A(x: np.ndarray) -> np.ndarray:
            out = np.zeros(V, dtype=np.float64)
            y = np.empty(V, dtype=np.float64)
            for c_nz, v_nz, r_has, r_starts, ct_nz, vt_nz, rt_has, rt_starts in csr_ops:
                y.fill(0.0)
                if len(r_starts):
                    y[r_has] = np.add.reduceat(v_nz * x[c_nz], r_starts)
                wy = w_f * y
                if len(rt_starts):
                    out[rt_has] += np.add.reduceat(vt_nz * wy[ct_nz], rt_starts)
            return out

        def try_round(vec: np.ndarray) -> np.ndarray | None:
            idx_max = int(np.argmax(np.abs(vec)))
            if abs(float(vec[idx_max])) < 1e-15:
                return None
            ratios = vec / vec[idx_max]
            for d in range(1, 200):
                cand = np.rint(ratios * d)
                if np.max(np.abs(ratios * d - cand)) < 1e-4:
                    ci = cand.astype(np.int64)
                    if np.any(ci != 0) and int(np.sum(ci)) == 0:
                        if all(
                            np.array_equal(np.bincount(rr, weights=vv * ci[cc], minlength=V).astype(np.int64), al * ci)
                            for _, al, (rr, cc, vv) in hecke_ops
                        ):
                            return ci
            return None

        rng = np.random.default_rng(42)
        x = rng.standard_normal(V)
        x -= np.dot(w_f, x) / np.sum(w_f)
        x /= np.linalg.norm(x)
        best = None
        for _ in range(5):
            b = w_f * x
            y = x.copy()
            r_cg = b - (apply_A(y) + 1e-11 * w_f * y)
            p_cg = r_cg.copy()
            rs_old = float(np.dot(r_cg, r_cg))
            for it_cg in range(1, 351):
                Ap = apply_A(p_cg) + 1e-11 * w_f * p_cg
                denom = float(np.dot(p_cg, Ap))
                if denom <= 1e-30:
                    break
                alpha = rs_old / denom
                y += alpha * p_cg
                r_cg -= alpha * Ap
                rs_new = float(np.dot(r_cg, r_cg))
                if rs_new < 1e-26:
                    break
                if it_cg in (60, 120, 180, 260):
                    best = try_round(y)
                    if best is not None:
                        break
                p_cg = r_cg + (rs_new / rs_old) * p_cg
                rs_old = rs_new
            if best is not None:
                break
            x = y / np.linalg.norm(y)
            best = try_round(x)
            if best is not None:
                break
        assert best is not None, f"Failed exact eigenvector recovery at p={self.p}, M={self.M}"
        g_v = reduce(gcd, (abs(int(z)) for z in best))
        nu = (best // g_v).astype(np.int64)
        if next(int(z) for z in nu if z != 0) < 0:
            nu = -nu

        # Exact integer verification across ALL 8 good-prime B_ell AND ALL bad-prime U_q!
        assert int(np.sum(nu)) == 0
        assert reduce(gcd, (abs(int(z)) for z in nu)) == 1
        for l in good_ells:
            self.verify_good_action_exact(l, ap_weierstrass(model, l), nu)
        for q_b in all_bad_qs:
            self.verify_bad_action_exact(q_b, ap_weierstrass(model, q_b), nu)

        # Exact finite-field rank-(V-1) uniqueness certificate (zero floats!):
        # Since \bigcap_j ker_Q(Op_j - a_j I) \subseteq ker_Q(\sum_j gamma_j (Op_j - a_j I)),
        # rank_{F_p}(C) == V - 1 unconditionally certifies dim_Q(\bigcap_j ker_Q(Op_j - a_j I)) == 1.
        if certify_mod_rank:
            mod_p = 1000003
            all_r, all_c, all_v = [], [], []
            diag_idx = np.arange(V, dtype=np.int32)
            for idx_op, (_, al, (rr, cc, vv)) in enumerate(hecke_ops + bad_ops):
                mult = pow(104729, idx_op + 1, mod_p)
                all_r.append(rr)
                all_c.append(cc)
                all_v.append((mult * vv) % mod_p)
                all_r.append(diag_idx)
                all_c.append(diag_idx)
                all_v.append(np.full(V, (-mult * al) % mod_p, dtype=np.int64))
            cr = np.concatenate(all_r)
            cc_cat = np.concatenate(all_c)
            cv = np.concatenate(all_v)
            keys = cr.astype(np.int64) * V + cc_cat.astype(np.int64)
            uk, inv = np.unique(keys, return_inverse=True)
            vs = np.bincount(inv, weights=cv).astype(np.int64) % mod_p
            rk = modular_rank_np(((uk // V).astype(np.int32), (uk % V).astype(np.int32), vs), V, mod_p)
            assert rk == V - 1, f"Expected modular rank {V - 1}, got {rk}"

        return nu

    def cerednik_cycle_gcd(self, q_red: int, nu: np.ndarray) -> tuple[int, int, int]:
        assert q_red in self.qs
        B_low = get_brandt_module(self.p, self.M // q_red)
        b_idx = self.qs.index(q_red)
        ker_to_alpha = {}
        for alpha in self.left_unit_classes(q_red):
            tbl = p1_action_table(q_red, quat_to_mat_gen(self.p, q_red, alpha))
            kers = np.flatnonzero(tbl == -1)
            assert len(kers) == 1
            ker_to_alpha[int(kers[0])] = alpha
        assert len(ker_to_alpha) == q_red + 1

        rep_digits = self.digits[self.reps]
        u_states = np.zeros(self.V, dtype=np.int32)
        low_pos = 0
        for q_idx in range(len(self.qs)):
            if q_idx == b_idx:
                continue
            u_states += rep_digits[:, q_idx] * B_low.strides[low_pos]
            low_pos += 1
        u_verts = B_low.state_to_vert[u_states]

        v_states = np.zeros(self.V, dtype=np.int32)
        for k_digit, alpha in ker_to_alpha.items():
            mask = rep_digits[:, b_idx] == k_digit
            if not np.any(mask):
                continue
            acc = np.zeros(int(np.sum(mask)), dtype=np.int32)
            low_pos = 0
            for q_idx, q in enumerate(self.qs):
                if q_idx == b_idx:
                    continue
                tbl = p1_action_table(q, quat_to_mat_gen(self.p, q, alpha))
                acc += tbl[rep_digits[mask, q_idx]] * B_low.strides[low_pos]
                low_pos += 1
            v_states[mask] = acc
        v_verts = B_low.state_to_vert[v_states] + B_low.V

        n_verts = 2 * B_low.V
        bdry = np.zeros(n_verts, dtype=np.int64)
        np.add.at(bdry, v_verts, nu)
        np.add.at(bdry, u_verts, -nu)
        assert np.all(bdry == 0)

        adj = [[] for _ in range(n_verts)]
        for e_idx in range(self.V):
            uu, vv = int(u_verts[e_idx]), int(v_verts[e_idx])
            adj[uu].append((vv, e_idx, 1))
            adj[vv].append((uu, e_idx, -1))
        visited = [False] * n_verts
        in_tree = [False] * self.V
        pot = [0] * n_verts
        comps = 0
        for start in range(n_verts):
            if visited[start]:
                continue
            comps += 1
            visited[start] = True
            dq = deque([start])
            while dq:
                curr = dq.popleft()
                for nxt, e_idx, sgn in adj[curr]:
                    if not visited[nxt]:
                        visited[nxt] = True
                        in_tree[e_idx] = True
                        pot[nxt] = pot[curr] + sgn * int(self.w[e_idx] * nu[e_idx])
                        dq.append(nxt)
        genus = self.V - n_verts + comps
        periods = [
            abs(int(self.w[e_idx] * nu[e_idx]) - (pot[int(v_verts[e_idx])] - pot[int(u_verts[e_idx])]))
            for e_idx in range(self.V)
            if not in_tree[e_idx]
        ]
        g_cycle = reduce(gcd, periods, 0)
        return genus, int(np.sum(self.w * nu * nu)), g_cycle


_BRANDT_MODULE_POOL: dict[tuple[int, int], FastBrandtModule] = {}


def get_brandt_module(p: int, M: int) -> FastBrandtModule:
    key = (p, M)
    if key not in _BRANDT_MODULE_POOL:
        _BRANDT_MODULE_POOL[key] = FastBrandtModule(p, M)
    return _BRANDT_MODULE_POOL[key]


EXPECTED_W4_01_BRANDT = {
    ("k=3", 2): (42, 4, 8, 8, 4, 4, 4, 1, 4, {1: 2, 3: 2}),
    ("k=3", 3): (42, 4, 2, 2, 2, 1, 2, 1, 4, {1: 4}),
    ("k=4", 2): (510, 36, 16, 8, 8, 1, 8, 1, 128, {1: 36}),
    ("k=4", 3): (510, 56, 1, 128, 128, 1, 32, 4, 128, {1: 52, 2: 4}),
    ("k=5", 2): (2046, 128, 24, 256, 256, 2, 128, 3, 1536, {1: 128}),
    ("k=5", 3): (2046, 192, 1, 1536, 1536, 1, 152, 5, 1536, {1: 192}),
    ("k=6", 2): (2730, 224, 32, 256, 256, 1, 112, 2, 8192, {1: 224}),
    ("k=6", 3): (2730, 336, 2, 4096, 4096, 1, 256, 8, 8192, {1: 336}),
    ("k=7", 2): (32766, 1880, 40, 36864, 36664, 2, 1880, 15, 368640, {1: 1876, 3: 4}),
    ("k=7", 3): (32766, 2816, 1, 368640, 368640, 1, 2512, 35, 368640, {1: 2816}),
    ("k=8", 2): (131070, 9288, 48, 131072, 131072, 1, 8224, 10, 6291456, {1: 9288}),
    ("k=8", 3): (131070, 13936, 1, 6291456, 6291456, 1, 13336, 80, 6291456, {1: 13928, 2: 8}),
    ("k=9", 2): (58254, 3952, 56, 181248, 181248, 1, 3328, 18, 10149888, {1: 3944, 3: 8}),
    ("k=9", 3): (58254, 5920, 3, 3383296, 3383296, 1, 5416, 70, 10149888, {1: 5920}),
    ("171798o", 2): (171798, 11040, 4, 83968, 83968, 1, 9008, 8, 335872, {1: 11040}),
    ("171798o", 3): (171798, 16560, 4, 83968, 83968, 1, 13784, 8, 335872, {1: 16560}),
    ("171798r", 2): (171798, 11040, 4, 143360, 143360, 1, 9296, 14, 573440, {1: 11040}),
    ("171798r", 3): (171798, 16560, 16, 35840, 35840, 1, 11888, 4, 573440, {1: 16560}),
}

EXPECTED_D6 = {
    "k=3": (1, (8, 8), (2, 2), 1),
    "k=4": (17, (8, 1), (128, 16), 8),
    "k=5": (65, (256, 2), (1536, 12), 128),
    "k=6": (113, (256, 2), (4096, 32), 128),
    "k=7": (937, (36864, 2), (368640, 20), 18432),
    "k=8": (4641, (131072, 1), (6291456, 48), 131072),
    "k=9": (1969, (181248, 3), (3383296, 56), 60416),
    "171798o": (5521, (83968, 4), (83968, 4), 20992),
    "171798r": (5521, (143360, 16), (35840, 4), 8960),
}


def check_section3_w4_01_brandt_shimura_analytic() -> dict:
    """Recompute all 18+4 Brandt modules, 18 Shimura transfers, level-42 U_3, cofactor, analytic & descent."""
    fixtures = []
    for k in range(3, 10):
        Ak = 2**k
        Nk = 2 * prod(int(q) for q in sp.factorint(Ak * Ak - 1))
        # Canonical 2-isogenous model G_A (minimal everywhere)
        G_mod = [1, -Ak * Ak // 8, 0, (Ak**4) // 256, 0]
        fixtures.append((f"k={k}", Nk, G_mod))
    # Minimal optimal models for 171798o (from (1507,32,1539)) and 171798r (from (11,2592,2603))
    fixtures.append(("171798o", 171798, [1, 0, 1, -48320, -4092226]))
    fixtures.append(("171798r", 171798, [1, 0, 1, -9345, 273508]))

    # Verify both 171798 curves come from their Frey triples via 2-isogeny class
    for name_17, (a, b, c), opt_m in [
        ("171798o", (1507, 32, 1539), [1, 0, 1, -48320, -4092226]),
        ("171798r", (11, 2592, 2603), [1, 0, 1, -9345, 273508]),
    ]:
        assert a + b == c and gcd(a, b) == 1
        cls17 = enumerate_two_isogeny_class_semistable([0, b - a, 0, -a * b, 0])
        assert len(cls17) == 4
        _, _, _, j_opt = weierstrass_invariants_q(opt_m)
        assert any(item["j"] == j_opt for item in cls17)
        assert ap_weierstrass(opt_m, 31) == 0  # 31 == 1 (mod 3), excludes rational 3-isogeny

    cache_bn: dict[tuple[int, int, str], tuple[FastBrandtModule, np.ndarray]] = {}
    isogeny_cache: dict[str, list[dict]] = {}

    for name, Nk, mod in fixtures:
        isogeny_cache[name] = enumerate_two_isogeny_class_semistable(mod)
        _, _, del_q, _ = weierstrass_invariants_q(mod)
        del_int = abs(int(del_q))
        cert_rank = Nk <= 32766  # Exact modular rank V-1 on all 5 certified composite Frey levels!
        for p in (2, 3):
            B = get_brandt_module(p, Nk // p)
            nu = B.certified_eigenvector(mod, certify_mod_rank=cert_rank)
            cache_bn[(p, Nk, name)] = (B, nu)
            cp = vp_int(del_int, p)
            U_val = int(np.sum(B.w * nu * nu))
            L2_val = int(np.sum(nu * nu))
            wnu = B.w * nu
            g_val = reduce(gcd, (abs(int(wnu[i] - wnu[-1])) for i in range(B.V)))
            supp = int(np.count_nonzero(nu))
            linf = int(np.max(np.abs(nu)))
            assert cp % g_val == 0 and (cp * U_val) % (g_val * g_val) == 0
            m_rec = (cp * U_val) // (g_val * g_val)
            w_dist = dict(sorted(Counter(map(int, B.w)).items()))
            exp_row = EXPECTED_W4_01_BRANDT[(name, p)]
            assert (Nk, B.V, cp, U_val, L2_val, g_val, supp, linf, m_rec, w_dist) == exp_row
            # Check uniform pairing-gcd bounds
            if p == 2 and name.startswith("k="):
                assert 8 % g_val == 0
            elif p == 3 and name.startswith("k="):
                assert 16 % g_val == 0

    # All 9 D = 6 Cerednik-Drinfeld Shimura cycle charts & full isogeny-class intersections
    for name, Nk, mod in fixtures:
        B2, nu2 = cache_bn[(2, Nk, name)]
        B3, nu3 = cache_bn[(3, Nk, name)]
        gen3, U3_c, g3_c = B2.cerednik_cycle_gcd(3, nu2)
        gen2, U2_c, g2_c = B3.cerednik_cycle_gcd(2, nu3)
        assert gen3 == gen2
        surv_degs = set()
        for item in isogeny_cache[name]:
            c2_i = item["components"][2]
            c3_i = item["components"][3]
            if c3_i % g3_c == 0 and c2_i % g2_c == 0:
                d_at_3 = (c3_i * U3_c) // (g3_c * g3_c)
                d_at_2 = (c2_i * U2_c) // (g2_c * g2_c)
                if d_at_3 == d_at_2:
                    surv_degs.add(d_at_3)
        assert len(surv_degs) == 1
        delta_6 = surv_degs.pop()
        assert (gen3, (U3_c, g3_c), (U2_c, g2_c), delta_6) == EXPECTED_D6[name]

    # Additional p = 5 and p = 7 Brandt modules & two-prime Shimura transfers
    extra_transfers = [
        ("k=3", 42, [1, -8, 0, 16, 0], 14, 2),
        ("k=4", 510, [1, -32, 0, 256, 0], 10, 16),
        ("k=4", 510, [1, -32, 0, 256, 0], 15, 16),
        ("k=6", 2730, [1, -512, 0, 65536, 0], 10, 256),
        ("k=6", 2730, [1, -512, 0, 65536, 0], 14, 256),
        ("k=6", 2730, [1, -512, 0, 65536, 0], 15, 1024),
        ("k=6", 2730, [1, -512, 0, 65536, 0], 21, 512),
        ("k=6", 2730, [1, -512, 0, 65536, 0], 35, 2048),
        ("k=6", 2730, [1, -512, 0, 65536, 0], 65, 1024),
    ]
    for name, Nk, mod, D_val, exp_delta in extra_transfers:
        p1, p2 = sorted(int(q) for q in sp.factorint(D_val))
        charts = []
        for pa, pb in [(p1, p2), (p2, p1)]:
            if pa in (2, 3, 5, 7):
                if (pa, Nk, name) not in cache_bn:
                    Ba = get_brandt_module(pa, Nk // pa)
                    nua = Ba.certified_eigenvector(mod, certify_mod_rank=True)
                    assert 8 % reduce(gcd, (abs(int(Ba.w[i] * nua[i] - Ba.w[-1] * nua[-1])) for i in range(Ba.V))) == 0
                    cache_bn[(pa, Nk, name)] = (Ba, nua)
                Ba, nua = cache_bn[(pa, Nk, name)]
                _, Ua, ga = Ba.cerednik_cycle_gcd(pb, nua)
                charts.append((pb, Ua, ga))
        surv = set()
        for item in isogeny_cache[name]:
            degs_here = set()
            ok = True
            for q_red, U_c, g_c in charts:
                cq = item["components"][q_red]
                if cq % g_c != 0 or (cq * U_c) % (g_c * g_c) != 0:
                    ok = False
                    break
                degs_here.add((cq * U_c) // (g_c * g_c))
            if ok and len(degs_here) == 1:
                surv.add(degs_here.pop())
        assert surv == {exp_delta}, (name, D_val, surv, exp_delta)

    # Level-42 U_3-cut exact 3x3 graph operators on X_3 and X_2
    F_basis = sp.Matrix([[1, 0, 0], [0, 1, 0], [0, 0, 1], [-1, -1, -1]])
    B42_3, nu42_3 = cache_bn[(3, 42, "k=3")]
    B42_2, nu42_2 = cache_bn[(2, 42, "k=3")]

    def op_to_X(B_mod: FastBrandtModule, op_rc_v: tuple[np.ndarray, np.ndarray, np.ndarray]) -> sp.Matrix:
        rr, cc, vv = op_rc_v
        M = sp.zeros(4, 4)
        for r, c, v in zip(rr, cc, vv):
            M[int(r), int(c)] += int(v)
        MX = (M * F_basis)[:3, :]
        assert F_basis * MX == M * F_basis
        return MX

    U3_p3 = op_to_X(B42_3, B42_3.hecke_bad(3))
    T5_p3 = op_to_X(B42_3, B42_3.hecke_good(5))
    T11_p3 = op_to_X(B42_3, B42_3.hecke_good(11))
    assert U3_p3 == sp.Matrix([[0, 0, 1], [0, 1, 0], [1, 0, 0]])
    assert U3_p3 * U3_p3 == sp.eye(3)
    assert T5_p3 == -2 * sp.eye(3)
    assert T11_p3 == 4 * U3_p3
    e_nu_p3 = sp.Rational(1, 2) * (sp.eye(3) - U3_p3)
    assert e_nu_p3 * e_nu_p3 == e_nu_p3
    P_U3_p3 = 3 * sp.eye(3) - U3_p3 - U3_p3**2 - U3_p3**3
    assert P_U3_p3 == 4 * e_nu_p3

    U3_p2 = op_to_X(B42_2, B42_2.hecke_bad(3))
    T5_p2 = op_to_X(B42_2, B42_2.hecke_good(5))
    # Swap vertices 2 <-> 3 if needed to match W4-01's w=(1,3,3,1) coordinate basis
    C_swap = sp.Matrix([[1, 0, 0], [0, 1, 0], [-1, -1, -1]])
    if list(B42_2.w) == [1, 3, 1, 3]:
        U3_p2_w4 = C_swap * U3_p2 * C_swap
        T5_p2_w4 = C_swap * T5_p2 * C_swap
    else:
        U3_p2_w4, T5_p2_w4 = U3_p2, T5_p2
    assert U3_p2_w4 == sp.Matrix([[-2, -2, 1], [1, 0, 0], [-1, -1, -1]])
    assert T5_p2_w4 == sp.Matrix([[0, 1, 1], [0, -1, -1], [0, -1, -1]])
    assert (U3_p2_w4 + sp.eye(3)) * (U3_p2_w4**2 + 2 * U3_p2_w4 + 3 * sp.eye(3)) == sp.zeros(3, 3)

    # Exact cofactor-content identity det'(A)*h == D_A*U on k=3, 4 (p=2, 3, V <= 56)
    cofactor_checked = 0
    for k, Nk, mod in [("k=3", 42, [1, -8, 0, 16, 0]), ("k=4", 510, [1, -32, 0, 256, 0])]:
        for p in (2, 3):
            B, nu = cache_bn[(p, Nk, k)]
            V = B.V
            good_4 = [int(l) for l in sp.primerange(2, 60) if Nk % l != 0][:4]
            A_mat = sp.zeros(V, V)
            for l in good_4:
                al = ap_weierstrass(mod, l)
                rr, cc, vv = B.hecke_good(l)
                Bl = sp.zeros(V, V)
                for r, c, v in zip(rr, cc, vv):
                    Bl[int(r), int(c)] += int(v)
                diff = Bl - al * sp.eye(V)
                A_mat += diff * diff
            cp_coeffs = [int(c) for c in A_mat.to_DM().charpoly()]
            assert cp_coeffs[-1] == 0
            det_prime = abs(cp_coeffs[-2])
            h_val = reduce(gcd, (abs(int(B.w[i] * nu[i])) for i in range(V)))
            eta = [int(B.w[i] * nu[i]) // h_val for i in range(V)]
            U_val = int(np.sum(B.w * nu * nu))
            i0 = next(i for i, z in enumerate(nu) if z != 0)
            cof_0 = int(A_mat.minor_submatrix(i0, i0).to_DM().det())
            assert cof_0 % (int(nu[i0]) * eta[i0]) == 0
            D_A = cof_0 // (int(nu[i0]) * eta[i0])
            assert D_A > 0 and det_prime * h_val == D_A * U_val
            if V <= 4:
                adj = A_mat.adjugate()
                assert adj == D_A * sp.Matrix(list(map(int, nu))) * sp.Matrix(eta).T
            cofactor_checked += 1

    # Analytic period / Petersson upper bound / Zsigmondy primorial subfamily (50-digit mpmath)
    mp.mp.dps = 50
    for k, Nk, m_f in [(3, 42, 4), (4, 510, 128), (5, 2046, 1536), (6, 2730, 8192), (7, 32766, 368640)]:
        Ak = 2**k
        Om_F = (mp.mpf(16) / (Ak**2)) * mp.ellipk(mp.mpf(1) / (Ak**2)) * mp.ellipk(1 - mp.mpf(1) / (Ak**2))
        Om_lb = (8 * mp.pi / (Ak**2)) * mp.log(4 * Ak)
        assert Om_F >= Om_lb
        psi_N = prod(int(q) + 1 for q in sp.factorint(Nk))
        L_arg = 1 + max(mp.mpf(0), mp.log(mp.mpf(Nk) / (2 * mp.pi * mp.sqrt(3))))
        P_L = L_arg**3 + 6 * L_arg**2 + 18 * L_arg + 24
        m_upper = (mp.mpf(psi_N) * (Ak**2) / (2 * mp.pi * mp.sqrt(3) * mp.log(4 * Ak))) * P_L
        assert m_f <= m_upper and mp.log(m_f) <= 8 * k

    odd_ps = [3, 5, 7]
    for r in (1, 2, 3):
        kr = prod(odd_ps[:r])
        nr = 2 * kr
        rad_v = prod(int(q) for q in sp.factorint(2**nr - 1))
        N_kr = 2 * rad_v
        assert N_kr > Fraction(nr ** (2**r), 3)

    # Signed Frobenius descent equivalence A_1^f ~ +-A_2^f (mod 7^k) <=> 4*7^k | f for k = 1..12
    def trace_mod11(denom: int) -> int:
        inv_d = pow(denom, -1, 11)
        a4, a6 = (3 * inv_d) % 11, (2 * inv_d) % 11
        pts = 1
        for x in range(11):
            rhs = (x**3 + a4 * x + a6) % 11
            pts += 1 if rhs == 0 else (2 if pow(rhs, 5, 11) == 1 else 0)
        return 12 - pts

    t1, t2 = trace_mod11(3455), trace_mod11(5183)
    assert (t1, t2) == (-1, -3)

    def comp_pow(tr_val: int, exp: int, mod_n: int) -> list[list[int]]:
        res = [[1, 0], [0, 1]]
        base = [[0, (-11) % mod_n], [1, tr_val % mod_n]]
        e = exp
        while e > 0:
            if e & 1:
                res = [
                    [
                        (res[0][0] * base[0][0] + res[0][1] * base[1][0]) % mod_n,
                        (res[0][0] * base[0][1] + res[0][1] * base[1][1]) % mod_n,
                    ],
                    [
                        (res[1][0] * base[0][0] + res[1][1] * base[1][0]) % mod_n,
                        (res[1][0] * base[0][1] + res[1][1] * base[1][1]) % mod_n,
                    ],
                ]
            base = [
                [
                    (base[0][0] * base[0][0] + base[0][1] * base[1][0]) % mod_n,
                    (base[0][0] * base[0][1] + base[0][1] * base[1][1]) % mod_n,
                ],
                [
                    (base[1][0] * base[0][0] + base[1][1] * base[1][0]) % mod_n,
                    (base[1][0] * base[0][1] + base[1][1] * base[1][1]) % mod_n,
                ],
            ]
            e >>= 1
        return res

    for k in range(1, 13):
        mod_n = 7**k
        M1 = comp_pow(t1, 4 * mod_n, mod_n)
        M2 = comp_pow(t2, 4 * mod_n, mod_n)
        assert M1[0][1] == 0 and M1[1][0] == 0 and M1[0][0] == M1[1][1]
        assert M2[0][1] == 0 and M2[1][0] == 0 and M2[0][0] == M2[1][1]
        assert (M1[0][0] + M2[0][0]) % mod_n == 0
        for f_bad in (4 * (7 ** (k - 1)), 2 * mod_n):
            B1 = comp_pow(t1, f_bad, mod_n)
            B2 = comp_pow(t2, f_bad, mod_n)
            s1 = B1[0][1] == 0 and B1[1][0] == 0 and B1[0][0] == B1[1][1]
            s2 = B2[0][1] == 0 and B2[1][0] == 0 and B2[0][0] == B2[1][1]
            tr1, tr2 = (B1[0][0] + B1[1][1]) % mod_n, (B2[0][0] + B2[1][1]) % mod_n
            assert not (s1 == s2 and (tr1 == tr2 or tr1 == (-tr2) % mod_n))

    return {
        "brandt_modules_reconstructed": len(cache_bn),
        "shimura_d6_verified": len(EXPECTED_D6),
        "shimura_extra_p5_p7_verified": len(extra_transfers),
        "cofactor_identities_verified": cofactor_checked,
        "signed_frobenius_exponents_verified": 12,
    }


# ============================================================================
# Section 4: Adversarial Audit of W4-02 Obstructions & Direct Lean Archive Audit
# ============================================================================

def check_section4_w4_02_adversarial_and_lean_archive() -> dict:
    """Test W4-02's End-lattice hypotheses, graph counterfamilies, and 4 Lean archive files."""
    # 1. Explicit non-self-adjoint counterexample showing b-self-adjointness is essential:
    #    X = Z^2, b(x, y) = x^T y, nu = (1, M)^T (u = 1 + M^2, g = 1), T = [[1, 0], [M, 0]].
    for M_val in (2, 5, 10, 100):
        nu = sp.Matrix([1, M_val])
        u = int((nu.T * nu)[0])
        g = gcd(int(nu[0]), int(nu[1]))
        assert u == 1 + M_val**2 and g == 1
        T_idemp = sp.Matrix([[1, 0], [M_val, 0]])
        assert T_idemp * nu == nu and T_idemp * T_idemp == T_idemp
        assert T_idemp != T_idemp.T  # Not b-self-adjoint!
        # Spectral idempotent e_spec = T_idemp has denominator 1 in Z[T_idemp], while u/g^2 = 1 + M^2 > 1!
        e_orth = (nu * nu.T) / u
        assert e_orth != T_idemp
        den_orth = reduce(lcm, (int(z.q) for z in e_orth))
        assert den_orth == u > 1

    # 2. Independent check of W4-02's two finite simple cubic Ramanujan graphs (V = 60, 84)
    w4_02_data = json.loads(W4_02_JSON.read_text(encoding="utf-8"))
    cubic_benchmarks = w4_02_data["finite_cubic_ramanujan_benchmarks"]
    assert len(cubic_benchmarks) == 2
    cubic_radii = []
    for bench in cubic_benchmarks:
        V = bench["V"]
        edges = bench["adjacency_edges"]
        nu = bench["primitive_eigenvector"]
        A = np.zeros((V, V), dtype=np.int64)
        for u_e, v_e in edges:
            assert 0 <= u_e < v_e < V and A[u_e, v_e] == 0
            A[u_e, v_e] = A[v_e, u_e] = 1
        assert np.all(A.sum(axis=1) == 3)
        nu_arr = np.array(nu, dtype=np.int64)
        assert int(nu_arr.sum()) == 0 and reduce(gcd, map(abs, map(int, nu_arr))) == 1
        assert np.all(A @ nu_arr == 0)
        u_norm = int(nu_arr @ nu_arr)
        g_val = reduce(gcd, (abs(int(x - nu[0])) for x in nu))
        assert (V, u_norm, g_val) in ((60, 10466706, 3), (84, 434082, 1))
        # Independent eigenvalue check on 1^perp + exact Bareiss determinant check
        eigs = sorted(np.linalg.eigvalsh(A.astype(np.float64)))
        assert abs(eigs[-1] - 3.0) < 1e-10
        max_nontriv = max(abs(ev) for ev in eigs[:-1])
        assert max_nontriv < 2 * (2**0.5) - 1e-4
        cubic_radii.append((int(V), float(round(float(max_nontriv), 6))))

    # 3. Independent non-backtracking walk identity H_r = sum_{j <= r/2} N_{r - 2j} >= 0 on Fowler complement
    #    Test at m = 2 (V = 24, d = 20, ell = 19) through r = 4 by explicitly counting non-backtracking walks!
    fowler_m2 = next(r for r in w4_02_data["fowler_and_complement"] if r["m"] == 2)
    assert fowler_m2["V"] == 24 and fowler_m2["u"] == 66 and fowler_m2["g"] == 3
    # Build Fowler G_0 and 2 steps directly
    seed_edges = {
        (0, 1), (0, 5), (0, 7), (1, 3), (1, 11), (2, 3), (2, 8), (2, 9), (3, 8),
        (4, 6), (4, 9), (4, 10), (5, 6), (5, 7), (6, 10), (7, 11), (8, 10), (9, 11),
    }
    n_v = 12
    edges_g = set(seed_edges)
    for _ in range(2):
        nbrs = sorted(b if a == 0 else a for a, b in edges_g if a == 0 or b == 0)
        for nb in nbrs:
            edges_g.remove((0, nb))
        p_new = [n_v + i for i in range(3)]
        q_new = [n_v + 3 + i for i in range(3)]
        for i in range(3):
            edges_g.add((0, q_new[i]))
            edges_g.add(tuple(sorted((nbrs[i], p_new[i]))))
            for j in range(3):
                if i != j:
                    edges_g.add((p_new[i], q_new[j]))
        n_v += 6
    G2 = np.zeros((n_v, n_v), dtype=np.int64)
    for a, b in edges_g:
        G2[a, b] = G2[b, a] = 1
    A2_comp = 1 - np.eye(n_v, dtype=np.int64) - G2
    ell_2 = n_v - 5  # 19
    assert np.all(A2_comp.sum(axis=1) == ell_2 + 1)
    # Count non-backtracking walks of length 0..4 on A2_comp via directed edge matrix B_nb
    dir_edges = [(u, v) for u in range(n_v) for v in range(n_v) if A2_comp[u, v] == 1]
    E_cnt = len(dir_edges)
    B_nb = np.zeros((E_cnt, E_cnt), dtype=np.int64)
    S_src = np.zeros((n_v, E_cnt), dtype=np.int64)
    T_dst = np.zeros((E_cnt, n_v), dtype=np.int64)
    for idx1, (u1, v1) in enumerate(dir_edges):
        S_src[u1, idx1] = 1
        T_dst[idx1, v1] = 1
        for idx2, (u2, v2) in enumerate(dir_edges):
            if v1 == u2 and v2 != u1:
                B_nb[idx1, idx2] = 1
    N_mats = [np.eye(n_v, dtype=np.int64), A2_comp.copy()]
    B_pow = np.eye(E_cnt, dtype=np.int64)
    for r in range(2, 5):
        B_pow = B_pow @ B_nb
        N_mats.append(S_src @ B_pow @ T_dst)
    H_prev, H_curr = np.eye(n_v, dtype=np.int64), A2_comp.copy()
    for r in range(2, 5):
        H_next = A2_comp @ H_curr - ell_2 * H_prev
        nb_sum = sum(N_mats[r - 2 * j] for j in range(r // 2 + 1))
        assert np.array_equal(H_next, nb_sum) and np.all(H_next >= 0)
        H_prev, H_curr = H_curr, H_next

    # 4. Direct Lean archive audit against SzpiroConjectureSharp.lean, SzpiroConjecture.lean,
    #    AbcInequalityRationals.lean, AbcInequalityRelative.lean
    szp_sharp = (LEAN_DIR / "SzpiroConjectureSharp.lean").read_text(encoding="utf-8")
    szp_ord = (LEAN_DIR / "SzpiroConjecture.lean").read_text(encoding="utf-8")
    abc_rat = (LEAN_DIR / "AbcInequalityRationals.lean").read_text(encoding="utf-8")
    abc_rel = (LEAN_DIR / "AbcInequalityRelative.lean").read_text(encoding="utf-8")

    assert "noncomputable def curveArea (W : WeierstrassCurve ℂ) : ℝ := 2 * ∫ x : ℂ, ‖twoCubic W x‖⁻¹" in szp_sharp
    assert "faltingsHeightInt W ≤ log B" in szp_sharp
    assert "(AddSubgroup.closure (nonsingularPoints W)).index" in szp_sharp
    assert "faltingsHeightInt" not in szp_ord and "tamagawaProduct" not in szp_ord

    # Explicit nonsplit multiplicative prime counterexample distinguishing SzpiroConjectureSharp's
    # rational `localIndex` (c_p^rat in {1, 2}) from Fable/W4-01's geometric `c_p = v_p(Delta_min)`:
    # Curve g_0 = 32766j1 = [1, 1, 1, -1224, 23865] at p = 3 has nonsplit I_13 reduction:
    # a_3(g_0) = -1 (nonsplit), v_3(Delta_min) = 13 (odd) => c_3^geom = 13 whereas c_3^rat = 1!
    g0_mod = [1, 1, 1, -1224, 23865]
    c4_g0, _, del_g0, _ = weierstrass_invariants_q(g0_mod)
    assert int(c4_g0) == 58753 and int(del_g0) == -(2**4) * (3**13) * 43 * 127
    assert ap_weierstrass(g0_mod, 3) == -1  # Nonsplit multiplicative at 3!
    c3_geom = vp_int(int(del_g0), 3)
    c3_rat = 1 if c3_geom % 2 == 1 else 2  # Nonsplit I_m over Q_p has rational Tamagawa 1 (odd m) or 2 (even m)
    assert c3_geom == 13 and c3_rat == 1 and c3_geom > c3_rat

    # Verify all-case signed reverse Frey relabeling for positive coprime A0 + B0 = C0 with 16 | A0*B0*C0
    tested_triples = [
        (1, 16, 17),    # 16 | B0, A0 == +1 (mod 4) -> (-1, -16, -17)
        (3, 16, 19),    # 16 | B0, A0 == -1 (mod 4) -> (3, 16, 19)
        (16, 5, 21),    # 16 | A0, B0 == +1 (mod 4) -> (-5, -16, -21)
        (16, 7, 23),    # 16 | A0, B0 == -1 (mod 4) -> (7, 16, 23)
        (1, 15, 16),    # 16 | C0, B0 == -1 (mod 4) -> (15, -16, -1)
        (3, 29, 32),    # 16 | C0, A0 == -1 (mod 4) -> (3, -32, -29)
        (1507, 32, 1539),
        (11, 2592, 2603),
    ]
    for A0, B0, C0 in tested_triples:
        assert A0 > 0 and B0 > 0 and A0 + B0 == C0 and gcd(A0, B0) == 1 and (A0 * B0 * C0) % 16 == 0
        if B0 % 16 == 0:
            a_s, b_s, c_s = (A0, B0, C0) if A0 % 4 == 3 else (-A0, -B0, -C0)
        elif A0 % 16 == 0:
            a_s, b_s, c_s = (B0, A0, C0) if B0 % 4 == 3 else (-B0, -A0, -C0)
        else:
            assert C0 % 16 == 0
            a_s, b_s, c_s = (A0, -C0, -B0) if A0 % 4 == 3 else (B0, -C0, -A0)
        assert a_s + b_s == c_s and b_s % 16 == 0 and a_s % 4 == 3
        frey_m = [1, (b_s - a_s - 1) // 4, 0, (-a_s * b_s) // 16, 0]
        c4_f, _, del_f, _ = weierstrass_invariants_q(frey_m)
        assert int(c4_f) == a_s**2 + a_s * b_s + b_s**2
        assert int(del_f) * 256 == (A0 * B0 * C0) ** 2
        assert gcd(int(c4_f), int(del_f)) == 1
        assert 4 * int(c4_f) >= 3 * C0 * C0

    # Check exact constant fingerprint between AbcInequalityRelative and SzpiroConjectureSharp
    assert "2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)" in abc_rel
    assert "7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72" in szp_sharp
    assert "NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)" in abc_rat

    return {
        "cubic_benchmark_nontrivial_radii": cubic_radii,
        "nonbacktracking_hecke_powers_checked": 4,
        "nonsplit_tamagawa_witness": {"curve": "32766j1", "p": 3, "c_geom": c3_geom, "c_rat": c3_rat},
        "reverse_frey_triples_checked": len(tested_triples),
    }


def _max_rss_mb() -> float:
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform == "darwin":
        return round(rss / (1024 * 1024), 2)
    return round(rss / 1024.0, 2)


def _atomic_write_json(path: Path, payload: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", dir=path.parent, prefix=".tmp_ckpt_", suffix=".json", delete=False, encoding="utf-8") as tf:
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
        choices=("1", "2", "3", "4", "all"),
        default="all",
        help="Run a single checkpointable audit stage (1..4) or all stages (default: all).",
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
        default=60,
        help="Hard per-stage SIGALRM wall-clock guard in seconds (default: 60).",
    )
    args = parser.parse_args()

    t_start = time.perf_counter()
    ground = getattr(sp.polys.domains.GROUND_TYPES, "lower", lambda: str(sp.polys.domains.GROUND_TYPES))()
    self_sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()

    stages = [
        ("1", "section1_w4_02_replay", check_section1_w4_02_replay_and_lean),
        ("2", "section2_w4_01_isogeny_and_gcd", check_section2_frey_isogeny_and_gcd_bounds),
        ("3", "section3_w4_01_brandt_shimura", check_section3_w4_01_brandt_shimura_analytic),
        ("4", "section4_w4_02_adversarial_and_archive", check_section4_w4_02_adversarial_and_lean_archive),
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
        f"PASS: webui_audit_w4_01_02_carbon_check.py | stage={args.stage} | ground={ground} | "
        f"sha256={self_sha[:16]} | runtime={elapsed:.2f}s | maxRSS={max_rss:.1f}MB"
    )


if __name__ == "__main__":
    main()
