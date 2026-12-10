#!/usr/bin/env python3
"""Independent Carbon cross-family verifier for Wave 10 Module #71 (Test C after rank loss)."""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
from itertools import combinations, product
import json
from math import gcd, lcm, prod
import os
from pathlib import Path
import re
import signal
import tempfile
import time


def _timeout_handler(_signum, _frame):
    raise TimeoutError("Verifier exceeded 15-second wall-clock budget")


if __name__ == "__main__":
    signal.signal(signal.SIGALRM, _timeout_handler)
    signal.alarm(15)

import sympy as sp
from sympy import Matrix, Rational as Q
from sympy.external.gmpy import GROUND_TYPES
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

REPO_ROOT = Path(__file__).resolve().parents[2]

EXPECTED_SHA256 = {
    "attacks/lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean":
        "ffb4366090ba0f1d56ae455bd649c73d456d301232d1900ffc809291ad444f2f",
    "attacks/wave-10/astra_w10_testc_rankloss.md":
        "a8403a9e49790842c6041d68be5414721c7353a5ddfc42a23c3904fccab4f627",
    "attacks/checks/astra_w10_testc_rankloss_check.py":
        "33ce9f2d6fc391e2b4764a9159fa936a0d00a53896eb8da3b06ee3f7cb9a8deb",
    "statements_only/statements_only/EffectiveSubspace.lean":
        "6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7",
    "statements_only/statements_only/BombieriLangHeights.lean":
        "4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d",
    "statements_only/statements_only/SharpMordellConjecture.lean":
        "2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283",
    "statements_only/statements_only/BogomolovMiyaokaYau.lean":
        "260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70",
    "wiki/ledger/gate-b-v13.tsv":
        "1a40eb9ad04e8d0f29c1a1f961821cdd657ee1331627ae7eca9a738d8185b318",
}

WAVE10_DECL_COUNTS = {
    "attacks/lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean": 98,
    "attacks/lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean": 319,
    "attacks/lean_direct/Wave10_BMY_GlobalModel_And_CrossFileAudit.lean": 148,
    "attacks/lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean": 331,
    "attacks/lean_direct/DirectArrow_E09Joint_Complete.lean": 212,
    "attacks/lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean": 42,
}


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise AssertionError(f"Carbon Test-C audit check failed: {msg}")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_rel(rel_path: str) -> str:
    return sha256_bytes((REPO_ROOT / rel_path).read_bytes())


def vp_int(n: int, p: int) -> int:
    val = abs(int(n))
    require(val > 0, "vp_int requires nonzero integer")
    out = 0
    while val % p == 0:
        val //= p
        out += 1
    return out


def strip_lean_comments_and_strings(src: str) -> str:
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        if in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
                continue
            if src[i] == '"':
                in_str = False
            i += 1
        elif depth > 0:
            if src[i:i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i:i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
        else:
            if src[i:i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i:i + 2] == "--":
                j = src.find("\n", i)
                if j == -1:
                    break
                out.append("\n")
                i = j + 1
            elif src[i] == '"':
                in_str = True
                out.append('""')
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def hnf_zz(mat: Matrix) -> Matrix:
    if mat.cols == 0 or mat.rows == 0:
        return sp.zeros(mat.rows, 0)
    return hermite_normal_form(mat.to_DM().convert_to(sp.ZZ).to_Matrix())


def integral_kernel_basis(int_mat: Matrix) -> Matrix:
    """Compute an exact Z-basis of ker_Z(int_mat) via saturation of Z^N."""
    t_rows, n_cols = int_mat.rows, int_mat.cols
    if n_cols == 0:
        return sp.zeros(0, 0)
    # Dual saturation: ker_Z(A) = ker_Z(B) where B^T is the primitive support of A^T.
    # More directly: take HNF of A^T, saturate via dual HNF!
    # If H = HNF(A^T) has r nonzero columns (spanning im(A^T)_Q), complete via dual saturation:
    h_at = hnf_zz(int_mat.T)
    r = h_at.cols
    if r == 0:
        return sp.eye(n_cols)
    if r == n_cols:
        return sp.zeros(n_cols, 0)
    # Rational nullspace vectors cleared to Z, then saturated by taking dual twice:
    # A subgroup K = ker_Z(A) <= Z^N is saturated, so K = (K^perp)^perp where K^perp = sat(im A^T).
    # Wait: sat(M) for M <= Z^N of rank r equals ker_Z of sat(ker_Z(M^T))!
    null_vecs = int_mat.nullspace()
    require(len(null_vecs) == n_cols - r, "nullspace dimension mismatch")
    cols = []
    for vec in null_vecs:
        den = lcm(*(int(Q(v).q) for v in vec))
        cleared = [int(Q(v) * den) for v in vec]
        g = gcd(*cleared)
        cols.append([c // g for c in cleared])
    raw_k = hnf_zz(Matrix(cols).T)
    # Saturate raw_k <= Z^N: write raw_k = P_k * S_k; primitive basis has gcd of (N-r)-minors = 1.
    # Using HNF on Q-row-echelon of raw_k^T:
    # For any full-column-rank M in Z^{N x k}, M_sat = ker_Z(HNF_primitive_orth) or via Smith of M^T:
    # Let's saturate directly by dividing out HNF(M^T)!
    # If M in Z^{N x k} has rank k, H = HNF(M^T) in Z^{k x k} is nonsingular and M * H^{-T}? Wait:
    # M^T = H * U with U in GL_N(Z) => M = U^T * H^T, so M * (H^T)^{-1} = U^T[:, :k] is primitive!
    h_mt = hnf_zz(raw_k.T)
    require(h_mt.shape == (n_cols - r, n_cols - r) and h_mt.det() != 0, "kernel HNF rank mismatch")
    prim_k = raw_k * (h_mt.T).inv()
    require(all(v.is_Integer for v in prim_k), "kernel saturation non-integral")
    prim_k = hnf_zz(prim_k)
    require((int_mat * prim_k).is_zero_matrix, "saturated kernel does not annihilate A")
    return prim_k


def primitive_support_basis(int_mat: Matrix) -> tuple[Matrix, Matrix]:
    """Return (P_basis, I_basis) in Z^{t x r} using pure HNF saturation M * (HNF(M^T)^T)^{-1}."""
    i_basis = hnf_zz(int_mat)
    r = i_basis.cols
    if r == 0:
        return sp.zeros(int_mat.rows, 0), sp.zeros(int_mat.rows, 0)
    h_it = hnf_zz(i_basis.T)
    require(h_it.shape == (r, r) and h_it.det() > 0, "support HNF rank mismatch")
    p_basis = i_basis * (h_it.T).inv()
    require(all(v.is_Integer for v in p_basis), "primitive support non-integral")
    p_basis = hnf_zz(p_basis)
    return p_basis, i_basis


def independent_lattice_certificate(rat_mat: Matrix, metric: Matrix, divisor: int | None = None) -> dict:
    """Independent HNF-saturation certificate (no smith_normal_decomp basis extraction)."""
    require(metric == metric.T and metric.shape == (rat_mat.rows, rat_mat.rows), "metric shape/symmetry")
    for k in range(1, metric.rows + 1):
        require(metric[:k, :k].det() > 0, "metric not positive definite")

    q = lcm(*(int(Q(x).q) for x in rat_mat)) if rat_mat.rows and rat_mat.cols else 1
    int_mat = Matrix(rat_mat.rows, rat_mat.cols, [int(Q(x) * q) for x in rat_mat])

    p_basis, i_basis = primitive_support_basis(int_mat)
    k_basis = integral_kernel_basis(int_mat)
    r = i_basis.cols
    require(r + k_basis.cols == int_mat.cols, "kernel_rank identity failed")

    if r == 0:
        d = 1
        v0_sq = Q(1)
        vi_sq = Q(1)
        smith = []
    else:
        # Solve p_basis * C = i_basis for exact integer transition matrix C in Z^{r x r}
        # Since p_basis has full column rank r, (p_basis^T p_basis) C = p_basis^T i_basis
        gram_p_eucl = p_basis.T * p_basis
        c_mat = gram_p_eucl.inv() * (p_basis.T * i_basis)
        require(p_basis * c_mat == i_basis and all(x.is_Integer for x in c_mat),
                "I not contained in saturated support P")
        d = abs(int(c_mat.det()))
        require(d > 0, "supported index must be positive")

        snf = smith_normal_form(int_mat, domain=sp.ZZ)
        smith = [abs(int(snf[j, j])) for j in range(min(snf.rows, snf.cols)) if snf[j, j] != 0]
        require(len(smith) == r and prod(smith) == d, "Smith product vs HNF index mismatch")
        require(all(smith[j + 1] % smith[j] == 0 for j in range(len(smith) - 1)), "Smith chain divisibility")

        minors = [
            abs(int(int_mat.extract(rows, cols).det()))
            for rows in combinations(range(int_mat.rows), r)
            for cols in combinations(range(int_mat.cols), r)
        ]
        require(gcd(*minors) == d, "gcd of r-minors != [P:I]")

        eucl_k_sq = int((k_basis.T * k_basis).det()) if k_basis.cols > 0 else 1
        require(sum(m * m for m in minors) == d * d * int(gram_p_eucl.det()) * eucl_k_sq,
                "Euclidean Cauchy-Binet / Jacobi coarea identity failed")

        v0_sq = Q((p_basis.T * metric * p_basis).det())
        vi_cleared_sq = Q((i_basis.T * metric * i_basis).det())
        require(v0_sq > 0 and vi_cleared_sq == d * d * v0_sq, "cleared covolume ratio != d^2")
        vi_sq = vi_cleared_sq / Q(q ** (2 * r))

    q_r = q ** r
    line_coeff = Fraction(d, q_r)
    D = d if divisor is None else int(divisor)
    require(D > 0 and d % D == 0, "forced divisor does not divide supported index")
    cancelled = gcd(d, q_r)
    D_red = D // gcd(D, cancelled)
    require(line_coeff.numerator % D_red == 0 and D_red <= line_coeff.numerator,
            "reduced_line_ceiling divisibility failed")

    return {
        "rank": r,
        "kernel_rank": k_basis.cols,
        "q": q,
        "smith": smith,
        "index": d,
        "v0_sq": str(v0_sq),
        "v_sq": str(vi_sq),
        "line_coeff": f"{line_coeff.numerator}/{line_coeff.denominator}" if line_coeff.denominator != 1 else str(line_coeff.numerator),
        "divisor": D,
        "exp_margin_cleared": str(Fraction(D, d)),
        "exp_margin_reduced": str(Fraction(D_red, line_coeff.numerator)),
        "kernel_basis": k_basis,
    }


def stage_custody_and_census() -> dict:
    for rel, expected in EXPECTED_SHA256.items():
        actual = sha256_rel(rel)
        require(actual == expected, f"SHA-256 mismatch on {rel}: {actual} != {expected}")

    m71_rel = "attacks/lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean"
    m71_text = (REPO_ROOT / m71_rel).read_text(encoding="utf-8")
    m71_lines = len(m71_text.splitlines())
    require(m71_lines == 347, f"Expected 347 lines in Module #71, got {m71_lines}")

    imports = re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$", m71_text)
    require(imports == ["Mathlib", "EffectiveSubspace"], f"Unexpected imports: {imports}")
    require("set_option autoImplicit false" in m71_text, "Missing autoImplicit false")
    hbs = [int(x) for x in re.findall(r"set_option\s+maxHeartbeats\s+(\d+)", m71_text)]
    require(hbs == [800000] and all(0 < h <= 1600000 for h in hbs), f"Unexpected maxHeartbeats: {hbs}")

    pub_thms = re.findall(r"(?m)^(?!private\s)(?:theorem|lemma)\s+([A-Za-z0-9_']+)", m71_text)
    printed = re.findall(r"(?m)^#print\s+axioms\s+Wave10RankLoss\.([A-Za-z0-9_']+)", m71_text)
    require(len(pub_thms) == 21 and pub_thms == printed,
            f"Public theorem / #print axioms mismatch: {len(pub_thms)} vs {len(printed)}")

    # Verify 70 -> 71 cumulative census and zero forbidden tokens across all 71 modules
    tsv13: dict[str, tuple[int, int, str]] = {}
    for line in (REPO_ROOT / "wiki/ledger/gate-b-v13.tsv").read_text(encoding="utf-8").splitlines():
        rel, l_s, d_s, sha = line.split("\t")
        tsv13[rel] = (int(l_s), int(d_s), sha)
    require(len(tsv13) == 65, "Expected 65 rows in gate-b-v13.tsv")

    all_lean = sorted(set(tsv13) | set(WAVE10_DECL_COUNTS))
    require(len(all_lean) == 71, f"Expected 71 pinned tracked Lean modules, found {len(all_lean)}")
    for rel in all_lean:
        require((REPO_ROOT / rel).is_file(), f"Missing pinned tracked Lean module: {rel}")

    rows_70: list[str] = []
    rows_71: list[str] = []
    lines_70 = decls_70 = lines_71 = decls_71 = 0
    forbidden = (
        r"\bsorry\b",
        r"\bsorryAx\b",
        r"\badmit\b",
        r"(?m)^\s*axiom\s+",
        r"(?m)^\s*unsafe\s+",
        r"(?m)^\s*partial\s+",
        r"\bimplemented_by\b",
        r"@\[extern",
        r"maxHeartbeats\s+0\b",
    )
    for rel in all_lean:
        raw = (REPO_ROOT / rel).read_bytes()
        require(raw.endswith(b"\n"), f"Missing trailing LF in {rel}")
        n_lines = len(raw.splitlines())
        sha = sha256_bytes(raw)
        if rel in tsv13:
            require((n_lines, sha) == (tsv13[rel][0], tsv13[rel][2]), f"Baseline drift in {rel}")
            n_decls = tsv13[rel][1]
        else:
            require(rel in WAVE10_DECL_COUNTS, f"Unaccounted module {rel}")
            n_decls = WAVE10_DECL_COUNTS[rel]
        stripped = strip_lean_comments_and_strings(raw.decode("utf-8"))
        for pat in forbidden:
            require(re.search(pat, stripped) is None, f"Forbidden token {pat} in {rel}")
        if rel == m71_rel:
            require(re.search(r"\b[A-Za-z0-9_]+\.statement\b", stripped) is None,
                    "Archive .statement placeholder referenced in Module #71")
        row = f"{rel}\t{n_lines}\t{n_decls}\t{sha}"
        rows_71.append(row)
        lines_71 += n_lines
        decls_71 += n_decls
        if rel != m71_rel:
            rows_70.append(row)
            lines_70 += n_lines
            decls_70 += n_decls

    tsv70_sha = sha256_bytes(("\n".join(rows_70) + "\n").encode("utf-8"))
    tsv71_sha = sha256_bytes(("\n".join(rows_71) + "\n").encode("utf-8"))
    require(
        (len(rows_70), lines_70, decls_70, tsv70_sha)
        == (70, 62186, 9265, "2f758c68ecf371fa76344c5fb1e30c2fcaa1f441068a38b8b26d9589cd40ddcb"),
        "70-module Audit #20 baseline mismatch",
    )
    require((len(rows_71), lines_71, decls_71) == (71, 62533, 9307), "71-module census arithmetic mismatch")

    return {
        "module71_sha256": EXPECTED_SHA256[m71_rel],
        "module71_lines": m71_lines,
        "module71_public_theorems": len(pub_thms),
        "census_70": {"modules": 70, "lines": lines_70, "decls": decls_70, "tsv_sha256": tsv70_sha},
        "census_71": {"modules": 71, "lines": lines_71, "decls": decls_71, "tsv_sha256": tsv71_sha},
    }


def verify_carrier_conservation(f_mat: Matrix, l_basis: Matrix, metric: Matrix) -> dict:
    """Verify [L:L_c] = [K:K cap L_c][f(L):f(L_c)], d_c = d*c, and exact carried margin."""
    require(l_basis.rows == l_basis.cols == f_mat.cols and l_basis.det() != 0, "L_c must have finite index")
    base = independent_lattice_certificate(f_mat, metric)
    carried = independent_lattice_certificate(f_mat * l_basis, metric)
    require(base["v0_sq"] == carried["v0_sq"], "primitive support changed under finite-index carrier")

    a = abs(int(l_basis.det()))
    k_base = base["kernel_basis"]
    k_sub = l_basis * carried["kernel_basis"]
    require(k_base.cols == k_sub.cols, "kernel rank changed under finite-index carrier")
    if k_base.cols == 0:
        b = 1
    else:
        g_base = k_base.T * k_base
        trans = g_base.inv() * (k_base.T * k_sub)
        require(k_base * trans == k_sub and all(v.is_Integer for v in trans),
                "K cap L_c not contained in K")
        b = abs(int(trans.det()))
    d = base["index"]
    d_c = carried["index"]
    require(d_c % d == 0, "d must divide d_c")
    c = d_c // d
    require(a == b * c and b * d_c == a * d, f"index conservation failed: a={a}, b={b}, c={c}")
    # Full source charge exp-margin at D = d_c is d_c / (a * d) = 1 / b <= 1
    exp_margin = Fraction(d_c, a * d)
    require(exp_margin == Fraction(1, b) and exp_margin <= 1, "sharper ceiling 1/b failed")
    return {"a": a, "b": b, "c": c, "d": d, "d_c": d_c, "exp_ceiling": str(exp_margin)}


def stage_index_conservation_and_november() -> dict:
    # 1. Zero map / rank-0 edge case + non-trivial sub-rank carriers in non-diagonal SPD metric
    zero_cert = independent_lattice_certificate(sp.zeros(3, 4), sp.eye(3))
    require(zero_cert["rank"] == 0 and zero_cert["kernel_rank"] == 4 and zero_cert["index"] == 1
            and zero_cert["v0_sq"] == "1", "rank-0 vacuity/edge check failed")
    zero_carrier = verify_carrier_conservation(sp.zeros(2, 3), Matrix([[2, 1, 0], [0, 3, 1], [0, 0, 5]]), sp.eye(2))
    require((zero_carrier["a"], zero_carrier["b"], zero_carrier["c"]) == (30, 30, 1),
            "rank-0 carrier conservation failed")

    spd3 = Matrix([[3, -1, 1], [-1, 4, 2], [1, 2, 5]])
    # Rank-2 map Z^4 -> Z^3 with nontrivial Smith factors (2, 6), d = 12, and non-aligned carrier L_c
    test_f = Matrix([[2, 4, 6, 2], [0, 6, 12, 6], [2, 10, 18, 8]])
    carrier_lc = Matrix([[3, 1, 0, 1], [0, 2, 1, 0], [0, 0, 5, 2], [0, 0, 0, 4]])  # index a = 120
    subrank_carrier = verify_carrier_conservation(test_f, carrier_lc, spd3)
    require(subrank_carrier["b"] > 1 and subrank_carrier["c"] > 1, "expected mixed kernel/image split")

    # Finite abelian group torsion check of carrier_index (A = Z/12 x Z/18, non-free!)
    a_elts = list(product(range(12), range(18)))
    # f(x, y) = (2x + 3y mod 6, 4y mod 12) into Z/6 x Z/12
    def f_ab(pt):
        return ((2 * pt[0] + 3 * pt[1]) % 6, (4 * pt[1]) % 12)
    # Subgroup L_c generated by (4, 0) and (0, 6) in Z/12 x Z/18
    lc_set = {((4 * u) % 12, (6 * v) % 18) for u in range(3) for v in range(3)}
    ker_set = {pt for pt in a_elts if f_ab(pt) == (0, 0)}
    im_a = {f_ab(pt) for pt in a_elts}
    im_lc = {f_ab(pt) for pt in lc_set}
    idx_a = len(a_elts) // len(lc_set)
    idx_b = len(ker_set) // len(ker_set & lc_set)
    idx_c = len(im_a) // len(im_lc)
    require(idx_a == idx_b * idx_c == 24 and (idx_b, idx_c) == (4, 6),
            f"finite torsion carrier_index check failed: {(idx_a, idx_b, idx_c)}")

    # 2. Z[sqrt(7)] trace-dual single different and rank-deficient jet map t = s^3
    trace_mat = sp.diag(2, 14)
    dual_metric = sp.diag(Q(1, 2), Q(1, 14))
    full_td = independent_lattice_certificate(trace_mat * Matrix([[1, 0, 1], [0, 1, 1]]), dual_metric, 7)
    require(full_td["smith"] == [2, 14] and full_td["index"] == 28 and full_td["v0_sq"] == "1/28",
            "Z[sqrt(7)] trace-dual inclusion mismatch")

    coprime_checked = 0
    for a_val in range(22):
        for b_val in range(11):
            if gcd(a_val, b_val) == 1:
                require(gcd(2 * a_val, 14 * b_val) == 2 * gcd(a_val, 7), "trace_line_gcd failed")
                coprime_checked += 1
    for a_val, b_val in ((0, 1), (1, 1), (7, 2), (14, 3)):
        line_cert = independent_lattice_certificate(
            trace_mat * Matrix([a_val, b_val]) * Matrix([[1, 2, -3]]), dual_metric
        )
        expected_s = 14 if a_val % 7 == 0 else 2
        require(line_cert["smith"] == [expected_s], "primitive line determinantal divisor mismatch")

    # Rank-deficient jet map (s, s^3, t) with t = s^3 specialized at s = sqrt(7)
    # Minors wrt D_s: (2 s^3, 2 s^3, 0) -> (14 sqrt(7), 14 sqrt(7), 0)
    # Minors wrt D_t = (1/(3 s^2)) D_s: (2 s / 3, 2 s / 3, 0) -> (2 sqrt(7)/3, 2 sqrt(7)/3, 0)
    def jet_trace_matrix(b_coeff: Fraction) -> Matrix:
        # Multiplication by b * sqrt(7) on basis (1, sqrt(7)) is [[0, 7*b], [b, 0]]; apply diag(2, 14)
        blk = trace_mat * Matrix([[0, 7 * Q(b_coeff.numerator, b_coeff.denominator)],
                                  [Q(b_coeff.numerator, b_coeff.denominator), 0]])
        return Matrix.hstack(blk, blk, sp.zeros(2, 2))

    ds_cert = independent_lattice_certificate(jet_trace_matrix(Fraction(14, 1)), dual_metric)
    dt_cert = independent_lattice_certificate(jet_trace_matrix(Fraction(2, 3)), dual_metric)
    require(ds_cert["q"] == 1 and ds_cert["smith"] == [196, 196] and ds_cert["line_coeff"] == "38416"
            and ds_cert["v_sq"] == "52706752", "D_s jet certificate mismatch")
    require(dt_cert["q"] == 3 and dt_cert["smith"] == [28, 28] and dt_cert["line_coeff"] == "784/9"
            and dt_cert["v_sq"] == "21952/81", "D_t jet certificate mismatch")
    require(Fraction(38416, 1) / Fraction(784, 9) == 441 == (3 * 7) ** 2, "parameter norm 441 mismatch")
    require(vp_int(784, 7) == vp_int(28, 7) + vp_int(abs(-4 * 7), 7) == 2,
            "single different + norm valuation split mismatch")

    # 3. Moving quadratic orders in Q(sqrt(2))^3 and twist carriers
    p7_table = {}
    for p, m in ((5, 1), (7, 1), (7, 2), (7, 5)):
        q_val = p ** m
        metric6 = sp.diag(2, 4, 2, 4, 2, 4)
        basis_change = sp.diag(1, q_val, 1, q_val, 1, q_val)
        for offsets in ((0, 1, 2), (0, 1, 1), (0, 0, 0)):
            rows = []
            for u in offsets:
                a_c, b_c = 1, 0
                r_a, r_b = [], []
                for _ in range(6):
                    r_a.append(a_c)
                    r_b.append(b_c)
                    a_c, b_c = u * a_c + 2 * q_val * b_c, q_val * a_c + u * b_c
                rows.extend([r_a, r_b])
            mat_ord = Matrix(rows)
            raw_c = independent_lattice_certificate(mat_ord, metric6)
            mov_c = independent_lattice_certificate(basis_change.inv() * mat_ord,
                                                    basis_change.T * metric6 * basis_change)
            k_dist = len(set(offsets))
            require(raw_c["rank"] == 2 * k_dist and vp_int(raw_c["index"], p) == k_dist * m,
                    "moving order rank or p-adic valuation mismatch")
            require(raw_c["index"] == mov_c["index"] * (q_val ** k_dist) and vp_int(mov_c["index"], p) == 0,
                    "moving basis failed to absorb p^(km)")
            require(Q(mov_c["v0_sq"]) == Q(raw_c["v0_sq"]) * (q_val ** (2 * k_dist))
                    and Q(mov_c["v_sq"]) == Q(raw_c["v_sq"]), "moving basis covolume scaling mismatch")
            if (p, m) == (7, 1):
                p7_table[",".join(map(str, offsets))] = (
                    raw_c["rank"], raw_c["index"], mov_c["index"], raw_c["v0_sq"], mov_c["v0_sq"]
                )

        dep_map = Matrix([[0, 0], [q_val, q_val]])
        t1 = verify_carrier_conservation(dep_map, sp.diag(q_val, 1), sp.diag(2, 4))
        t2 = verify_carrier_conservation(dep_map, sp.diag(1, q_val), sp.diag(2, 4))
        t12 = verify_carrier_conservation(dep_map, sp.diag(q_val, q_val), sp.diag(2, 4))
        require((t1["a"], t1["b"], t1["c"]) == (q_val, q_val, 1)
                and (t2["a"], t2["b"], t2["c"]) == (q_val, q_val, 1)
                and (t12["a"], t12["b"], t12["c"]) == (q_val * q_val, q_val, q_val),
                "dependent vs common twist carrier split mismatch")
        require(t1["exp_ceiling"] == t2["exp_ceiling"] == t12["exp_ceiling"] == f"1/{q_val}",
                "twist carrier exp-margin != 1/q")

    require(
        p7_table == {
            "0,1,2": (6, 81384060016, 237271312, "512", "60236288"),
            "0,1,1": (4, 19159, 391, "256", "614656"),
            "0,0,0": (2, 7, 1, "72", "3528"),
        },
        f"p=7,m=1 moving-order table mismatch: {p7_table}",
    )

    # 4. November per-lift B1/B4 balance identity 1/m + m/s^2 - 2/s = (m-s)^2/(m s^2)
    m_sym, s_sym = sp.symbols("m s", positive=True)
    require(sp.simplify(1 / m_sym + m_sym / s_sym ** 2 - 2 / s_sym - (m_sym - s_sym) ** 2 / (m_sym * s_sym ** 2)) == 0,
            "symbolic lift_balance identity failed")
    excess_4_5 = Fraction(1, 5) + Fraction(5, 4) - Fraction(2, 2)
    require(excess_4_5 == Fraction((5 - 2) ** 2, 5 * 4) == Fraction(9, 20),
            "numerical lift_balance at x=4, m=5 failed")

    return {
        "subrank_carrier": subrank_carrier,
        "torsion_group_check": {"a": idx_a, "b": idx_b, "c": idx_c},
        "coprime_lines_checked": coprime_checked,
        "jet_ds_coeff": ds_cert["line_coeff"],
        "jet_dt_coeff": dt_cert["line_coeff"],
        "p7_m1_table": p7_table,
        "lift_excess_x4_m5": str(excess_4_5),
    }


def fp2_add(u, v, p=7):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)


def fp2_sub(u, v, p=7):
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)


def fp2_mul(u, v, p=7):
    # F_p(i) with i^2 = -1
    return ((u[0] * v[0] - u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)


def fp2_inv(u, p=7):
    norm = (u[0] * u[0] + u[1] * u[1]) % p
    require(norm != 0, "division by zero in F_49")
    inv_n = pow(norm, -1, p)
    return ((u[0] * inv_n) % p, (-u[1] * inv_n) % p)


def ec_add_f49(P, Q_pt):
    """Exact projective/affine group law on E_0: y^2 = x^3 - 2x over F_49 = F_7(i)."""
    if P is None:
        return Q_pt
    if Q_pt is None:
        return P
    x1, y1 = P
    x2, y2 = Q_pt
    if x1 == x2:
        if fp2_add(y1, y2) == (0, 0):
            return None
        # Tangent slope (3 x1^2 - 2) / (2 y1)
        num = fp2_sub(fp2_mul((3, 0), fp2_mul(x1, x1)), (2, 0))
        den = fp2_mul((2, 0), y1)
        lam = fp2_mul(num, fp2_inv(den))
    else:
        lam = fp2_mul(fp2_sub(y2, y1), fp2_inv(fp2_sub(x2, x1)))
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam), x1), x2)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3)), y1)
    return (x3, y3)


def ec_neg_f49(P):
    if P is None:
        return None
    return (P[0], ((-P[1][0]) % 7, (-P[1][1]) % 7))


def alpha_f49(P):
    """Endomorphism alpha(x, y) = (R(x), -i y W(x)) on E_0(F_49) with kernel {O, (3, 0)}."""
    if P is None or P[0] == (3, 0):
        return None
    x, y = P
    u = fp2_sub(x, (3, 0))
    u_inv = fp2_inv(u)
    rx = fp2_mul((3, 0), fp2_add(x, fp2_mul((4, 0), u_inv)))
    wx = fp2_sub((1, 0), fp2_mul((4, 0), fp2_mul(u_inv, u_inv)))
    # -i * y * W(x) where -i = (0, 6) mod 7
    ry = fp2_mul((0, 6), fp2_mul(y, wx))
    return (rx, ry)


def stage_cm_witness_and_char7() -> dict:
    # 1. End(E_0) = Z[i] has no square root of -2; [1+i] graph identities over Q(i)
    for a_i in range(-10, 11):
        for b_i in range(-10, 11):
            require(not (a_i * a_i - b_i * b_i == -2 and 2 * a_i * b_i == 0),
                    "impossible integer solution to (a+bi)^2 = -2")

    x = sp.Symbol("x")
    # Chord between (x, y) and (-x, i y) on y^2 = x^3 - 2x: slope / y = (i - 1)/(-2 x) = (1 - i)/(2 x)
    lam_over_y = (sp.I - 1) / (-2 * x)
    xq_x = sp.cancel(lam_over_y ** 2 * (x ** 3 - 2 * x))
    yq_ratio = sp.cancel(lam_over_y * (x - xq_x) - 1)
    require(sp.cancel(xq_x - (-sp.I * (x ** 2 - 2) / (2 * x))) == 0, "x([1+i]P) formula mismatch")
    require(sp.cancel(yq_ratio - (-(1 + sp.I) * (x ** 2 + 2) / (4 * x ** 2))) == 0, "y([1+i]P) formula mismatch")
    require(sp.cancel((x ** 3 - 2 * x) * yq_ratio ** 2 - (xq_x ** 3 - 2 * xq_x)) == 0,
            "[1+i]P does not lie on y^2 = x^3 - 2x")
    # Differential pullback dx_Q / y_Q = (1 + i) dx / y
    pullback_ratio = sp.cancel(sp.diff(xq_x, x) / yq_ratio)
    require(sp.cancel(pullback_ratio - (1 + sp.I)) == 0, "[1+i]* omega != (1+i) omega")
    require(sp.cancel(2 * sp.I * x * xq_x - (x ** 2 - 2)) == 0, "section 2 i x x_Q != x^2 - 2")

    # 2. Three-prime witness at P = (-1, 1), (2, 2), (9/4, -21/8)
    pts = [(Fraction(-1, 1), Fraction(1, 1)),
           (Fraction(2, 1), Fraction(2, 1)),
           (Fraction(9, 4), Fraction(-21, 8)),
           (Fraction(338, 1), Fraction(-6214, 1))]
    for px, py in pts:
        require(py * py == px ** 3 - 2 * px, f"Point {(px, py)} not on E_0")

    scales3 = (1, 1, 16)
    for p in (5, 13, 17):
        roots_i = [j for j in range(p) if (j * j + 1) % p == 0]
        require(len(roots_i) == 2, f"-1 not split mod {p}")
        for i_mod in roots_i:
            residues_col3 = []
            for (px, py), sc in zip(pts[:3], scales3):
                ax = (px.numerator * pow(px.denominator, -1, p)) % p
                ay = (py.numerator * pow(py.denominator, -1, p)) % p
                # Add (ax, ay) + (-ax, i_mod * ay) directly in E_0(F_p)
                bx, by = (-ax) % p, (i_mod * ay) % p
                require(ax != bx, "unexpected 2-torsion collision mod p")
                slope = ((by - ay) * pow(bx - ax, -1, p)) % p
                qx = (slope * slope - ax - bx) % p
                qy = (slope * (ax - qx) - ay) % p
                require((qy * qy - (qx ** 3 - 2 * qx)) % p == 0, "F_p sum off E_0")
                val = (sc * 2 * i_mod * ax * qx) % p
                residues_col3.append(val)
            require(residues_col3 == [(-1) % p, 2 % p, 49 % p],
                    f"Mod-{p} graph residues mismatch for i={i_mod}: {residues_col3}")

    # Verify cofactors, strict margin, pairwise prime insufficiency, and uniqueness in box
    a_sym, b_sym, c_sym = sp.symbols("a b c")
    cm_mat_sym = Matrix([[1, 1, a_sym], [1, 4, b_sym], [16, 81, c_sym]])
    require(sp.expand(cm_mat_sym.det() - (17 * a_sym - 65 * b_sym + 3 * c_sym)) == 0, "cmTest_det mismatch")
    require(17 * 1 + 65 * 2 + 3 * 49 == 294 < 5 * 13 * 17 == 1105, "archimedean bound vs 1105")
    require(max(5 * 13, 5 * 17, 13 * 17) == 221 < 294, "pairwise prime product check")

    # Every integer triple (a,b,c) in [-1,1]x[-2,2]x[-49,49] matching mod 5,13,17 is (-1,2,49) -> det = 0
    admissible = [
        (aa, bb, cc)
        for aa in range(-1, 2)
        for bb in range(-2, 3)
        for cc in range(-49, 50)
        if all((aa + 1) % p == 0 and (bb - 2) % p == 0 and (cc - 49) % p == 0 for p in (5, 13, 17))
    ]
    require(admissible == [(-1, 2, 49)], f"Unexpected admissible box lifts: {admissible}")

    cm_int = Matrix([[1, 1, -1], [1, 4, 2], [16, 81, 49]])
    U_wit = Matrix([[24, -87, 4], [-6, 22, -1], [17, -65, 3]])
    V_wit = Matrix([[1, 0, 2], [0, 1, -1], [0, 0, 1]])
    require(U_wit.det() == 1 and V_wit.det() == 1 and U_wit * cm_int * V_wit == sp.diag(1, 1, 0),
            "CMWitness.numeric unimodular Smith decomposition failed")

    cert_int = independent_lattice_certificate(cm_int, sp.eye(3))
    require(cert_int["rank"] == 2 and cert_int["smith"] == [1, 1] and cert_int["v0_sq"] == "4523"
            and cert_int["v_sq"] == "4523" and 17 ** 2 + 65 ** 2 + 3 ** 2 == 4523,
            "cleared 3-prime surviving covolume mismatch")

    cm_rat = sp.diag(1, 1, Q(1, 16)) * cm_int
    cert_rat = independent_lattice_certificate(cm_rat, sp.eye(3))
    require(cert_rat["rank"] == 2 and cert_rat["q"] == 16 and cert_rat["smith"] == [1, 16]
            and cert_rat["v0_sq"] == "6818" and Q(cert_rat["v_sq"]) == Q(6818, 16 ** 2)
            and cert_rat["line_coeff"] == "1/16" and cert_rat["exp_margin_reduced"] == "1",
            f"rational 3-prime surviving certificate mismatch: {cert_rat}")

    # 3. Four-row test (on-graph rank 3 vs off-graph rank 4)
    rows4 = []
    for px, py in pts:
        qx = Q(px.numerator, px.denominator)
        rows4.append([Q(1), qx ** 2, qx ** 2 - 2, (qx ** 3 - qx) * (qx ** 5 - qx)])
    mat4_on = Matrix(rows4)
    v4 = Matrix([1, -1, 2, 1])
    metric4 = sp.eye(4) + v4 * v4.T
    cert4_on = independent_lattice_certificate(mat4_on, metric4, 15)
    require(cert4_on["rank"] == 3 and cert4_on["q"] == 65536
            and cert4_on["smith"] == [1, 65536, 50135040]
            and cert4_on["line_coeff"] == "765/65536"
            and cert4_on["exp_margin_reduced"] == "1/51",
            f"4-row on-graph certificate mismatch: {cert4_on}")

    mat4_off = mat4_on.copy()
    mat4_off[1, 2] = -mat4_off[1, 2]
    cert4_off = independent_lattice_certificate(mat4_off, metric4, 15)
    require(cert4_off["rank"] == 4
            and cert4_off["line_coeff"] == "45352695627467672095457325/16384",
            f"4-row off-graph certificate mismatch: {cert4_off}")

    # 4. Characteristic-7 alpha^2 = [-2] polynomial identities AND all 64 points of E_0(F_49)
    t_var = sp.Symbol("t")
    u_p = t_var - 3
    n_p = 3 * (t_var * u_p + 4)
    v_p = n_p - 3 * u_p
    h_p = t_var ** 3 - 2 * t_var
    e_p = (t_var ** 2 + 2) ** 2
    id1 = sp.Poly(-(h_p * (u_p ** 2 - 4) ** 2) - (n_p ** 3 - 2 * n_p * u_p ** 2) * u_p, t_var, modulus=7)
    id2 = sp.Poly(3 * (n_p * v_p + 4 * u_p ** 2) * (4 * h_p) - e_p * u_p * v_p, t_var, modulus=7)
    id3 = sp.Poly(-(8 * h_p ** 2 * (u_p ** 2 - 4) * (v_p ** 2 - 4 * u_p ** 2))
                  - (8 * h_p ** 2 - (3 * t_var ** 2 - 2) * (4 * h_p * t_var - e_p)) * (u_p * v_p) ** 2,
                  t_var, modulus=7)
    require(id1.is_zero and id2.is_zero and id3.is_zero, "cm_seven_polynomials mod 7 failed")

    # Enumerate ALL projective points of E_0(F_49) (including infinity None) and verify alpha(alpha(P)) == [-2]P
    f49_elts = list(product(range(7), repeat=2))
    e0_f49 = [None]
    for xx in f49_elts:
        rhs = fp2_sub(fp2_mul(xx, fp2_mul(xx, xx)), fp2_mul((2, 0), xx))
        for yy in f49_elts:
            if fp2_mul(yy, yy) == rhs:
                e0_f49.append((xx, yy))
    require(len(e0_f49) == 64, f"Expected #E_0(F_49) = 64, got {len(e0_f49)}")
    ker_alpha = []
    for pt in e0_f49:
        a_pt = alpha_f49(pt)
        if a_pt is not None:
            lhs = fp2_mul(a_pt[1], a_pt[1])
            rhs = fp2_sub(fp2_mul(a_pt[0], fp2_mul(a_pt[0], a_pt[0])), fp2_mul((2, 0), a_pt[0]))
            require(lhs == rhs, "alpha(P) off E_0(F_49)")
        else:
            ker_alpha.append(pt)
        a2_pt = alpha_f49(a_pt)
        minus2_pt = ec_neg_f49(ec_add_f49(pt, pt))
        require(a2_pt == minus2_pt, f"alpha^2(P) != [-2]P at P={pt}: {a2_pt} != {minus2_pt}")
    require(len(ker_alpha) == 2 and ((3, 0), (0, 0)) in ker_alpha, "deg(alpha) / ker(alpha) mismatch")

    # 10 affine F_49 points over x in F_7 \ {3} and rank-3 vs rank-2 integer lifts
    fp_abscissae_pts = [pt for pt in e0_f49 if pt is not None and pt[0][1] == 0 and pt[0][0] != 3]
    require(len(fp_abscissae_pts) == 10, f"Expected 10 affine points over F_7\\{{3}}, got {len(fp_abscissae_pts)}")

    res_rows = []
    for a_x in range(7):
        if a_x == 3:
            continue
        rx_mod = (3 * (a_x + 4 * pow(a_x - 3, -1, 7))) % 7
        res_rows.append([1, (a_x * (a_x - 3)) % 7, ((a_x - 3) * rx_mod) % 7])
    least_mat = Matrix(res_rows)
    rel_vec = Matrix([-12, -3, 1])
    require(all(int(z) % 7 == 0 for z in least_mat * rel_vec), "mod-7 relation (-12,-3,1) failed")
    least_cert = independent_lattice_certificate(least_mat, sp.eye(6), 7)
    require(least_cert["rank"] == 3 and least_cert["smith"] == [1, 1, 14]
            and least_cert["v0_sq"] == "14" and least_cert["v_sq"] == "2744"
            and least_cert["exp_margin_cleared"] == "1/2",
            f"char-7 least-residue lift mismatch: {least_cert}")

    exact_mat = least_mat.copy()
    exact_mat[:, 2] = 12 * exact_mat[:, 0] + 3 * exact_mat[:, 1]
    require((exact_mat * rel_vec).is_zero_matrix, "char-7 exact relation lift nonzero")
    exact_cert = independent_lattice_certificate(exact_mat, sp.eye(6))
    require(exact_cert["rank"] == 2 and exact_cert["smith"] == [1, 1]
            and exact_cert["v0_sq"] == "105" and exact_cert["v_sq"] == "105",
            f"char-7 exact-relation lift mismatch: {exact_cert}")

    return {
        "top_exp_margin_3prime": "1105/294",
        "surviving_3prime_int_v0_sq": cert_int["v0_sq"],
        "surviving_3prime_rat_v0_sq": cert_rat["v0_sq"],
        "surviving_3prime_line_coeff": cert_rat["line_coeff"],
        "on_graph_4row_coeff": cert4_on["line_coeff"],
        "off_graph_4row_coeff": cert4_off["line_coeff"],
        "f49_group_order_verified": len(e0_f49),
        "char7_least_smith": least_cert["smith"],
        "char7_exact_v0_sq": exact_cert["v0_sq"],
    }


STAGES = {
    "custody": stage_custody_and_census,
    "conservation": stage_index_conservation_and_november,
    "cm": stage_cm_witness_and_char7,
}


def canonical_digest(obj: object) -> str:
    return sha256_bytes(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8"))


def execute(args: argparse.Namespace, ckpt_path: Path) -> None:
    meta = {
        "verifier_sha256": sha256_bytes(Path(__file__).read_bytes()),
        "sympy": sp.__version__,
        "backend": GROUND_TYPES,
    }
    completed: dict[str, dict] = {}
    if args.resume:
        payload = json.loads(ckpt_path.read_text(encoding="utf-8"))
        completed = payload["stages"]
        if (payload.get("meta") != meta
                or payload.get("digest") != canonical_digest(completed)
                or not set(completed) <= set(STAGES)):
            raise ValueError("Checkpoint metadata or digest integrity check failed")

    targets = list(STAGES) if args.stage == "all" else [args.stage]
    for name in targets:
        if name in completed:
            print(f"{name} reused {canonical_digest(completed[name])}")
            continue
        t0 = time.perf_counter()
        out = STAGES[name]()
        completed[name] = out
        doc = {"meta": meta, "stages": completed, "digest": canonical_digest(completed)}
        with tempfile.TemporaryDirectory(dir=ckpt_path.parent) as stage_dir:
            staged = Path(stage_dir) / "checkpoint.json"
            staged.write_text(json.dumps(doc, sort_keys=True, indent=2) + "\n", encoding="utf-8")
            os.replace(staged, ckpt_path)
        dt = time.perf_counter() - t0
        print(f"{name} passed {dt:.3f}s {canonical_digest(out)}")

    print(f"PASS backend={GROUND_TYPES} sympy={sp.__version__} stages={','.join(completed)} "
          f"results_sha256={canonical_digest(completed)}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=["all", *STAGES], default="all")
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.resume and args.checkpoint is None:
        parser.error("--resume requires --checkpoint")
    if args.checkpoint is not None:
        args.checkpoint.parent.mkdir(parents=True, exist_ok=True)
        execute(args, args.checkpoint)
    else:
        with tempfile.TemporaryDirectory() as scratch:
            execute(args, Path(scratch) / "checkpoint.json")


if __name__ == "__main__":
    main()
