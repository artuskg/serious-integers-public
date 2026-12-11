#!/usr/bin/env python3
"""Opus audit of Wave 15R P0 Batch A (W15R-01..05, Lanes D and A): exact, resumable verifier.

Stages (each under its own 15 s alarm):
  custody  pinned SHA-256 and sizes of the 5 responses, 5 prompts and the TAR; mirror copies; quoted seals
  archive  literals read in memory from the TAR: jump, nestedBound, the (+3, -1) pair, the depths 22/23/23/24,
           monotone receivers, the copied constant chain, RelativeAt / fixed / all-degree constants, the four
           W15R-05 predicates
  w01      log Riemann-Hurwitz line table, t^n falsifier, base change, abc identification, Weierstrass ballast
  w02      Tate data, both dyadic Newton polygons, irreducibility, branch valuation chain, valuation basis,
           Du identities, upper-cover rates, E_3 and the two controls, the x^3-x+4 chart break
  w03      Ackermann normal form, J affine control, c16, T^3-2, small-case premises of the already Lean-proved
           DivisorAckermannBounds => DivisorForms, level-4 cross-check of Module #90's tower comparison
  w04      factorizations and bit lengths, 40+120, Model L count, D(x) for x = 1..3 with every intermediate bound,
           sandwich arithmetic
  w05      tensor-square obstruction, dt versus dt/t, unit-witness lemma instances, Jacobians, rho envelope, 8w4
  atlas    six candidate specs screened by the literal atlas command inside tempfile.TemporaryDirectory()
  privacy  0-hit scan of the audit deliverables

Usage
  uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w15r_01_05_check.py
  ... [--stage NAME ...] [--checkpoint FILE.json] [--resume] [--selftest]

--checkpoint writes stage results atomically after every stage; --resume reuses PASS stages only when the
SHA-256 of every pinned input and of this script is unchanged (the privacy stage always reruns).
--selftest runs each mutation control against its baseline (baseline must pass, mutation must be detected)
and exercises checkpoint/resume inside a TemporaryDirectory. Exit 0 only when everything passes.
Reads pinned inputs only; writes nothing except an explicitly requested checkpoint.
"""
import argparse
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import tarfile
import tempfile
import time
from fractions import Fraction as Fr
from math import ceil
from pathlib import Path

import mpmath
import sympy as sp

REPO = Path(__file__).resolve().parents[2]
SELF = Path(__file__).resolve()
OUT = "attacks/wave-15r/web_ui_outputs"
PRM = "attacks/wave-15r/web_ui_prompts"
RESPONSES = {
    "01": (f"{OUT}/prompt_w15r_01_response.md", 23463, "f3041cbea576b4041d5ce8550386667400980587f2807000f44667d31bbccd31"),
    "02": (f"{OUT}/prompt_w15r_02_response.md", 21867, "112098cada5d50422003d047969758e54ab11a291dec39633ab70878b8c5400c"),
    "03": (f"{OUT}/prompt_w15r_03_response.md", 11585, "3963e60b5871d6633f718a8395404315b16ecb6083da42453550d4dd1c1f11d3"),
    "04": (f"{OUT}/prompt_w15r_04_response.md", 21860, "b8c560fe892d4347a742ae3fb2ce6ac9a2c387ddbd7cbb5716ec7204f73acc71"),
    "05": (f"{OUT}/prompt_w15r_05_response.md", 19341, "cb41b0ca5fc967f5db61f0949dd68ec7df04c90d42198c99f34c1f37ad356722"),
}
PROMPTS = {
    "01": (f"{PRM}/prompt_w15r_01_56pro_function_field_discmordell_pair_conductor.md", 8052,
           "8991cb7801134097bcd5dd01e6b1b554da6b41403927f4dcb44ab092ae93563f"),
    "02": (f"{PRM}/prompt_w15r_02_56pro_wild_log_different_fieldwise_thresholds.md", 7740,
           "65e8d01ae734f44588ed626064ada2541d517a7a0b9dc00b9e6ad41682f15428"),
    "03": (f"{PRM}/prompt_w15r_03_56pro_mordell_ackermann_induction.md", 7821,
           "eae67c548b5d169730013a13692dff26a6e04817f6416b090754f6691ebf4df7"),
    "04": (f"{PRM}/prompt_w15r_04_56pro_relative_abc_and_tower_constants.md", 7371,
           "d34060b0dcc5a3619073cd5df38355695abf3ef74fbc310c7ae5ed408b5ffe68"),
    "05": (f"{PRM}/prompt_w15r_05_56pro_one_adelic_pseudonorm_four_predicates.md", 7434,
           "3212831ac90990ed97bf1380ad087c5b2b7e7fd431f7030c240341619a938edd"),
}
TAR = ("attacks/wave-15r/statements_only.tar", 346624, "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8")
MANIFEST = "attacks/wave-15r/w15r_p0_reset_manifest_astra.md"
ATLAS_CHECKER = "tools/check_calibration_atlas.py"
ATLAS_DOC = "calibration/ATLAS.md"
REPORT = "attacks/wave-15r/opus_audit_w15r_01_05_p0_reset.md"
WIKI_GLOB = "*_opus-w15r-batch-a_p0-lanes-d-a-audit_*.md"
ATLAS_CMD = ["uv", "run", "--offline", "--with", "sympy", "python3", "-B", ATLAS_CHECKER, "--screen"]
STAGES = ["custody", "archive", "w01", "w02", "w03", "w04", "w05", "atlas", "privacy"]
ALWAYS_RERUN = {"privacy"}


class CheckError(AssertionError):
    pass


def check(cond, msg):
    if not cond:
        raise CheckError(msg)


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha_file(rel):
    return sha_bytes((REPO / rel).read_bytes())


# ---------------------------------------------------------------- custody
def stage_custody(responses=RESPONSES):
    facts = {}
    for key, (rel, size, digest) in sorted(responses.items()):
        data = (REPO / rel).read_bytes()
        check(len(data) == size, f"response {key}: {len(data)} bytes, pinned {size}")
        check(sha_bytes(data) == digest, f"response {key}: SHA-256 differs from the pin")
        check(TAR[2] in data.decode("utf-8"), f"response {key} does not quote the TAR seal")
        facts[f"response_{key}"] = [size, digest[:16]]
    for key, (rel, size, digest) in sorted(PROMPTS.items()):
        data = (REPO / rel).read_bytes()
        check(len(data) == size and sha_bytes(data) == digest, f"prompt {key} differs from the manifest receipt")
        facts[f"prompt_{key}"] = [size, digest[:16]]
    data = (REPO / TAR[0]).read_bytes()
    check(len(data) == TAR[1] and sha_bytes(data) == TAR[2], "TAR differs from its pin")
    with tarfile.open(REPO / TAR[0]) as tf:
        regular = [m for m in tf.getmembers() if m.isfile()]
    check(len(regular) == 41, f"TAR has {len(regular)} regular members, expected 41")
    mirrors = {sha_bytes(p.read_bytes()) for p in (REPO / OUT).glob("*/response.md")}
    found = sum(1 for _, _, d in responses.values() if d in mirrors)
    check(found == 5, f"{found}/5 pinned responses have a byte-identical mirror copy")
    facts.update(tar=[TAR[1], TAR[2][:16], 41], mirrors="5/5 byte-identical",
                 manifest_sha256=sha_file(MANIFEST)[:16])
    return facts


# ---------------------------------------------------------------- archive
def archive_lines():
    with tarfile.open(REPO / TAR[0]) as tf:
        def lines(name):
            return tf.extractfile(f"statements_only/{name}.lean").read().decode("utf-8").split("\n")
        return {n: lines(n) for n in ("SharpMordellConjecture", "UniformMordellCount", "UniformMordellCountSharp",
                                      "EffectiveFaltingsCosets", "FueterPolyaConjecture", "AbcInequalityRelative",
                                      "AbcInequalityFields", "AbcInequalityRationals", "HeightConjecture",
                                      "BombieriLangHeights", "BogomolovMiyaokaYau")}


def stage_archive():
    L = archive_lines()
    smc = L["SharpMordellConjecture"]

    def at(name, lo, hi=None):
        return "\n".join(L[name][lo - 1:(hi or lo)])

    check(smc[11] == "def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b", "L12 jump")
    check("jump^[n] fun b => ack (4 * b + 21) (b + 5)" in smc[71], "L72 nestedBound")
    df = at("SharpMordellConjecture", 592, 594)
    da = at("SharpMordellConjecture", 676, 678)
    check(df.startswith("def DivisorForms") and da.startswith("def DivisorAckermannBounds"), "L592/L676 headers")
    j0, j1 = map(int, re.findall(r"nestedBound (\d+) s \+ 4 \* s", df))
    a0, a1 = map(int, re.findall(r"ack (\d+) \(s \+ 5\) \+ 4 \* s", da))
    check((a0, a1, j0, j1) == (16, 19, 24, 23), "the four divisor-form literals")
    recv = "DivisorFormsAt 0 n s (1 / (s + 1))"
    check(df.count(recv) == 1 and da.count(recv) == 1 and df.count("DivisorFormsAt g n s (1 / (s + 1))") == 1
          and da.count("DivisorFormsAt g n s (1 / (s + 1))") == 1, "same receiver, only the bound differs")
    check(at("SharpMordellConjecture", 373).strip().endswith("+ b * Real.log |(discr F : ℝ)| + B"), "bound adds B")
    check(at("SharpMordellConjecture", 441).strip().endswith("≤ h"), "CanonicalLe is an upper bound in h")
    check("CanonicalLe σ.x (σ.p ⁻¹' P.Δ) m (m * finrank F E * bound S (1 + ε) (1 + ε) B)"
          in at("SharpMordellConjecture", 583), "DivisorFormsAt scales bound by m [E:F]")
    check("DiscMordell fun s => ack 19 (s + 5)" in at("SharpMordellConjecture", 768), "W15R-01 intercept ack 19")
    check("ack 16 (s + 5)" in at("SharpMordellConjecture", 668) and "ack 19 (s + 5)" in at("SharpMordellConjecture", 669),
          "HeightAckermannBounds levels")
    check("jump^[16] fun b => ack (4 * b + 21) (b + 5)" in at("UniformMordellCount", 19), "J^[16] count")
    check("def PointHeightDiagonal" in at("SharpMordellConjecture", 74) and "(nestedBound 22)" in at("SharpMordellConjecture", 74)
          and "(nestedBound 22 s)" in at("SharpMordellConjecture", 75), "point-height depth 22")
    check("def PairHeightDiagonal" in at("SharpMordellConjecture", 203)
          and at("SharpMordellConjecture", 203).count("(nestedBound 23)") == 2, "pair depth 23")
    check("ack 18 (g + 5)" in at("UniformMordellCountSharp", 47) and "ack 11 (b + 5)" in at("UniformMordellCountSharp", 108),
          "fixed levels 18 and 11")
    efc, fpc = L["EffectiveFaltingsCosets"][321:355], L["FueterPolyaConjecture"][47:81]
    check(efc == fpc and sum(x.startswith("def ") for x in efc) == 9, "copied constant chain")
    chain_sha = sha_bytes(("\n".join(efc) + "\n").encode())
    check("let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)" in "\n".join(efc), "comparisonConstant H")
    rel = at("AbcInequalityRelative", 25, 36)
    check("def RelativeAt (r n C E : ℕ)" in rel and "C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)"
          in rel, "RelativeAt base-field term")
    check("RelativeAt r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))"
          in rel, "C = T2(H) passed before E = T1(H)")
    fld = at("AbcInequalityFields", 57, 68)
    check("2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))" in fld
          and "2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2)" in fld, "all-degree T3(Q^(d+1)) and fixed T2(Q^2)")
    check("tower 3 (12 * n + 90)" in at("AbcInequalityRationals", 40), "rational abc constant")
    check("∃ u ∈ Subfield.closure (A : Set F⸨X⸩)" in at("SharpMordellConjecture", 92), "IsIntegralForm witness domain")
    check("∃ c ∈ W, ∃ u : K, ω = c • power k m (u⁻¹ • D k K u)" in at("SharpMordellConjecture", 414), "IsLogarithmic")
    check("∀ l, O.valuation (u l) = 1" in at("BombieriLangHeights", 159), "IsDivisorialForm unit proviso")
    check("(∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R)" in at("HeightConjecture", 154), "RegularOn uses f in O")
    check("smoothMultipliers L' (𝓞 L') (m.formIn L' K')" in "\n".join(L["HeightConjecture"]) and
          "isTranscendenceBasis : IsTranscendenceBasis L fun j => (coord j : K)" in at("HeightConjecture", 22),
          "smoothMultipliers is applied to top forms")
    check("2 * g - 2 - (g - 1) ^ 2 / (3 * s)" in at("BogomolovMiyaokaYau", 245), "rho")
    return {"fixed_gap": a1 - a0, "jump_change": j1 - j0, "staged_depths": [22, 23, j1, j0], "chain_lines": 34, "chain_defs": 9,
            "chain_sha256_joined_nl": chain_sha[:16], "a6535df0_reproduced": chain_sha.startswith("a6535df0")}


# ---------------------------------------------------------------- W15R-01
t = sp.Symbol("t")


def n_distinct(g):
    g = sp.Poly(g, t)
    return sp.degree(sp.quo(g, sp.gcd(g, g.diff(t))))


def line_row(f):
    """(deg f, #S, H_root, C_log, deg R_away) for a polynomial f : P^1 -> P^1, D = {0, 1, oo}, d = 1."""
    s_b = n_distinct(f) + n_distinct(f - 1) + 1
    r_away = 0
    for fac, e in sp.factor_list(sp.diff(f, t))[1]:
        if sp.rem(f, fac, t) != 0 and sp.rem(f - 1, fac, t) != 0:
            r_away += e * sp.degree(fac, t)
    return sp.degree(f, t), s_b, sp.degree(f, t), -2 + s_b, r_away


def stage_w01():
    rows = {"t^3": t**3, "t^3+t": t**3 + t, "(t^2+2)^3": (t**2 + 2)**3}
    table = {k: line_row(f) for k, f in rows.items()}
    check(table == {"t^3": (3, 5, 3, 3, 0), "t^3+t": (3, 7, 3, 5, 2), "(t^2+2)^3": (6, 9, 6, 7, 1)}, f"table {table}")
    for row in table.values():
        check(row[2] == row[3] - row[4], "H_root = C_log - deg R_away")
    for n in range(1, 9):
        check(line_row(t**n)[2:] == (n, n, 0), f"t^{n} is Belyi with H = C_log")
    for q, r0 in ((t**2, 0), (t**2 + 2, 1)):
        lhs = -2 + n_distinct(q) + n_distinct(q - 1) + 1
        check(lhs == sp.degree(q, t) * (-2 + 3) + r0 == sp.degree(q, t) + line_row(q)[4], "base change")
    abc = []
    for a, b in ((1, 8), (5, 27), (1, 2), (3, 125), (1, 48), (1, 4374), (2, 6436341)):
        c = a + b
        check(sp.gcd(a, b) == 1, "coprime")
        vec = [c * (yi - yj) for yi in (0, 1, Fr(a, c)) for yj in (0, 1, Fr(a, c))]
        g = 0
        for z in vec:
            g = sp.gcd(g, int(z))
        check(g == 1 and max(abs(int(z)) for z in vec) == c, "diffHeight(0,1,a/c) = log c")
        abc.append([a, b, c, int(sp.prod(sp.primefactors(a * b * c)))])
    z, g2, g3 = sp.symbols("z g2 g3")
    wp = z**-2 + g2 * z**2 / 20 + g3 * z**4 / 28
    dwp = sp.diff(wp, z)
    resid = sp.expand(dwp**2 - (4 * wp**3 - g2 * wp - g3))
    low = [resid.coeff(z, k) for k in range(-6, 1)]
    check(all(c == 0 for c in low), "Weierstrass X ~ u^-2, Y ~ -2u^-3 ballast")
    h = sp.Symbol("h")
    check(sp.expand(-(2 - 2 * h) - (2 * h - 2)) == 0, "diagonal equality sign")
    return {"line_table": {k: list(map(int, v)) for k, v in table.items()}, "abc_triples": abc,
            "base_change_examples": 2, "tn_falsifier_n": "1..8"}


# ---------------------------------------------------------------- W15R-02
q, u, v, B, T = sp.symbols("q u v B T")
C_TU = (1 + u)**2 * t**3 + (1 + 2 * u) * t**2 - 2 * t - 2
PRINTED = {
    0: ("3*q*u**9 + (6*q+1)*u**8 + (3*q+2)*u**7 + (2*q+1)*u**6 + (q+2)*u**5 + u**4 - 2*u**2 - 2",
        "q*u**7 + (2*q+3)*u**6 + (q+6)*u**5 + 3*u**4 + 4*u**3 + 2*u**2 - 2"),
    256: ("q**2*u**12 + (2*q**2+6*q)*u**11 + (q**2+12*q+1)*u**10 + (6*q+2)*u**9 + (6*q+1)*u**8 + (3*q+2)*u**7"
          " + u**6 - 2*q*u**5 - 2*u**4 - 2*u**2 - 256",
          "4*q*u**9 + (8*q+4)*u**8 + (4*q+8)*u**7 + (2*q+4)*u**6 + (q+6)*u**5 + 3*u**4 - 4*u**2 - 2"),
}


def weier(a1, a2, a3, a4, a6):
    b2, b4, b6 = a1**2 + 4 * a2, 2 * a4 + a1 * a3, a3**2 + 4 * a6
    b8 = a1**2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3**2 - a4**2
    c4 = b2**2 - 24 * b4
    disc = -b2**2 * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6
    return dict(b2=b2, b6=b6, b8=b8, c4=c4, disc=disc, j=Fr(c4**3, disc))


def vp(n, p):
    n, k = abs(int(n)), 0
    if n == 0:
        return 10**9
    while n % p == 0:
        n, k = n // p, k + 1
    return k


def vpq(x, p):
    x = Fr(x)
    return vp(x.numerator, p) - vp(x.denominator, p)


def tate_type(a2, a4, a6, p):
    w = weier(0, a2, 0, a4, a6)
    check(a4 % p == 0 and a6 % p == 0 and w["b2"] % p == 0, "additive with singular point at (0,0)")
    if a6 % p**2:
        return "II", 1, w
    if w["b8"] % p**3:
        return "III", 2, w
    if w["b6"] % p**3:
        return "IV", 3, w
    return "deeper", None, w


def reduce_pair(G):
    expr = sp.Poly(sp.expand(G.subs(t, u**2 + v)), v)
    A = Bp = 0
    for (k,), c in expr.terms():
        red = (q * u**5)**(k // 2) * c
        A, Bp = (A + red, Bp) if k % 2 == 0 else (A, Bp + red)
    return sp.expand(A), sp.expand(Bp)


def newton(P, p=2):
    """Lower Newton polygon of P(u) over Q_p(q) with the Gauss valuation: (vertices, {i: (min v, coeff)})."""
    pts = {}
    for (i,), c in sp.Poly(P, u).terms():
        cq = sp.Poly(c, q)
        pts[i] = (min(vp(a, p) for a in cq.coeffs()), c)
    hull = []
    for i in sorted(pts):
        pt = (i, Fr(pts[i][0]))
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (pt[0] - x1) >= (pt[1] - y1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pt)
    return [(int(x), int(y)) for x, y in hull], pts


def residual(pts, start, end, p=2):
    (i0, v0), (i1, v1) = start, end
    slope = Fr(v1 - v0, i1 - i0)
    step = slope.denominator
    out = []
    for i in range(i0, i1 + 1, step):
        val = v0 + slope * (i - i0)
        if i in pts and pts[i][0] == val:
            cq = sp.Poly(sp.expand(pts[i][1] / p**int(val)), q)
            out.append(sp.Poly([int(a) % p for a in cq.all_coeffs()], q).as_expr())
        else:
            out.append(0)
    return out


def unique_min(vals):
    m = min(vals)
    check(sum(1 for x in vals if x == m) == 1, f"no unique minimum in {vals}")
    return m


def branch_chain(Bval=256, wu=Fr(1, 4)):
    """Exact valuations on the slope -1/4 branch, w(2) = 1, q a Gauss unit, B = Bval."""
    wB = Fr(vp(Bval, 2))
    w = {"u": wu, "q": Fr(0)}
    w["v"] = (w["q"] + 5 * w["u"]) / 2                       # v^2 = q u^5
    w["t"] = unique_min([2 * w["u"], w["v"]])                 # t = u^2 + v
    w["1+t"] = unique_min([Fr(0), w["t"]])
    rel = [wB - w["t"], 2 * w["u"] + 3 * w["t"], 1 + w["u"] + 2 * w["t"] + w["1+t"]]
    w["t2-2"] = unique_min(rel) - w["1+t"]                    # (1+t)(t^2-2) = B/t - u^2t^3 - 2ut^2(1+t)
    check(w["t2-2"] == 2, f"chart identity needs w(t^2-2) = 2, got {w['t2-2']}")
    w["N"] = unique_min([2 * w["t2-2"], 3 + w["t"] + w["1+t"], w["v"] + 3 * w["t"]])
    w["Bterm"] = unique_min([2 + w["t"], Fr(0)]) + wB - 3 * w["t"] - w["1+t"]
    w["Du"] = unique_min([w["N"] - 2 * w["t"] - w["1+t"], w["Bterm"]])
    w["Dt"] = 1 + w["t"] + unique_min([Fr(0), w["t"]])          # Dt = 2t(1 + (1+u)t)
    w["Dv"] = unique_min([w["Dt"], 1 + w["u"] + w["Du"]])       # Dv = Dt - 2u Du
    rates = {"Du/u": w["Du"] - w["u"], "Dv/v": w["Dv"] - w["v"]}
    rates["Dq/q"] = unique_min([1 + rates["Dv/v"], rates["Du/u"]])  # Dq/q = 2 Dv/v - 5 Du/u
    basis = sorted(((a * w["u"] + b * w["v"]) % 1) for a in range(4) for b in range(2))
    check(len(set(basis)) == 8, "valuation basis")
    return w, rates, basis


def stage_w02(printed=PRINTED, Bchain=256):
    f = {}
    data = {"E2": (3, 2, 256), "E4": (3, 2, 4)}
    for name, (a2, a4, a6) in data.items():
        typ, comps, w = tate_type(a2, a4, a6, 2)
        d = vp(w["disc"], 2)
        f[name] = [typ, d, d + 1 - comps, d - 1 - comps]
        check(f[name] == ["III", 6, 5, 3], f"{name} Tate data {f[name]}")
    e2 = weier(0, 0, 0, -1, 256)
    e4 = weier(0, 0, 0, -1, 4)
    check(e2["c4"] == 48 and e2["disc"] == -28311488 == -2**6 * 442367 and e2["j"] == Fr(-1728, 442367), "E2 invariants")
    check(weier(0, 3, 0, 2, 256)["b8"] == 3068 and weier(0, 3, 0, 2, 4)["b8"] == 44 and e4["disc"] == -6848 == -2**6 * 107
          and e4["j"] == Fr(-1728, 107), "b8, Delta(E4) and j(E4)")
    check(vpq(e2["j"] - 1728, 2) == 20 and vpq(e4["j"] - 1728, 2) == 8, "dyadic distance to j = 1728")
    typ, comps, w3 = tate_type(0, 27, 18, 3)
    e3 = weier(0, 0, 0, 27, 18)
    check((typ, vp(e3["disc"], 3), e3["c4"], e3["disc"], e3["j"]) == ("IV", 7, -1296, -1399680, Fr(7776, 5)), "E3")
    check(w3["b6"] == 72 and w3["b8"] == -729 and Fr(7 + 3, 12) == Fr(5, 6), "E3 = Fable N1 (d + Sw)/12")
    # identities of the (t, u, v) chart
    x, y, Y = 1 + t, t + (1 + u) * t**2, sp.Symbol("Y")
    check(sp.expand(y**2 - (x**3 - x + B) - (t * C_TU - B)) == 0, "chart equation t C = B")
    check(sp.expand((1 + t) * (t**2 - 2 + 2 * u * t**2) + u**2 * t**3 - C_TU) == 0, "(5.1) rewritten")
    check(sp.expand(u**2 * t**3 + 4 * (1 + t)**2 - ((t**2 - 2)**2 + 8 * t * (1 + t) - (t - u**2) * t**3)) == 0, "(5.3)")
    uu = (Y - t - t**2) / t**2
    Du = (sp.diff(uu, t) * 2 * Y + sp.diff(uu, Y) * (3 * x**2 - 1)).subs(Y, y)
    R = sp.expand(t * C_TU - B)
    for label, formula in (("(5.2)", -4 * (1 + t) / t**2 - u**2 * t / (1 + t) - (4 * t + 3) * B / (t**3 * (1 + t))),
                           ("general", -(4 * B + t * (6 + 4 * t - t**2 - 2 * u * t**2)) / t**3)):
        num = sp.numer(sp.together(Du - formula))
        check(sp.prem(sp.expand(num), R, u) == 0, f"Du formula {label} vanishes modulo t C - B")
    out = {}
    for Bv, G, hull_exp in ((0, C_TU, [(0, 2), (8, 0), (19, 0)]), (256, t * C_TU - 256, [(0, 16), (4, 2), (12, 0), (24, 0)])):
        A, Bp = reduce_pair(G)
        pa, pb = (sp.expand(sp.sympify(s)) for s in printed[Bv])
        check(sp.expand(A - pa) == 0 and sp.expand(Bp - pb) == 0, f"printed A_{Bv}, B_{Bv} match the recomputation")
        P = sp.expand(A**2 - q * u**5 * Bp**2)
        hull, pts = newton(P)
        check(hull == hull_exp, f"P_{Bv} hull {hull}")
        seg = (hull[0], hull[1]) if Bv == 0 else (hull[1], hull[2])
        res = residual(pts, *seg)
        check(res == [1, 0, 1], f"P_{Bv} residual {res} is T^2 + 1 = (T + 1)^2 over F_2")
        facs = sp.factor_list(P, q, u)[1]
        check(len(facs) == 1 and facs[0][1] == 1, f"P_{Bv} irreducible over Q")
        lead = sp.Poly(P, u).LC()
        spec_q = [q0 for q0 in (3, 5, 7) if lead.subs(q, q0) != 0 and sp.Poly(P.subs(q, q0), u).is_irreducible]
        check(spec_q, f"P_{Bv}: no irreducible specialization (independent irreducibility cross-check)")
        out[f"P{Bv}"] = {"hull": hull, "deg_u": int(sp.degree(P, u)), "irreducible_over_Q": True,
                         "irreducible_at_q": spec_q}
        if Bv == 256:
            check(pts[4][1] == 1028 and sp.expand(pts[12][1] + 7 * (72 * q**2 + 1)) == 0, "[u^4], [u^12]")
    w, rates, basis = branch_chain(Bchain)
    check(rates == {"Du/u": Fr(7, 8), "Dv/v": Fr(7, 8), "Dq/q": Fr(7, 8)} and w["v"] == Fr(5, 8) and w["Du"] == Fr(9, 8),
          f"branch rates {rates}")
    check(w["Bterm"] == Fr(13, 2), "perturbation weight 13/2")
    check(3 * 8 < 4 * 7 and ceil(Fr(7 * 4, 8)) == 4 and ceil(Fr(3 * 4, 4)) == 3, "2^3 w^4 rejected, k_4 = 4")
    first = min(m for m in range(1, 50) if ceil(Fr(7 * m, 8)) != ceil(Fr(3 * m, 4)))
    check(first == 4, "first distinguishing pluridegree")
    for s in [Fr(k, 32) for k in range(0, 48)]:                      # upper-cover rates (5.4), (5.5)
        wv = Fr(1, 2) + s
        wN = unique_min([Fr(4), Fr(7, 2), wv + Fr(3, 2)])
        r_u, r_v = wN - 1 - Fr(1, 4), Fr(3, 2) - wv
        check(r_u == Fr(3, 4) + s and r_v == 1 - s and min(r_u, r_v) <= Fr(7, 8), "rates")
        check((min(r_u, r_v) == Fr(7, 8)) == (s == Fr(1, 8)), "equality only at s = 1/8")
    for a in [Fr(k, 64) for k in range(1, 64) if k != 16]:
        check(min(Fr(1), Fr(1, 2) + 2 * a) - a < Fr(3, 4), "w(u) != 1/4 gives w(Du/u) < 3/4")
    # E_3: x^3 - 27q + 18 = 0 over Q_3(q), y^2 = 27(q + x)
    hull3, _ = newton(sp.expand(u**3 - 27 * q + 18), 3)
    check(hull3 == [(0, 2), (3, 0)], "E3 hull")
    wx, wy = Fr(2, 3), Fr(3, 2)
    wx29 = unique_min([2 * wx, Fr(2)])
    e3r = [wy - wx, 1 + wx29 - wy, 2 * wx + wy - 2]
    check(e3r == [Fr(5, 6)] * 3, "E3 rates")
    check(len({(a * wx + b * wy) % 1 for a in range(3) for b in range(2)}) == 6, "E3 basis")
    # controls: y^2 = x^3 - 2x at 2 and y^2 = x^3 + 1 at 3
    h2, _ = newton(sp.expand(q * u**3 - 3 * u**2 - 2 * q * u + 2), 2)
    h3, _ = newton(sp.expand((q - 1) * u**2 + 3 * u - 3), 3)
    check(h2 == [(0, 1), (2, 0), (3, 0)] and h3 == [(0, 1), (2, 0)], "control hulls")
    ctl = {"x3-2x_p2": [Fr(5, 2) - Fr(5, 4), 2 + Fr(1, 2) + Fr(5, 4) - Fr(5, 2)], "x3+1_p3": [Fr(3, 4) - Fr(1, 2), 1 - Fr(3, 4)]}
    check(ctl == {"x3-2x_p2": [Fr(5, 4)] * 2, "x3+1_p3": [Fr(1, 4)] * 2}, "control rates")
    check(len({Fr(0), Fr(1, 2), Fr(5, 4) % 1, Fr(7, 4) % 1}) == 4 and len({Fr(0), Fr(1, 2), Fr(3, 4), Fr(5, 4) % 1}) == 4,
          "control bases")
    # holdout y^2 = x^3 - x + 4: same Tate data, the 7/8 chart breaks
    try:
        branch_chain(4)
        broke = False
    except CheckError:
        broke = True
    wt = Fr(1, 2)
    check(broke and unique_min([2 - wt, Fr(1, 2) + 3 * wt, 1 + Fr(1, 4) + 2 * wt]) == Fr(3, 2)
          and Fr(2) - 3 * wt < 1, "E4: w(t^2-2) = 3/2 and the B-term of Du has value 1/2 < 1")
    out.update(tate={"E2": f["E2"], "E4": f["E4"], "E3": ["IV", 7, 5, 3]}, v2_j_minus_1728={"E2": 20, "E4": 8},
               branch={k: str(val) for k, val in w.items()}, rates={k: str(val) for k, val in rates.items()},
               basis=[str(b) for b in basis], k4="2^4 accepted, 2^3 rejected", alpha={"E2": "7/8", "E3": "5/6"})
    return out


# ---------------------------------------------------------------- W15R-03
def ack(m, n):
    stack = [m]
    while stack:
        m = stack.pop()
        if m == 0:
            n += 1
        elif n == 0:
            n = 1
            stack.append(m - 1)
        else:
            n -= 1
            stack.extend((m - 1, m))
    return n


def iterate(G, k, b):
    for _ in range(k):
        b = G(b)
    return b


def jump(G, b, r=99):
    return iterate(G, iterate(G, r, b), b)


def stage_w03(r_jump=99):
    for n in range(7):
        check((ack(0, n), ack(1, n), ack(2, n), ack(3, n)) == (n + 1, n + 2, 2 * n + 3, 2**(n + 3) - 3), "ack levels 0..3")
    for m in range(3):
        check(all(n < ack(m, n) < ack(m + 1, n) for n in range(6)), "ack inflationary and increasing in m")
    check(all(ack(0, b + 5) == b + 6 and ack(1, b + 5) == b + 7 for b in range(6)), "H0, H1")
    for c in range(1, 8):
        G = (lambda c: lambda x: x + c)(c)
        for r in (0, 1, 2, 5, 99):
            for b in range(6):
                check(jump(G, b, r) == (1 + c) * b + r * c * c, "J_r(G_c)(b) = (1+c) b + r c^2")
                if r == 99:
                    check(jump(G, b) >= G(b), "jump G >= G")
    j0 = jump(lambda x: x + 6, 0, r_jump)
    check(j0 == 3564 and j0 != ack(1, 5) == 7, f"J_99(H0)(0) = {j0}")
    mpmath.mp.dps = 50
    c16 = mpmath.log(16 / mpmath.sqrt(mpmath.pi))
    s16, slack = mpmath.nstr(c16, 31), mpmath.nstr(4 - c16, 31)
    check(abs(c16 - mpmath.mpf("2.200223779315081150597214810156")) < mpmath.mpf(10)**-30
          and abs(4 - c16 - mpmath.mpf("1.799776220684918849402785189844")) < mpmath.mpf(10)**-30 and c16 < 4, "c16")
    m = sp.Symbol("m", positive=True)
    check(sp.simplify(m / 2 * sp.log(256 / sp.pi) - m * sp.log(16 / sp.sqrt(sp.pi))) == 0, "area estimate")
    TT = sp.Symbol("TT")
    cub = sp.Poly(TT**3 - 2, TT)
    check(sp.discriminant(cub) == -108 and not sp.sqrt(sp.Integer(-108)).is_rational and cub.is_irreducible, "T^3 - 2")
    # Module #90 cross-check at level 4: ack(4, m) = 2^^(m+3) - 3 and 2^^(n+5) >= 12 n + 91
    a40 = ack(4, 0)
    a41 = 2**(a40 + 3) - 3
    check(a40 == 13 == 2**2**2 - 3 and a41 == 65533 == 2**16 - 3, "ack(4, 0..1)")
    check((2**65536).bit_length() > (91).bit_length() and all(2**Y >= Y + 12 for Y in range(5, 200)), "2^^(n+5) >= 12n + 91")
    return {"J99_H0_0": j0, "H1_0": 7, "c16": s16[:20], "four_minus_c16": slack[:20], "T3_minus_2_disc": -108,
            "level4_cross_check": "ack(4,n+5) > tower 3 (12n+90) for all n >= 0",
            "domination_cited": "nestedBound k s >= ack(4s+21, s+5) > ack(19, s+5) > ack(16, s+5) (Lean, RemainingArchive)"}


# ---------------------------------------------------------------- W15R-04
def comparison(b, n, k, extra=0):
    E = 100 * (b + 1) * k * (10**4 * b**2 * (2 * b)**b * k + 1)
    Ab = 4 * n * (5 + (b + 2) * E + 2 * b)
    H = (3**(25 + b) * E**(b + 2))**(8 * n**2 + extra)
    Y = 7 * n * H * b * E**3 * Ab**2
    return E, Ab, H, Y, 100 * b * n * E**3 * Ab * Y**(2 * b) + 100


def stage_w04(extra=0):
    facts = {}
    for (r, n), fac, bits in (((1, 0), {2: 241, 3: 80}, 736), ((4, 3), {2: 320, 3: 160, 5: 81, 7: 80}, 1973)):
        F = sp.factorial(r + 3)
        Q = F**80 * (n + 2)
        check(sp.factorint(Q) == fac and int(Q**2).bit_length() == bits, f"Q_{r},{n}")
        check(Q**(r + 1) == F**(80 * (r + 1)) * (n + 2)**(r + 1), "A = Q^(d+1)")
        facts[f"H_{r}_{n}_bits"] = bits
    for r in range(6):
        F = sp.factorial(r + 3)
        for n in range(6):
            check((F**40 * (n + 2)) * (F**120 * (n + 2)) == (F**80 * (n + 2))**2 and F**40 != F**120, "40 + 120")
    for r in range(8):
        check(sp.ff(r + 3, 3) == (r + 1) * (r + 2) * (r + 3) and sp.factorial(r) * sp.ff(r + 3, 3) == sp.factorial(r + 3),
              "Model L: |Inj(D, P)| = (r+1)(r+2)(r+3) and r! [G_r : S_r] = (r+3)!")
    C, E, d = sp.symbols("C E d", positive=True)
    base = C * (sp.log(4) / 2 + (1 + sp.log(2))**E)
    check(sp.simplify(sp.diff(base, E) - C * (1 + sp.log(2))**E * sp.log(1 + sp.log(2))) == 0
          and (1 + sp.log(2)) > 1, "E visible over Q(i)")
    check(C * (0 + (1 + sp.log(1))**E) == C, "Q-receiver keeps only C")
    bl = {}
    for x in (1, 2, 3):
        e, a, h, y, D = comparison(x * x, x, x, extra)
        check(h > 2**(8 * x * x) and y >= h and D > 2**(16 * x**4) > 2**x, f"lower bounds at x = {x}")
        check(e < 2**(34 * x**3) and a < 2**(43 * x**3) and h < 2**(1232 * x**7) and y < 2**(1426 * x**7)
              and D - 100 < 2**(3007 * x**9) and D < 2**(3008 * x**9), f"upper chain at x = {x}")
        bl[x] = D.bit_length()
    check(bl[1] == 2050 and bl[2] == 75519, f"bit lengths {bl}")
    check(300003 < 2**19 and 4096 * 20**9 < 2**57, "constants")
    check(all(58 + 36 * qq < qq * qq for qq in range(39, 400)) and 39 * 39 - 36 * 39 - 58 > 0, "58 + 36q < q^2 for q > 38")
    check(all(2**2**(a + 1) == (2**2**a)**2 for a in range(5)) and all((2**2**b)**8 == 2**2**(b + 3) for b in range(4)),
          "T2(a+1) = T2(a)^2 and T2(B)^8 = T2(B+3)")
    M = sp.Symbol("M", positive=True)
    check(sp.expand(M**4 - (M**3 + M**2 + M)).subs(M, 2) > 0 and sp.Poly(M**4 - M**3 - M**2 - M - 1, M).count_roots(2, sp.oo) == 0,
          "L < M((M+1)M+1) < M^4 for M >= 2")
    facts.update(D_bits={str(k): val for k, val in bl.items()}, sandwich="T6(v+4) < constantZero(k) < T6(v+5) (W10-05)")
    return facts


# ---------------------------------------------------------------- W15R-05
def tensor_square_solutions(off=0):
    a, b, c = sp.symbols("a b c")
    return sp.solve([c * a**2 - 1, c * a * b - off, c * b**2 - 1], [a, b, c], dict=True)


def vt(expr):
    """t-adic valuation of a nonzero rational function of t."""
    num, den = sp.fraction(sp.factor(expr))
    def ordp(p):
        p, k = sp.Poly(p, t), 0
        while p.eval(0) == 0:
            p, k = sp.quo(p, sp.Poly(t, t)), k + 1
        return k
    return ordp(num) - ordp(den)


def unit_witness(f, force_identity=False):
    return f if (force_identity or f.subs(t, 0) != 0) else 1 + f


def stage_w05(off=0, force_identity=False):
    check(tensor_square_solutions(off) == [], "alpha^2 + beta^2 is not c (d log u)^2")
    check(vt(1 / t) == -1, "1/t is not in Q[t]_(t)")
    samples = [t, t**2 + 3 * t, (t + 2) / (t - 5), t / (1 + t**2), (t**3 - 7) / (2 + t), 5 + 0 * t, (t**2 + t) / (3 - t)]
    for f in samples:
        check(vt(f) >= 0, "f in O")
        uw = unit_witness(f, force_identity)
        check(vt(uw) == 0, f"unit witness for {f}")
        check(sp.simplify(sp.diff(uw, t) - sp.diff(f, t)) == 0, "same differential")
        if sp.diff(f, t) != 0:
            check(vt(sp.diff(f, t)) >= 0, "f' in O, so df in O dt")
            check(vt(uw / (t * sp.diff(uw, t))) <= -1, "dt/t = c du/u with u a unit forces c outside O")
    terms = [(2, t**2 + 3 * t), (t, (t + 2) / (t - 5)), (1 + t, t / (1 + t**2))]
    dvals = [vt(sp.diff(f, t)) for _, f in terms]
    jstar = dvals.index(min(dvals))
    total = sum(a * sp.diff(f, t) for a, f in terms)
    check(vt(total / sp.diff(terms[jstar][1], t)) >= 0, "a finite ordinary sum lies in one cone O d f_j*")
    check(vt(1 + t) == 0 and sp.simplify((1 + t) * sp.diff(sp.log(1 + t), t) - 1) == 0, "dt = (1+t) dlog(1+t)")
    X, Yv = sp.symbols("X Y", nonzero=True)
    j1 = sp.Matrix([[1 / X, 0], [0, 1 / Yv]]).det()
    j2 = sp.Matrix([[1 / X, 0], [0, 1 / (1 + Yv)]]).det()
    check(sp.simplify(j1 - 1 / (X * Yv)) == 0 and sp.simplify(j2 - 1 / (X * (1 + Yv))) == 0, "log Jacobians")
    g, s, uu = sp.symbols("g s uu", positive=True)
    Phi = 2 * g - 2 - 2 * (g - 1) * uu + 3 * s * uu**2
    ustar = sp.solve(sp.diff(Phi, uu), uu)[0]
    check(sp.simplify(ustar - (g - 1) / (3 * s)) == 0 and sp.simplify(Phi.subs(uu, ustar) - (2 * g - 2 - (g - 1)**2 / (3 * s))) == 0
          and sp.simplify(Phi.subs(uu, 1) - 3 * s) == 0, "rho envelope")
    rho = lambda gg, ss: 3 * ss if 3 * ss <= gg - 1 else 2 * gg - 2 - Fr((gg - 1)**2) / (3 * ss)
    check(rho(2, Fr(1, 2)) == Fr(4, 3) and Phi.subs({g: 2, s: sp.Rational(1, 2), uu: sp.Rational(2, 3)}) == sp.Rational(4, 3), "rho_2(1/2)")
    check((ceil(Fr(5 * 4, 4)), Fr(3 * 4, 4)) == (5, 3) and 3 < ceil(Fr(7 * 4, 8)) and 3 >= Fr(4, 2), "8 w^4 thresholds")
    return {"tensor_square": "no (c, a, b)", "dt_over_t": "log accepts, ordinary rejects, unit cone rejects",
            "unit_witness_samples": len(samples), "rho_2_half": "4/3", "8w4": "(5, 3), 3 < 4, 3 >= 2"}


# ---------------------------------------------------------------- atlas
def spec(sid, **kw):
    base = {"id": sid, "claim_type": "exploration", "scope": "unconditional", "prime_additive": "none",
            "jet_symbol": "m", "gain_expr": None, "cost_expr": None, "certified_symbols": {}, "invariants": None,
            "wild_slopes": None, "trap_gains": None, "offset_11a1_X1583": None, "assumed_lower_bounds": []}
    base.update(kw)
    return base


ATLAS_SPECS = [
    (spec("w15r01-line-defect-conditional", claim_type="positivity", scope="conditional", gain_expr="m*(n+R)",
          cost_expr="m*n", assumed_lower_bounds=["R >= 0"]), "NOT_YET_REFUTED", []),
    (spec("w15r01-line-defect-unconditional", claim_type="positivity", gain_expr="m*(n+R)", cost_expr="m*n"),
     "CONDITIONAL_ON_LOWER_BOUND", ["UNPROVED_LOWER_BOUND_SMUGGLED"]),
    (spec("w15r01-adelic-psi-sign-linear", claim_type="positivity", prime_additive="valuation_linear",
          gain_expr="m*(1+e)*N", cost_expr="m*hpsi"), "KILLED", ["CONSERVATION_COLLAPSE"]),
    (spec("w15r01-adelic-psi-sign-nonlinear", claim_type="positivity", prime_additive="nonlinear",
          gain_expr="m*(1+e)*N", cost_expr="m*hpsi"), "CONDITIONAL_ON_LOWER_BOUND", ["UNPROVED_LOWER_BOUND_SMUGGLED"]),
    (spec("w15r05-unit-ball-readouts", wild_slopes={"x3-2x_p2": "5/4", "x3-x_p2": "7/8"}, trap_gains={"8w4_Q": "0"}),
     "NOT_YET_REFUTED", []),
    (spec("w15r02-dyadic-triadic-controls", wild_slopes={"x3-x_p2": "7/8", "x3-2x_p2": "5/4", "x3+1_p3": "1/4"}),
     "NOT_YET_REFUTED", []),
]


def run_screens(specs):
    with tempfile.TemporaryDirectory() as tmp:
        procs = []
        for i, (sp_, _, _) in enumerate(specs):
            path = Path(tmp) / f"candidate_{i}.json"
            path.write_text(json.dumps(sp_, sort_keys=True), encoding="utf-8")
            procs.append(subprocess.Popen(ATLAS_CMD + [str(path)], cwd=REPO, stdout=subprocess.PIPE,
                                          stderr=subprocess.PIPE, text=True))
        results = []
        for p in procs:
            out, err = p.communicate(timeout=12)
            last = [ln for ln in out.splitlines() if ln.startswith("{")]
            check(last, f"atlas produced no JSON (rc {p.returncode}): {err[-200:]}")
            res = json.loads(last[-1])
            res["exit"] = p.returncode
            results.append(res)
    return results


def stage_atlas(specs=ATLAS_SPECS):
    rows = {}
    for (sp_, verdict, codes), res in zip(specs, run_screens(specs)):
        check(res["verdict"] == verdict and res["codes"] == codes, f"{sp_['id']}: {res['verdict']} {res['codes']}")
        check(res["exit"] == (1 if verdict == "KILLED" else 0), f"{sp_['id']} exit {res['exit']}")
        rows[sp_["id"]] = [res["verdict"], res["codes"], res["exit"]]
    return {"screens": rows, "command": " ".join(ATLAS_CMD) + " <TemporaryDirectory>/candidate_i.json"}


# ---------------------------------------------------------------- privacy
def privacy_patterns():
    s = "/"
    toks = [s + "Us" + "ers" + s, s + "Vol" + "umes" + s, s + "t" + "mp" + s, s + "." + "vol" + s, "sand" + "box:",
            "." + "t3" + s, "t3" + "-context"]
    ids = ["art" + "us", "crab" + "botix", "tinta" + "gel", "mer" + "lin", "gala" + "had", "excal" + "ibur",
           "sar" + "ras", "perci" + "vio", "ly" + "tiq", "tide" + "pool", "mac" + "mini", "gm" + "ail"]
    regs = [re.compile(re.escape(x)) for x in toks] + [re.compile(re.escape(x), re.I) for x in ids]
    regs.append(re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+\.[A-Za-z0-9.-]*[A-Za-z]{2,}"))
    regs.append(re.compile(r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}"))   # any conversation UUID
    return regs


def scan_text(text):
    return [(rx.pattern, m.start()) for rx in privacy_patterns() for m in rx.finditer(text)]


def deliverables():
    files = [SELF.relative_to(REPO).as_posix()]
    if (REPO / REPORT).exists():
        files.append(REPORT)
    for p in sorted((REPO / "wiki" / "inbox").glob(WIKI_GLOB)) + sorted((REPO / "wiki" / "archive_inbox").glob(WIKI_GLOB)):
        files.append(p.relative_to(REPO).as_posix())
    return files


def stage_privacy(paths=None):
    paths = paths or deliverables()
    hits = {}
    for rel in paths:
        found = scan_text((REPO / rel).read_text(encoding="utf-8") if not os.path.isabs(rel) else Path(rel).read_text())
        if found:
            hits[rel] = found[:5]
    check(not hits, f"privacy hits: {hits}")
    return {"scanned": [Path(p).name for p in paths], "hits": 0}


FUNCS = {"custody": stage_custody, "archive": stage_archive, "w01": stage_w01, "w02": stage_w02, "w03": stage_w03,
         "w04": stage_w04, "w05": stage_w05, "atlas": stage_atlas, "privacy": stage_privacy}


# ---------------------------------------------------------------- driver
def inputs_digest():
    h = hashlib.sha256()
    rels = [r for r, _, _ in RESPONSES.values()] + [r for r, _, _ in PROMPTS.values()] + [TAR[0], MANIFEST, ATLAS_CHECKER,
                                                                                          ATLAS_DOC]
    for rel in rels:
        h.update(rel.encode() + b"\0" + sha_file(rel).encode())
    h.update(sha_bytes(SELF.read_bytes()).encode())
    return h.hexdigest()


def _alarm(signum, frame):
    raise TimeoutError("15 s stage guard expired")


def atomic_write(path, obj):
    path = Path(path)
    tmp = path.with_name(path.name + ".partial")
    tmp.write_text(json.dumps(obj, indent=1, sort_keys=True), encoding="utf-8")
    os.replace(tmp, path)


def run(stages, checkpoint=None, resume=False, quiet=False):
    digest = inputs_digest()
    state, mode = {"version": 1, "inputs_sha256": digest, "stages": {}}, "fresh"
    if resume:
        try:
            old = json.loads(Path(checkpoint).read_text(encoding="utf-8"))
            if old.get("inputs_sha256") == digest:
                state, mode = old, "resumed"
            else:
                mode = "fresh (inputs or script changed)"
        except (OSError, ValueError, TypeError):
            mode = "fresh (no usable checkpoint)"
    signal.signal(signal.SIGALRM, _alarm)
    t_all, ok = time.perf_counter(), True
    if not quiet:
        print(f"mode: {mode}; inputs SHA-256 {digest[:16]}")
    for name in stages:
        prev = state["stages"].get(name)
        if mode == "resumed" and prev and prev["status"] == "PASS" and name not in ALWAYS_RERUN:
            if not quiet:
                print(f"skip {name:8} PASS from checkpoint ({prev['seconds']:.2f} s, facts {prev['facts_sha256'][:12]})")
            continue
        t0 = time.perf_counter()
        signal.alarm(15)
        try:
            facts, status, note = FUNCS[name](), "PASS", ""
        except Exception as exc:  # every failure, including an unexpected one, is recorded as a FAIL row
            facts, status, note = {}, "FAIL", f"{type(exc).__name__}: {exc}"
        finally:
            signal.alarm(0)
        dt = time.perf_counter() - t0
        ok &= status == "PASS"
        blob = json.dumps(facts, sort_keys=True, default=str)
        state["stages"][name] = {"status": status, "seconds": round(dt, 3), "facts_sha256": sha_bytes(blob.encode()),
                                 "facts": json.loads(blob), "note": note}
        if checkpoint:
            atomic_write(checkpoint, state)
        if not quiet:
            print(f"{status:4} {name:8} {dt:6.2f} s  facts {sha_bytes(blob.encode())[:12]}  {note}")
            if status == "PASS":
                print("      " + blob[:1500])
    total = time.perf_counter() - t_all
    ok = ok and all(state["stages"].get(n, {}).get("status") == "PASS" for n in stages)
    return ok, total, state


def selftest():
    controls = []

    def expect_fail(label, fn):
        try:
            fn()
            controls.append((label, False))
        except (CheckError, AssertionError):
            controls.append((label, True))

    def expect_pass(label, fn):
        try:
            fn()
            controls.append((label, True))
        except (CheckError, AssertionError) as exc:
            controls.append((f"{label}: {exc}", False))

    bad = dict(RESPONSES)
    rel, size, dig = bad["01"]
    bad["01"] = (rel, size, dig[:-1] + ("0" if dig[-1] != "0" else "1"))
    expect_pass("baseline custody", stage_custody)
    expect_fail("mutated response hash", lambda: stage_custody(bad))
    expect_pass("baseline E2 branch (B = 256)", lambda: branch_chain(256))
    expect_fail("E2 chain with B = 4 (holdout chart)", lambda: branch_chain(4))
    expect_fail("branch at w(u) = 3/16 instead of 1/4", lambda: check(branch_chain(256, Fr(3, 16))[1]["Du/u"] == Fr(7, 8), "slope"))
    expect_fail("Rival B slope 3/4 against the k = 3 test", lambda: check(3 * 8 >= 4 * 7, "2^3 w^4 integral"))
    printed = dict(PRINTED)
    printed[256] = (PRINTED[256][0].replace("- 256", "- 255"), PRINTED[256][1])
    expect_fail("altered printed A_256", lambda: stage_w02(printed=printed))
    expect_fail("altered P_256 coefficient (extra 2u^6)", lambda: check(newton(sp.expand(
        reduce_pair(t * C_TU - 256)[0]**2 - q * u**5 * reduce_pair(t * C_TU - 256)[1]**2 + 2 * u**6))[0]
        == [(0, 16), (4, 2), (12, 0), (24, 0)], "hull"))
    expect_pass("baseline J and ack", stage_w03)
    expect_fail("J with 98 inner iterations", lambda: stage_w03(r_jump=98))
    expect_fail("comparisonConstant exponent 8n^2 + 1", lambda: stage_w04(extra=1))
    expect_pass("baseline W05", stage_w05)
    expect_fail("tensor square (alpha + beta)^2", lambda: stage_w05(off=1))
    expect_fail("non-unit witness u = f", lambda: stage_w05(force_identity=True))
    mutated_specs = [(spec("mutation-x3-x-at-3-4", wild_slopes={"x3-x_p2": "3/4"}), "KILLED", ["WILD_SLOPE_MISMATCH"]),
                     (spec("mutation-8w4-accepted-over-Q", trap_gains={"8w4_Q": "log(2)"}), "KILLED",
                      ["FALSE_POSITIVE_ON_TRAP"])]
    expect_pass("atlas kills both mutated readouts", lambda: stage_atlas(mutated_specs))
    expect_fail("atlas expectation flipped", lambda: stage_atlas([(mutated_specs[0][0], "NOT_YET_REFUTED", [])]))
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "probe.md"
        probe.write_text("clean text\n" + "/" + "Users" + "/someone/file\n", encoding="utf-8")
        expect_fail("privacy scan catches an injected path", lambda: stage_privacy([str(probe)]))
        ck = Path(tmp) / "ckpt.json"
        ok1, _, st1 = run(["w03"], checkpoint=ck, quiet=True)
        ok2, _, st2 = run(["w03"], checkpoint=ck, resume=True, quiet=True)
        same = st2["stages"]["w03"]["facts_sha256"] == st1["stages"]["w03"]["facts_sha256"]
        controls.append(("checkpoint written and resumed", ok1 and ok2 and same and ck.exists()))
        ck.write_text("{not json", encoding="utf-8")
        ok3, _, _ = run(["w03"], checkpoint=ck, resume=True, quiet=True)
        controls.append(("corrupt checkpoint falls back to a fresh run", ok3 and json.loads(ck.read_text())["version"] == 1))
    for label, good in controls:
        print(f"{'ok ' if good else 'BAD'} {label}")
    passed = all(g for _, g in controls)
    print(f"{'PASS' if passed else 'FAIL'}: {sum(g for _, g in controls)}/{len(controls)} self-test controls")
    return passed


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--stage", action="append", choices=STAGES, help="run only this stage (repeatable)")
    ap.add_argument("--checkpoint", help="JSON checkpoint written after every stage")
    ap.add_argument("--resume", action="store_true", help="reuse PASS stages from --checkpoint if inputs are unchanged")
    ap.add_argument("--selftest", action="store_true", help="mutation controls plus checkpoint/resume test")
    args = ap.parse_args(argv)
    if args.resume and not args.checkpoint:
        ap.error("--resume needs --checkpoint")
    t0 = time.perf_counter()
    if args.selftest:
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(15)
        try:
            ok = selftest()
        finally:
            signal.alarm(0)
        print(f"self-test runtime {time.perf_counter() - t0:.2f} s")
        return 0 if ok else 1
    ok, total, state = run(args.stage or STAGES, args.checkpoint, args.resume)
    facts = {k: v["facts_sha256"] for k, v in sorted(state["stages"].items())}
    print(f"facts digest {sha_bytes(json.dumps(facts, sort_keys=True).encode())[:16]}")
    print(f"{'PASS' if ok else 'FAIL'}: {sum(1 for s in state['stages'].values() if s['status'] == 'PASS')}/"
          f"{len(state['stages'])} stages in {total:.2f} s (script {time.perf_counter() - t0:.2f} s after imports)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
