#!/usr/bin/env python3
"""Opus audit of W16-6P1 (GPT-6 Pro: dyadic E_4, E_{2^k} and the wild slope law): exact, resumable verifier.

Stages (each under its own 15 s alarm):
  custody   pinned prompt and response (size, SHA-256), one byte-identical mirror, the TAR seal and its 41 members,
            five context files, the seals quoted by the response, its eight unreachable sandbox-scheme links
  archive   TAR anchors SharpMordellConjecture L88-93 and L99-105, BombieriLangHeights L156-159; 41/41 read-only
            archive files byte-identical to the TAR
  tate      E_B for every B in 4Z_2 and B = 2^k (k = 2..8): Delta, the model (2,2,0,2,B), Tate type III, f, Sw,
            v(j - 1728), 2-torsion, the B = 12 control; Q8 inertia (resolvent cubic of psi_3, SL2(F3) facts,
            exhaustive filtration search) and the Herbrand upper breaks
  chart     (2.1)-(2.5) for symbolic A and a, inverse map, covering family, Hensel roots, (2.4), irreducibility
  lower     the valuation with e = 8 for every B in 4Z_2 (a = 4n with n symbolic, 2-adic Mahler bounds): exact
            values, both residue equations, orthogonal basis, Gauss derivative lemma, 48 random test functions
  upper     the six-region cover as an exact tropical computation on a dense grid with every breakpoint
  controls  y^2 = x^3 + x (alpha 5/6) and y^2 = x^3 - x + B with v(B) = 1 (alpha 1, j symbolic): identities,
            residue towers, orthogonality, covers, Tate data
  graded    generating degrees, presentations, root-stack lattices, membership table, open versus closed endpoints
  formula   Sw/(4p), Sw/12 and every constant-ratio law against all certified dyadic cells
  stratum   (III, v(Delta) = 6) is {A = 3 mod 4, 4 | B}; the shifted chart proves alpha = 7/8 on the whole stratum
            (k, n symbolic); named curves, Carbon's two controls, response-family and Class I/II membership
  atlas     ten candidate specs screened by the literal atlas command inside tempfile.TemporaryDirectory()
  privacy   0-hit scan of the audit deliverables

Usage
  uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w16_6p1_dyadic_e4_check.py
  ... [--stage NAME ...] [--checkpoint FILE.json] [--resume] [--selftest]

--checkpoint writes stage results atomically after every stage; --resume reuses PASS stages only when the
SHA-256 of every pinned input and of this script is unchanged (the privacy stage always reruns).
--selftest runs each mutation control against its baseline (baseline must pass, mutation must be detected)
and exercises checkpoint/resume inside a TemporaryDirectory. Exit 0 only when everything passes.
Reads pinned inputs only; writes nothing except an explicitly requested checkpoint.
"""
import argparse
import hashlib
import itertools
import json
import os
import random
import re
import signal
import subprocess
import sys
import tarfile
import tempfile
import time
from fractions import Fraction as Fr
from math import comb, gcd
from pathlib import Path

import sympy as sp

REPO = Path(__file__).resolve().parents[2]
SELF = Path(__file__).resolve()
W16 = "attacks/wave-16"
OUT = W16 + "/web_ui_outputs"
PROMPT = (W16 + "/web_ui_prompts/prompt_w16_6p1_6pro_dyadic_e4_and_wild_slope_law.md", 8882,
          "201f08c8d01654ac9163516e9a548357435a4e90c3d37b2d781d95238019485d")
RESPONSE = (OUT + "/prompt_w16_6p1_response.md", 19972,
            "dca0f4aaed6200220802bcbb1434da51abccec7a776b423694b1ecff6cdb346c")
TAR = ("attacks/wave-15r/statements_only.tar", 346624, "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8")
RESPONSE_ARCHIVE_SEAL = "bd36e31b5b6f0793a41aa79060b0dd32a6164fd1cc3bf84d2e66ec4557b12ab3"
CONTEXT = {
    "plan": (W16 + "/w16_foundational_attack_plan.md", 14137,
             "228715f2699d5fd98d63b0a1353fe04b53af70c3f86ed926fd97daf2820b3c63"),
    "carbon": (W16 + "/carbon_review_w16_attack_plan.md", 11273,
               "e9dbdb1a169d44c0b089244c807a5f668d46c6998e26b7bc8c912849ccfec91d"),
    "atlas_doc": ("calibration/ATLAS.md", 11814, "03b6856288444486fd55b4ab3cf9b0e7f9b2fb296db3544f4a5336fb3e64810d"),
    "atlas_checker": ("tools/check_calibration_atlas.py", 51120,
                      "069afefe69fb98f26032e35434b07ab61d90016700cc56a5144156e4566fd274"),
    "w15r_audit": ("attacks/wave-15r/opus_audit_w15r_01_05_p0_reset.md", 34162,
                   "15d8be28aefd5547e3cf6c5dc9731ebe0854b8ef799dc03ddeefa2cb11329dbd"),
}
SIBLING = W16 + "/opus_w16_adelic_witness_defect_and_ectrl.md"   # post-pin context, read only for overlap labels
REPORT = W16 + "/opus_audit_w16_6p1_dyadic_e4.md"
WIKI_GLOB = "*_opus-w16-6p1_dyadic-e4-4z2-graded-filtration-audit_*.md"
ATLAS_CHECKER = CONTEXT["atlas_checker"][0]
ATLAS_CMD = ["uv", "run", "--offline", "--with", "sympy", "python3", "-B", ATLAS_CHECKER, "--screen"]
STAGES = ["custody", "archive", "tate", "chart", "lower", "upper", "controls", "graded", "formula", "stratum",
          "atlas", "privacy"]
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


# ---------------------------------------------------------------- 2-adic helpers
def vp(q, p=2):
    """p-adic valuation of a rational (int, Fraction or SymPy Rational); None for 0."""
    q = Fr(int(sp.numer(q)), int(sp.denom(q))) if isinstance(q, sp.Basic) else Fr(q)
    if q == 0:
        return None
    num, den, c = q.numerator, q.denominator, 0
    while num % p == 0:
        num //= p
        c += 1
    while den % p == 0:
        den //= p
        c -= 1
    return c


def v2(q):
    return vp(q, 2)


def v2i(q):
    return 10 ** 9 if q == 0 else v2(q)


def poly_dict(expr, gens):
    """{exponent tuple: Fraction} of a polynomial in gens with rational coefficients."""
    if not gens:
        c = sp.sympify(expr)   # never nsimplify: it may replace a large rational by a nearby simpler one
        check(c.is_Rational, f"non-rational coefficient {c}")
        return {(): Fr(int(c.p), int(c.q))} if c != 0 else {}
    P = sp.Poly(sp.expand(expr), *gens)
    return {m: Fr(int(sp.numer(c)), int(sp.denom(c))) for m, c in P.terms() if c != 0}


def mahler_val(cdict, nvars):
    """(m, exact) for f in Q[x_1..x_r]: m = min v_2 of the Mahler coefficients, so v_2(f(x)) >= m for every
    x in Z_2^r; exact means v_2(f(x)) = m for every x (constant coefficient at m, all others strictly above)."""
    if not cdict:
        return None, True
    if nvars == 0:
        return v2(cdict[()]), True
    degs = [max(mon[i] for mon in cdict) for i in range(nvars)]

    def ev(pt):
        tot = Fr(0)
        for mon, c in cdict.items():
            term = c
            for e, xv in zip(mon, pt):
                term *= xv ** e
            tot += term
        return tot
    grid = {pt: ev(pt) for pt in itertools.product(*[range(d + 1) for d in degs])}
    coeffs = {}
    for idx in grid:
        c = Fr(0)
        for sub in itertools.product(*[range(i + 1) for i in idx]):
            b = 1
            for i, j in zip(idx, sub):
                b *= comb(i, j)
            c += (-1 if (sum(idx) - sum(sub)) % 2 else 1) * b * grid[sub]
        if c != 0:
            coeffs[idx] = c
    if not coeffs:
        return None, True
    vals = {i: v2(c) for i, c in coeffs.items()}
    m = min(vals.values())
    zero = (0,) * nvars
    return m, (vals.get(zero) == m and all(v > m for i, v in vals.items() if i != zero))


def laurent(expr, var, params):
    """{exponent: (m, exact)} of a Laurent polynomial in var with coefficients in Q[params]."""
    groups = {}
    for term in sp.Add.make_args(sp.expand(expr)):
        coeff, rest = term.as_independent(var, as_Add=False)
        e = 0 if rest == 1 else int(rest.as_base_exp()[1])
        check(rest == 1 or rest.as_base_exp()[0] == var, f"not a monomial in {var}: {term}")
        groups[e] = groups.get(e, 0) + coeff
    out = {}
    for e, c in groups.items():
        m, ex = mahler_val(poly_dict(c, params), len(params))
        if m is not None:
            out[e] = (m, ex)
    return out


def gauss(expr, var, wt, params=()):
    """Weighted Gauss valuation nu(var) = wt; returns (value, exact for every parameter value)."""
    terms = laurent(expr, var, params)
    vals = [(m + wt * e, ex) for e, (m, ex) in terms.items()]
    lo = min(v for v, _ in vals)
    return lo, any(ex for v, ex in vals if v == lo)   # distinct monomials never cancel


def zero_terms(expr, var, wt, params=()):
    """Exponents of the value-0 terms; checks every term has value >= 0 and every value-0 term is exact."""
    terms = laurent(expr, var, params)
    check(all(m + wt * e >= 0 for e, (m, _) in terms.items()), f"negative-value term in {expr}")
    at = sorted(e for e, (m, _) in terms.items() if m + wt * e == 0)
    check(all(terms[e][1] for e in at), f"value-0 term not exact in {expr}")
    return at


def umin(*terms):
    """Value of a sum from (value, exact) summands: exact iff a unique exact summand attains the minimum."""
    lo = min(v for v, _ in terms)
    at = [e for v, e in terms if v == lo]
    return lo, (len(at) == 1 and at[0])


def quad_root(L, C):
    """Valuation of a root of X^2 + L X + C from (value, exact) data: exact single-slope case, else lower bound."""
    (vL, _), (vC, exC) = L, C
    if exC and vL > vC / 2:
        return vC / 2, True
    return min(vL, vC / 2), False


def hensel_root(A, B, prec=64):
    """The even root of x^3 + A x + B (A odd) modulo 2^prec."""
    mod, a = 2 ** prec, 0
    for _ in range(12):
        a = (a - (a ** 3 + A * a + B) * pow(3 * a * a + A, -1, mod)) % mod
    check((a ** 3 + A * a + B) % mod == 0 and a % 2 == 0, "Hensel root")
    return a if a < mod // 2 else a - mod


# ---------------------------------------------------------------- Weierstrass helpers
def binv(a):
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4, c6 = b2 * b2 - 24 * b4, -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return {"b2": b2, "b4": b4, "b6": b6, "b8": b8, "c4": c4, "c6": c6, "Delta": disc}


def transform(a, r, s, t):
    """x = x' + r, y = y' + s x' + t (u = 1)."""
    a1, a2, a3, a4, a6 = a
    return (a1 + 2 * s, a2 - s * a1 + 3 * r - s * s, a3 + r * a1 + 2 * t,
            a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t,
            a6 + r * a4 + r * r * a2 + r ** 3 - t * a3 - t * t - r * t * a1)


def tate_p2(a):
    """Steps 1-4 of Tate's algorithm at 2 for an integral model: I0, mult, II, III or deeper."""
    D = binv(a)["Delta"]
    check(D != 0, "singular model")
    if v2(D) == 0:
        return "I0"
    if a[0] % 2:
        return "mult"
    check(a[2] % 2 == 0, "a1 even with a3 odd has good reduction")
    x0 = a[3] % 2
    y0 = (x0 ** 3 + a[1] * x0 ** 2 + a[3] * x0 + a[4]) % 2
    b = transform(a, x0, 0, y0)
    check(b[2] % 2 == 0 and b[3] % 2 == 0 and b[4] % 2 == 0, "singular point moved to the origin")
    if v2i(b[4]) < 2:
        return "II"
    if v2i(binv(b)["b8"]) < 3:
        return "III"
    return "deeper"


def tate_data(a):
    """(type, v(Delta), f, Sw) for types II and III via Ogg's formula."""
    typ, vd = tate_p2(a), v2(binv(a)["Delta"])
    f = vd - {"II": 1, "III": 2}[typ] + 1
    return typ, vd, f, f - 2


def short(A, B):
    return (0, 0, 0, A, B)


# ---------------------------------------------------------------- custody
def stage_custody(response=RESPONSE):
    facts = {}
    for label, (rel, size, digest) in (("prompt", PROMPT), ("response", response)):
        data = (REPO / rel).read_bytes()
        check(len(data) == size, f"{label}: {len(data)} bytes, pinned {size}")
        check(sha_bytes(data) == digest, f"{label}: SHA-256 differs from the pin")
        facts[label] = [size, digest[:16]]
    text = (REPO / response[0]).read_text(encoding="utf-8")
    check(TAR[2] in text and "346,624" in text and "41 regular Lean files" in text, "response quotes the TAR seal")
    check(text.count(RESPONSE_ARCHIVE_SEAL) == 2, "response quotes its own archive seal twice")
    links = text.count("(" + "sand" + "box" + ":")
    check(links == 8, f"{links} sandbox-scheme links")
    mirrors = [p for p in (REPO / OUT).glob("*/response.md") if sha_bytes(p.read_bytes()) == response[2]]
    check(len(mirrors) == 1, f"{len(mirrors)} byte-identical mirror copies")
    data = (REPO / TAR[0]).read_bytes()
    check(len(data) == TAR[1] and sha_bytes(data) == TAR[2], "TAR differs from its pin")
    with tarfile.open(REPO / TAR[0]) as tf:
        regular = [m for m in tf.getmembers() if m.isfile()]
    check(len(regular) == 41, f"TAR has {len(regular)} regular members")
    for key, (rel, size, digest) in sorted(CONTEXT.items()):
        blob = (REPO / rel).read_bytes()
        check(len(blob) == size and sha_bytes(blob) == digest, f"context {key} differs from its pin")
        facts[key] = [size, digest[:16]]
    present = [p.name for p in (REPO / "attacks").rglob("W16-6P1*")]
    facts.update(tar=[TAR[1], TAR[2][:16], 41], mirror="1 byte-identical", sandbox_links=links,
                 response_archive=[RESPONSE_ARCHIVE_SEAL[:16], "absent from the repository" if not present else present])
    return facts


# ---------------------------------------------------------------- archive
def stage_archive():
    with tarfile.open(REPO / TAR[0]) as tf:
        members = {m.name: tf.extractfile(m).read() for m in tf.getmembers() if m.isfile()}
    smc = members["statements_only/SharpMordellConjecture.lean"].decode("utf-8").split("\n")
    blh = members["statements_only/BombieriLangHeights.lean"].decode("utf-8").split("\n")
    check(smc[87].startswith("def IsPluriform (m : ℕ)"), "L88 IsPluriform")
    check(smc[90].startswith("def IsIntegralForm (m : ℕ)"), "L91 IsIntegralForm")
    check("∀ O : ValuationSubring F⸨X⸩" in smc[91] and "∃ u ∈ Subfield.closure (A : Set F⸨X⸩)" in smc[91],
          "L92 valuation-subring quantifier and witness domain")
    check("O.valuation η ≤ O.valuation (LaurentSeries.derivative F u / u) ^ m" in smc[92], "L93 dlog comparison")
    check(smc[98].startswith("def FormsLe [NumberField F] (m : ℕ)"), "L99 FormsLe")
    check("IsIntegralForm m A (θ v) v.1" in smc[101], "L102 IsIntegralForm inside FormsLe")
    check(smc[104].strip().endswith("≤ h"), "L105 height assertion")
    check(smc[106].startswith("def extend"), "L107 extend follows")
    check(blh[155].startswith("def IsDivisorialForm (P : Pair) (m k : ℕ)"), "L156 IsDivisorialForm")
    check("P.logJacobian u ≠ 0" in blh[157] and "∀ l, O.valuation (u l) = 1" in blh[158], "L158-159 Jacobian, units")
    ro = REPO / "statements_only" / "statements_only"
    same = sum((ro / Path(name).name).read_bytes() == data for name, data in members.items())
    check(same == 41, f"{same}/41 read-only archive files byte-identical to the TAR")
    return {"anchors": ["SMC L88-93", "SMC L99-105", "BLH L156-159"], "read_only_identical": "41/41"}


# ---------------------------------------------------------------- tate
def q8_facts(sw=3):
    """SL2(F3), its Q8, the action on P^1(F3), and every lower filtration of Q8 with Swan conductor sw."""
    def mul(P, Q):
        return tuple(tuple(sum(P[i][k] * Q[k][j] for k in range(2)) % 3 for j in range(2)) for i in range(2))
    I2 = ((1, 0), (0, 1))
    sl2 = [((a, b), (c, d)) for a, b, c, d in itertools.product(range(3), repeat=4) if (a * d - b * c) % 3 == 1]
    check(len(sl2) == 24, "SL2(F3) has 24 elements")

    def order(g):
        k, x = 1, g
        while x != I2:
            x, k = mul(x, g), k + 1
        return k
    q8 = [g for g in sl2 if order(g) in (1, 2, 4)]
    neg = ((2, 0), (0, 2))
    check(len(q8) == 8 and [g for g in q8 if order(g) == 2] == [neg], "2-Sylow is Q8 with unique involution -I")
    check(any(mul(g, h) != mul(h, g) for g in q8 for h in q8), "Q8 is non-abelian")
    comm = {mul(mul(g, h), mul(next(x for x in sl2 if mul(x, g) == I2), next(x for x in sl2 if mul(x, h) == I2)))
            for g in sl2 for h in sl2}
    closure = set(comm)
    while True:
        new = {mul(p, q) for p in closure for q in closure} | closure
        if new == closure:
            break
        closure = new
    check(closure == set(q8), "commutator subgroup of SL2(F3) is Q8, so the abelianisation is C3")
    pts = [(1, 0), (0, 1), (1, 1), (1, 2)]

    def line(v):
        for lam in (1, 2):
            w = ((lam * v[0]) % 3, (lam * v[1]) % 3)
            if w in pts:
                return pts.index(w)
    perms = {g: tuple(line((g[0][0] * p[0] + g[0][1] * p[1], g[1][0] * p[0] + g[1][1] * p[1])) for p in pts)
             for g in sl2}

    def parity(pm):
        return sum(1 for i in range(4) for j in range(i + 1, 4) if pm[i] > pm[j]) % 2
    check(all(parity(pm) == 0 for pm in perms.values()) and len(set(perms.values())) == 12, "image A4 in S4")
    v4 = {pm for pm in perms.values() if all(pm[pm[i]] == i for i in range(4))}
    check(len(v4) == 4 and {g for g in sl2 if perms[g] in v4} == set(q8), "preimage of V4 is Q8")
    # every non-trivial subgroup of Q8 contains -I, so a faithful 2-dimensional V has V^H = 0 for H != 1
    subgroups = set()
    for g, h in itertools.product(q8, repeat=2):
        S = {I2, g, h}
        while True:
            new = {mul(p, q) for p in S for q in S} | S
            if new == S:
                break
            S = new
        subgroups.add(frozenset(S))
    check(all(neg in H for H in subgroups if len(H) > 1), "every non-trivial subgroup contains -I")
    normal = sorted((H for H in subgroups if all(frozenset(mul(mul(g, x), next(y for y in q8 if mul(y, g) == I2))
                                                          for x in H) == H for g in q8)), key=len)

    def elem_ab(H, K):  # H/K elementary abelian 2-group
        return all(mul(x, x) in K for x in H) and all(mul(mul(x, y), next(z for z in q8 if mul(z, mul(y, x)) == I2))
                                                       in K for x in H for y in H)
    chains, sols = [], []

    def extend_chain(ch):
        if len(ch[-1]) == 1:
            chains.append(ch)
            return
        for K in normal:
            if K < ch[-1] and elem_ab(ch[-1], K):
                extend_chain(ch + [K])
    extend_chain([frozenset(q8)])
    for ch in chains:
        r = len(ch) - 1
        for breaks in itertools.combinations(range(1, 13), r):
            total, prev = Fr(0), 0
            for j in range(r):
                total += Fr(len(ch[j]) * 2, 8) * (breaks[j] - prev)
                prev = breaks[j]
            if total == sw:
                sols.append(([len(H) for H in ch], breaks))
    check(len(sols) == 1 and sols[0] == ([8, 2, 1], (1, 3)), f"filtrations with Sw = {sw}: {sols}")
    orders, breaks = sols[0]
    phi = lambda u: sum(Fr(orders[0] if i <= breaks[0] else orders[1], 8) for i in range(1, u + 1))
    upper = [phi(b) for b in breaks]
    check(upper == [1, Fr(3, 2)], f"upper breaks {upper}")
    check(2 * upper[-1] == sw, "Sw = dim V * largest upper break, since V^H = 0 for every H != 1")
    return {"normal_subgroup_orders": [len(H) for H in normal], "chains": [[len(H) for H in c] for c in chains],
            "unique_filtration": "G0=G1=Q8, G2=G3=C2, G4=1", "lower_breaks": list(breaks),
            "upper_breaks": [str(u) for u in upper]}


def stage_tate(Bs=(4, 8, 16, 32, 64, 128, 256), sw=3):
    facts = {}
    A, B, X, Y = sp.symbols("A B X Y")
    D = sp.expand(-16 * (4 * A ** 3 + 27 * B ** 2))
    check(sp.expand(D.subs(A, -1) - (64 - 432 * B ** 2)) == 0, "Delta = 64 - 432 B^2")
    j = sp.factor(sp.cancel((-48 * A) ** 3 / D - 1728))
    check(sp.simplify(j.subs(A, -1) - (-46656 * B ** 2 / (27 * B ** 2 - 4))) == 0, "j - 1728 for A = -1")
    m = sp.Symbol("m")   # B = 4m covers 4Z_2
    for name, expr, val in (("Delta", 64 - 432 * (4 * m) ** 2, 6), ("27B^2-4", 27 * (4 * m) ** 2 - 4, 2),
                            ("b8", 12 * 4 * m - 4, 2)):
        check(mahler_val(poly_dict(expr, (m,)), 1) == (val, True), f"v({name}) = {val} on 4Z_2")
    check(transform((0, 0, 0, -1, sp.Symbol("B")), 1, 1, 0) == (2, 2, 0, 2, sp.Symbol("B")), "model (2,2,0,2,B)")
    bi = binv((2, 2, 0, 2, B))
    check(bi["b2"] == 12 and sp.expand(bi["b8"] - (12 * B - 4)) == 0, "b2 = 12, b8 = 12B - 4")
    rows = []
    for Bv in Bs:
        data = tate_data(short(-1, Bv))
        check(data == ("III", 6, 5, 3), f"B = {Bv}: {data}")
        jm = Fr(-46656 * Bv * Bv, 27 * Bv * Bv - 4)
        check(binv((2, 2, 0, 2, Bv))["Delta"] == 64 - 432 * Bv * Bv and v2(12 * Bv - 4) == 2, f"B = {Bv} model")
        check(v2(jm) == 2 * v2(Bv) + 4, f"v(j - 1728) at B = {Bv}")
        a = hensel_root(-1, Bv)
        disc2 = 4 - 3 * a * a
        unit = Fr(disc2, 4)
        cls = "unramified (5 mod 8)" if unit.numerator % 8 == 5 else ("square" if unit.numerator % 8 == 1 else "?")
        check(cls == ("unramified (5 mod 8)" if v2(Bv) == 2 else "square"), f"2-torsion class at B = {Bv}")
        rows.append([Bv, v2(jm), v2(a), cls])
    facts["E_2^k"] = rows
    # 2-torsion: 4 - 3a^2 with a = 4n; unit part 1 - 12 n^2 is 5 mod 8 for n odd and 1 mod 16 for n even
    check(all((1 - 12 * nn * nn) % 8 == 5 for nn in range(1, 64, 2)) and all((1 - 12 * nn * nn) % 16 == 1 for nn in
                                                                              range(0, 64, 2)), "2-torsion classes")
    # B = 12
    inv = binv(short(-1, 12))
    check(inv["Delta"] == -64 * 971 and sp.isprime(971) and Fr(inv["c4"] ** 3, inv["Delta"]) == Fr(-1728, 971),
          "B = 12 invariants")
    check(tate_data(short(-1, 12)) == ("III", 6, 5, 3) and v2(Fr(-46656 * 144, 27 * 144 - 4)) == 8, "B = 12 data")
    js = {Fr(binv(short(-1, Bv))["c4"] ** 3, binv(short(-1, Bv))["Delta"]) for Bv in Bs}
    check(Fr(-1728, 971) not in js and len(js) == len(Bs), "distinct j-invariants")
    facts["B12"] = {"Delta": "-64*971", "j": "-1728/971", "v(j-1728)": 8, "in_family_B_in_4Z2": True,
                    "same_v(j-1728)_as_E4": True}
    # resolvent cubic of psi_3 splits over K(mu_3, Delta^(1/3))
    x1, x2, x3 = sp.Rational(3, 7), sp.Rational(-5, 2), sp.Rational(11, 13)
    roots = [x1, x2, x3, -(x1 + x2 + x3)]
    yv = sp.Symbol("yv")
    pq = sp.Poly(sp.prod([X - r for r in roots]), X).all_coeffs()
    p_, q_, r_ = pq[2], pq[3], pq[4]
    theta = [roots[0] * roots[1] + roots[2] * roots[3], roots[0] * roots[2] + roots[1] * roots[3],
             roots[0] * roots[3] + roots[1] * roots[2]]
    check(sp.expand(sp.prod([yv - th for th in theta]) - (yv ** 3 - p_ * yv ** 2 - 4 * r_ * yv + 4 * p_ * r_ - q_ ** 2))
          == 0, "Ferrari resolvent")
    P_, Q_, R_ = 2 * A, 4 * B, -A ** 2 / 3          # psi_3 / 3 = x^4 + 2A x^2 + 4B x - A^2/3
    res = yv ** 3 - P_ * yv ** 2 - 4 * R_ * yv + 4 * P_ * R_ - Q_ ** 2
    check(sp.expand(res - ((yv - 2 * A / 3) ** 3 + D / 27)) == 0, "resolvent = (y - 2A/3)^3 + Delta/27")
    facts["Q8"] = q8_facts(sw)
    facts["Q8"]["argument"] = ("Phi in SL2(F3); 3 | v(Delta) = 6 so the resolvent splits over K^nr and Phi lies in "
                               "the preimage Q8 of V4; Sw = 3 odd excludes the cyclic subgroups")
    return facts


# ---------------------------------------------------------------- chart
x, y, t, s, z, w, h, H, u = sp.symbols("x y t s z w h H u")
k, n, jj = sp.symbols("k n j")


def on_curve(expr, A, B):
    num, _ = sp.fraction(sp.together(expr))
    rem = sp.rem(sp.Poly(sp.expand(num), y), sp.Poly(y ** 2 - (x ** 3 + A * x + B), y))
    return sp.expand(rem.as_expr()) == 0


def delta(expr, A):
    return sp.diff(expr, x) * 2 * y + sp.diff(expr, y) * (3 * x ** 2 + A)


def chart_exprs(A, a, sign=-1):
    q = x - a
    tt = y / q
    ss = 2 * q + 3 * a - tt ** 2
    mu, c0 = A + 1, 3 * A + 1
    hh = 3 * tt ** 2 + c0                       # h' (= h = 3t^2 - 2 when A = -1)
    rr = tt ** 2 + A - 1                        # r' (= r = t^2 - 2 when A = -1)
    zz = ss - tt ** 2 - 2 * tt + 2              # response's z
    ww = zz - mu                                # shifted w
    kap = -mu ** 2 + 4 * mu - 6 * a * mu + 3 * a ** 2 + 12 * a
    return dict(q=q, t=tt, s=ss, h=hh, r=rr, z=zz, w=ww, mu=mu, c0=c0, kappa=kap, sign=sign)


def stage_chart(dz_sign=-1):
    facts = {}
    A_, a_ = sp.symbols("A a")
    for label, A, a in (("A=-1", -1, a_), ("general A", A_, a_)):
        B = -a ** 3 - A * a
        c = chart_exprs(A, a)
        T, S, Z, W, Hh, R, mu = c["t"], c["s"], c["z"], c["w"], c["h"], c["r"], c["mu"]
        ok = {
            "(2.1)": on_curve(S ** 2 - (T ** 4 - 6 * a * T ** 2 - 4 * A - 3 * a ** 2), A, B),
            "dt=s": on_curve(delta(T, A) - S, A, B),
            "ds": on_curve(delta(S, A) - (2 * T ** 3 - 6 * a * T), A, B),
            "dh=6ts": on_curve(delta(Hh, A) - 6 * T * S, A, B),
            "(2.2)+4(A+1)": on_curve(Z ** 2 + (2 * (T ** 2 - 2) + 4 * T) * Z + (4 * T + 6 * a) * (T ** 2 - 2)
                                     + 3 * a * (a + 4) + 4 * (A + 1), A, B),
            "w-equation": on_curve(W ** 2 + (2 * R + 4 * T) * W + 4 * T * R + (2 * mu + 6 * a) * R + c["kappa"], A, B),
            "dw": on_curve(delta(W, A) - (-2 * Hh - 2 * mu * (T - 2) - 6 * a * T - 2 * (T + 1) * W), A, B),
            "r'=(h'-4)/3": sp.simplify(R - (Hh - 4) / 3) == 0,
            "inverse map": sp.simplify(a + (S + T ** 2 - 3 * a) / 2 - x) == 0 and sp.simplify(
                T * (S + T ** 2 - 3 * a) / 2 - y) == 0,
            "cover z = 2x + a - 2t^2 - 2t + 2": sp.simplify(Z - (2 * x + a - 2 * T ** 2 - 2 * T + 2)) == 0,
        }
        if label == "A=-1":
            ok["(2.3)"] = on_curve(delta(Z, A) - (dz_sign * 2 * Hh - 6 * a * T - 2 * (T + 1) * Z), A, B)
            ok["(2.2)"] = on_curve(Z ** 2 + (2 * R + 4 * T) * Z + (4 * T + 6 * a) * R + 3 * a * (a + 4), A, B)
        bad = [key for key, val in ok.items() if not val]
        check(not bad, f"{label}: identities fail {bad}")
        facts[label] = sorted(ok)
    # (2.4) and the kappa bound
    check(sp.expand(4 * n * (4 * n + 4) - 16 * n * (n + 1)) == 0, "(2.4) identity")
    check(mahler_val(poly_dict(4 * n * (4 * n + 4), (n,)), 1)[0] == 5, "v(a(a+4)) >= 5")
    # Hensel roots for B = 2^k and B = 12
    roots = {}
    for Bv in (4, 8, 16, 32, 64, 128, 256, 12):
        a = hensel_root(-1, Bv)
        check(v2(a) == v2(Bv) and a % 4 == 0 and v2(a * (a + 4)) >= 5, f"Hensel root at B = {Bv}")
        check(v2(Bv) > 2 or Bv % 16 != 4 or v2(a * (a + 4)) == 5, f"v(a(a+4)) = 5 exactly at B = {Bv}")
        roots[Bv] = [v2(a), v2(a * (a + 4))]
    facts["hensel_v(a),v(a(a+4))"] = roots
    # (2.5): A + 4t(z + r) is the left side of (2.2); F = A^2 - 16 t^2 (z + r)^2
    a_s, r_s = sp.symbols("a r")
    calA = z ** 2 + 2 * r_s * z + 6 * a_s * r_s + 3 * a_s * (a_s + 4)
    lhs22 = z ** 2 + (2 * r_s + 4 * t) * z + (4 * t + 6 * a_s) * r_s + 3 * a_s * (a_s + 4)
    check(sp.expand(calA + 4 * t * (z + r_s) - lhs22) == 0, "t = -A(z)/(4(z + r)) on (2.2)")
    check(sp.expand(calA ** 2 - 16 * t ** 2 * (z + r_s) ** 2 - (calA - 4 * t * (z + r_s)) * lhs22) == 0, "(2.5) factor")
    degs = {}
    for av in (0, 4, -4, 8, 12):
        F = sp.expand(81 * (calA.subs({a_s: av, r_s: (h - 4) / 3}) ** 2
                            - sp.Rational(16, 3) * (h + 2) * (z + (h - 4) / 3) ** 2))
        fl = sp.factor_list(F, z, h)[1]
        degs[av] = [sp.Poly(f, z).degree() for f, _ in fl]
        check(degs[av] == [4], f"F irreducible over Q(h) at a = {av}: {degs[av]}")
    facts["F_degrees_over_Q(h)"] = degs
    facts["F_over_Q2(h)"] = "z generates the degree-4 extension (stage lower), so F is its minimal polynomial"
    return facts


# ---------------------------------------------------------------- lower
def norm4(P, Q, S, t2):
    """N_{K(t,s)/K(h)}(P + Q s) with s^2 = S(t) and t^2 = t2(h)."""
    n1 = sp.expand(P ** 2 - Q ** 2 * S)
    n2 = sp.expand(n1 * n1.subs(t, -t))
    out = 0
    for (i,), c in sp.Poly(n2, t).terms():
        check(i % 2 == 0, "norm is even in t")
        out += c * t2 ** (i // 2)
    return sp.expand(out)


def nu4(P, Q, S, t2, wt, params=()):
    val, ex = gauss(norm4(P, Q, S, t2), h, wt, params)
    return val / 4, ex


def shifted_values(A, a, wt, params, unshifted=False):
    """Values at the Gauss point nu(h') = wt of t, s, w (or z), delta w, delta s; h' = 3t^2 + 3A + 1."""
    mu, c0 = A + 1, 3 * A + 1
    S = t ** 4 - 6 * a * t ** 2 - 4 * A - 3 * a ** 2
    t2 = (h - c0) / 3
    Pw = -t ** 2 - 2 * t + 2 - (0 if unshifted else mu)
    hp = 3 * t ** 2 + c0
    dw = (-2 * hp - 2 * mu * (t - 2) - 6 * a * t - 2 * (t + 1) * (-t ** 2 - 2 * t + 2 - mu), -2 * (t + 1))
    out = {}
    for name, (P, Q) in (("t", (t, 0)), ("s", (0, 1)), ("w", (Pw, 1)), ("dw", dw), ("ds", (2 * t ** 3 - 6 * a * t, 0))):
        out[name] = nu4(P, Q, S, t2, wt, params)
    return out


def residue_checks(A, a, wt, params):
    """T^2 = H^{-1} and Z^2 = T at nu(h') = wt, for h' = 3t^2 + 3A + 1, w the shifted (A = -1: response) z."""
    mu, c0 = A + 1, 3 * A + 1
    rp = (h - 4) / 3
    kap = -mu ** 2 + 4 * mu - 6 * a * mu + 3 * a ** 2 + 12 * a
    T2 = sp.Integer(2) ** 16 * ((h - c0) / 3) / h ** 8
    check(zero_terms(T2, h, wt, params) == [-8], "T^2 has the single residue term h^-8, so T^2 = H^-1")
    L0, L1 = 8 * rp / h ** 2, 16 / h ** 2
    check(gauss(L0, h, wt, params)[0] > 0 and gauss(L1, h, wt, params)[0] + Fr(1, 2) > 0, "linear coefficient > 0")
    C0 = 16 * ((2 * mu + 6 * a) * rp + kap) / h ** 4
    check(gauss(C0, h, wt, params)[0] > 0, "t-free constant has positive value")
    check(zero_terms(rp / 4, h, wt, params) == [0], "r/4 has residue 1, so Z^2 = T")
    return {"linear_coeff_value": str(min(gauss(L0, h, wt, params)[0], gauss(L1, h, wt, params)[0] + Fr(1, 2))),
            "C0_value_lower": str(gauss(C0, h, wt, params)[0])}


def stage_lower(wt=Fr(17, 8), a_scale=4, samples=16):
    facts = {}
    A, a = -1, a_scale * n
    vals = shifted_values(A, a, wt, (n,))
    for name, (v, ex) in vals.items():
        check(ex, f"nu({name}) is not constant on B in 4Z_2")
    val = {name: v for name, (v, _) in vals.items()}
    val.update(h=wt, dh=1 + val["t"] + val["s"])
    rates = {"t": val["s"] - val["t"], "h": val["dh"] - val["h"], "z": val["dw"] - val["w"]}
    check(val["t"] == Fr(1, 2) and val["s"] == Fr(3, 2) and val["w"] == Fr(9, 4) and val["dw"] == Fr(25, 8)
          and val["dh"] == 3, f"value table {val}")
    check(rates == {"t": 1, "h": Fr(7, 8), "z": Fr(7, 8)}, f"rates {rates}")
    # (2.2) coefficient table at this valuation: nu(r) = 2, then 2r+4t: 5/2, 4tr: 9/2, 6ar >= 5, 3a(a+4) >= 5
    r_val = gauss((h - 4) / 3, h, wt, (n,))
    check(r_val == (2, True), "nu(r) = 2")
    six_ar = mahler_val(poly_dict(6 * a, (n,)), 1)[0] + 2
    check(umin((1 + 2, True), (Fr(5, 2), True)) == (Fr(5, 2), True) and six_ar >= 5
          and mahler_val(poly_dict(3 * a * (a + 4), (n,)), 1)[0] >= 5, "(2.2) table")
    check(quad_root((Fr(5, 2), True), (Fr(9, 2), True)) == (Fr(9, 4), True), "Newton: nu(z) = 9/4")
    facts["residues"] = residue_checks(A, a, wt, (n,))
    per_b = {}
    for Bv in (4, 8, 16, 32, 64, 128, 256, 12):   # integer 2-adic approximations of the Hensel root
        av = hensel_root(-1, Bv)
        got = {nm: vv for nm, (vv, _) in shifted_values(-1, av, wt, ()).items()}
        residue_checks(-1, av, wt, ())
        check(got == {nm: val[nm] for nm in got}, f"B = {Bv}: {got}")
        per_b[Bv] = [str(got["t"]), str(got["w"]), str(got["dw"] - got["w"])]
    facts["per_B_rows_t_z_rate"] = per_b
    check(2 + val["w"] - 2 * wt == 0 and 8 + val["t"] - 4 * wt == 0, "Z = 4z/h^2 and T = 2^8 t/h^4 have value 0")
    check(Fr(wt).denominator == 8 and gcd(Fr(wt).numerator, 8) == 1, "value group (1/8)Z, so e = 8")
    check(sorted(e % 4 for e in (0, 2, 1, 3)) == [0, 1, 2, 3], "residues 1, Z^2, Z, Z^3 independent over F2(Z^4)")
    # Gauss derivative lemma on K(h): nu(c'(h)) >= nu(c) - nu(h) on random Laurent polynomials
    rng = random.Random(20261211)
    for _ in range(40):
        c = sum(sp.Rational(rng.randint(-40, 40), 3 ** rng.randint(0, 2)) * sp.Integer(2) ** rng.randint(-3, 6) * h ** e
                for e in range(-4, 5))
        if c == 0:
            continue
        check(gauss(sp.diff(c, h), h, wt)[0] >= gauss(c, h, wt)[0] - wt, "Gauss derivative lemma")
    # random test functions f = P(t) + Q(t) s on E_B for B in {0 (n=0), 4-ish (n=1), -12-ish (n=-3)}
    worst, attained = None, 0
    for nv in (0, 1, -3):
        av = a_scale * nv
        S = t ** 4 - 6 * av * t ** 2 + 4 - 3 * av ** 2
        for i in range(samples):
            P = sum(rng.randint(-9, 9) * t ** e for e in range(4))
            Q = sum(rng.randint(-9, 9) * t ** e for e in range(3)) if i % 4 else 0
            if P == 0 and Q == 0:
                continue
            dP = sp.expand(sp.diff(Q, t) * S + Q * (2 * t ** 3 - 6 * av * t))
            dQ = sp.diff(P, t)
            vf = nu4(P, Q, S, (h + 2) / 3, wt)[0]
            vdf = nu4(dP, dQ, S, (h + 2) / 3, wt)[0]
            rate = vdf - vf
            check(rate >= Fr(7, 8), f"random f violates the lower bound: {P} + ({Q}) s at a = {av}: {rate}")
            worst = rate if worst is None else min(worst, rate)
            attained += rate == Fr(7, 8)
    facts.update(values={kk: str(v) for kk, v in val.items()}, rates={kk: str(v) for kk, v in rates.items()},
                 e=8, residue_equations=["T^2 = H^-1", "Z^2 = T"], residue_field="F2(Z), H = Z^-4",
                 random_functions={"count": 3 * samples, "min_rate": str(worst), "rate_7/8_attained": attained})
    return facts


# ---------------------------------------------------------------- upper (tropical cover)
def cover_rates(b, c=None, rho=None, general=False):
    """Usable upper bounds for nu(df/f), f in {t, h', w}, at nu(t) = b, nu(h') = c; rho = nu(r') when c = 2.
    Uses only v(a) >= 2, A odd, v(2 mu + 6a) >= 3 and v(kappa) >= 5 (A = -1: mu = 0, kappa = 3a(a+4))."""
    half = Fr(1, 2)
    if b != half:
        s2 = umin((4 * b, True), (3 + 2 * b, False), (Fr(2), True), (Fr(4), False))
        check(s2[1], "s^2 has a unique dominant term off b = 1/2")
        return {"t": (s2[0] / 2 - b, "exact")}
    check(c >= 1, "nu(h') >= 1 when nu(t) = 1/2")
    if c == 2:
        check(rho is not None and rho >= 2, "c = 2 needs rho = nu(r') >= 2")
        r = (rho, True)
    else:
        r = umin((c, True), (Fr(2), True))
    L = umin((1 + r[0], r[1]), (Fr(5, 2), True))
    C = umin((Fr(5, 2) + r[0], r[1]), (3 + r[0], False), (Fr(5), False))
    wv = quad_root(L, C)
    dterms = [(1 + c, True), (Fr(7, 2), False), (1 + wv[0], wv[1])]
    if general:
        dterms.append((Fr(7, 2), False))
    dw = umin(*dterms)
    s2 = umin((2 * c, True), (2 + c, True), (Fr(3), True), (3 + c, False), (Fr(4), False))
    out = {}
    if s2[1]:
        out["t"] = (s2[0] / 2 - half, "exact")
        out["h"] = (1 + half + s2[0] / 2 - c, "exact")
    if dw[1]:
        out["w"] = (dw[0] - wv[0], "exact" if wv[1] else "upper")
    return out


def cover_grid():
    cs = sorted({Fr(i, 48) for i in range(48, 241)} | {Fr(1), Fr(3, 2), Fr(2), Fr(17, 8), Fr(9, 4), Fr(5, 2)})
    rhos = [Fr(2), Fr(33, 16), Fr(17, 8), Fr(9, 4), Fr(5, 2), Fr(3), Fr(4), Fr(10)]
    bs = [Fr(-1), Fr(0), Fr(1, 4), Fr(1, 3), Fr(15, 32), Fr(17, 32), Fr(5, 8), Fr(3, 4), Fr(1), Fr(2)]
    pts = [(b, None, None) for b in bs]
    for c in cs:
        pts += [(Fr(1, 2), c, rho) for rho in rhos] if c == 2 else [(Fr(1, 2), c, None)]
    return pts


def run_cover(general=False, claim_split=Fr(17, 8), target=Fr(7, 8)):
    worst, argmax, rows = Fr(-100), None, set()
    for b, c, rho in cover_grid():
        rates = cover_rates(b, c, rho, general)
        check(rates, f"no usable cover member at b = {b}, c = {c}")
        best = min(v for v, _ in rates.values())
        check(best <= target, f"cover fails at b = {b}, c = {c}, rho = {rho}: {rates}")
        if best > worst or (best == worst and argmax is None):
            worst, argmax = best, (b, c)
        if b < Fr(1, 2):
            check(rates["t"][0] == b, "row b < 1/2")
            rows.add(1)
        elif b > Fr(1, 2):
            check(rates["t"][0] == 1 - b, "row b > 1/2")
            rows.add(2)
        elif c < 2:
            check(rates["w"] == (c / 2 - Fr(1, 4), "exact"), f"row 1 <= c < 2 at {c}")
            rows.add(3)
        elif c == 2:
            check(rates["w"][0] <= Fr(3, 4), "row c = 2")
            rows.add(4)
        elif c < claim_split:
            check(rates["w"] == (c - Fr(5, 4), "exact") and c - Fr(5, 4) < target, f"row 2 < c < 17/8 at {c}")
            rows.add(5)
        else:
            check(rates["h"] == (3 - c, "exact") and 3 - c <= target, f"row c >= 17/8 at {c}")
            rows.add(6)
    check(rows == {1, 2, 3, 4, 5, 6}, "all six table rows exercised")
    check(worst == target and argmax == (Fr(1, 2), Fr(17, 8)), f"maximum of the cover bound {worst} at {argmax}")
    return {"grid_points": len(cover_grid()), "max_cover_bound": str(worst), "attained_at": "nu(t)=1/2, nu(h)=17/8",
            "rows_checked": 6}


def stage_upper(claim_split=Fr(17, 8)):
    facts = run_cover(False, claim_split)
    # central calculations L307-L318
    for c in (Fr(1), Fr(5, 4), Fr(3, 2), Fr(7, 4), Fr(15, 8)):
        L = umin((1 + c, True), (Fr(5, 2), True))
        C = umin((Fr(5, 2) + c, True), (3 + c, False), (Fr(5), False))
        check(quad_root(L, C) == (Fr(5, 4) + c / 2, True), f"nu(z) = 5/4 + c/2 at c = {c}")
    for rho in (Fr(2), Fr(9, 4), Fr(3), Fr(7)):
        zv = quad_root(umin((1 + rho, True), (Fr(5, 2), True)), umin((Fr(5, 2) + rho, True), (3 + rho, False),
                                                                      (Fr(5), False)))
        check(zv[0] >= Fr(9, 4), f"c = 2: nu(z) >= 9/4 at rho = {rho}")
    facts["central_calculations"] = ["c<2: nu(z)=5/4+c/2, nu(dz)=1+c", "c=2: nu(z)>=9/4, nu(dz)=3",
                                     "c>2: nu(r)=2, nu(z)=9/4, nu(s)=3/2; crossing at c=17/8"]
    return facts


# ---------------------------------------------------------------- controls
def norm8(P, Q, S, C0):
    """N_{K(t,s)/K(h)}(P + Q s) with s^2 = S(t), t^4 = h - C0."""
    n1 = sp.expand(P ** 2 - Q ** 2 * S)
    n2 = sp.expand(n1 * n1.subs(t, -t))
    q_u = 0
    for (i,), c in sp.Poly(n2, t).terms():
        check(i % 2 == 0, "even in t")
        q_u += c * u ** (i // 2)
    n3 = sp.expand(q_u * q_u.subs(u, -u))
    out = 0
    for (i,), c in sp.Poly(n3, u).terms():
        check(i % 2 == 0, "even in u")
        out += c * (h - C0) ** (i // 2)
    return sp.expand(out)


def stage_controls(wt_xx=Fr(4, 3), wt_x2=Fr(7, 2)):
    facts = {}
    # y^2 = x^3 + x: the general chart with A = 1, a = 0; h = t^2 - 2, w = s - h
    c = chart_exprs(1, 0)
    T, S = c["t"], c["s"]
    Hx = T ** 2 - 2
    Wx = S - Hx
    ok = [on_curve(S ** 2 - (T ** 4 - 4), 1, 0), on_curve(S ** 2 - Hx * (Hx + 4), 1, 0),
          on_curve(Wx ** 2 + 2 * Hx * Wx - 4 * Hx, 1, 0), on_curve(delta(T, 1) - S, 1, 0),
          on_curve(delta(Wx, 1) - 2 * T * (2 - Wx), 1, 0)]
    check(all(ok), f"x^3 + x identities {ok}")
    Sx = t ** 4 - 4
    vals = {nm: nu4(P, Q, Sx, h + 2, wt_xx) for nm, (P, Q) in
            (("t", (t, 0)), ("s", (0, 1)), ("w", (2 - t ** 2, 1)), ("dw", (2 * t ** 3, -2 * t)))}
    check(all(ex for _, ex in vals.values()), "x^3 + x values exact")
    v = {nm: val for nm, (val, _) in vals.items()}
    rates = {"t": v["s"] - v["t"], "w": v["dw"] - v["w"], "h": 1 + v["t"] + v["s"] - wt_xx}
    check(v == {"t": Fr(1, 2), "s": Fr(4, 3), "w": Fr(5, 3), "dw": Fr(5, 2)} and rates["t"] == rates["w"] == Fr(5, 6)
          and rates["h"] == Fr(3, 2), f"x^3 + x values {v}, rates {rates}")
    check(gauss(4 / h, h, wt_xx)[0] > 0 and zero_terms(-16 / h ** 3, h, wt_xx) == [-3], "W^2 = H^-1, H = h^3/16")
    check(1 + v["w"] - 2 * wt_xx == 0, "W = 2w/h^2 has value 0")
    classes = {}
    for nm, val in (("1", 0), ("t", v["t"]), ("w", v["w"]), ("tw", v["t"] + v["w"])):
        classes.setdefault(val % Fr(1, 3), []).append(nm)
    check(sorted(map(sorted, classes.values())) == [["1", "w"], ["t", "tw"]], "orthogonality classes for x^3 + x")
    check(Fr(wt_xx).denominator == 3 and (Fr(1, 2) / Fr(1, 3)).denominator == 2, "e = 3 * 2 = 6")
    worst = Fr(-100)
    for b in [Fr(i, 24) for i in range(-24, 49)]:
        if b != Fr(1, 2):
            s2 = umin((4 * b, True), (Fr(2), True))
            worst = max(worst, s2[0] / 2 - b)
            continue
        for cc in sorted({Fr(i, 48) for i in range(48, 241)} | {Fr(4, 3)}):
            wv = quad_root((1 + cc, True), (2 + cc, True))
            rw = Fr(5, 2) - wv[0]
            best = min([rw] + ([cc - Fr(1, 2)] if cc < 2 else []))
            worst = max(worst, best)
            if cc < 2:
                check(wv == (1 + cc / 2, True), "nu(w) = 1 + c/2")
    check(worst == Fr(5, 6), f"x^3 + x cover maximum {worst}")
    check(tate_data(short(1, 0)) == ("II", 6, 6, 4), "x^3 + x Tate data")
    facts["x3+x"] = {"alpha": "5/6", "values": {kk: str(vv) for kk, vv in v.items()}, "e": 6, "residue": "W^2 = H^-1",
                     "cover_max": "5/6 at nu(h)=4/3", "data": ["II", 6, 6, 4], "j": 1728}
    # y^2 = x^3 - x + B with v(B) = 1: a = 2 + 4j (j symbolic), C0 = 4 - 3a^2, h = t^4 + C0
    a = 2 + 4 * jj
    C0 = 4 - 3 * a ** 2
    check(mahler_val(poly_dict(C0, (jj,)), 1) == (3, True), "v(C0) = 3 for every v(B) = 1")
    S2 = t ** 4 - 6 * a * t ** 2 + C0
    vv = {}
    for nm, (P, Q) in (("t", (t, 0)), ("s", (0, 1)), ("ds", (2 * t ** 3 - 6 * a * t, 0))):
        val, ex = gauss(norm8(P, Q, S2, C0), h, wt_x2, (jj,))
        check(ex, f"nu({nm}) constant on v(B) = 1")
        vv[nm] = val / 8
    rates2 = {"t": vv["s"] - vv["t"], "s": vv["ds"] - vv["s"], "h": 2 + 3 * vv["t"] + vv["s"] - wt_x2}
    check(vv == {"t": Fr(3, 4), "s": Fr(7, 4), "ds": Fr(11, 4)} and rates2["t"] == rates2["s"] == 1
          and rates2["h"] == Fr(5, 2), f"x^3 - x + 2 values {vv}")
    check(zero_terms(16 * (h - C0) / h ** 2, h, wt_x2, (jj,)) == [-2], "T^2 = H^-1 with T = 4u/h, H = h^2/2^7")
    check(mahler_val(poly_dict(3 * a / 2, (jj,)), 1) == (0, True), "3a/2 is a unit, so S^2 = T^-1 + 1")
    check(sp.expand(S2 - (t ** 4 + C0 - 6 * a * t ** 2)) == 0, "s^2 = h - 6au")
    seen = {}
    for i, jx in itertools.product(range(4), range(2)):
        cls = (i + jx) % 2
        seen.setdefault(cls, set()).add((((i + jx) // 2) % 2, jx))
    check(all(len(sset) == 4 for sset in seen.values()), "residues 1, T, S, TS in each value class")
    worst2 = Fr(-100)
    for b in [Fr(i, 32) for i in range(-32, 97)]:
        s2 = umin((4 * b, True), (2 + 2 * b, True), (Fr(3), True))
        if b != Fr(3, 4):
            check(s2[1], "unique dominant term")
            worst2 = max(worst2, s2[0] / 2 - b)
        else:
            dsv = umin((1 + 3 * b, True), (2 + b, True))
            check(dsv == (Fr(11, 4), True), "nu(ds) = 11/4 at b = 3/4")
            for sv in [Fr(3, 2) + Fr(i, 16) for i in range(0, 40)]:
                worst2 = max(worst2, min(sv - b, dsv[0] - sv))
    check(worst2 == 1, f"x^3 - x + 2 cover maximum {worst2}")
    for Bv in (2, -2, 6, 10, 2 + 2 ** 20):
        check(tate_data(short(-1, Bv)) == ("II", 7, 7, 5), f"(II,7,7,5) at B = {Bv}")
    facts["x3-x+2"] = {"alpha": "1", "scope": "every B with v(B) = 1 (response claims B = 2)",
                       "values": {kk: str(vv2) for kk, vv2 in vv.items()}, "e": 4,
                       "steps": ["T^2 = H^-1 (1,2)", "t^2 = u (2,1)", "S^2 = T^-1 + 1 (1,2)"],
                       "cover": "rates of t and s sum to 2 at nu(t) = 3/4", "data": ["II", 7, 7, 5]}
    return facts


# ---------------------------------------------------------------- graded
def ceil_div(a, b):
    return -(-a // b)


def gen_degrees(a, b):
    e = lambda m: ceil_div(a * m, b)
    return [d for d in range(1, b + 1) if all(e(d) < e(i) + e(d - i) for i in range(1, d))]


def generates(a, b, D, upto):
    e = lambda m: ceil_div(a * m, b)
    best = {0: 0}
    for m in range(1, upto + 1):
        cands = [best[m - d] + e(d) for d in D if d <= m and m - d in best]
        if not cands or min(cands) != e(m):
            return False
        best[m] = min(cands)
    return True


def stage_graded(claim78=(1, 8)):
    facts = {}
    slopes = {"7/8": (7, 8), "5/6": (5, 6), "5/4": (5, 4), "1": (1, 1), "2/3": (2, 3), "1/3": (1, 3), "1/4": (1, 4)}
    table = {}
    for label, (a, b) in slopes.items():
        D = gen_degrees(a, b)
        check(all(ceil_div(a * (m + b), b) == ceil_div(a * m, b) + a for m in range(1, 3 * b + 1)), "e_{m+b} = e_m + a")
        check(generates(a, b, D, 4 * b), f"D generates for {label}")
        check(all(not generates(a, b, [d for d in D if d != dd], 4 * b) for dd in D), f"D minimal for {label}")
        table[label] = D
    check(tuple(table["7/8"]) == tuple(claim78) and table["5/6"] == [1, 6], f"generating degrees {table}")
    check(table["5/4"] == [1, 2, 3, 4] and table["1/4"] == [1, 2, 3, 4], "5/4 and 1/4")
    for m in range(0, 65):
        q, r = divmod(m, 8)
        check(7 * q + r == ceil_div(7 * m, 8), f"A^r C^q is primitive in degree {m}")
    check(8 * 1 - 7 == 1, "A^8 = 2C")
    for m in range(0, 37):
        q, r = divmod(m, 6)
        check(5 * q + r == ceil_div(5 * m, 6), f"5/6 presentation in degree {m}")
    check(8 * ceil_div(7, 8) == 8 and ceil_div(56, 8) == 7, "I_1^8 = 2 I_8")
    for label, (a, b) in slopes.items():
        for m in range(1, 3 * b + 1):
            vmin = next(vv for vv in range(-5, 10 * a * m + 5) if b * vv >= a * m)
            check(vmin == ceil_div(a * m, b), "root-stack lattice")
    member = [(m, ceil_div(3 * m, 4), ceil_div(7 * m, 8)) for m in (1, 2, 3, 4, 8)]
    check(member == [(1, 1, 1), (2, 2, 2), (3, 3, 3), (4, 3, 4), (8, 6, 7)], f"membership table {member}")
    check(next(m for m in range(1, 50) if ceil_div(3 * m, 4) != ceil_div(7 * m, 8)) == 4, "least separating degree 4")
    check(not (3 >= Fr(7 * 4, 8)) and 4 >= Fr(7 * 4, 8), "2^3 w^4 not in I_4, 2^4 w^4 in I_4")
    for label, (a, b) in slopes.items():
        diff = [m for m in range(1, 5 * b + 1) if (a * m) // b + 1 != ceil_div(a * m, b)]
        check(diff == list(range(b, 5 * b + 1, b)), f"open and closed endpoints differ exactly at multiples of b ({label})")
    facts.update(generating_degrees=table, presentation_7_8="Z2[A,C]/(A^8 - 2C)", presentation_5_6="Z2[A,C]/(A^6 - 2C)",
                 membership=member, least_separating_from_3_4=4, open_vs_closed="differ only at multiples of b")
    return facts


# ---------------------------------------------------------------- formula
def certified_cells():
    """(prime, label, alpha, model, f override) for every certified cell with an exact slope."""
    return [
        (2, "x3-x+B, B in 4Z2 (III,6)", Fr(7, 8), short(-1, 4), None),
        (2, "x3-2x", Fr(5, 4), short(-2, 0), None),
        (2, "x3+2u", Fr(5, 6), short(0, 2), None),
        (2, "x3+x", Fr(5, 6), short(1, 0), None),
        (2, "x3-x+2", Fr(1), short(-1, 2), None),
        (2, "20a1 (tame)", Fr(2, 3), (0, 1, 0, 4, 4), 2),
        (2, "36a1 (tame)", Fr(1, 3), short(0, 1), 2),
    ]


def stage_formula(rival=None):
    rows, ratios, l1_fail = [], set(), []
    for p, label, alpha, model, f_override in certified_cells():
        vd = v2(binv(model)["Delta"])
        f = f_override if f_override is not None else tate_data(model)[2]
        sw = f - 2
        defect = alpha - Fr(vd, 12)
        cand = Fr(sw, 4 * p) if rival is None else rival(sw, p)
        rows.append([label, str(alpha), vd, f, sw, str(defect), str(cand), str(Fr(sw, 12))])
        if sw:
            ratios.add(defect / sw)
        if defect != Fr(sw, 12):
            l1_fail.append((label, str(defect - Fr(sw, 12))))
    check(rows[1][5] == "1/2" and rows[1][6] == "3/4", "x^3 - 2x refutes Sw/(4p)")
    mism = [r[0] for r in rows if r[5] != r[6]]
    check(mism == ["x3-2x", "x3+2u", "x3+x", "x3-x+2"], f"Sw/(4p) mismatches {mism}")
    check(ratios == {Fr(1, 8), Fr(1, 12)}, f"defect/Sw ratios {ratios}")
    check(l1_fail == [("x3-x+B, B in 4Z2 (III,6)", "1/8")], f"stable + Sw/12 failures {l1_fail}")
    # 3 | v(Delta) puts inertia inside Q8, every non-trivial subgroup contains -I, so Sw = 2 * (largest upper break)
    ubreak = [(r[0], str(Fr(r[4], 2) / 4), r[5]) for r in rows if r[2] % 3 == 0 and r[4] > 0]
    check([u[0] for u in ubreak if u[1] != u[2]] == ["x3-2x", "x3+2u", "x3+x"], f"u_max/4 law {ubreak}")
    for p, curve, alpha, vd, sw in ((3, "x3+1", Fr(1, 4), 3, 0), (3, "x3+27x+18", Fr(5, 6), 7, 3)):
        check(Fr(sw, 4 * p) == Fr(sw, 12) == alpha - Fr(vd, 12), f"p = 3 row {curve} (pinned law)")
    check(v2(binv(short(-2, 0))["Delta"]) == 9 and vp(-16 * (4 * 27 ** 3 + 27 * 18 ** 2), 3) == 7, "v(Delta) inputs")
    return {"columns": ["cell", "alpha", "v(Delta)", "f", "Sw", "defect", "Sw/(4p)", "Sw/12"], "rows": rows,
            "Sw/(4p)": "REFUTED on x3-2x, x3+2u, x3+x, x3-x+2", "defect/Sw ratios": ["1/8", "1/12"],
            "stable+Sw/12": "holds on every certified dyadic cell except the (III,6) stratum (+1/8)",
            "u_max/4 (3 | v(Delta) cells)": ubreak}


# ---------------------------------------------------------------- stratum
def stage_stratum(A_of_k=None, unshifted=False):
    facts = {}
    # (a) exhaustive classification of short models modulo 16 (v(Delta) = 6 and steps 1-4 depend on A, B mod 8)
    cls = {"III6": set(), "II6": set()}
    for A0, B0 in itertools.product(range(16), repeat=2):
        A1, B1 = A0 + 48, B0 + 80
        if v2(binv(short(A1, B1))["Delta"]) != 6:
            continue
        typ = tate_p2(short(A1, B1))
        cls.setdefault("III6" if typ == "III" else "II6" if typ == "II" else typ, set()).add((A0, B0))
    check(sorted(cls) == ["II6", "III6"], f"unexpected types with v(Delta) = 6: {sorted(cls)}")
    check(cls["III6"] == {(A0, B0) for A0 in range(16) for B0 in range(16) if A0 % 4 == 3 and B0 % 4 == 0},
          "(III, 6) is exactly A = 3 mod 4, 4 | B")
    check(cls["II6"] == {(A0, B0) for A0 in range(16) for B0 in range(16) if (A0 % 2 == 0 and B0 % 4 == 2)
                         or (A0 % 4 == 1 and B0 % 4 == 0)}, "(II, 6) classes")
    # (b) every integral model of a curve with additive reduction at 2 has a1, a3 even, so completing the square
    # and x -> x - b2/12 are integral with u = 1; random unimodular images of stratum models reduce back
    rng = random.Random(611)
    for _ in range(200):
        A0 = 3 + 4 * rng.randint(-50, 50)
        B0 = 4 * rng.randint(-50, 50)
        if 4 * A0 ** 3 + 27 * B0 ** 2 == 0:
            continue
        g = transform(short(A0, B0), rng.randint(-20, 20), rng.randint(-20, 20), rng.randint(-20, 20))
        check(g[0] % 2 == 0 and g[2] % 2 == 0 and tate_p2(g) == "III" and v2(binv(g)["Delta"]) == 6, "general model")
        sq = transform(g, 0, Fr(-g[0], 2), Fr(-g[2], 2))
        sh = transform(sq, Fr(-sq[1], 3), 0, 0)
        check(tuple(sh) == short(A0, B0), "completing the square and x -> x - a2/3 return the short model")
        check(binv(sh)["Delta"] == binv(g)["Delta"], "u = 1 keeps Delta")
    facts["classification"] = "(III, v(Delta)=6) <=> short model with A = 3 mod 4, 4 | B (agrees with sibling C1)"
    # (c) shifted chart, symbolic k and n: A = 3 + 4k (or a mutation), a = 4n
    A = (3 + 4 * k) if A_of_k is None else A_of_k
    a = 4 * n
    mu, c0 = A + 1, 3 * A + 1
    kap = -mu ** 2 + 4 * mu - 6 * a * mu + 3 * a ** 2 + 12 * a
    check(mahler_val(poly_dict(kap, (k, n)), 2)[0] >= 5, "v(kappa) >= 5")
    check(mahler_val(poly_dict(2 * mu + 6 * a, (k, n)), 2)[0] >= 3, "v(2 mu + 6a) >= 3")
    check(mahler_val(poly_dict(c0, (k, n)), 2) == (1, True), "v(3A + 1) = 1")
    check(mahler_val(poly_dict(c0 ** 2 - 36 * A, (k, n)), 2) == (3, True), "v(c0^2 - 36A) = 3")
    vals = shifted_values(A, a, Fr(17, 8), (k, n), unshifted)
    for nm, (vv, ex) in vals.items():
        check(ex, f"nu({nm}) constant on the stratum")
    v = {nm: vv for nm, (vv, _) in vals.items()}
    rates = {"t": v["s"] - v["t"], "h'": 1 + v["t"] + v["s"] - Fr(17, 8), "w": v["dw"] - v["w"]}
    check(v == {"t": Fr(1, 2), "s": Fr(3, 2), "w": Fr(9, 4), "dw": Fr(25, 8), "ds": Fr(5, 2)}
          and rates == {"t": 1, "h'": Fr(7, 8), "w": Fr(7, 8)}, f"stratum values {v}, rates {rates}")
    facts["residues"] = residue_checks(A, a, Fr(17, 8), (k, n))
    facts["cover"] = run_cover(True)
    facts["shifted_chart"] = {"values": {kk: str(vv) for kk, vv in v.items()},
                              "rates": {kk: str(vv) for kk, vv in rates.items()},
                              "statement": "alpha = 7/8 for every (A, B) with A = 3 mod 4, 4 | B (k, n in Z_2)"}
    # (d) the unshifted z needs A = 7 mod 8
    obs = {}
    for lab, A8 in (("A=3 mod 8", 3 + 8 * k), ("A=7 mod 8", 7 + 8 * k)):
        vz = shifted_values(A8, a, Fr(17, 8), (k, n), unshifted=True)
        obs[lab] = {"z": str(vz["w"][0]), "dz/z": str(vz["dw"][0] - vz["w"][0]), "exact": vz["w"][1] and vz["dw"][1]}
    check(obs["A=3 mod 8"]["z"] == "2" and obs["A=7 mod 8"]["z"] == "9/4", f"unshifted z {obs}")
    facts["unshifted_z"] = obs
    # (e) named curves
    named = [("E4 x3-x+4", -1, 4), ("x3-x+12", -1, 12), ("x3-x+256", -1, 256), ("x3+3x", 3, 0), ("x3-5x", -5, 0),
             ("x3+3x+8", 3, 8), ("x3+7x+4", 7, 4), ("x3+11x+16", 11, 16), ("x3+3x-4", 3, -4), ("x3-21x-20", -21, -20)]
    table = []
    for label, Av, Bv in named:
        check(tate_data(short(Av, Bv)) == ("III", 6, 5, 3), f"{label} in the stratum")
        av = hensel_root(Av, Bv)
        check(av % 4 == 0 and (Av - 3) % 4 == 0, f"{label}: a in 4Z_2, k integral")
        vb = v2(Bv) if Bv else 99
        klass = "I" if (vb == 2 and Av % 8 == 3) or (vb >= 3 and Av % 8 == 7) else "II"
        inv = binv(short(Av, Bv))
        jv = Fr(inv["c4"] ** 3, inv["Delta"])
        table.append([label, Av % 16, klass, Av % 16 == 15, str(jv), v2(jv - 1728) if jv != 1728 else "inf"])
    check([r[2] for r in table] == ["II", "II", "I", "II", "II", "II", "II", "II", "I", "I"], "Class I/II labels")
    facts["named_curves"] = {"columns": ["curve", "A mod 16", "class", "in response family", "j", "v(j-1728)"],
                             "rows": table}
    # (f) Carbon's two proposed controls are type II
    check(tate_data((0, 2, 0, -1, 0)) == ("II", 7, 7, 5) and tate_data(short(-3, 4)) == ("II", 6, 6, 4), "Carbon")
    j1 = Fr(binv((0, 2, 0, -1, 0))["c4"] ** 3, binv((0, 2, 0, -1, 0))["Delta"])
    j2 = Fr(binv(short(-3, 4))["c4"] ** 3, binv(short(-3, 4))["Delta"])
    check(v2(j1 - 1728) == 5 and v2(j2 - 1728) == 8, "Carbon controls v(j - 1728)")
    facts["carbon_controls"] = [["x3+2x2-x", "II", 7, 7, 5, 5], ["x3-3x+4", "II", 6, 6, 4, 8]]
    # (g) overlap with the post-pin sibling report (informational, never fatal)
    sib = REPO / SIBLING
    if sib.exists():
        text = sib.read_text(encoding="utf-8")
        facts["sibling"] = {"sha256": sha_bytes(text.encode())[:16],
                            "C1_class_mod4": "`B ≡ 3` and `C ≡ 0 (mod 4)`" in text,
                            "C3_carbon_type_II": "`(II, 7, 7, 5)`" in text and "`(II, 6, 6, 4)`" in text,
                            "C7_classII_alpha_open": "α OPEN here" in text}
    else:
        facts["sibling"] = "absent"
    return facts


# ---------------------------------------------------------------- atlas
def spec(sid, **kw):
    base = {"id": sid, "claim_type": "exploration", "scope": "unconditional", "prime_additive": "none",
            "jet_symbol": "m", "gain_expr": None, "cost_expr": None, "certified_symbols": {}, "invariants": None,
            "wild_slopes": None, "trap_gains": None, "offset_11a1_X1583": None, "assumed_lower_bounds": []}
    base.update(kw)
    return base


ALL_WILD = {"x3-x_p2": "7/8", "x3-2x_p2": "5/4", "x3+1_p3": "1/4"}
ATLAS_SPECS = [
    (spec("w16-6p1-s1-rival-b-and-anchors", wild_slopes=dict(ALL_WILD), trap_gains={"8w4_Q": "0"}),
     "NOT_YET_REFUTED", [], 0),
    (spec("w16-6p1-s2-j1728-readout-invariant", claim_type="invariant", invariants={"weierstrass": "c6^2/Delta"}),
     "NOT_YET_REFUTED", [], 0),
    (spec("w16-6p1-s3-sw-over-4p-on-x3-2x", wild_slopes={"x3-2x_p2": "3/2"}), "KILLED", ["WILD_SLOPE_MISMATCH"], 1),
    (spec("w16-6p1-s4-stable-plus-sw12-on-x3-x", wild_slopes={"x3-x_p2": "3/4"}), "KILLED", ["WILD_SLOPE_MISMATCH"], 1),
    (spec("w16-6p1-s5-stable-plus-sw12-off-stratum", wild_slopes={"x3-2x_p2": "5/4", "x3+1_p3": "1/4"}),
     "NOT_YET_REFUTED", [], 0),
    (spec("w16-6p1-s6-graded-gain-vs-jet-cost", claim_type="positivity", gain_expr="m*log(2)/8",
          cost_expr="d*m*(m+1)/2", certified_symbols={"d": "residue_count_d"}), "KILLED", ["CONSERVATION_COLLAPSE"], 1),
    (spec("w16-6p1-s7-graded-gain-single-scalar", claim_type="positivity", prime_additive="valuation_linear",
          gain_expr="m*log(2)/8", cost_expr="0"), "KILLED", ["CONSERVATION_COLLAPSE"], 1),
    (spec("w16-6p1-m1-2cube-w4-accepted", trap_gains={"8w4_Q": "log(2)"}), "KILLED", ["FALSE_POSITIVE_ON_TRAP"], 1),
    (spec("w16-6p1-m2-j1728-readout-c6sq", claim_type="invariant", invariants={"weierstrass": "c6^2"}), "KILLED",
     ["BASIS_DEPENDENT"], 1),
    (dict(spec("w16-6p1-m3-fifteen-key-spec"), alpha_E4="7/8", rival="B"), "INVALID", [], 2),
]


def run_screens(specs):
    with tempfile.TemporaryDirectory() as tmp:
        procs = []
        for i, item in enumerate(specs):
            path = Path(tmp) / f"candidate_{i}.json"
            path.write_text(json.dumps(item[0], sort_keys=True), encoding="utf-8")
            procs.append(subprocess.Popen(ATLAS_CMD + [str(path)], cwd=REPO, stdout=subprocess.PIPE,
                                          stderr=subprocess.PIPE, text=True))
        results = []
        for p in procs:
            out, err = p.communicate(timeout=12)
            last = [ln for ln in out.splitlines() if ln.startswith("{")]
            if last:
                res = json.loads(last[-1])
            else:
                check(out.startswith("[INVALID]"), f"atlas produced no verdict (rc {p.returncode}): {err[-200:]}")
                res = {"verdict": "INVALID", "codes": [], "detail": out.strip()[:120]}
            res["exit"] = p.returncode
            results.append(res)
    return results


def stage_atlas(specs=ATLAS_SPECS):
    rows = {}
    for (sp_, verdict, codes, rc), res in zip(specs, run_screens(specs)):
        check(res["verdict"] == verdict and res["codes"] == codes, f"{sp_['id']}: {res['verdict']} {res['codes']}")
        check(res["exit"] == rc, f"{sp_['id']} exit {res['exit']}")
        rows[sp_["id"]] = [res["verdict"], res["codes"], res["exit"], len(sp_)]
    return {"screens": rows, "command": " ".join(ATLAS_CMD) + " <TemporaryDirectory>/candidate_i.json",
            "schema": "the checker accepts exactly 13 keys; the 15-key control is INVALID (exit 2)"}


# ---------------------------------------------------------------- privacy
def privacy_patterns():
    sl = "/"
    toks = [sl + "Us" + "ers" + sl, sl + "Vol" + "umes" + sl, sl + "t" + "mp" + sl, sl + "." + "vol" + sl,
            "sand" + "box:", "." + "t3" + sl, "t3" + "-context"]
    ids = ["art" + "us", "crab" + "botix", "tinta" + "gel", "mer" + "lin", "gala" + "had", "excal" + "ibur",
           "sar" + "ras", "perci" + "vio", "ly" + "tiq", "tide" + "pool", "mac" + "mini", "gm" + "ail", "oper" + "ator@"]
    regs = [re.compile(re.escape(xx), re.I) for xx in toks + ids]
    regs.append(re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+\.[A-Za-z0-9.-]*[A-Za-z]{2,}"))
    regs.append(re.compile(r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}"))
    return regs


def scan_text(text):
    return [(rx.pattern, mm.start()) for rx in privacy_patterns() for mm in rx.finditer(text)]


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
        text = Path(rel).read_text(encoding="utf-8") if os.path.isabs(rel) else (REPO / rel).read_text(encoding="utf-8")
        found = scan_text(text)
        if found:
            hits[rel] = found[:5]
    check(not hits, f"privacy hits: {hits}")
    return {"scanned": [Path(p).name for p in paths], "hits": 0}


FUNCS = {"custody": stage_custody, "archive": stage_archive, "tate": stage_tate, "chart": stage_chart,
         "lower": stage_lower, "upper": stage_upper, "controls": stage_controls, "graded": stage_graded,
         "formula": stage_formula, "stratum": stage_stratum, "atlas": stage_atlas, "privacy": stage_privacy}


# ---------------------------------------------------------------- driver
def inputs_digest():
    hsh = hashlib.sha256()
    rels = [PROMPT[0], RESPONSE[0], TAR[0]] + [r for r, _, _ in CONTEXT.values()]
    for rel in rels:
        hsh.update(rel.encode() + b"\0" + sha_file(rel).encode())
    hsh.update(sha_bytes(SELF.read_bytes()).encode())
    return hsh.hexdigest()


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
    ok = ok and all(state["stages"].get(nm, {}).get("status") == "PASS" for nm in stages)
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

    rel, size, dig = RESPONSE
    expect_pass("baseline custody", stage_custody)
    expect_fail("mutated response hash", lambda: stage_custody((rel, size, dig[:-1] + ("0" if dig[-1] != "0" else "1"))))
    expect_pass("baseline Q8 search (Sw = 3)", lambda: q8_facts(3))
    expect_fail("Q8 search with Sw = 4 has no unique (1, 3) filtration", lambda: q8_facts(4))
    expect_fail("(2.3) with +2h instead of -2h", lambda: stage_chart(dz_sign=+1))
    expect_pass("baseline lower valuation", lambda: stage_lower(samples=2))
    expect_fail("lower valuation at nu(h) = 2", lambda: stage_lower(wt=Fr(2), samples=2))
    expect_fail("B in 2Z_2 (a = 2n) instead of 4Z_2", lambda: stage_lower(a_scale=2, samples=2))
    expect_fail("cover with h claimed from c = 2 on", lambda: stage_upper(claim_split=Fr(2)))
    expect_fail("cover target 3/4 instead of 7/8", lambda: run_cover(False, Fr(17, 8), Fr(3, 4)))
    expect_fail("x^3 + x at nu(h) = 3/2", lambda: stage_controls(wt_xx=Fr(3, 2)))
    expect_fail("D(7/8) claimed {1, 4, 8}", lambda: stage_graded(claim78=(1, 4, 8)))
    expect_fail("defect = Sw/12 claimed for every cell", lambda: stage_formula(rival=lambda sw, p: Fr(sw, 12)))
    expect_fail("shifted chart on A = 1 mod 4 (type II)", lambda: stage_stratum(A_of_k=1 + 4 * k))
    expect_fail("unshifted z on the whole stratum", lambda: stage_stratum(unshifted=True))
    mutated = [(spec("mutation-x3-x-at-3-4", wild_slopes={"x3-x_p2": "3/4"}), "KILLED", ["WILD_SLOPE_MISMATCH"], 1),
               (spec("mutation-8w4-accepted", trap_gains={"8w4_Q": "log(2)"}), "KILLED", ["FALSE_POSITIVE_ON_TRAP"], 1)]
    expect_pass("atlas kills both mutated readouts", lambda: stage_atlas(mutated))
    expect_fail("atlas expectation flipped", lambda: stage_atlas([(mutated[0][0], "NOT_YET_REFUTED", [], 0)]))
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "probe.md"
        probe.write_text("clean text\n" + "/" + "Users" + "/someone/file\n", encoding="utf-8")
        expect_fail("privacy scan catches an injected path", lambda: stage_privacy([str(probe)]))
        ck = Path(tmp) / "ckpt.json"
        ok1, _, st1 = run(["graded"], checkpoint=ck, quiet=True)
        ok2, _, st2 = run(["graded"], checkpoint=ck, resume=True, quiet=True)
        same = st2["stages"]["graded"]["facts_sha256"] == st1["stages"]["graded"]["facts_sha256"]
        controls.append(("checkpoint written and resumed", ok1 and ok2 and same and ck.exists()))
        ck.write_text("{not json", encoding="utf-8")
        ok3, _, _ = run(["graded"], checkpoint=ck, resume=True, quiet=True)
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
    facts = {kk: vv["facts_sha256"] for kk, vv in sorted(state["stages"].items())}
    print(f"facts digest {sha_bytes(json.dumps(facts, sort_keys=True).encode())[:16]}")
    print(f"{'PASS' if ok else 'FAIL'}: {sum(1 for st in state['stages'].values() if st['status'] == 'PASS')}/"
          f"{len(state['stages'])} stages in {total:.2f} s (script {time.perf_counter() - t0:.2f} s after imports)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
