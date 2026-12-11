#!/usr/bin/env python3
"""Fable cross-family audit verifier for the Wave 12 5.6 Pro swarm, batch C (W12-P04 and W12-P16).

Companion to attacks/wave-12/fable_audit_w12_p04_p16_swarm.md.
Standalone, exact (integers and fractions.Fraction), resumable, a few seconds in total.

    SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B \
        attacks/checks/fable_audit_w12_p04_p16_check.py
    ... --stage upper --checkpoint CKPT.json          (run one stage, save it)
    ... --stage all --checkpoint CKPT.json --resume   (reuse saved stages)
    ... --selftest   (checkpoint/resume round trip in a TemporaryDirectory, then mutation controls)

Stages
  custody   SHA-256 and size of the two audited responses, digests of their prompts, the 41 archive
            files and their 7,424 lines, literal anchors of every audited claim with line numbers
  tate      Tate's algorithm at every bad prime of the 18 input models: Kodaira symbol, v(disc),
            v(c4), conductor exponent, Swan term, v(j); conductors against the labels; minimality
            of 32a1 and 64a1 by the exhaustive u = 2 search; the eleven additive cells at 2 and 3
  lower     necessity: six explicit divisorial valuations (MacLane data and a quadratic extension),
            the invariant derivation, and the two rates that bound every logarithmic derivative
  upper     sufficiency: six finite ultrametric case trees, each leaf with one rational witness,
            checked by a small affine-inequality prover; thresholds k_p(m) for m = 1..8
  laws      rival slope laws on the six certified and five open cells, the good-reduction model of
            27a1 over a field with e = 12, and the mass of y^2 = x^3 - 2x
  graph     W12-P16 denominator: closures, strongly connected components, generator counts with and
            without W11-01 and R8, every drop certificate, both one-premise controls
  numerics  W12-P16 constants: abc exponents, class-group tower comparison, Serre thresholds, the
            277.a model, the Shafarevich count, the Minkowski constant
  slope     W12-P16 section 4.7: the Legendre family with parameter 2^k has height 6k log 2, so the
            stable-height to conductor ratio tends to 1/2 per factor (the response says 1/6)
  text      the outer conjunctions of all 41 archive statements and the quantifier facts used

Every assertion goes through require(); nothing depends on `assert`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import random
import re
import resource
import signal
import sys
import tempfile
import time
from fractions import Fraction as Fr
from pathlib import Path

import mpmath
import sympy as sp

SCRIPT_NAME = "fable_audit_w12_p04_p16_check.py"
ROOT = Path(__file__).resolve().parents[2]
W12 = ROOT / "attacks" / "wave-12"
STMT = ROOT / "statements_only" / "statements_only"
MUT = {}  # mutation switches; empty in a normal run, set one at a time by --selftest


class CheckFailure(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def fs(q):
    """Fraction to a short string."""
    q = Fr(q)
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def vp(n, p):
    """p-adic valuation of a nonzero integer or Fraction."""
    q = Fr(n)
    require(q != 0, "valuation of zero")
    k, a, b = 0, abs(q.numerator), q.denominator
    while a % p == 0:
        a //= p
        k += 1
    while b % p == 0:
        b //= p
        k -= 1
    return k


def ceil_frac(q):
    q = Fr(q)
    return -((-q.numerator) // q.denominator)


# --------------------------------------------------------------------------
# custody
# --------------------------------------------------------------------------
INPUTS = {
    "p04": ("private-response-archive/prompt_w12_p04_response.md", 8721,
            "28226d466a1b888682db8efbcd89edaa025e1d9ea4463e826be56b99092f807d"),
    "p16": ("private-response-archive/prompt_w12_p16_response.md", 45863,
            "ec65b1e1ea84baa0c111843a8e03a56d9b17c29226abe5eaa766fb42db8cdaa2"),
}
PROMPTS = {
    "p04": "web_ui_prompts/prompt_w12_p04_56pro_wild_defect_p2_p3_elliptic_sweep.md",
    "p16": "web_ui_prompts/prompt_w12_p16_56pro_archive_unconditional_leaves_harvest.md",
}
# (1-based line, literal substring) pairs; the report cites these lines.
ANCHORS = {
    "p04": [
        (20, r"\boxed{\lambda_2(E)=\frac78},"),
        (28, r"k_2(1),\ldots,k_2(8)=(1,2,3,4,5,6,7,7)."),
        (67, r"v(\psi)=\frac{17}{8},"),
        (71, r"so this obstruction has \(e=8\) and residual degree \(1\)"),
        (112, r"(d+\frac12)/2,&d<2,"),
        (138, r"| \(E_0:y^2=x^3-2x\), \(p=2\) | \(5/4\) | \(2,3,4,5,7,8,9,10\) | **PROVED** |"),
        (140, r"| \(20\mathrm a1\), \(p=2\) | \(2/3\) | \(1,2,2,3,4,4,5,6\) | **PROVED** |"),
        (141, r"| \(36\mathrm a1\), \(p=2\) | \(1/3\) | \(1,1,1,2,2,2,3,3\) | **PROVED** |"),
        (142, r"| \(27\mathrm a1\), \(p=3\) | \(5/6\) | \(1,2,3,4,5,5,6,7\) | **PROVED** |"),
        (143, r"| \(36\mathrm a1\), \(p=3\) | \(1/4\) | \(1,1,1,1,2,2,2,2\) | **PROVED** |"),
        (154, r"\nu(2)=4,\qquad \nu(t)=-3,\qquad \nu(q)=2,"),
        (179, r"v(V)=\frac{13}{6}."),
        (196, r"\boxed{32\mathrm a1:\ y^2=x^3+4x\text{ has type }I_3^*\text{ at }2.}"),
        (210, r"with \(r,s,t\) modulo \(64\)"),
        (227, r"| \(x^3-x\) at \(2\) | \(7/8\) | \(3/4\) | **REFUTED**, first at \(m=4\) |"),
        (244, r"| \(27\mathrm a1@3\) | \(5/6\) | \(3/4\) |"),
        (262, r"v_w(\omega_{\mathrm{good}}/\omega)=9."),
        (297, r"-k_2(m)\log2-k_3(m)\log3."),
        (304, r"=\frac{\Gamma(1/4)^4}{8\sqrt2\,\pi}."),
        (320, r"\frac23,\quad1,\quad1,\quad\frac23,\quad\frac34."),
        (326, r"\frac34,\quad\frac54,\quad\frac43,\quad\frac{13}{12},\quad\frac54"),
        (335, "18-by-2 Markdown table"),
    ],
    "p16": [
        (9, "and contains exactly **41 Lean members** and **7,424 source lines**."),
        (19, "- **31 irredundant generating SCCs** after adjoining W11-01"),
        (30, "I did not run Lean 4.34.1 in this audit."),
        (104, "**PROVED — identified target.**"),
        (125, r"- \(d=0\): \(B=A^2\), and \(A\ge 6^{80}\cdot2\), so \(A^2\le2^A\)."),
        (146, "`Logarithmic.General → Special`; projective `Special → Hyperbolic` using the cited analytic theorem"),
        (148, "both printed Ackermann clauses follow internally"),
        (158, "StableHeight plus DegreeIsStable gives StableNeronHeight"),
        (162, "hypersurface Szpiro implies hypersurface Count"),
        (166, "geometric CM-fixed bound implies rational torsion bound"),
        (244, r"7(g+2)^8+6(g+1)\le(g+2)^{27}."),
        (458, "stable genus-\\(g\\) curves with one distinguished point and an unordered"),
        (495, "subclauses are unconditional primitive-recursive facts."),
        (592, r"\operatorname{disc}(D)=1\,134\,592=2^{12}\cdot277."),
        (597, r"- no singular point on either chart over \(\mathbb F_2\);"),
        (614, r"P(22,101)/277\equiv228\not\equiv0\pmod{277}."),
        (806, "paper proves the stronger compact-hyperbolic/general-type direction"),
        (869, "**REFUTED.** A product of Legendre elliptic curves with parameter"),
        (871, r"factor, hence \(g/6\) for a \(g\)-fold product. It does not approach the"),
        (877, "`SlopeSharp` remains genuine content."),
        (903, r"\prod_{i=1}^{r}q(Q_i)\le r^r\det(q)"),
        (927, r"For \(r=0\), use \(t=1/B\); the target constant is \(1\)."),
        (989, r"2^{1\,010\,008}+240,"),
        (995, r"2^{1\,048\,576}+4."),
        (1036, "Thus `Hypersurfaces` reduces from `Count ∧ Szpiro` to `Szpiro`."),
        (1070, "The entire file is equivalent to the first, geometric CM-fixed torsion"),
        (1218, "- `BombieriLangHeights`: logarithmic General ⇒ Special; projective Special ⇒ Hyperbolic using the cited analytic theorem."),
        (1275, r"\boxed{\text{final whole-file generator count}=31}."),
        (1351, "RESULT: PASS"),
    ],
}


def stage_custody():
    out = {"inputs": {}, "prompts": {}, "anchors": {}}
    for key, (rel, size, digest) in INPUTS.items():
        path = W12 / rel
        require(path.is_file(), f"audited response missing: attacks/wave-12/{rel}")
        data = path.read_bytes()
        require(len(data) == size, f"{key}: size {len(data)} != {size}")
        got = hashlib.sha256(data).hexdigest()
        require(got == digest, f"{key}: SHA-256 {got} != {digest}")
        lines = data.decode("utf-8").split("\n")
        for line_no, needle in ANCHORS[key]:
            require(needle in lines[line_no - 1], f"{key}: line {line_no} lacks {needle!r}")
        out["inputs"][key] = {"bytes": size, "sha256": got, "lines": len(data.decode("utf-8").splitlines())}
        out["anchors"][key] = len(ANCHORS[key])
    for key, rel in PROMPTS.items():
        path = W12 / rel
        require(path.is_file(), f"prompt missing: attacks/wave-12/{rel}")
        out["prompts"][key] = hashlib.sha256(path.read_bytes()).hexdigest()
    lean = sorted(STMT.glob("*.lean"))
    total = sum(len(p.read_text(encoding="utf-8").splitlines()) for p in lean)
    require(len(lean) == 41, f"expected 41 archive files, found {len(lean)}")
    require(total == 7424, f"expected 7,424 archive lines, found {total}")
    # The files the two responses point to were never collected with them.
    p04 = (W12 / INPUTS["p04"][0]).read_text(encoding="utf-8")
    p16 = (W12 / INPUTS["p16"][0]).read_text(encoding="utf-8")
    out["uncollected_attachments"] = {"p04": p04.count("](sand" + "box:"), "p16": p16.count("](sand" + "box:")}
    require(out["uncollected_attachments"] == {"p04": 6, "p16": 2}, "attachment link count changed")
    out["archive"] = {"files": 41, "lines": total}
    return out


# --------------------------------------------------------------------------
# tate
# --------------------------------------------------------------------------
CURVES = {
    "x3-x": (0, 0, 0, -1, 0), "E0": (0, 0, 0, -2, 0),
    "11a1": (0, -1, 1, -10, -20), "14a1": (1, 0, 1, 4, -6),
    "15a1": (1, 1, 1, -10, -10), "17a1": (1, -1, 1, -1, -14),
    "19a1": (0, 1, 1, -9, -15), "20a1": (0, 1, 0, 4, 4),
    "21a1": (1, 0, 0, -4, -1), "24a1": (0, -1, 0, -4, 4),
    "27a1": (0, 0, 1, 0, -7), "32a1": (0, 0, 0, 4, 0),
    "36a1": (0, 0, 0, 0, 1), "37a1": (0, 0, 1, -1, 0),
    "49a1": (1, -1, 0, -2, -1), "64a1": (0, 0, 0, -4, 0),
    "128a1": (0, 1, 0, 1, 1), "256a1": (0, 1, 0, -3, 1),
}
CONDUCTOR = {"x3-x": 32, "E0": 256, "11a1": 11, "14a1": 14, "15a1": 15, "17a1": 17, "19a1": 19,
             "20a1": 20, "21a1": 21, "24a1": 24, "27a1": 27, "32a1": 32, "36a1": 36, "37a1": 37,
             "49a1": 49, "64a1": 64, "128a1": 128, "256a1": 256}
COMPONENTS = {"II": 1, "III": 2, "IV": 3, "I0*": 5, "IV*": 7, "III*": 8, "II*": 9}
# The audit's own table for the additive cells at 2 and 3: (symbol, v(disc), v(c4), f, Swan).
ADDITIVE = {
    ("x3-x", 2): ("III", 6, 4, 5, 3), ("E0", 2): ("III", 9, 5, 8, 6),
    ("20a1", 2): ("IV*", 8, 4, 2, 0), ("24a1", 2): ("I1*", 8, 4, 3, 1),
    ("27a1", 3): ("IV*", 9, None, 3, 1), ("32a1", 2): ("I3*", 12, 6, 5, 3),
    ("36a1", 2): ("IV", 4, None, 2, 0), ("36a1", 3): ("III", 3, None, 2, 0),
    ("64a1", 2): ("I2*", 12, 6, 6, 4), ("128a1", 2): ("III", 8, 5, 7, 5),
    ("256a1", 2): ("III", 9, 5, 8, 6),
}


def invariants(a):
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1 * a1 + 4 * a2, a1 * a3 + 2 * a4, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return b2, b4, b6, b8, c4, c6, disc


def transform(a, r, s, t):
    """x = x' + r, y = y' + s x' + t."""
    a1, a2, a3, a4, a6 = a
    return (a1 + 2 * s,
            a2 - s * a1 + 3 * r - s * s,
            a3 + r * a1 + 2 * t,
            a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t,
            a6 + r * a4 + r * r * a2 + r ** 3 - t * a3 - t * t - r * t * a1)


def tate(a, p):
    """Tate's algorithm over Z at p, in the form of Cremona, Algorithms for Modular Elliptic Curves, 3.2."""
    a = tuple(a)
    restarts = 0
    while True:
        b2, b4, b6, b8, c4, c6, disc = invariants(a)
        n = vp(disc, p)
        res = {"n": n, "vc4": vp(c4, p) if c4 else None, "restarts": restarts}
        if n == 0:
            return {**res, "symbol": "I0", "f": 0, "kind": "good"}
        a1, a2, a3, a4, a6 = a
        if p == 2:
            if b2 % 2 == 0:
                r = a4 % 2
                t = (r * (1 + a2 + a4) + a6) % 2
            else:
                r = a3 % 2
                t = (r + a4) % 2
        elif p == 3:
            r = (-b6) % 3 if b2 % 3 == 0 else (-b2 * b4) % 3
            t = (a1 * r + a3) % 3
        else:
            r = (-pow(12, -1, p) * b2) % p if c4 % p == 0 else (-pow(12 * c4, -1, p) * (c6 + b2 * c4)) % p
            t = (-pow(2, -1, p) * (a1 * r + a3)) % p
        a = transform(a, r, 0, t)
        a1, a2, a3, a4, a6 = a
        b2, b4, b6, b8, c4, c6, disc = invariants(a)
        require(a3 % p == 0 and a4 % p == 0 and a6 % p == 0, "Tate step 1 failed")
        if c4 % p != 0:
            return {**res, "symbol": f"I{n}", "f": 1, "kind": "multiplicative"}
        if a6 % p ** 2 != 0:
            return {**res, "symbol": "II", "f": n, "kind": "additive"}
        if b8 % p ** 3 != 0:
            return {**res, "symbol": "III", "f": n - 1, "kind": "additive"}
        if b6 % p ** 3 != 0:
            return {**res, "symbol": "IV", "f": n - 2, "kind": "additive"}
        if p == 2:
            s, t = a2 % 2, 2 * ((a6 // 4) % 2)
        elif p == 3:
            s, t = a1, a3
        else:
            half = pow(2, -1, p)
            s, t = (-a1 * half) % p, (-a3 * half) % p
        a = transform(a, 0, s, t)
        a1, a2, a3, a4, a6 = a
        require(a1 % p == 0 and a2 % p == 0 and a3 % p ** 2 == 0 and a4 % p ** 2 == 0 and a6 % p ** 3 == 0,
                "Tate step 6 failed")
        b, c, d = a2 // p, a4 // p ** 2, a6 // p ** 3
        w = 27 * d * d - b * b * c * c + 4 * b ** 3 * d - 18 * b * c * d + 4 * c ** 3
        x = 3 * c - b * b
        if w % p != 0:
            return {**res, "symbol": "I0*", "f": n - 4, "kind": "additive"}
        if x % p != 0:
            if p == 2:
                r = c % 2
            elif p == 3:
                r = (b * c) % 3
            else:
                r = ((b * c - 9 * d) * pow(2 * x, -1, p)) % p
            a = transform(a, p * r, 0, 0)
            ix = iy = 3
            mx = my = p * p
            while True:
                a1, a2, a3, a4, a6 = a
                a2t, a3t, a4t, a6t = a2 // p, a3 // my, a4 // (p * mx), a6 // (mx * my)
                require(a3 % my == 0 and a4 % (p * mx) == 0 and a6 % (mx * my) == 0, "Tate I_m* loop failed")
                if (a3t * a3t + 4 * a6t) % p != 0:
                    break
                t = my * (a6t % 2) if p == 2 else my * ((-a3t * pow(2, -1, p)) % p)
                a = transform(a, 0, 0, t)
                my *= p
                iy += 1
                a1, a2, a3, a4, a6 = a
                a2t, a3t, a4t, a6t = a2 // p, a3 // my, a4 // (p * mx), a6 // (mx * my)
                if (a4t * a4t - 4 * a6t * a2t) % p != 0:
                    break
                r = mx * ((a6t * a2t) % 2) if p == 2 else mx * ((-a4t * pow(2 * a2t, -1, p)) % p)
                a = transform(a, r, 0, 0)
                mx *= p
                ix += 1
            m = ix + iy - 5
            return {**res, "symbol": f"I{m}*", "f": n - m - 4, "kind": "additive"}
        if p == 2:
            r = b % 2
        elif p == 3:
            r = (-d) % 3
        else:
            r = (-b * pow(3, -1, p)) % p
        a = transform(a, p * r, 0, 0)
        a1, a2, a3, a4, a6 = a
        a3t, a6t = a3 // p ** 2, a6 // p ** 4
        if (a3t * a3t + 4 * a6t) % p != 0:
            return {**res, "symbol": "IV*", "f": n - 6, "kind": "additive"}
        t = -p * p * (a6t % 2) if p == 2 else p * p * ((-a3t * pow(2, -1, p)) % p)
        a = transform(a, 0, 0, t)
        a1, a2, a3, a4, a6 = a
        if a4 % p ** 4 != 0:
            return {**res, "symbol": "III*", "f": n - 7, "kind": "additive"}
        if a6 % p ** 6 != 0:
            return {**res, "symbol": "II*", "f": n - 8, "kind": "additive"}
        require(a1 % p == 0 and a2 % p ** 2 == 0 and a3 % p ** 3 == 0, "non-minimal branch failed")
        a = (a1 // p, a2 // p ** 2, a3 // p ** 3, a4 // p ** 4, a6 // p ** 6)
        restarts += 1


def has_smaller_model(a, p=2):
    """Exhaustive search for (r, s, t) mod p^6 with u = p giving an integral model (the test of W12-P04)."""
    mod = p ** 6
    for s in range(mod):
        if (a[0] + 2 * s) % p:
            continue
        for r in range(mod):
            if (a[1] - s * a[0] + 3 * r - s * s) % p ** 2:
                continue
            for t in range(mod):
                b = transform(a, r, s, t)
                if b[2] % p ** 3 == 0 and b[3] % p ** 4 == 0 and b[4] % p ** 6 == 0:
                    return True
    return False


def prime_factors(n):
    n, out, q = abs(n), [], 2
    while q * q <= n:
        if n % q == 0:
            out.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        out.append(n)
    return out


def stage_tate():
    curves = dict(CURVES)
    if MUT.get("tate_coefficient"):
        curves["27a1"] = (0, 0, 1, 0, -6)
    disc = {k: invariants(a)[6] for k, a in curves.items()}
    require(len(set(curves.values())) == 18, "the 18 inputs are not distinct")
    if not MUT:
        require((disc["x3-x"], disc["E0"], disc["11a1"]) == (64, 512, -11 ** 5), "prompt discriminant controls")
    table, additive, cells = {}, {}, {"good": 0, "multiplicative": 0, "additive": 0}
    for label, a in curves.items():
        cond = 1
        for p in sorted(set(prime_factors(disc[label])) | {2, 3}):
            res = tate(a, p)
            require(res["restarts"] == 0, f"{label}: the input model is not minimal at {p}")
            cond *= p ** res["f"]
            c4 = invariants(a)[4]
            vj = (3 * vp(c4, p) - res["n"]) if c4 else None  # None stands for j = 0
            row = {"symbol": res["symbol"], "vdisc": res["n"], "vc4": res["vc4"], "f": res["f"],
                   "swan": res["f"] - 2 if res["kind"] == "additive" else 0, "vj": vj, "kind": res["kind"]}
            table[f"{label}@{p}"] = row
            if p in (2, 3):
                cells[res["kind"]] += 1
            if res["kind"] == "additive":
                require(vj is None or vj >= 0, f"{label}@{p}: not potentially good")
                sym = res["symbol"]
                comps = COMPONENTS[sym] if sym in COMPONENTS else int(sym[1:-1]) + 5
                require(res["f"] == res["n"] - comps + 1, f"{label}@{p}: Ogg's formula")
                if p in (2, 3):
                    additive[(label, p)] = (sym, res["n"], res["vc4"], res["f"], res["f"] - 2)
                else:
                    # tame and potentially good: the symbol is read off v(disc) mod 12
                    require({2: "II", 3: "III", 4: "IV", 6: "I0*", 8: "IV*", 9: "III*", 10: "II*"}[res["n"] % 12] == sym,
                            f"{label}@{p}: tame symbol")
            elif res["kind"] == "multiplicative":
                require(res["symbol"] == f"I{res['n']}", f"{label}@{p}: multiplicative symbol")
        require(cond == CONDUCTOR[label], f"{label}: conductor {cond} != label {CONDUCTOR[label]}")
    require(additive == ADDITIVE, f"additive cells at 2 and 3 differ from the audit table: {additive}")
    require(cells == {"good": 21, "multiplicative": 4, "additive": 11}, f"cell census {cells}")
    require(table["49a1@7"]["symbol"] == "III" and table["49a1@7"]["vdisc"] == 3, "49a1 at 7")
    # W12-P04's one printed reduction row, and its remark on the isogenous curve.
    require(ADDITIVE[("32a1", 2)] == ("I3*", 12, 6, 5, 3) and ADDITIVE[("x3-x", 2)][0] == "III", "32a1 row")
    # 32a1: the cubic T^3 + bT^2 + cT + d of Tate's step 6 has a double and a simple root, so the
    # symbol is I_m^* and not III^*; both have eight components, so Ogg's formula cannot decide.
    b, c, d = 0, 1, 0
    require([(t ** 3 + b * t * t + c * t + d) % 2 for t in (0, 1)] == [0, 0] and (3 * 1 + 2 * b * 1 + c) % 2 == 0
            and (3 * 0 + c) % 2 == 1, "32a1: double root at T = 1, simple root at T = 0")
    require(COMPONENTS["III*"] == 3 + 5, "I3* and III* both have eight components")
    minimal = {}
    for label in ("32a1", "64a1"):
        require(vp(disc[label], 2) == 12, f"{label}: v_2(disc) = 12")
        minimal[label] = not has_smaller_model(curves[label])
        require(minimal[label], f"{label}: a smaller model exists")
    require(has_smaller_model((0, 0, 0, 4 * 16, 0)), "control: the search finds the scaling of y^2 = x^3 + 4x")
    return {"table": table, "cells_at_2_and_3": cells, "minimal_by_search": minimal,
            "additive_cells": sorted(f"{k}@{p}" for k, p in additive)}


# --------------------------------------------------------------------------
# lower: explicit divisorial valuations
# --------------------------------------------------------------------------
# A cell is a valuation v of Q(E) = Q(T)(g) given by
#   * v(p) = unit, v(T) = mu on Q[T] (monomial valuation v1),
#   * optionally a key polynomial `key` with assigned value vkey > v1(key) (MacLane augmentation v2),
#   * g^2 = R1 g + R0 with v(A + B g) = min(v2(A), v2(B) + vg).
# All values are integers: multiples of v(p)/unit.  The last formula needs {1, g} to be a valuation
# basis; the reason is recorded per cell (`basis`) and tested against v2(Norm x) = 2 v(x).
# Necessity argument: the valuation ring O is a discrete valuation ring essentially of finite type
# over Z_(p) (a prime divisor), its residue field is F_p(kappa-bar) with kappa-bar a separating
# generator, so the module of differentials of O is O dpi + O dkappa (conormal sequence and
# Nakayama).  Hence every u has v(delta u / u) >= min(v(delta pi / pi), v(delta kappa)).

def ptrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def P(*c):
    return ptrim([Fr(x) for x in c])


def padd(a, b, sign=1):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else 0) + sign * (b[i] if i < len(b) else 0) for i in range(n)])


def pmul(a, b):
    if not a or not b:
        return []
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return ptrim(out)


def pdivmod(a, b):
    a = list(a)
    q = [Fr(0)] * max(0, len(a) - len(b) + 1)
    while a and len(a) >= len(b):
        c, k = a[-1] / b[-1], len(a) - len(b)
        q[k] = c
        for i, y in enumerate(b):
            a[i + k] -= c * y
        a = ptrim(a)
    return ptrim(q), a


def pder(a):
    return ptrim([i * a[i] for i in range(1, len(a))])


class Cell:
    def __init__(self, name, p, unit, mu, key, vkey, R1, R0, vg, dT, dg, basis):
        self.name, self.p, self.unit, self.mu = name, p, unit, mu
        self.key, self.vkey = (P(*key) if key else None), vkey
        self.R1, self.R0, self.vg = P(*R1), P(*R0), vg
        self.dT, self.dg = self.E(*dT), self.E(*dg)
        self.basis = basis

    @staticmethod
    def E(A=(), B=()):
        return (P(*A), P(*B))

    def v1(self, a):
        return min(self.unit * vp(c, self.p) + self.mu * i for i, c in enumerate(a) if c)

    def v2(self, a):
        require(bool(a), "valuation of zero")
        if self.key is None:
            return self.v1(a)
        best, level = None, 0
        while a:
            a, rem = pdivmod(a, self.key)
            if rem:
                val = self.v1(rem) + level * self.vkey
                best = val if best is None else min(best, val)
            level += 1
        return best

    # ring elements A + B g
    def emul(self, x, y):
        bb = pmul(x[1], y[1])
        return (padd(pmul(x[0], y[0]), pmul(bb, self.R0)),
                padd(padd(pmul(x[0], y[1]), pmul(x[1], y[0])), pmul(bb, self.R1)))

    @staticmethod
    def eadd(x, y, sign=1):
        return (padd(x[0], y[0], sign), padd(x[1], y[1], sign))

    def ev(self, x):
        vals = ([self.v2(x[0])] if x[0] else []) + ([self.v2(x[1]) + self.vg] if x[1] else [])
        require(bool(vals), "valuation of zero")
        return min(vals)

    def eder(self, x):
        return self.eadd(self.emul((pder(x[0]), pder(x[1])), self.dT), self.emul((x[1], []), self.dg))

    def conj(self, x):
        return (padd(x[0], pmul(x[1], self.R1)), [-c for c in x[1]])

    def norm(self, x):
        n = self.emul(x, self.conj(x))
        require(not n[1], "norm is not in the base field")
        return n[0]

    # field elements (ring element, polynomial denominator)
    def F(self, A=(), B=(), den=(1,)):
        return (self.E(A, B), P(*den))

    def fmul(self, x, y):
        return (self.emul(x[0], y[0]), pmul(x[1], y[1]))

    def finv(self, x):
        return (self.emul(self.conj(x[0]), (x[1], [])), self.norm(x[0]))

    def fadd(self, x, y, sign=1):
        return (self.eadd(self.emul(x[0], (y[1], [])), self.emul(y[0], (x[1], [])), sign), pmul(x[1], y[1]))

    def fder(self, x):
        num = self.eadd(self.emul(self.eder(x[0]), (x[1], [])), self.emul(x[0], self.eder((x[1], []))), -1)
        return (num, pmul(x[1], x[1]))

    def fzero(self, x):
        return not x[0][0] and not x[0][1]

    def fv(self, x):
        return self.ev(x[0]) - self.v2(x[1])

    def rate(self, x):
        return self.fv(self.fder(x)) - self.fv(x)

    def fpow(self, x, n):
        out = self.F((1,))
        for _ in range(n):
            out = self.fmul(out, x)
        return out


def cell_x3mx():
    vkey = 16 if MUT.get("lower_key_value") else 17
    dg = ((-2, 4, 3), (-3,)) if MUT.get("lower_derivation") else ((-2, 4, 3), (-2,))
    # T = s = x - 1, key psi = 3 s^2 - 2, g = h = y - s - 2, 3 h^2 + 6 (s + 2) h + (s + 2)(4 - psi) = 0
    return Cell("x3-x@2", 2, 8, 4, (-2, 0, 3), vkey, (-4, -2), (-4, -2, 2, 1), 10,
                ((4, 2), (2,)), dg,
                "in(h)^2 = theta^-5 pi0^20 with theta = in(psi^4 / s^17) transcendental: not a square, so the "
                "residue extension is purely inseparable of degree 2 and the extension of v is unique")


CELLS = {
    # name: (constructor, curve, x, y, pi, kappa, expected rate in units, generic witnesses)
    "x3-x@2": dict(curve=(0, 0, 0, -1, 0), slope=Fr(7, 8)),
    "E0@2": dict(curve=(0, 0, 0, -2, 0), slope=Fr(5, 4)),
    "27a1@3": dict(curve=(0, 0, 1, 0, -7), slope=Fr(5, 6)),
    "36a1@3": dict(curve=(0, 0, 0, 0, 1), slope=Fr(1, 4)),
    "36a1@2": dict(curve=(0, 0, 0, 0, 1), slope=Fr(1, 3)),
    "20a1@2": dict(curve=(0, 1, 0, 4, 4), slope=Fr(2, 3)),
}


def build_cells():
    out = {}
    c = cell_x3mx()
    psi, s = c.F((-2, 0, 3)), c.F((0, 1))
    h = c.F((), (1,))
    out["x3-x@2"] = dict(cell=c, x=c.F((1, 1)), y=c.F((2, 1), (1,)),
                         pi=c.fmul(psi, c.finv(c.fpow(s, 4))),
                         kappa=c.fmul(c.fmul(c.F((2,)), c.fpow(psi, 2)), c.finv(c.fmul(c.fpow(s, 8), h))),
                         named={"s": s, "psi": psi, "h": h})
    # T = t = x / y, key phi = 8 t^4 + 1, g = q with q^2 = phi
    c = Cell("E0@2", 2, 4, -3, (1, 0, 0, 0, 8), 4, (), (1, 0, 0, 0, 8), 2, ((), (-1,)), ((0, 0, 0, -16), ()),
             "in(q)^2 = theta pi0^4 with theta = in(phi / 2) transcendental: not a square; unique extension")
    t, q = c.F((0, 1)), c.F((), (1,))
    out["E0@2"] = dict(cell=c, x=c.F((1,), (1,), (0, 0, 2)), y=c.F((1,), (1,), (0, 0, 0, 2)),
                       pi=c.F((0, 2)), kappa=c.F((), (1,), (0, 0, 4)), named={"t": t, "q": q})
    # T = S = x - 3, key Phi = 4 S^3 + 108 S + 81, g = V = 2 y + 1 with V^2 = Phi + 36 S^2
    c = Cell("27a1@3", 3, 6, 8, (81, 108, 0, 4), 26, (), (81, 108, 36, 4), 13, ((), (1,)), ((54, 36, 6), ()),
             "v(V) = 13/6 lies outside the value group (1/3)Z of the base: totally ramified, unique extension")
    out["27a1@3"] = dict(cell=c, x=c.F((3, 1)), y=c.F((-1,), (1,), (2,)),
                         pi=c.F((), (1,), (9,)), kappa=c.F((81, 108, 0, 4), (), (0, 108)),
                         named={"S": c.F((0, 1)), "V": c.F((), (1,))})
    # T = u = x + 1, g = y with y^2 = u (u^2 - 3 u + 3), monomial valuation v(u) = 1/2
    c = Cell("36a1@3", 3, 4, 2, None, None, (), (0, 3, -3, 1), 3, ((), (2,)), ((3, -6, 3), ()),
             "v(y) = 3/4 lies outside the value group (1/2)Z of the base: totally ramified, unique extension")
    out["36a1@3"] = dict(cell=c, x=c.F((-1, 1)), y=c.F((), (1,)),
                         pi=c.F((), (1,), (0, 1)), kappa=c.F((0, 0, 1), (), (3,)), named={"u": c.F((0, 1))})
    # T = x, g = G = y - 1 with G^2 + 2 G = x^3, monomial valuation v(x) = 2/3
    c = Cell("36a1@2", 2, 3, 2, None, None, (-2,), (0, 0, 0, 1), 3, ((2,), (2,)), ((0, 0, 3), ()),
             "(G/2)^2 + (G/2) = x^3/4 is an Artin-Schreier equation over F_2(x^3/4): inert, unique extension")
    out["36a1@2"] = dict(cell=c, x=c.F((0, 1)), y=c.F((1,), (1,)),
                         pi=c.F((2,), (), (0, 1)), kappa=c.F((), (1,), (2,)), named={"y-1": c.F((), (1,))})
    # T = x, g = h2 = y - x - 2 with h2^2 + (2 x + 4) h2 = x^3, monomial valuation v(x) = 4/3
    c = Cell("20a1@2", 2, 3, 4, None, None, (-4, -2), (0, 0, 0, 1), 6, ((4, 2), (2,)), ((0, 0, 3), (-2,)),
             "(h2/4)^2 + (h2/4) = x^3/16 is an Artin-Schreier equation over F_2(x^3/16): inert, unique extension")
    out["20a1@2"] = dict(cell=c, x=c.F((0, 1)), y=c.F((2, 1), (1,)),
                         pi=c.F((0, 1), (), (2,)), kappa=c.F((), (1,), (4,)), named={"h2": c.F((), (1,))})
    return out


def stage_lower():
    rng = random.Random(20261211)
    out = {}
    for name, d in build_cells().items():
        c, x, y = d["cell"], d["x"], d["y"]
        a1, a2, a3, a4, a6 = CELLS[name]["curve"]
        K = lambda n: c.F((n,))
        # the relation is respected by the derivation: delta(g^2) = 2 g delta(g)
        lhs = c.eder((c.R0, c.R1))
        rhs = c.emul(c.E((), (2,)), c.dg)
        require(lhs == rhs, f"{name}: the derivation does not respect g^2 = R1 g + R0")
        # (x, y) lies on the model and delta is the invariant derivation: delta x = 2 y + a1 x + a3
        x2, x3 = c.fmul(x, x), c.fmul(c.fmul(x, x), x)
        eq = c.fadd(c.fadd(c.fmul(y, y), c.fadd(c.fmul(K(a1), c.fmul(x, y)), c.fmul(K(a3), y))),
                    c.fadd(c.fadd(x3, c.fmul(K(a2), x2)), c.fadd(c.fmul(K(a4), x), K(a6))), -1)
        require(c.fzero(eq), f"{name}: (x, y) is not on the curve")
        dx = c.fadd(c.fder(x), c.fadd(c.fadd(y, y), c.fadd(c.fmul(K(a1), x), K(a3))), -1)
        require(c.fzero(dx), f"{name}: delta x != 2 y + a1 x + a3")
        # Newton polygon of g over v2 has the single slope vg
        require(c.v2(c.R0) == 2 * c.vg and (not c.R1 or c.v2(c.R1) >= c.vg), f"{name}: Newton polygon of g")
        # valuation-basis test: v(x) = v2(Norm x) / 2 on random elements, and multiplicativity
        for _ in range(60):
            e1 = c.E([rng.randint(-9, 9) for _ in range(4)], [rng.randint(-9, 9) for _ in range(4)])
            e2 = c.E([rng.randint(-9, 9) for _ in range(3)], [rng.randint(-9, 9) for _ in range(3)])
            if (not e1[0] and not e1[1]) or (not e2[0] and not e2[1]):
                continue
            require(2 * c.ev(e1) == c.v2(c.norm(e1)), f"{name}: v(x) != v(Norm x)/2")
            require(c.ev(c.emul(e1, e2)) == c.ev(e1) + c.ev(e2), f"{name}: v is not multiplicative")
        pi, kappa = d["pi"], d["kappa"]
        require(c.fv(pi) == 1, f"{name}: pi is not a uniformizer (v = {c.fv(pi)}/{c.unit})")
        require(c.fv(kappa) == 0, f"{name}: kappa is not a unit")
        r_pi, r_kappa = c.rate(pi), c.rate(kappa)
        lam = Fr(min(r_pi, r_kappa), c.unit)
        require(lam == CELLS[name]["slope"], f"{name}: lower bound {lam} != {CELLS[name]['slope']}")
        named = {k: [fs(Fr(c.fv(v), c.unit)), fs(Fr(c.rate(v), c.unit))] for k, v in d["named"].items()}
        for k, v in d["named"].items():
            require(Fr(c.rate(v), c.unit) >= lam, f"{name}: witness {k} beats the bound")
        out[name] = {"p": c.p, "e": c.unit, "v_x": fs(Fr(c.fv(x), c.unit)), "v_y": fs(Fr(c.fv(y), c.unit)),
                     "rate_pi": fs(Fr(r_pi, c.unit)), "rate_kappa": fs(Fr(r_kappa, c.unit)),
                     "lambda_lower": fs(lam), "value_and_rate": named, "basis": c.basis}
    # W12-P04's printed data
    cells = build_cells()
    c = cells["x3-x@2"]["cell"]
    nm = cells["x3-x@2"]["named"]
    require([c.fv(nm[k]) for k in ("s", "psi", "h")] == [4, 17, 10] and c.unit == 8, "P04: v(s), v(psi), v(h)")
    require([c.rate(nm[k]) for k in ("s", "psi", "h")] == [8, 7, 7], "P04: rates 1, 7/8, 7/8")
    # the same discrete valuation ring as the dual-verified Wave 11 chart: X = s, Z - 1 = (X^2 - 6)/4,
    # varpi = (y - X - X^2)/X^2, monomial weights 1/8 and 1/4, and varpi/(Z-1)^2 = 1/kappa in the residue field
    zm1 = c.F((-6, 0, 1), (), (4,))
    varpi = c.F((2, 0, -1), (1,), (0, 0, 1))
    require(c.fv(zm1) == 1 and c.fv(varpi) == 2, "Wave 11 chart: w(Z - 1) = 1/8, w(varpi) = 1/4")
    unit = c.fmul(varpi, c.finv(c.fmul(zm1, zm1)))
    require(c.fv(unit) == 0 and c.fv(c.fadd(unit, c.finv(cells["x3-x@2"]["kappa"]), -1)) > 0,
            "Wave 11 chart: the monomial residue varpi/(Z-1)^2 is 1/kappa, a transcendental residue")
    k2 = c.fmul(cells["x3-x@2"]["kappa"], cells["x3-x@2"]["kappa"])
    theta = c.fmul(c.fpow(nm["psi"], 4), c.finv(c.fpow(nm["s"], 17)))
    require(c.fv(c.fadd(k2, theta, -1)) > 0, "kappa^2 = psi^4 / s^17 in the residue field")
    # in(h)^2 = in(-4 s / 3): the residual polynomial of h
    require(c.ev(c.eadd(c.emul(c.E((), (3,)), c.E((), (1,))), c.E((0, 4)))) > 20, "3 h^2 + 4 s has value > 5/2")
    c = cells["E0@2"]["cell"]
    nm = cells["E0@2"]["named"]
    require([c.fv(c.F((2,))), c.fv(nm["t"]), c.fv(nm["q"])] == [4, -3, 2], "P04: nu(2), nu(t), nu(q)")
    require(c.rate(nm["t"]) == 5 and c.rate(nm["q"]) == 5, "P04: shift 5")
    c = cells["27a1@3"]["cell"]
    nm = cells["27a1@3"]["named"]
    require([c.fv(nm["S"]), c.fv(c.F((81, 108, 0, 4))), c.fv(nm["V"])] == [8, 26, 13], "P04: v(S), v(Phi), v(V)")
    return out


# --------------------------------------------------------------------------
# upper: finite ultrametric case trees
# --------------------------------------------------------------------------
# Values are affine forms in named parameters (the value of a chosen function, in units of w(p)).
# A value is a pair (form, exact): `exact` means w = form, otherwise only w >= form.  Every rule is a
# consequence of the ultrametric inequality, so each leaf is a linear statement about an ordered
# abelian group with a positive element w(p); such statements hold in every rank once they hold
# over Q.  A leaf proves w(delta u / u) <= bound for one witness u on its whole region.

def a_add(f, g, sign=1):
    out = dict(f)
    for k, v in g.items():
        out[k] = out.get(k, Fr(0)) + sign * v
    return out


def a_scale(f, c):
    return {k: v * c for k, v in f.items()}


def iv(lo, hi, lo_closed=False, hi_closed=False):
    return (None if lo is None else Fr(lo), lo_closed, None if hi is None else Fr(hi), hi_closed)


def pt(v):
    return (Fr(v), True, Fr(v), True)


def tiles(ivs, lo):
    """Do the intervals cover every value >= lo (every value if lo is None)?  Only order comparisons
    with the endpoints are used, so the answer is valid in any totally ordered group."""
    ivs = sorted(ivs, key=lambda t: (t[0] is not None, t[0] or 0, not t[1]))
    l0, c0, reach, closed = ivs[0]
    if l0 is not None and (lo is None or l0 > lo or (l0 == lo and not c0)):
        return False
    for l, lc, h, hc in ivs[1:]:
        if reach is None:
            break
        if l is not None and (l > reach or (l == reach and not (lc or closed))):
            return False
        if h is None or h > reach or (h == reach and hc):
            reach, closed = h, hc or (h == reach and closed)
    return reach is None


class Ctx:
    def __init__(self, p, region):
        self.p, self.region = p, region

    def inf(self, f):
        total, attained = Fr(f.get("1", 0)), True
        for k, c in f.items():
            if k == "1" or c == 0:
                continue
            lo, lc, hi, hc = self.region[k]
            end, closed = (lo, lc) if c > 0 else (hi, hc)
            if end is None:
                return None, False
            total += c * end
            attained = attained and closed
        return total, attained

    def lt(self, f, g):
        m, attained = self.inf(a_add(g, f, -1))
        return m is not None and (m > 0 or (m == 0 and not attained))

    def le(self, f, g):
        m, _ = self.inf(a_add(g, f, -1))
        return m is not None and m >= 0

    def c(self, q):
        return ({"1": Fr(vp(q, self.p))}, True)

    def par(self, name):
        return ({"1": Fr(0), name: Fr(1)}, True)

    def mul(self, *vals):
        form, exact = {"1": Fr(0)}, True
        for v in vals:
            form, exact = a_add(form, v[0]), exact and v[1]
        return (form, exact)

    def root(self, val, k):
        return (a_scale(val[0], Fr(1, k)), val[1])

    def add(self, *vals):
        """Value of a sum: the strictly smallest exact term, else a lower bound."""
        for i, v in enumerate(vals):
            if v[1] and all(self.lt(v[0], w[0]) for j, w in enumerate(vals) if j != i):
                return (v[0], True)
        for v in vals:
            if all(self.le(v[0], w[0]) for w in vals):
                return (v[0], False)
        raise CheckFailure(f"no uniformly smallest term on {self.region}: the region needs a split")

    def poly(self, coeffs, x):
        require(x[1], "poly needs an exact argument")
        terms = [self.mul(self.c(cf), *([x] * i)) for i, cf in enumerate(coeffs) if cf]
        return terms[0] if len(terms) == 1 else self.add(*terms)

    def quad_root(self, B, C):
        """A root r of r^2 + B r + C = 0 has w(r) >= min(w(B), w(C)/2), with equality w(r) = w(C)/2
        for both roots when w(B) >= w(C)/2."""
        half = a_scale(C[0], Fr(1, 2))
        if self.le(half, B[0]):
            return (half, C[1])
        if self.le(B[0], half):
            return (B[0], False)
        raise CheckFailure(f"Newton polygon undecided on {self.region}")

    def quad_big_root(self, B, C):
        """If w(B) < w(C)/2 the two roots have the values w(B) and w(C) - w(B); return the larger."""
        require(B[1] and C[1] and self.lt(B[0], a_scale(C[0], Fr(1, 2))), "quad_big_root needs w(B) < w(C)/2")
        return (a_add(C[0], B[0], -1), True)

    def name(self, val, pname):
        """Introduce the exact value of a function as the parameter pname; val is its proved lower bound."""
        require(self.le(val[0], {"1": Fr(0), pname: Fr(1)}), f"{pname} is outside the proved range")
        return self.par(pname)

    def rate_sup(self, d, u):
        require(d[1], "the value of the derivative must be exact")
        m, attained = self.inf(a_add(u[0], d[0], -1))
        require(m is not None, "unbounded rate")
        return -m, attained


def region_text(region):
    parts = []
    for name, (lo, lc, hi, hc) in region.items():
        if lo is not None and lo == hi:
            parts.append(f"{name}={fs(lo)}")
        elif lo is None:
            parts.append(f"{name}{'<=' if hc else '<'}{fs(hi)}")
        elif hi is None:
            parts.append(f"{name}{'>=' if lc else '>'}{fs(lo)}")
        else:
            parts.append(f"{fs(lo)}{'<=' if lc else '<'}{name}{'<=' if hc else '<'}{fs(hi)}")
    return ", ".join(parts)


def leaf(fn):
    return ("leaf", fn)


def split(pname, via, cases):
    return ("split", pname, via, cases)


def run_tree(p, node, bound, region, log):
    if node[0] == "leaf":
        ctx = Ctx(p, region)
        witness, d, u = node[1](ctx)
        sup, attained = ctx.rate_sup(d, u)
        require(sup <= bound, f"leaf {region}: witness {witness} has rate up to {sup} > {bound}")
        log.append((sup, attained, witness, region))
        return
    _, pname, via, cases = node
    lo = None
    if via is not None:
        ctx = Ctx(p, region)
        val = via(ctx)
        lo, hi = ctx.inf(val[0])[0], ctx.inf(a_scale(val[0], Fr(-1)))[0]
        require(not val[1] and lo is not None and hi is not None and lo == -hi,
                f"{pname}: a split needs a constant lower bound")
    require(tiles([c[0] for c in cases], lo), f"the cases for {pname} on {region} do not cover")
    for interval, child in cases:
        run_tree(p, child, bound, {**region, pname: interval}, log)


def tree_x3mx():
    # a = w(s), s = x - 1;  y^2 = (s + 1) s (s + 2);  delta y = 3 s^2 + 6 s + 2
    def base(c):
        a = c.par("a")
        s2 = c.poly((2, 1), a)
        return a, s2, c.root(c.mul(c.poly((1, 1), a), a, s2), 2)

    def by_y(c):
        a, _, y = base(c)
        return "y", c.poly((2, 6, 3), a), y

    psi_bound = lambda c: c.poly((-2, 0, 3), c.par("a"))  # psi = 3 s^2 - 2

    def by_h(c):  # h = y - s - 2:  h^2 + 2 (s + 2) h + (s + 2)(4 - psi)/3 = 0,  delta h = psi + 4 s - 2 h
        a, s2, _ = base(c)
        d = c.name(psi_bound(c), "d")
        h = c.quad_root(c.mul(c.c(2), s2), c.mul(s2, c.add(c.c(4), d)))
        return "h", c.add(d, c.mul(c.c(4), a), c.mul(c.c(2), h)), h

    def by_psi(c):  # delta psi = 12 s y
        a, _, y = base(c)
        return "psi", c.mul(c.c(12), a, y), c.name(psi_bound(c), "d")

    last = by_h if MUT.get("upper_witness") else by_psi
    critical = [(iv(1, 2, True), leaf(by_h)), (pt(2), leaf(by_h)),
                (iv(2, Fr(17, 8), False, True), leaf(by_h)), (iv(Fr(17, 8), None, True), leaf(last))]
    if MUT.get("upper_gap"):
        del critical[1]
    return 2, split("a", None, [
        (iv(None, 0), leaf(by_y)), (pt(0), leaf(by_y)), (iv(0, Fr(1, 2)), leaf(by_y)),
        (pt(Fr(1, 2)), split("d", psi_bound, critical)),
        (iv(Fr(1, 2), 1), leaf(by_y)), (pt(1), leaf(by_y)), (iv(1, None), leaf(by_y))])


def tree_e0():
    # a = w(x);  y^2 = x (x^2 - 2);  delta y = 3 x^2 - 2;  delta t / t = -(x^2 + 2)/y for t = x/y;
    # delta (x^2 + 2) = 4 x y
    xm_bound = lambda c: c.poly((-2, 0, 1), c.par("a"))

    def by_y(c):
        a = c.par("a")
        return "y", c.poly((-2, 0, 3), a), c.root(c.mul(a, xm_bound(c)), 2)

    def crit(c):
        a = c.par("a")
        n = c.name(xm_bound(c), "n")
        return a, n, c.root(c.mul(a, n), 2)

    xp_bound = lambda c: c.add(crit(c)[1], c.c(4))  # x^2 + 2 = (x^2 - 2) + 4

    def by_t(c):
        _, n, y = crit(c)
        return "t=x/y", c.add(n, c.c(4)), y

    def by_y_crit(c):  # 3 x^2 - 2 = 3 (x^2 - 2) + 4
        _, n, y = crit(c)
        return "y", c.add(n, c.c(4)), y

    def by_t2(c):
        _, _, y = crit(c)
        return "t=x/y", c.name(xp_bound(c), "m"), y

    def by_xp(c):
        a, _, y = crit(c)
        return "x^2+2", c.mul(c.c(4), a, y), c.name(xp_bound(c), "m")

    return 2, split("a", None, [
        (iv(None, 0), leaf(by_y)), (pt(0), leaf(by_y)), (iv(0, Fr(1, 2)), leaf(by_y)),
        (pt(Fr(1, 2)), split("n", xm_bound, [
            (iv(1, 2, True), leaf(by_t)),
            (pt(2), split("m", xp_bound, [(iv(2, Fr(5, 2), True, True), leaf(by_t2)),
                                           (iv(Fr(5, 2), None, True), leaf(by_xp))])),
            (iv(2, None), leaf(by_y_crit))])),
        (iv(Fr(1, 2), None), leaf(by_y))])


def tree_27a1():
    # sg = w(S), S = x - 3;  V^2 = 4 S^3 + 36 S^2 + 108 S + 81 = Phi + 36 S^2;  delta S = V;  delta V = 6 x^2
    def by_s(c):
        sg = c.par("sg")
        return "S", c.root(c.poly((81, 108, 36, 4), sg), 2), sg

    phi_bound = lambda c: c.poly((81, 108, 0, 4), c.par("sg"))

    def crit(c):
        sg = c.par("sg")
        d = c.name(phi_bound(c), "d")
        return sg, c.root(c.add(d, c.mul(c.c(36), sg, sg)), 2)

    def by_s_crit(c):
        sg, V = crit(c)
        return "S", V, sg

    def by_v(c):
        sg, V = crit(c)
        x = c.poly((3, 1), sg)
        return "V", c.mul(c.c(6), x, x), V

    return 3, split("sg", None, [
        (iv(None, 0), leaf(by_s)), (pt(0), leaf(by_s)), (iv(0, 1), leaf(by_s)), (pt(1), leaf(by_s)),
        (iv(1, Fr(4, 3)), leaf(by_s)),
        (pt(Fr(4, 3)), split("d", phi_bound, [
            (iv(4, Fr(13, 3), True, True), leaf(by_s_crit)),
            (iv(Fr(13, 3), Fr(14, 3), True), leaf(by_v)),
            (iv(Fr(14, 3), None, True), leaf(by_v))])),
        (iv(Fr(4, 3), None), leaf(by_s))])


def tree_36a1_3():
    # a = w(u), u = x + 1;  y^2 = u (u^2 - 3 u + 3);  delta u = 2 y;  delta y = 3 x^2
    def base(c):
        a = c.par("a")
        return a, c.root(c.mul(a, c.poly((3, -3, 1), a)), 2)

    def by_u(c):
        a, y = base(c)
        return "u", c.mul(c.c(2), y), a

    def by_y(c):
        a, y = base(c)
        x = c.poly((-1, 1), a)
        return "y", c.mul(c.c(3), x, x), y

    return 3, split("a", None, [
        (iv(None, 0), leaf(by_u)), (pt(0), leaf(by_u)), (iv(0, Fr(1, 2)), leaf(by_u)),
        (pt(Fr(1, 2)), leaf(by_y)), (iv(Fr(1, 2), None), leaf(by_u))])


def tree_36a1_2():
    # b = w(G), G = y - 1;  x^3 = G (G + 2);  delta G = delta (G + 2) = 3 x^2
    gp_bound = lambda c: c.poly((2, 1), c.par("b"))

    def by_g(c):
        b = c.par("b")
        x = c.root(c.mul(b, gp_bound(c)), 3)
        return "y-1", c.mul(c.c(3), x, x), b

    def by_gp(c):
        b = c.par("b")
        gp = c.name(gp_bound(c), "c")
        x = c.root(c.mul(b, gp), 3)
        return "y+1", c.mul(c.c(3), x, x), gp

    return 2, split("b", None, [
        (iv(None, 0), leaf(by_g)), (pt(0), leaf(by_g)), (iv(0, 1), leaf(by_g)),
        (pt(1), split("c", gp_bound, [(iv(1, None, True), leaf(by_gp))])),
        (iv(1, None), leaf(by_g))])


def tree_20a1():
    # a = w(x);  y^2 = (x + 1)(x^2 + 4);  delta y = 3 x^2 + 2 x + 4;
    # h2 = y - x - 2 and its conjugate -y - x - 2 are the roots of T^2 + (2 x + 4) T - x^3,
    # with delta H = +-(3 x^2 - 2 H) for either root H
    def by_y(c):
        a = c.par("a")
        return "y", c.poly((4, 2, 3), a), c.root(c.mul(c.poly((1, 1), a), c.poly((4, 0, 1), a)), 2)

    def coeffs(c):
        a = c.par("a")
        return a, c.mul(c.c(2), c.poly((2, 1), a)), c.mul(a, a, a)

    def by_h(c):
        a, B, C = coeffs(c)
        h = c.quad_root(B, C)
        return "h2", c.add(c.mul(c.c(3), a, a), c.mul(c.c(2), h)), h

    def by_big(c):
        a, B, C = coeffs(c)
        h = c.quad_big_root(B, C)
        return "h2 or its conjugate", c.add(c.mul(c.c(3), a, a), c.mul(c.c(2), h)), h

    return 2, split("a", None, [
        (iv(None, 0), leaf(by_y)), (pt(0), leaf(by_y)), (iv(0, 1), leaf(by_h)), (pt(1), leaf(by_h)),
        (iv(1, Fr(4, 3), False, True), leaf(by_h)), (iv(Fr(4, 3), None), leaf(by_big))])


TREES = {"x3-x@2": tree_x3mx, "E0@2": tree_e0, "27a1@3": tree_27a1,
         "36a1@3": tree_36a1_3, "36a1@2": tree_36a1_2, "20a1@2": tree_20a1}
P04_K = {"E0@2": (2, 3, 4, 5, 7, 8, 9, 10), "x3-x@2": (1, 2, 3, 4, 5, 6, 7, 7),
         "20a1@2": (1, 2, 2, 3, 4, 4, 5, 6), "36a1@2": (1, 1, 1, 2, 2, 2, 3, 3),
         "27a1@3": (1, 2, 3, 4, 5, 5, 6, 7), "36a1@3": (1, 1, 1, 1, 2, 2, 2, 2)}


def stage_upper():
    # the identities the trees use, as polynomial identities
    s, h, x, y, S, V, u, G = sp.symbols("s h x y S V u G")
    psi = 3 * s ** 2 - 2
    xs, ys = s + 1, h + s + 2
    ident = [
        3 * (ys ** 2 - xs ** 3 + xs) - (3 * h ** 2 + 6 * (s + 2) * h + (s + 2) * (4 - psi)),      # curve in (s, h)
        (3 * xs ** 2 - 1 - 2 * ys) - (psi + 4 * s - 2 * h),                                      # delta h
        xs ** 3 - xs - (s + 1) * s * (s + 2), 3 * xs ** 2 - 1 - (3 * s ** 2 + 6 * s + 2),          # y^2, delta y
        (2 * (x ** 3 - 2 * x) - x * (3 * x ** 2 - 2)) + x * (x ** 2 + 2),                         # E0: y^2 delta t / t
        (3 * x ** 2 - 2) - (3 * (x ** 2 - 2) + 4),
        4 * (S + 3) ** 3 - 27 - (4 * S ** 3 + 108 * S + 81 + 36 * S ** 2),                         # 27a1: V^2
        (u - 1) ** 3 + 1 - u * (u ** 2 - 3 * u + 3),                                             # 36a1 at 3
        (G + 1) ** 2 - 1 - G * (G + 2),                                                          # 36a1 at 2
        x ** 3 + x ** 2 + 4 * x + 4 - (x + 1) * (x ** 2 + 4),                                     # 20a1
        ((h + x + 2) ** 2 - (x ** 3 + x ** 2 + 4 * x + 4)) - (h ** 2 + (2 * x + 4) * h - x ** 3),
        (3 * x ** 2 + 2 * x + 4 - 2 * (h + x + 2)) - (3 * x ** 2 - 2 * h),
    ]
    require(all(sp.expand(e) == 0 for e in ident), "an identity used by the case trees fails")
    # the cover test itself: a missing point, a missing end and a late start must all be rejected
    require(tiles([iv(None, 0), pt(0), iv(0, None)], None) and not tiles([iv(None, 0), iv(0, None)], None)
            and not tiles([iv(None, 0), pt(0)], None) and not tiles([iv(1, 2, False), iv(2, None, True)], 1)
            and tiles([iv(1, 2, True, True), iv(2, None)], 1) and not tiles([iv(0, None, True)], None),
            "interval cover test")
    out = {}
    for name, build in TREES.items():
        lam = CELLS[name]["slope"]
        bound = lam - Fr(1, 1000) if MUT.get("upper_bound") and name == "x3-x@2" else lam
        p, tree = build()
        log = []
        run_tree(p, tree, bound, {}, log)
        top = max(r[0] for r in log)
        require(top == lam and any(r[0] == lam and r[1] for r in log), f"{name}: the tree is not tight at {lam}")
        ks = tuple(ceil_frac(m * lam) for m in range(1, 9))
        require(ks == P04_K[name], f"{name}: thresholds {ks} != W12-P04 {P04_K[name]}")
        out[name] = {"lambda_upper": fs(lam), "leaves": len(log),
                     "witnesses": sorted({r[2] for r in log}), "k_1_to_8": list(ks),
                     "critical": sorted({r[2] for r in log if r[0] == lam and r[1]}),
                     "leaf_table": [[region_text(r[3]), r[2], fs(r[0]), "attained" if r[1] else "not attained"] for r in log]}
    # outside the critical chart of x^3 - x the single witness y already gives 1/2 (W12-P04 says "at most 3/4")
    require(max(Fr(r[2]) for r in out["x3-x@2"]["leaf_table"] if "d" not in r[0]) == Fr(1, 2), "x^3 - x outside the critical chart")
    # W12-P04 prints one formula for w(h) and w(delta h / h) on 2 <= w(psi) <= 9/4; at both ends it is only a bound
    c = Ctx(2, {"a": pt(Fr(1, 2)), "d": pt(2)})
    require(not c.add(c.c(4), c.par("d"))[1], "at w(psi) = 2 the value of 4 - psi is not determined")
    c = Ctx(2, {"a": pt(Fr(1, 2)), "d": pt(Fr(9, 4))})
    require(not c.add(c.par("d"), c.mul(c.c(4), c.par("a")), c.mul(c.c(2), ({"1": Fr(5, 4)}, True)))[1],
            "at w(psi) = 9/4 two terms of delta h tie")
    k = lambda lam, m: ceil_frac(m * Fr(lam))
    first = lambda l1, l2: next(m for m in range(1, 200) if k(l1, m) != k(l2, m))
    require(first(Fr(3, 4), Fr(7, 8)) == 4 and first(1, Fr(7, 8)) == 8, "first separating m for 3/4 and for 1")
    require((k(Fr(3, 4), 4), k(Fr(7, 8), 4), k(Fr(7, 8), 8)) == (3, 4, 7), "the two refutations")
    out["separation"] = {"3/4 vs 7/8": 4, "1 vs 7/8": 8}
    return out


# --------------------------------------------------------------------------
# laws
# --------------------------------------------------------------------------
OPEN_CELLS = ["24a1@2", "32a1@2", "64a1@2", "128a1@2", "256a1@2"]
P04_STABLE_BOUNDS = [Fr(2, 3), Fr(1), Fr(1), Fr(2, 3), Fr(3, 4)]
P04_CANDIDATES = [Fr(3, 4), Fr(5, 4), Fr(4, 3), Fr(13, 12), Fr(5, 4)]


def stage_laws():
    laws = {
        "S=(vdisc+Sw)/12": lambda n, f, sw: Fr(n + sw, 12),
        "(f+2)/8": lambda n, f, sw: Fr(f + 2, 8),
        "stable+1/2": lambda n, f, sw: Fr(n, 12) + Fr(1, 2),
        "stable=vdisc/12": lambda n, f, sw: Fr(n, 12),
    }
    rows, fits = {}, {k: [] for k in laws}
    for (label, p), (sym, n, vc4, f, sw) in ADDITIVE.items():
        key = f"{label}@{p}"
        vals = {k: fn(n, f, sw) for k, fn in laws.items()}
        actual = CELLS.get(key, {}).get("slope")
        rows[key] = {"symbol": sym, "vdisc": n, "f": f, "swan": sw, "actual": fs(actual) if actual else "open",
                     **{k: fs(v) for k, v in vals.items()}}
        if actual is not None:
            require(actual >= vals["stable=vdisc/12"], f"{key}: base slope below the stable slope")
            for k, v in vals.items():
                if v == actual:
                    fits[k].append(key)
    certified = sorted(CELLS)
    expected = {
        "S=(vdisc+Sw)/12": sorted(set(certified) - {"x3-x@2"}),
        "(f+2)/8": ["E0@2", "x3-x@2"],
        "stable+1/2": ["E0@2"],
        "stable=vdisc/12": ["20a1@2", "36a1@2", "36a1@3"],
    }
    if MUT.get("law_universal"):
        expected["S=(vdisc+Sw)/12"] = certified
    require({k: sorted(v) for k, v in fits.items()} == expected, f"law fits changed: {fits}")
    # W12-P04's Discriminant-Swan table: proposed slope column, and its stable column
    require([rows[k]["S=(vdisc+Sw)/12"] for k in ("x3-x@2", "E0@2", "20a1@2", "36a1@2", "27a1@3", "36a1@3")]
            == ["3/4", "5/4", "2/3", "1/3", "5/6", "1/4"], "P04 proposed column")
    require([rows[k]["stable=vdisc/12"] for k in ("E0@2", "x3-x@2", "27a1@3")] == ["3/4", "1/2", "3/4"], "P04 stable column")
    # open cells: P04's bounds are the stable slopes, its candidates are the S values
    stable = [Fr(ADDITIVE[tuple_key(k)][1], 12) for k in OPEN_CELLS]
    svals = [laws["S=(vdisc+Sw)/12"](*[ADDITIVE[tuple_key(k)][i] for i in (1, 3, 4)]) for k in OPEN_CELLS]
    cvals = [laws["(f+2)/8"](*[ADDITIVE[tuple_key(k)][i] for i in (1, 3, 4)]) for k in OPEN_CELLS]
    require(stable == P04_STABLE_BOUNDS and svals == P04_CANDIDATES, "P04 open-cell bounds and candidates")
    below = [k for k, c, s in zip(OPEN_CELLS, cvals, stable) if c < s]
    require(below == ["24a1@2", "32a1@2"], "(f+2)/8 falls below the stable bound exactly at 24a1 and 32a1")
    out = {"rows": rows, "fits": {k: sorted(v) for k, v in fits.items()},
           "open": {k: {"stable_lower": fs(s), "S_candidate": fs(v), "(f+2)/8": fs(c)}
                    for k, s, v, c in zip(OPEN_CELLS, stable, svals, cvals)},
           "(f+2)/8_below_stable": below}

    # 27a1: good reduction over Q_3(xi, s) with xi^4 = 3, 4 s^3 = 1 (e = 12, f = 1)
    X, Y, a, r, al, s = sp.symbols("X Y a r al s")
    expr = sp.expand((a ** 3 * Y + al * a ** 2 * X) ** 2 - (4 * (a ** 2 * X + r) ** 3 - 27))
    expr = sp.expand(expr.subs(al ** 2, 3 * r).subs(r ** 3, sp.Rational(27, 4)))
    target = a ** 6 * Y ** 2 + 2 * al * a ** 5 * X * Y - 4 * a ** 6 * X ** 3 - 9 * r * a ** 4 * X ** 2 - 12 * r ** 2 * a ** 2 * X
    require(sp.expand(expr - target) == 0, "27a1: transformed equation")
    require(sp.expand(((6 * s ** 2) ** 2 - 9 * s) - 9 * s * (4 * s ** 3 - 1)) == 0, "27a1: alpha = 6 s^2 lies in Q_3(s)")
    require(sorted({pow(u, 3, 9) for u in range(9) if u % 3}) == [1, 8] and pow(4, -1, 9) == 7,
            "1/4 is not a cube in Z_3, so 4 s^3 = 1 is a ramified cubic")
    w = {"3": 12, "a": 9, "r": 12, "al": 12}  # normalised by w(3) = e = 12; a = xi^3, alpha^2 = 3 r
    coeff = {"2al/a": w["al"] - w["a"], "9r/a^2": 2 * w["3"] + w["r"] - 2 * w["a"],
             "12r^2/a^4": w["3"] + 2 * w["r"] - 4 * w["a"]}
    require(coeff == {"2al/a": 3, "9r/a^2": 18, "12r^2/a^4": 0}, "27a1: integral coefficients")
    disc = invariants(CURVES["27a1"])[6]
    require(disc == -3 ** 9 and 12 * vp(disc, 3) - 12 * w["a"] == 0, "27a1: transformed discriminant is a unit (-1)")
    require(Fr(w["a"], 12) == Fr(vp(disc, 3), 12) == Fr(3, 4), "27a1: v_w(omega_good/omega) = 9, stable slope 3/4")
    out["27a1_good_model"] = {"e": 12, "coefficient_values": coeff, "v_w(omega_good/omega)": 9}

    # mass of E0 with omega = dx/(2y): product of the real and imaginary periods of a rectangular lattice
    mpmath.mp.dps = 30
    real = mpmath.quad(lambda t: 1 / mpmath.sqrt(t ** 3 - 2 * t), [mpmath.sqrt(2), 2, 10, mpmath.inf])
    imag = mpmath.quad(lambda t: 1 / mpmath.sqrt(2 * t - t ** 3), [0, 1, mpmath.sqrt(2)])
    claim = mpmath.gamma(mpmath.mpf(1) / 4) ** 4 / (8 * mpmath.sqrt(2) * mpmath.pi)
    lemn = mpmath.pi / mpmath.agm(1, mpmath.sqrt(2))
    require(abs(mpmath.re(real * imag) - claim) < mpmath.mpf(10) ** -12, "mass of E0 by direct quadrature")
    # x = sqrt(2) / sin^2 and x = sqrt(2) sin^2 turn both periods into the same smooth integral
    smooth = mpmath.quad(lambda t: mpmath.mpf(2) ** mpmath.mpf("0.75") / mpmath.sqrt(1 + mpmath.sin(t) ** 2), [0, mpmath.pi / 2])
    require(abs(smooth - real) < mpmath.mpf(10) ** -12 and abs(smooth ** 2 - claim) < mpmath.mpf(10) ** -25,
            "mass of E0 by the smooth form of the period integral")
    require(abs(lemn ** 2 / mpmath.sqrt(2) - claim) < mpmath.mpf(10) ** -25, "mass of E0 by the lemniscate constant")
    out["mass_E0"] = float(claim)
    # the printed endpoint has no term at 7, but 49a1 has additive reduction there
    out["endpoint_formula_omits"] = {"49a1@7": "stable slope 1/4 > 0"}
    require(invariants(CURVES["49a1"])[6] == -7 ** 3, "49a1 discriminant")
    return out


def tuple_key(key):
    label, p = key.split("@")
    return (label, int(p))


# --------------------------------------------------------------------------
# graph
# --------------------------------------------------------------------------
UNARY = [("AbcInequalityRelative", "AbcInequalityFields"), ("EffectiveMordell", "MordellPlaneCurves"),
         ("SzpiroConjectureSharp", "SzpiroConjecture"), ("EffectiveFaltingsCosets", "EffectiveFaltings"),
         ("UniformMordellCountSharp", "UniformMordellCount"), ("ArtinHolomorphy", "DedekindConjecture"),
         ("EffectiveSubspace", "EffectiveRidout"), ("MordellPlaneCurves", "EffectiveMordell"),
         ("UniformBombieriLang", "UniformMordellCount"), ("EffectiveSubspace", "FueterPolyaExplicit")]
JOINT = [(("BombieriLangHeights", "BombieriLangConjecture"), "BombieriLangHypersurface"),
         (("AbcInequalityFields", "AbcInequalityRationals"), "SzpiroConjectureSharp")]
SEEDS = """AbcInequalityRationals AbcInequalityRelative ArtinHolomorphy BogomolovMiyaokaYau
BombieriLangConjecture BombieriLangHeights ClassGroupsAndFields EffectiveFaltingsCosets
EffectiveMordell EffectiveMordellSharp EffectiveRoth EffectiveShafarevich EffectiveSubspace
ErdosSzemeredi ExtendedRiemannHypothesis FourTermEquation FueterPolyaConjecture HeightConjecture
LangSilvermanConjecture PolynomialValues SerreUniformityQuestion ShafarevichVarieties
SharpMordellConjecture SkolemPositivity SkolemProblem TorsionConjecture UniformBombieriLang
UniformMordellCountSharp VojtaConjecture ZilberPinkConjecture ZilberPinkHeights""".split()
W11_01 = ("EffectiveSubspace", "FueterPolyaExplicit")
R8 = ("MordellPlaneCurves", "EffectiveMordell")
R9 = ("UniformBombieriLang", "UniformMordellCount")
# W12-P16 section 7: endpoints lost with each generator, other than the generator itself
P16_LOST = {
    "AbcInequalityRationals": {"SzpiroConjectureSharp", "SzpiroConjecture"},
    "AbcInequalityRelative": {"AbcInequalityFields", "SzpiroConjectureSharp", "SzpiroConjecture"},
    "ArtinHolomorphy": {"DedekindConjecture"},
    "BombieriLangConjecture": {"BombieriLangHypersurface"},
    "BombieriLangHeights": {"BombieriLangHypersurface"},
    "EffectiveFaltingsCosets": {"EffectiveFaltings"},
    "EffectiveMordell": {"MordellPlaneCurves"},
    "EffectiveSubspace": {"EffectiveRidout", "FueterPolyaExplicit"},
}


def closure(seed, unary, joint):
    reached = set(seed)
    while True:
        new = {b for a, b in unary if a in reached}
        new.update(b for args, b in joint if set(args) <= reached)
        if new <= reached:
            return reached
        reached |= new


def graph_summary(nodes, unary, joint):
    reach = {v: closure([v], unary, []) for v in nodes}
    comps = {frozenset(w for w in nodes if w in reach[v] and v in reach[w]) for v in nodes}
    incoming = {v: {a for a, b in unary if b == v} | {a for args, b in joint if b == v for a in args} for v in nodes}
    sources = [c for c in comps if all(incoming[v] <= c for v in c)]
    reps = sorted(min(c) for c in sources)
    # every generating set meets every source component, and one representative of each suffices
    return {"sccs": len(comps), "generators": len(sources),
            "sufficient": closure(reps, unary, joint) == set(nodes), "sources": sources}


def stage_graph():
    nodes = sorted(p.stem for p in STMT.glob("*.lean"))
    unary = [e for e in UNARY if not (MUT.get("graph_edge") and e == W11_01)]
    require(len(nodes) == 41 and {x for e in UNARY for x in e} | {x for a, b in JOINT for x in (*a, b)} <= set(nodes),
            "graph vertices are archive stems")
    full = closure(SEEDS, unary, JOINT)
    working = graph_summary(nodes, unary, JOINT)
    require(len(SEEDS) == 31 and full == set(nodes), "the 31 seeds do not reach all 41 endpoints")
    require((working["sccs"], working["generators"], working["sufficient"]) == (40, 31, True), f"working graph {working}")
    cycle = [sorted(c) for c in {frozenset(w for w in nodes if w in closure([v], unary, []) and v in closure([w], unary, []))
                                 for v in nodes} if len(c) > 1]
    require(cycle == [["EffectiveMordell", "MordellPlaneCurves"]], "the only nontrivial component")
    require({min(c) for c in working["sources"]} == {s for s in SEEDS}, "source components are the seeds")
    before = graph_summary(nodes, [e for e in UNARY if e != W11_01], JOINT)
    require((before["sccs"], before["generators"], before["sufficient"]) == (40, 32, True), "registered graph before W11-01")
    no_geo = [e for e in UNARY if e not in (R8, R9)]
    geo = graph_summary(nodes, no_geo, JOINT)
    require(geo["sccs"] == 41 and geo["generators"] == 31 and closure(SEEDS, no_geo, JOINT) == set(nodes),
            "graph without R8 and R9")
    lost = {}
    for s in SEEDS:
        gone = full - closure(set(SEEDS) - {s}, unary, JOINT)
        require(s in gone, f"dropping {s} loses nothing")
        require(gone - {s} == P16_LOST.get(s, set()), f"drop certificate for {s}: {sorted(gone)}")
        lost[s] = len(gone)
    # one-premise controls for the two joint rules
    for args, target in JOINT:
        for one in args:
            require(target not in closure([one], unary, JOINT), f"{one} alone reaches {target}")
        require(target in closure(args, unary, JOINT), f"{args} do not reach {target}")
    require("SzpiroConjectureSharp" not in closure(["AbcInequalityRelative"], unary, JOINT)
            and "SzpiroConjecture" in closure(["AbcInequalityRelative", "AbcInequalityRationals"], unary, JOINT)
            and closure(["EffectiveSubspace"], unary, JOINT) == {"EffectiveSubspace", "EffectiveRidout", "FueterPolyaExplicit"},
            "prompt controls")
    return {"vertices": 41, "sccs": 40, "generators_with_W11_01": 31, "generators_before_W11_01": 32,
            "without_R8_R9": {"sccs": 41, "generators": 31}, "drop_certificates": 31,
            "multi_endpoint_drops": sum(1 for v in lost.values() if v > 1)}


# --------------------------------------------------------------------------
# numerics
# --------------------------------------------------------------------------
def stage_numerics():
    out = {}
    # abc over fields: fixed-degree constant 2^2^B against all-degrees constant 2^2^2^A
    fact = math.factorial
    for d in range(1, 8):
        for n in range(0, 8):
            A = fact(d + 3) ** (80 * (d + 1)) * (n + 2) ** (d + 1)
            B = fact(d + 3) ** 160 * (n + 2) ** 2
            require(B <= A and (A == B) == (d == 1), f"abc exponents at d={d}, n={n}")
    for n in range(0, 8):  # the degree-zero row of the response; no number field has degree 0
        A, B = 6 ** 80 * (n + 2), 6 ** 160 * (n + 2) ** 2
        require(B == A * A and A >= 2 * 6 ** 80 and 2 * A.bit_length() <= A, "abc degree-zero arithmetic")
    out["abc"] = {"d>=1": "B <= A <= 2^A", "d=1": "A = B", "d=0": "B = A^2 <= 2^A, vacuous"}

    # class groups: 2^(7 (q+4)^4) (g+1)^6 <= 2^((g+2)^27) for q = g and q = (g+1) g
    coeffs = [math.comb(27, k) * 2 ** (27 - k) - (7 * math.comb(8, k) * 2 ** (8 - k) if k <= 8 else 0) - (6 if k <= 1 else 0)
              for k in range(28)]
    g = sp.symbols("g")
    require(sp.Poly((g + 2) ** 27 - 7 * (g + 2) ** 8 - 6 * (g + 1), g).all_coeffs()[::-1] == coeffs, "expansion")
    require(min(coeffs) == 1 and coeffs[27] == 1 and all(c > 0 for c in coeffs), "all coefficients positive, least 1")
    for gg in range(0, 120):
        for q in (gg, (gg + 1) * gg):
            require(q + 4 <= (gg + 2) ** 2 and (gg + 1) ** 6 <= 2 ** (6 * (gg + 1))
                    and 7 * (q + 4) ** 4 + 6 * (gg + 1) <= (gg + 2) ** 27, f"class-group chain at g={gg}")
    out["class_groups"] = {"min_coefficient": 1, "positive_coefficients": 28}

    # Serre: exponents of 2 of the three thresholds
    c_serre = 262144 if MUT.get("serre_threshold") else 252500
    e_large = lambda d: 2 ** (2 ** 20) + 4 * math.log2(d)             # log2 of 2^2^2^20 d^4
    e_serre_min = lambda d: 2 ** (c_serre * 2 ** d + 8)               # log2 of the first factor
    near_serre = 2 ** (c_serre * 4 + 8) + 120 * 2                     # d = 2, |disc| = 5: (2 + 2)^120 = 2^240
    near_large = 2 ** (2 ** 20) + 4                                   # d = 2: 2^2^2^20 * 16
    require(int(math.log2(5)) == 2 and c_serre * 4 + 8 == 1010008 and near_serre < near_large,
            "near miss at d = 2, |disc| = 5: the Serre threshold is the smaller one")
    require(all(2 ** 20 + 4 * d <= c_serre * 2 ** d + 8 for d in range(3, 400)), "d >= 3: LargeImage threshold is below")
    require(2 ** 20 + 4 * 2 > c_serre * 4 + 8 and 2 ** 20 + 4 > c_serre * 2 + 8, "d = 1, 2: it is not")
    require(all(2 ** 20 + 4 * d <= 360 * d * d + 13 + 2 ** 21 for d in range(1, 400)) and 360 + 13 > 21,
            "LargeImage threshold below the StrongUniformity threshold")
    require(c_serre * 2 + 8 > 161, "d = 1: the rational threshold 2^2^161 is below the Serre threshold")
    out["serre"] = {"near_miss_exponents": ["2^1010008+240", "2^1048576+4"], "follows_from_large_image": "finrank >= 3",
                    "follows_from_rational_clause": "finrank = 1", "independent": "finrank = 2"}

    # BMY: the 277.a model
    x, y, u, v = sp.symbols("x y u v")
    hx = x ** 3 + x ** 2 + x + 1
    Pm = y ** 2 + hx * y + x ** 2 + x
    Qm = v ** 2 + (1 + u + u ** 2 + u ** 3) * v + u ** 4 + u ** 5
    require(sp.expand(sp.cancel(u ** 6 * Pm.subs({x: 1 / u, y: v / u ** 3})) - Qm) == 0, "overlap identity")
    D = sp.expand(hx ** 2 - 4 * (x ** 2 + x))
    require(sp.discriminant(D, x) == 1134592 == 2 ** 12 * 277, "disc(D)")
    # characteristic 2, geometric points: dP/dy = (x+1)^3 forces x = 1, where dP/dx = 1; same at infinity
    require(sp.Poly(hx - (x + 1) ** 3, x, modulus=2).is_zero and sp.Poly(1 + u + u ** 2 + u ** 3 - (1 + u) ** 3, u, modulus=2).is_zero,
            "h = (x+1)^3 mod 2")
    px, qu = sp.diff(Pm, x), sp.diff(Qm, u)
    require(sp.Poly(px.subs(x, 1), y, modulus=2) == sp.Poly(1, y, modulus=2)
            and sp.Poly(qu.subs(u, 1), v, modulus=2) == sp.Poly(1, v, modulus=2), "smooth over the closure of F_2")
    # characteristic 277, geometric points: singular points are the multiple roots of D
    gcd = sp.Poly(D, x, modulus=277).gcd(sp.Poly(sp.diff(D, x), x, modulus=277))
    require(gcd.degree() == 1 and gcd.eval(22) % 277 == 0, "gcd(D, D') = x - 22 mod 277")
    q = 277
    f1 = lambda a, b: (b * b + (a ** 3 + a * a + a + 1) * b + a * a + a) % q
    f1x = lambda a, b: ((3 * a * a + 2 * a + 1) * b + 2 * a + 1) % q
    f1y = lambda a, b: (2 * b + a ** 3 + a * a + a + 1) % q
    f2 = lambda a, b: (b * b + (1 + a + a * a + a ** 3) * b + a ** 4 + a ** 5) % q
    f2u = lambda a, b: ((1 + 2 * a + 3 * a * a) * b + 4 * a ** 3 + 5 * a ** 4) % q
    f2v = lambda a, b: (2 * b + 1 + a + a * a + a ** 3) % q
    sing1 = [(a, b) for a in range(q) for b in [(-(a ** 3 + a * a + a + 1) * 139) % q] if f1(a, b) == 0 and f1x(a, b) == 0]
    sing2 = [(a, b) for a in range(q) for b in [(-(1 + a + a * a + a ** 3) * 139) % q] if f2(a, b) == 0 and f2u(a, b) == 0]
    require(all(f1y(a, b) == 0 for a, b in sing1) and sing1 == [(22, 101)] and sing2 == [(63, 103)], "the node")
    require((22 * 63) % q == 1 and (101 * pow(63, 3, q)) % q == 103, "the two charts name the same point")
    pxx = ((6 * 22 + 2) * 101 + 2) % q
    tangent = ((3 * 22 * 22 + 2 * 22 + 1) ** 2 - 2 * pxx) % q
    require(tangent == 153 and pow(153, (q - 1) // 2, q) == q - 1, "tangent discriminant 153 is a non-residue")
    val = 101 * 101 + (22 ** 3 + 22 * 22 + 22 + 1) * 101 + 22 * 22 + 22
    require(val % q == 0 and (val // q) % q == 228, "smoothing coefficient 228")
    out["bmy_277"] = {"disc_D": 1134592, "node": [22, 101], "tangent_discriminant": 153, "smoothing": 228}
    # elementary identities quoted by the response: BMY 4 -> 2, Riemann-Roch ranks, tricanonical data, Gram matrices
    for gg in range(2, 60):
        require(Fr(2 * gg + 1, gg - 1) * (2 * gg - 2) == 4 * gg + 2, "BMY delta coefficient")
        require(3 * (2 * gg - 2) == 6 * gg - 6 and 3 * (2 * gg - 2) - gg + 1 == 5 * gg - 5, "tricanonical degree and rank")
        require(all(mm * (2 * gg - 2) - gg + 1 == (2 * mm - 1) * (gg - 1) for mm in range(2, 12)), "pluricanonical rank")
    require(all(1 * (N * N + 1) - N * N == 1 for N in range(0, 50)), "Gram matrices of determinant 1")

    # Shafarevich: Szpiro -> Count with G1(k) = G(k) + k + 2
    for dk in range(1, 9):
        for k in range(3, 14):
            mono = max(math.comb(n + d - 1, d) for d in range(3, k + 1) for n in [k - d] if n >= 1) if k > 3 else 1
            require(mono <= 2 ** (k - 1), "monomial count")
            for H in (1, 2, 7, 10 ** 3, 10 ** 9):
                # log #{x in K : logHeight1 x <= H} <= (dk + 1)(H + dk + 2), via Mahler measure and the
                # coefficients of the minimal polynomial; then raise to the number of monomials
                log_count = math.log(dk) + (dk + 1) * math.log(2 ** (dk + 1) * math.e ** min(H, 600) + 1) + (dk + 1) * max(0, H - 600)
                require(log_count <= (dk + 1) * (H + dk + 2), "Northcott count")
                require(2 ** (k - 1) * (dk + 1) * (H + dk + 2) <= (2 * dk) ** (k + 2) * H, "Count exponent")
    for B in range(1, 40):  # the count for K = Q: fractions of height <= B
        cnt = 1 + 2 * sum(1 for a in range(1, B + 1) for b in range(1, B + 1) if math.gcd(a, b) == 1)
        require(cnt <= (4 * B + 1) ** 2, "rational points of bounded height")
    out["shafarevich"] = {"G1": "G(k) + k + 2"}

    # Lang-Silverman: Minkowski's second theorem gives prod q(Q_i) <= (4^r / V_r^2) det <= r^r det
    mpmath.mp.dps = 30
    worst = 0
    for r in range(1, 80):
        ratio = mpmath.mpf(4) ** r * mpmath.gamma(mpmath.mpf(r) / 2 + 1) ** 2 / mpmath.pi ** r / mpmath.mpf(r) ** r
        require(ratio <= 1 + mpmath.mpf(10) ** -25, f"Minkowski constant at r={r}")
        worst = max(worst, float(ratio))
    require(abs(worst - 1) < 1e-12, "equality only at r = 1")
    out["minkowski"] = {"max_ratio": 1.0, "at": 1}
    return out


# --------------------------------------------------------------------------
# slope
# --------------------------------------------------------------------------
def stage_slope():
    rows = {}
    for k in list(range(5, 41)) + [60, 100, 250, 1000]:
        lam = 2 ** k
        j = Fr(256 * (lam * lam - lam + 1) ** 3, lam * lam * (lam - 1) ** 2)
        num, den = j.numerator, j.denominator
        require(num == (lam * lam - lam + 1) ** 3 and den == 2 ** (2 * k - 8) * (lam - 1) ** 2, "j in lowest terms")
        require(num > den and num.bit_length() == 6 * k, "h(j) = log num, with 2^(6k-1) <= num < 2^(6k)")
        require(2 ** (2 * k + 7) * den < num < 2 ** (2 * k + 9) * den, "log|j| lies between (2k+7) and (2k+9) log 2")
        require(den.bit_length() - 1 in (4 * k - 9, 4 * k - 8), "the finite places carry about 4k log 2")
        a = (0, -(1 + lam), 0, lam, 0)  # y^2 = x (x - 1)(x - lam)
        b2, b4, b6, b8, c4, c6, disc = invariants(a)
        require(disc == 16 * lam * lam * (lam - 1) ** 2 and Fr(c4 ** 3, disc) == j, "discriminant and j of the model")
        if k <= 14:
            for p in prime_factors(lam - 1):
                res = tate(a, p)
                require(res["kind"] == "multiplicative" and res["n"] == 2 * vp(lam - 1, p), f"k={k}: reduction at {p}")
            require(3 * vp(c4, 2) - vp(disc, 2) == 8 - 2 * k < 0, "potentially multiplicative at 2")
        # good reduction outside 2 (2^k - 1): sum of log p over bad primes <= log(2 (2^k - 1)) < (k + 1) log 2
        height_bits = Fr(num.bit_length() - 1)          # lower bound for h(j) / log 2
        arch_bits = Fr(2 * k + 9)                       # upper bound for log|j| / log 2
        true_ratio = height_bits / 12 / (k + 1)
        p16_ratio = arch_bits / 12 / k
        if MUT.get("slope_archimedean"):
            true_ratio = p16_ratio
        rows[k] = (true_ratio, p16_ratio)
        if k >= 60:
            require(true_ratio > Fr(49, 100), f"k={k}: main-term ratio above 0.49")
        if k >= 23:
            require(p16_ratio < Fr(1, 5), f"k={k}: the archimedean reading stays below 0.2")
        # stable Faltings height, main terms: (h(j) - 6 log(log|j| / 2 pi)) / 12; the remainder is bounded
        hj = math.log(2) * (6 * k - 1)
        corr = 6 * math.log(math.log(2) * (2 * k + 9) / (2 * math.pi))
        est = (hj - corr) / 12 / ((k + 1) * math.log(2))
        if k == 60:
            require(est > 0.45, "corrected ratio at k = 60")
        if k == 1000:
            require(est > 0.49, "corrected ratio at k = 1000")
    require(all(rows[k][0] < Fr(1, 2) for k in rows), "the ratio approaches 1/2 from below")
    return {"k=1000": {"height_ratio_lower_bound": float(rows[1000][0]), "archimedean_only": float(rows[1000][1])},
            "limit_with_heights": "1/2", "limit_with_log_abs_j": "1/6", "family": "y^2 = x(x-1)(x-2^k), 1 + (2^k - 1) = 2^k"}


# --------------------------------------------------------------------------
# text
# --------------------------------------------------------------------------
CONJUNCTS = {
    "AbcInequalityFields": (82, 3), "AbcInequalityRationals": (46, 1), "AbcInequalityRelative": (67, 2),
    "ArtinHolomorphy": (57, 1), "BogomolovMiyaokaYau": (320, 7), "BombieriLangConjecture": (223, 2),
    "BombieriLangHeights": (424, 3), "BombieriLangHypersurface": (190, 3), "ClassGroupsAndFields": (137, 2),
    "DedekindConjecture": (22, 2), "EffectiveFaltings": (119, 2), "EffectiveFaltingsCosets": (428, 3),
    "EffectiveMordell": (106, 2), "EffectiveMordellSharp": (121, 2), "EffectiveRidout": (50, 1),
    "EffectiveRoth": (24, 1), "EffectiveShafarevich": (99, 1), "EffectiveSubspace": (72, 1),
    "ErdosSzemeredi": (60, 2), "ExtendedRiemannHypothesis": (8, 1), "FourTermEquation": (34, 1),
    "FueterPolyaConjecture": (279, 2), "FueterPolyaExplicit": (16, 1), "HeightConjecture": (303, 5),
    "LangSilvermanConjecture": (376, 3), "MordellPlaneCurves": (67, 1), "PolynomialValues": (53, 2),
    "SerreUniformityQuestion": (105, 4), "ShafarevichVarieties": (240, 2), "SharpMordellConjecture": (782, 8),
    "SkolemPositivity": (201, 10), "SkolemProblem": (172, 7), "SzpiroConjecture": (188, 3),
    "SzpiroConjectureSharp": (249, 2), "TorsionConjecture": (85, 2), "UniformBombieriLang": (99, 3),
    "UniformMordellCount": (70, 1), "UniformMordellCountSharp": (113, 2), "VojtaConjecture": (384, 2),
    "ZilberPinkConjecture": (310, 4), "ZilberPinkHeights": (392, 3),
}
# W12-P16 line 100: cited ranges of the ten reached endpoints
P16_DESTINATIONS = {"AbcInequalityFields": (82, 85), "BombieriLangHypersurface": (184, 190), "DedekindConjecture": (10, 22),
                    "EffectiveFaltings": (116, 120), "EffectiveRidout": (50, 51), "FueterPolyaExplicit": (16, 17),
                    "MordellPlaneCurves": (67, 68), "SzpiroConjecture": (188, 191), "SzpiroConjectureSharp": (236, 251),
                    "UniformMordellCount": (70, 71)}
# (file, 1-based line, literal) facts about quantifiers and constants that the verdicts rest on
LEAN_FACTS = [
    ("AbcInequalityFields", 46, "finrank ℚ F = d → ∀ x : F"),
    ("AbcInequalityFields", 58, "2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))"),
    ("AbcInequalityFields", 68, "2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2)"),
    ("SerreUniformityQuestion", 51, "2 ^ 2 ^ 2 ^ (360 * finrank ℚ F ^ 2 + 13) < p"),
    ("SerreUniformityQuestion", 71, "2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) * (2 + Nat.log 2 (discr F).natAbs) ^ 120 < p"),
    ("SerreUniformityQuestion", 72, "¬ (p : ℤ) ∣ discr F →"),
    ("SerreUniformityQuestion", 103, "c * finrank ℚ F ^ 4 < p → ContainsSpecialLinear W p ∧ (¬(p : ℤ) ∣ discr F → Full W p)"),
    ("SerreUniformityQuestion", 106, "LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧"),
    ("SerreUniformityQuestion", 109, "SerreUniformityRatAbove (2 ^ 2 ^ 161)"),
    ("TorsionConjecture", 71, "{P : GeometricPoint A | IsOfFinOrder P ∧ ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard ≤ X ∧"),
    ("TorsionConjecture", 72, "{P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤ X"),
    ("HeightConjecture", 226, "∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']"),
    ("HeightConjecture", 284, "def DegreeIsStable : Prop := ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ))"),
    ("HeightConjecture", 294, "def SlopeSharp : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (g : ℕ) (a C : ℝ),"),
    ("HeightConjecture", 295, "0 < g → a < g / 2 → ∃ (A : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K)))"),
    ("HeightConjecture", 297, "a * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) + C < stableHeight m"),
    ("LangSilvermanConjecture", 372, "Generates (Set.range P) → Over A ((B * r) ^ r * c.reg P)"),
    ("LangSilvermanConjecture", 357, "(∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.canon P) ∧"),
    ("LangSilvermanConjecture", 323, "∃ n : ℕ, n ≠ 0 ∧ ∀ O : A.toOver.left.Opens, Nonempty O → ∃ Q, n • Q ∈ module S ∧ IsMember Q O"),
    ("ShafarevichVarieties", 52, "≤ (2 * finrank ℚ K) ^ G (n + d) * cond S"),
    ("ShafarevichVarieties", 56, "(T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ G (n + d) * cond S)"),
    ("ShafarevichVarieties", 235, "SmoothHypersurfaces.EffectiveCase.Count ∧ SmoothHypersurfaces.EffectiveCase.Szpiro"),
    ("EffectiveFaltingsCosets", 414, "jump^[j] V b ≤ ack (12 + j) (b + 5)) ∧"),
    ("EffectiveFaltingsCosets", 418, "Corollaries.LogCotangent.CosetListWith (Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V)"),
    ("EffectiveFaltingsCosets", 422, "Corollaries.LogCotangent.CosetListWith (fun g => ack 18 (g + 5)) fun g d => ack 18 (g + d + 5)"),
    ("EffectiveFaltingsCosets", 68, "P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g"),
    ("EffectiveFaltingsCosets", 258, "G.SizedSubgroup (A g) H ∧"),
    ("EffectiveFaltingsCosets", 260, "logHeight y ≤ A g * ω.boundaryCount z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)"),
    ("BombieriLangHeights", 412, "def LogFormsAreDivisorial"),
    ("SharpMordellConjecture", 91, "def IsIntegralForm (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) (v : AbsoluteValue F ℝ) : Prop :="),
    ("SharpMordellConjecture", 93, "O.valuation η ≤ O.valuation (LaurentSeries.derivative F u / u) ^ m"),
]


def statement_block(lines):
    idx = [i for i, l in enumerate(lines) if re.match(r"def Statement\s*:", l)]
    require(len(idx) == 1, "exactly one `def Statement`")
    i = idx[0]
    block, j = [lines[i]], i + 1
    while j < len(lines) and lines[j].strip() and not lines[j].startswith(("theorem", "end", "def ", "namespace")):
        block.append(lines[j])
        j += 1
    body = " ".join(block).split(":=", 1)[1].strip()
    if body.startswith(("∀", "∃", "fun")):
        return i + 1, 1
    depth, n = 0, 1
    for ch in body:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == "∧" and depth == 0:
            n += 1
    return i + 1, n


def stage_text():
    files = {p.stem: p.read_text(encoding="utf-8").split("\n") for p in sorted(STMT.glob("*.lean"))}
    require(sorted(files) == sorted(CONJUNCTS), "archive stems")
    got = {k: statement_block(v) for k, v in files.items()}
    require(got == CONJUNCTS, f"statement lines or conjunct counts differ: { {k: v for k, v in got.items() if CONJUNCTS[k] != v} }")
    for stem, (lo, hi) in P16_DESTINATIONS.items():
        require(lo <= CONJUNCTS[stem][0] <= hi, f"W12-P16 range for {stem}")
    require(set(P16_DESTINATIONS) == set(files) - set(SEEDS) and len(P16_DESTINATIONS) == 10, "the ten reached endpoints")
    for stem, line_no, needle in LEAN_FACTS:
        require(needle in files[stem][line_no - 1], f"{stem}.lean:{line_no} lacks {needle!r}")
    hist = {}
    for _, n in CONJUNCTS.values():
        hist[n] = hist.get(n, 0) + 1
    require(hist == {1: 11, 2: 15, 3: 8, 4: 2, 5: 1, 7: 2, 8: 1, 10: 1}, f"conjunct histogram {hist}")
    return {"files": 41, "outer_conjuncts": {k: v[1] for k, v in CONJUNCTS.items()}, "lean_facts": len(LEAN_FACTS),
            "ackermann_rows": {"OffCosets": 12 + 5, "CosetList": 12 + 6}}


# --------------------------------------------------------------------------
# harness
# --------------------------------------------------------------------------
STAGES = [
    ("custody", stage_custody),
    ("tate", stage_tate),
    ("lower", stage_lower),
    ("upper", stage_upper),
    ("laws", stage_laws),
    ("graph", stage_graph),
    ("numerics", stage_numerics),
    ("slope", stage_slope),
    ("text", stage_text),
]
MUTATIONS = [
    ("tate_coefficient", stage_tate, "a changed a6 of 27a1 breaks the conductor"),
    ("lower_key_value", stage_lower, "v(psi) = 2 instead of 17/8 destroys the uniformizer"),
    ("lower_derivation", stage_lower, "a wrong delta h does not respect the curve"),
    ("upper_bound", stage_upper, "the bound 7/8 - 1/1000 fails on the critical leaf"),
    ("upper_witness", stage_upper, "without the witness psi the last leaf cannot be decided"),
    ("upper_gap", stage_upper, "dropping the case w(psi) = 2 leaves a hole in the cover"),
    ("law_universal", stage_laws, "the discriminant-Swan law does not fit all six cells"),
    ("graph_edge", stage_graph, "without W11-01 the 31 seeds no longer reach FueterPolyaExplicit"),
    ("serre_threshold", stage_numerics, "with 262144 in place of 252500 the near miss disappears"),
    ("slope_archimedean", stage_slope, "log|j| in place of the height gives 1/6, not 1/2"),
]


def max_rss_mb():
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return rss / (1024 * 1024) if sys.platform == "darwin" else rss / 1024


def atomic_write_json(path, payload):
    path = Path(path)
    with tempfile.NamedTemporaryFile("w", dir=str(path.parent), prefix=".ckpt_", suffix=".json", delete=False) as fh:
        json.dump(payload, fh, indent=1, sort_keys=True)
        tmp = fh.name
    os.replace(tmp, path)


def stable(obj):
    """Round floats to ten significant digits so that the result digest does not depend on the last bits."""
    if isinstance(obj, float):
        return float(f"{obj:.10g}")
    if isinstance(obj, list):
        return [stable(v) for v in obj]
    if isinstance(obj, dict):
        return {k: stable(v) for k, v in obj.items()}
    return obj


def _alarm(_signum, _frame):
    raise TimeoutError("stage exceeded its time limit")


def run(argv=None, emit=True):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--stage", default="all", choices=["all"] + [name for name, _ in STAGES])
    parser.add_argument("--checkpoint", type=Path, default=None)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--stage-timeout", type=int, default=15)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args(argv)
    if args.selftest:
        return selftest()

    t_start = time.perf_counter()
    sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    ground = str(sp.polys.domains.GROUND_TYPES)
    saved = {}
    if args.resume and args.checkpoint and args.checkpoint.exists():
        data = json.loads(args.checkpoint.read_text())
        if data.get("sha256_prefix") == sha[:16] and data.get("ground_types") == ground:
            saved = data.get("stages", {})
    selected = [s for s in STAGES if args.stage in ("all", s[0])]
    done, resumed = dict(saved), []
    signal.signal(signal.SIGALRM, _alarm)
    for name, fn in selected:
        if name in saved:
            resumed.append(name)
            if emit:
                print(f"[STAGE {name}] RESUMED | saved_time={saved[name]['time']:.3f}s", file=sys.stderr)
            continue
        t0 = time.perf_counter()
        signal.alarm(args.stage_timeout)
        try:
            result = fn()
        finally:
            signal.alarm(0)
        dt = time.perf_counter() - t0
        done[name] = {"result": stable(json.loads(json.dumps(result))), "time": dt}
        if emit:
            print(f"[STAGE {name}] OK | time={dt:.3f}s | maxRSS={max_rss_mb():.2f} MB", file=sys.stderr)
        if args.checkpoint:
            atomic_write_json(args.checkpoint, {"script": SCRIPT_NAME, "sha256_prefix": sha[:16], "ground_types": ground, "stages": done})
    runtime = time.perf_counter() - t_start
    results = {name: done[name]["result"] for name, _ in selected}
    digest = hashlib.sha256(json.dumps(results, sort_keys=True).encode()).hexdigest()
    summary = {
        "script": SCRIPT_NAME,
        "stage": args.stage,
        "ground_types": ground,
        "sha256": sha,
        "resumed": resumed,
        "results": results,
        "results_sha256": digest,
    }
    if emit:
        print(json.dumps(summary, indent=1, sort_keys=True))
        print(
            f"PASS: {SCRIPT_NAME} | stage={args.stage} | ground={ground} | sha256={sha[:16]} | "
            f"results={digest[:16]} | runtime={runtime:.2f}s | maxRSS={max_rss_mb():.1f}MB"
        )
    return 0, summary


def selftest():
    names = [name for name, _ in STAGES]
    with tempfile.TemporaryDirectory() as tmp:
        ckpt = str(Path(tmp) / "ckpt.json")
        _, s1 = run(["--stage", "graph", "--checkpoint", ckpt], emit=False)
        require(s1["resumed"] == [], "first run must compute")
        _, s2 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s2["resumed"] == ["graph"], "second run must reuse exactly the saved stage")
        _, s3 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s3["resumed"] == names, "third run must reuse every stage")
        require(s2["results"] == s3["results"] and s2["results_sha256"] == s3["results_sha256"], "resumed results differ from computed results")
        # A checkpoint written by a different script version must be ignored.
        data = json.loads(Path(ckpt).read_text())
        data["sha256_prefix"] = "0" * 16
        Path(ckpt).write_text(json.dumps(data))
        _, s4 = run(["--stage", "graph", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s4["resumed"] == [], "a foreign checkpoint must not be reused")
    print("CHECKPOINT_RESUME_ROUNDTRIP_OK")
    signal.signal(signal.SIGALRM, _alarm)
    for flag, fn, why in MUTATIONS:
        MUT.clear()
        MUT[flag] = True
        signal.alarm(15)
        try:
            fn()
            caught = None
        except CheckFailure as exc:
            caught = str(exc)
        finally:
            signal.alarm(0)
            MUT.clear()
        require(caught is not None, f"mutation {flag} was not detected ({why})")
        print(f"MUTATION_DETECTED {flag}: {why} | {caught[:110]}")
    print(f"MUTATION_CONTROLS_OK {len(MUTATIONS)}/{len(MUTATIONS)}")
    return 0, {}


if __name__ == "__main__":
    try:
        code, _ = run()
    except CheckFailure as exc:
        print(f"FAIL: {SCRIPT_NAME} | {exc}", file=sys.stderr)
        code = 1
    except TimeoutError as exc:
        print(f"FAIL: {SCRIPT_NAME} | {exc}", file=sys.stderr)
        code = 1
    sys.exit(code)
