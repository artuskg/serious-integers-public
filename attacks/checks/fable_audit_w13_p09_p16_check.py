#!/usr/bin/env python3
"""Fable cross-family audit verifier for the Wave 13 5.6 Pro swarm, batch B (W13-P09, W13-P11 to W13-P16).

Companion to attacks/wave-13/fable_audit_w13_p09_p16_swarm.md.
Standalone, exact where possible, resumable, well under 30 s in total.

    SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B \
        attacks/checks/fable_audit_w13_p09_p16_check.py
    ... --stage p11 --checkpoint CKPT.json           (run one stage, save it)
    ... --stage all --checkpoint CKPT.json --resume  (reuse saved stages)
    ... --selftest     (checkpoint/resume round trip in a TemporaryDirectory)
    ... --emit-lean DIR  (write the two Lean replay sources of stage p13 into DIR)

Stages
  custody  SHA-256 and size of the seven audited responses and their prompts, the manifest, the
           pinned Lean sources (16 named files and the digest of all 41), three kernel modules,
           the pinned degree <= 6 classification, and a path-hygiene check of this file
  p09      the 1,029 genus-four sextics: centred canonical form, the quadric, the moduli cubic,
           the tetrahedral pencil and both icosahedral parameters, Jacobian factors and their
           j-invariants, the nine-row Euler table (cross-checked against the post-pin W14 audit),
           torsion, every bad prime with its nodes
  p11      space octics on X_7: the rank-91 line lattice, all reguli of Fermat lines, the 13,377
           six-line quadrics and their nine orbits, smoothness certificates for the residual
           (4,4) curves, and the closure of the quadric stratum from the degree <= 6 census
  p12      Newton identities at exponents 5, 7, 11, 13, the coefficient ideals, the plane e_1 = 0
  x5       Fermat quintic: the rank-37 lattice and an independent exact enumeration of line-nef
           classes of degree 2, 3, 4, including the cell the response left open
  p13      R8: the response's Lean text rebuilt byte for byte, the recorded Lean 4.34.1 replay
           receipts (not re-run here), the SymPy starter
  p14      signed integer polynomial bijections: the cubic collision theorem (generic identity,
           Pell witnesses, the degenerate Hessian case), the two controls, kernel coverage
  p15      relative abc, Vojta, Szpiro and height statements: literal constants, the tower
           comparisons, equation (9) and its counterexample, the Legendre proxy
  p16      torsion, Serre and Shafarevich statements: literal constants, the non-split Cartan
           group at 5, the genus-two test curve
  graph    41 statement files, 12 Horn rules, 40 unary classes, minimum generating set 31, and
           what each proposed arrow would change

Kernel receipts of stage p13 are recorded constants; this script does not run Lean.
Every assertion goes through require(); nothing depends on `assert`.
"""
from __future__ import annotations

import argparse
import functools
import hashlib
import itertools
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
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, factorial, gcd, isqrt, log
from pathlib import Path
from types import SimpleNamespace

import sympy as sp

SCRIPT_NAME = "fable_audit_w13_p09_p16_check.py"
ROOT = Path(__file__).resolve().parents[2]
OUT_DIR = "attacks/wave-13/private-response-archive"
PROMPT_DIR = "attacks/wave-13/private-prompt-archive"
MANIFEST = "attacks/wave-13/w13_56pro_swarm_manifest_astra.md"
MANIFEST_SHA = "c9e9a9e7dc9130406eaa9691afb148df8fcab5219517ba7338c301b312da54f6"
LEAN_DIR = "statements_only/statements_only"
KERNEL_DIR = "attacks/lean_direct"
CLASSIFICATION = "attacks/wave-12/astra_w12_x7_complete_d6_lean_certificate.md"
CLASSIFICATION_SHA = "1172b7b353d49ed2739db6fe951fb1e768fef310658e659779f872b4245d7842"
REPORT = "attacks/wave-13/fable_audit_w13_p09_p16_swarm.md"
ARCHIVE_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
# A tracked file at the pin that registers four of the seven (untracked) response snapshots.
SNAPSHOT_REGISTER = "attacks/wave-14/w14_56pro_swarm_manifest_astra.md"
SNAPSHOT_REGISTER_SHA = "1e5f1e8c96c024312fea99bc49fdf1179b4c078e596dfb9b2a8a8e0132c06e93"
SNAPSHOT_REGISTERED = ["W13-P09", "W13-P11", "W13-P12", "W13-P14"]
# Post-pin cross-family audit of W14-P11 (Jacobian splitting of the same sextics); used only as a cross-check.
W14_AUDIT = "attacks/wave-14/opus_audit_w14_p09_p16_swarm.md"

# key: (response file, bytes, SHA-256, prompt file, bytes, SHA-256)
AUDITED = {
    "W13-P09": ("prompt_w13_p09_response.md", 24200, "4e1e8534e0021326872a5bef7936dff41199c7578d48903c61eb87c3198709c8",
                "prompt_w13_p09_56pro_sextic_arithmetic_rulings_and_jacobians.md", 4465,
                "a10fae49706ccea7b2017d9569ef75856407bc67f2c4f3d2966daa04d0413faf"),
    "W13-P11": ("prompt_w13_p11_response.md", 18176, "74d689622e50ffab4711be52a8f32c31417dd063baf1f929be252ee56e0d149f",
                "prompt_w13_p11_56pro_space_octics_low_normalization_genus.md", 3971,
                "05fd2c770b3b0dc8985f751351d633c670f485f6999fa71864141bee6d9e8861"),
    "W13-P12": ("prompt_w13_p12_response.md", 29390, "55765e0caf73763212da1622af1000cb3fe13b07b84acaa2f461f3dd6381a180",
                "prompt_w13_p12_56pro_newton_identities_fermat_degrees_5_7_11_13.md", 4128,
                "8e5102836f1e61ee1f623d092bf33b394593f7a18fb96744a2b0e0bb98fcc45d"),
    "W13-P13": ("prompt_w13_p13_response.md", 26516, "378d122699121193f60f0fdb64968537f08458e28ac52553c6fe201a7df07e65",
                "prompt_w13_p13_56pro_r8_function_fields_realization_and_comparison.md", 5351,
                "cb862b633d5e94905136b928fc7eb7fe99f656b39cefbcd21205c8aa4a09db81"),
    "W13-P14": ("prompt_w13_p14_response.md", 29097, "3993c1419d134d27d0a125b6b25f97b76641c38e911b6307d3a51e61dcd3462f",
                "prompt_w13_p14_56pro_signed_integer_polynomial_bijections.md", 4869,
                "21986f5f46952ce7c74b37ecd8b6eb6a9b4ef8d6e7165dccc253f80ad30d11e4"),
    "W13-P15": ("prompt_w13_p15_response.md", 32440, "dbd23dd410179bc508a13dfa1062f6cf0a9f3f70566295dbcf52e6d51af80545",
                "prompt_w13_p15_56pro_relative_abc_szpiro_and_stable_height.md", 4516,
                "32ed29c4d2e5efd89655676d2ca2f02e283bb198aa895c07fb4ffb8517920bec"),
    "W13-P16": ("prompt_w13_p16_response.md", 28354, "1b74db56075b6ae2fa14c2239f3ddd1cb999895da653ecba907bb03158fae29f",
                "prompt_w13_p16_56pro_torsion_serre_shafarevich_joint_arrows.md", 6150,
                "a530f2f19a969291485e7d7710e285f32e340ba6225e33d22d96b25a24a03d8a"),
}

ANCHORS = {
    "W13-P09": ["7645373m^3-36518013m^2-58826817m-862407=0", "193865196655121704943616", "(883,t-372)",
                "This is the Bring-curve case", "(0;2,2,2,4)"],
    "W13-P11": ["D^2=\\frac{1792-7Q+S}{49}", "1^{48}\\oplus7^{38}\\oplus49^5",
                "exactly 13,377 quadrics containing exactly six Fermat lines",
                "2058,1029,2058,1029,1372,1372,1372,2058,1029", "**OPEN — mixed quadric residual assertion.**"],
    "W13-P12": ["5633", "4{,}750", "2{,}250", "58{,}150", "Search not closed", "418738217"],
    "W13-P13": ["theorem W13P13.r8_native", "simpa using (le_trans (le_max_left _ _) hm)",
                "simpa using (le_trans (le_max_right _ _) hm)", ARCHIVE_SHA],
    "W13-P14": ["Every rational cubic has an integer collision", "\\max G=2664"],
    "W13-P15": ["the truncated count is exactly", "\\operatorname{tower}_{11}(x)", "0.418", "0.535"],
    "W13-P16": ["1134592=2^{12}\\cdot277", "no justified 30, 29, or 28", "x^6+2x^5+3x^4+4x^3-x^2-2x+1"],
}

LEAN_SHA = {
    "VojtaConjecture.lean": "85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd",
    "AbcInequalityRelative.lean": "1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185",
    "AbcInequalityFields.lean": "6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9",
    "AbcInequalityRationals.lean": "3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af",
    "SzpiroConjecture.lean": "5b263260bd27c4c5df723b5ad31f7bdfaf741e150e8454b59d168a8b76e0c77d",
    "SzpiroConjectureSharp.lean": "b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9",
    "HeightConjecture.lean": "0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1",
    "FourTermEquation.lean": "d3f2dd28ba65e089b505f5f7b7d706464e4b41dcfa8828cb2b170cd33820ca2e",
    "MordellPlaneCurves.lean": "c13055d5ae5ec9e3734edc6b80d12c4aab876976b381642a136bb65ffc3b9b47",
    "EffectiveMordell.lean": "ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a",
    "EffectiveShafarevich.lean": "6db94726324e3b09d3a19411c5a3735c53e7ee6b5bfbd566e4d5012b16be32dd",
    "TorsionConjecture.lean": "0fe297372b47e1874fa39ea69fc89ba00b86e05dd263e9aecac934272276f353",
    "SerreUniformityQuestion.lean": "3b3654d52d7d8096451c355c56aec2aa982cf050ce5f8dd8384aad0d6473f8cc",
    "FueterPolyaConjecture.lean": "6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92",
    "ShafarevichVarieties.lean": "a753bc1bb1db405210164e92c3853bb2bdc9b36cba8c22ea7befaa2a34f4ca43",
    "LangSilvermanConjecture.lean": "2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1",
}
# SHA-256 over the lines "<file name> <sha256 of the file>\n" for all 41 Lean sources, sorted by name.
LEAN_TREE_SHA = "31da2d76cf943e71a6aaa0d2c82aece18d416de2ade6428303501558616d26bc"

KERNEL = {
    "DirectArrow_W11_R8_Unconditional_Complete.lean": (54568, "ea1a08f1dc944ee00f3dbc3055dead06f875bf2c05c85c15c0430b3f072900ea"),
    "DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean": (23060, "94075b7f6dc332f009cc62496ba51ae30bf976b182057f8c6daab26b4f74d4e4"),
    "DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean": (26930, "191b6da74422f7bdddfc277c8b59e6c597effea418a3a2e78bd9edfbf4c41c3d"),
}
MODULE_75 = "DirectArrow_W11_R8_Unconditional_Complete.lean"
MODULE_86 = "DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean"
MODULE_89 = "DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean"

CLASSIFICATION_ROWS = [
    "| 1 | 147 Fermat lines |",
    "| 2 and 3 | No integral curves |",
    "| 4 | 343 smooth plane quartics of genus three |",
    "| 5 | No integral curves |",
    "| 6 | 147 plane-pencil classes and 1,029 smooth genus-four space sextics |",
]

# Substrings that must not occur in this file, in the report or in the wiki entry.  They are
# assembled from pieces so that this list does not itself contain them.
FORBIDDEN = ["/" + "Users/", "/" + "Volumes/", "/" + "tmp/", "/." + "vol/", "sand" + "box:"]


class CheckFailure(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def rejects(log, label, mutated_claim_holds):
    """Negative test: a deliberately wrong variant of a claim must be false."""
    require(not mutated_claim_holds, f"mutation not rejected: {label}")
    log.append(label)


# --------------------------------------------------------------------------
# Shared helpers
# --------------------------------------------------------------------------
_CACHE = {}


def lean(name):
    """Lines of a pinned Lean source, 1-indexed, or None when the source tree is absent."""
    key = ("lean", name)
    if key not in _CACHE:
        path = ROOT / LEAN_DIR / name
        if path.is_file():
            data = path.read_bytes()
            require(hashlib.sha256(data).hexdigest() == LEAN_SHA[name], f"{name}: bytes differ from the pinned source")
            _CACHE[key] = [""] + data.decode("utf-8").split("\n")
        else:
            _CACHE[key] = None
    return _CACHE[key]


def kernel(name):
    """Lines of a pinned kernel module, 1-indexed, or None when it is absent."""
    key = ("kernel", name)
    if key not in _CACHE:
        path = ROOT / KERNEL_DIR / name
        if path.is_file():
            data = path.read_bytes()
            size, sha = KERNEL[name]
            require(len(data) == size and hashlib.sha256(data).hexdigest() == sha, f"{name}: bytes differ from the pinned module")
            _CACHE[key] = [""] + data.decode("utf-8").split("\n")
        else:
            _CACHE[key] = None
    return _CACHE[key]


def response(key):
    path = ROOT / OUT_DIR / AUDITED[key][0]
    if not path.is_file():
        return None
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == AUDITED[key][2], f"response {key}: bytes differ from the audited ones")
    return data.decode("utf-8")


def factorint(n):
    n = abs(int(n))
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def facstr(n):
    return {str(k): v for k, v in sorted(factorint(n).items())}


# ---- polynomials over F_p as coefficient lists, lowest degree first ----
def ptrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b, p):
    n = max(len(a), len(b))
    return ptrim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)])


def pscale(a, c, p):
    return ptrim([x * c % p for x in a])


def pmul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return ptrim(out)


def pdivmod(a, b, p):
    a = ptrim(a)
    b = ptrim(b)
    q = [0] * max(1, len(a) - len(b) + 1)
    inv = pow(b[-1], p - 2, p)
    while a and len(a) >= len(b):
        f = a[-1] * inv % p
        k = len(a) - len(b)
        q[k] = f
        for i, y in enumerate(b):
            a[i + k] = (a[i + k] - f * y) % p
        a = ptrim(a)
    return q, a


def pgcd(a, b, p):
    a = ptrim(a)
    b = ptrim(b)
    while b:
        a, b = b, pdivmod(a, b, p)[1]
    return a


def peval(a, x, p):
    r = 0
    for c in reversed(a):
        r = (r * x + c) % p
    return r


def pderiv(a, p):
    return ptrim([(i * c) % p for i, c in enumerate(a)][1:])


def interpolate(xs, ys, p):
    res = []
    for i, (xi, yi) in enumerate(zip(xs, ys)):
        if yi == 0:
            continue
        num = [1]
        den = 1
        for j, xj in enumerate(xs):
            if j != i:
                num = pmul(num, [(-xj) % p, 1], p)
                den = den * (xi - xj) % p
        res = padd(res, pscale(num, yi * pow(den, p - 2, p) % p, p), p)
    return ptrim(res)


def det_mod(mat, p):
    n = len(mat)
    a = [r[:] for r in mat]
    det = 1
    for c in range(n):
        piv = next((r for r in range(c, n) if a[r][c]), None)
        if piv is None:
            return 0
        if piv != c:
            a[c], a[piv] = a[piv], a[c]
            det = -det
        det = det * a[c][c] % p
        inv = pow(a[c][c], p - 2, p)
        for r in range(c + 1, n):
            if a[r][c]:
                f = a[r][c] * inv % p
                ar = a[r]
                ac = a[c]
                for k in range(c, n):
                    ar[k] = (ar[k] - f * ac[k]) % p
    return det % p


def rank_basis_mod(rows, p):
    """Indices of a maximal independent subset of the rows modulo the prime p."""
    red = []
    basis = []
    for idx, r in enumerate(rows):
        r = [x % p for x in r]
        for pc, pr_ in red:
            if r[pc]:
                f = r[pc]
                r = [(x - f * y) % p for x, y in zip(r, pr_)]
        pc = next((c for c in range(len(r)) if r[c]), None)
        if pc is not None:
            inv = pow(r[pc], p - 2, p)
            r = [(x * inv) % p for x in r]
            red.append((pc, r))
            basis.append(idx)
    return basis


def nullspace_mod(rows, p, ncols):
    """(rank, basis of the vectors h with h . r = 0 mod p for every row r)."""
    red = []
    for r in rows:
        r = [x % p for x in r]
        for pc, pr_ in red:
            if r[pc]:
                f = r[pc]
                r = [(x - f * y) % p for x, y in zip(r, pr_)]
        pc = next((c for c in range(ncols) if r[c]), None)
        if pc is not None:
            inv = pow(r[pc], p - 2, p)
            r = [(x * inv) % p for x in r]
            red = [(c0, [(x - r0[pc] * y) % p for x, y in zip(r0, r)]) for c0, r0 in red]
            red.append((pc, r))
    piv = dict(red)
    basis = []
    for fcol in (c for c in range(ncols) if c not in piv):
        h = [0] * ncols
        h[fcol] = 1
        for pc, r in piv.items():
            h[pc] = (-r[fcol]) % p
        basis.append(h)
    return len(red), basis


def bareiss_det(mat):
    """Exact determinant of an integer matrix."""
    n = len(mat)
    a = [r[:] for r in mat]
    prev = 1
    sign = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if a[i][k]), None)
            if sw is None:
                return 0
            a[k], a[sw] = a[sw], a[k]
            sign = -sign
        akk = a[k][k]
        rowk = a[k]
        for i in range(k + 1, n):
            ai = a[i]
            aik = ai[k]
            for j in range(k + 1, n):
                ai[j] = (ai[j] * akk - aik * rowk[j]) // prev
        prev = akk
    return sign * a[n - 1][n - 1]


def inverse_frac(mat):
    n = len(mat)
    a = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(mat)]
    for c in range(n):
        piv = next(r for r in range(c, n) if a[r][c] != 0)
        a[c], a[piv] = a[piv], a[c]
        inv = 1 / a[c][c]
        a[c] = [x * inv for x in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0:
                f = a[r][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return [r[n:] for r in a]


def smith_valuations(mat, p, k):
    """p-adic valuations of the nonzero elementary divisors, computed over Z/p^k (valid while all are < k)."""
    mod = p ** k
    n = len(mat)
    m = len(mat[0])
    a = [[x % mod for x in r] for r in mat]

    def val(x):
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        return v

    out = []
    for step in range(min(n, m)):
        best = None
        for i in range(step, n):
            ai = a[i]
            for j in range(step, m):
                x = ai[j]
                if x:
                    v = val(x)
                    if best is None or v < best[0]:
                        best = (v, i, j)
                        if v == 0:
                            break
            if best and best[0] == 0:
                break
        if best is None:
            break
        v, pi, pj = best
        a[step], a[pi] = a[pi], a[step]
        for r in a:
            r[step], r[pj] = r[pj], r[step]
        out.append(v)
        uinv = pow(a[step][step] // p ** v, -1, mod)
        prow = a[step]
        for i in range(step + 1, n):
            x = a[i][step]
            if x:
                f = (x // p ** v) * uinv % mod
                ai = a[i]
                for j in range(step, m):
                    ai[j] = (ai[j] - f * prow[j]) % mod
        for j in range(step + 1, m):
            prow[j] = 0
    return out


# ---- Fermat surfaces x0^m + x1^m + x2^m + x3^m = 0, m an odd prime ----
PAIRINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
PERMS4 = []
for _perm in itertools.permutations(range(4)):
    _inv = sum(1 for _i in range(4) for _j in range(_i + 1, 4) if _perm[_i] > _perm[_j])
    PERMS4.append((_perm, -1 if _inv % 2 else 1))
BIG_PRIME = 1000003


def cyc_zero(cnt):
    """sum cnt[e] zeta^e vanishes in Z[zeta_m], m prime, exactly when all coefficients agree."""
    return all(c == cnt[0] for c in cnt)


def cyc_det4(rows, m):
    """4 x 4 determinant with entries None (zero) or (sign, exponent of zeta_m), as a coefficient vector."""
    cnt = [0] * m
    for perm, sg in PERMS4:
        s = sg
        e = 0
        for r in range(4):
            x = rows[r][perm[r]]
            if x is None:
                s = 0
                break
            s *= x[0]
            e += x[1]
        if s:
            cnt[e % m] += s
    return cnt


@functools.lru_cache(maxsize=None)
def fermat(m):
    """The 3 m^2 lines {x_i = -zeta^a x_j, x_k = -zeta^b x_l}; index = m^2 * pairing + m * a + b."""
    nl = 3 * m * m
    le = []
    for idx in range(nl):
        pr, r = divmod(idx, m * m)
        a, b = divmod(r, m)
        (i, j), (k, l) = PAIRINGS[pr]
        u = [None] * 4
        v = [None] * 4
        u[i] = (-1, a)
        u[j] = (1, 0)
        v[k] = (-1, b)
        v[l] = (1, 0)
        le.append((u, v))
    meet = [0] * nl
    for i in range(nl):
        for j in range(i + 1, nl):
            if cyc_zero(cyc_det4([le[i][0], le[i][1], le[j][0], le[j][1]], m)):
                meet[i] |= 1 << j
                meet[j] |= 1 << i
    gram = [[(2 - m if i == j else (meet[i] >> j) & 1) for j in range(nl)] for i in range(nl)]
    return SimpleNamespace(m=m, nl=nl, le=le, meet=meet, gram=gram)


def bits(mask):
    out = []
    while mask:
        low = mask & -mask
        out.append(low.bit_length() - 1)
        mask ^= low
    return out


def diag_sums(mat, m):
    """(sums over a - b = r, sums over a + b = r) of an m x m grid stored row by row."""
    dm = [0] * m
    dp = [0] * m
    for a in range(m):
        for b in range(m):
            x = mat[m * a + b]
            if x:
                dm[(a - b) % m] += x
                dp[(a + b) % m] += x
    return tuple(dm), tuple(dp)


def shape_vector(n, m, d):
    """(A^- - d, A^+ - d, B^+ - d): the 3 m sums entering formula (2)."""
    mm = m * m
    am, ap = diag_sums(n[:mm], m)
    _, bp = diag_sums(n[mm:2 * mm], m)
    return [x - d for x in am] + [x - d for x in ap] + [x - d for x in bp]


def linear_relations(m):
    """Homogeneous relations among the intersection numbers with the 3 m^2 lines:
    first the row and column sums, then the relations (1)."""
    mm = m * m
    nl = 3 * mm

    def vec(pred):
        return [1 if pred(i // mm, (i % mm) // m, (i % mm) % m) else 0 for i in range(nl)]

    base = vec(lambda g, a, b: g == 0 and a == 0)
    sums = []
    for g in range(3):
        for a in range(m):
            sums.append([x - y for x, y in zip(vec(lambda gg, aa, bb: gg == g and aa == a), base)])
            sums.append([x - y for x, y in zip(vec(lambda gg, aa, bb: gg == g and bb == a), base)])
    diag = []
    for r in range(m):
        am = vec(lambda g, a, b: g == 0 and (a - b) % m == r)
        ap = vec(lambda g, a, b: g == 0 and (a + b) % m == r)
        bm = vec(lambda g, a, b: g == 1 and (a - b) % m == r)
        bp = vec(lambda g, a, b: g == 1 and (a + b) % m == r)
        cm = vec(lambda g, a, b: g == 2 and (a - b) % m == r)
        cp = vec(lambda g, a, b: g == 2 and (a + b) % m == r)
        diag.append([x + y - 2 * z for x, y, z in zip(am, bm, base)])
        diag.append([x + y - 2 * z for x, y, z in zip(ap, cm, base)])
        diag.append([x + y - 2 * z for x, y, z in zip(bp, cp, base)])
    return sums, diag


def lattice_basics(m, log):
    """Checks shared by X_5 and X_7: incidence, relations (1), the polarised formula (2), the rank."""
    F = fermat(m)
    G = F.gram
    nl = F.nl
    mm = m * m
    per_line = {bin(x).count("1") for x in F.meet}
    require(per_line == {4 * m - 2}, "every line meets exactly 4m - 2 others")
    sums, diag = linear_relations(m)
    rel = sums + diag
    require(all(sum(c * x for c, x in zip(row, G[j])) == 0 for row in rel for j in range(nl)),
            "every line satisfies the row, column and diagonal relations")
    rank_sums = len(rank_basis_mod(sums, BIG_PRIME))
    rank_rel = len(rank_basis_mod(rel, BIG_PRIME))
    sv = [shape_vector(G[i], m, 1) for i in range(nl)]
    bad = 0
    for i in range(nl):
        gi = G[i]
        si = sv[i]
        for j in range(i, nl):
            gj = G[j]
            val = 4 * m - m * sum(x * y for x, y in zip(gi, gj)) + sum(x * y for x, y in zip(si, sv[j]))
            if val != mm * gi[j]:
                bad += 1
    require(bad == 0, "polarised formula (2): m^2 D.D' = 4 m d d' - m n.n' + s.s' on all pairs of lines")
    wrong = sum(1 for i in range(nl) if 4 * m - (m + 1) * sum(x * x for x in G[i]) + sum(x * x for x in sv[i]) == mm * G[i][i])
    rejects(log, f"formula (2) for m = {m} with the coefficient m replaced by m + 1", wrong == nl)
    basis = rank_basis_mod(G, BIG_PRIME)
    require(len(basis) + rank_rel == nl, "rank of the Gram matrix: lower bound mod a prime, upper bound from the relations")
    return SimpleNamespace(F=F, per_line=sorted(per_line), rank_sums=rank_sums, rank_rel=rank_rel, basis=basis,
                           pairs=nl * (nl + 1) // 2)


# --------------------------------------------------------------------------
# Stage custody
# --------------------------------------------------------------------------
def stage_custody():
    res = {"responses": {}, "prompts": {}, "anchors": {}, "lean": {}, "kernel_modules": {}}
    mut = []
    for key, (resp, size, resp_sha, prompt, prompt_size, prompt_sha) in AUDITED.items():
        path = ROOT / OUT_DIR / resp
        if path.is_file():
            data = path.read_bytes()
            require(len(data) == size and hashlib.sha256(data).hexdigest() == resp_sha, f"response {key}: bytes differ from the audited ones")
            text = data.decode("utf-8")
            missing = [a for a in ANCHORS[key] if a not in text]
            require(not missing, f"response {key}: anchors not found: {missing}")
            rejects(mut, f"{key}: one appended byte keeps the digest", hashlib.sha256(data + b" ").hexdigest() == resp_sha)
            res["responses"][key] = "match"
            res["anchors"][key] = len(ANCHORS[key])
        else:
            res["responses"][key] = "absent"
        path = ROOT / PROMPT_DIR / prompt
        if path.is_file():
            data = path.read_bytes()
            require(len(data) == prompt_size and hashlib.sha256(data).hexdigest() == prompt_sha, f"prompt {key}: bytes differ from the manifest")
            res["prompts"][key] = "match"
        else:
            res["prompts"][key] = "absent"
    rejects(mut, "two audited responses share a digest", len({v[2] for v in AUDITED.values()}) != len(AUDITED))
    path = ROOT / MANIFEST
    if path.is_file():
        data = path.read_bytes()
        require(hashlib.sha256(data).hexdigest() == MANIFEST_SHA, "manifest: bytes differ from the pinned ones")
        text = data.decode("utf-8")
        require(all(text.count(v[5]) == 1 for v in AUDITED.values()), "manifest: every prompt digest occurs exactly once")
        require(ARCHIVE_SHA in text, "manifest: the archive digest quoted by W13-P11 and W13-P13 is the registered one")
        rejects(mut, "the manifest registers a response digest as a prompt digest", any(v[2] in text for v in AUDITED.values()))
        res["manifest"] = "match"
    else:
        res["manifest"] = "absent"
    path = ROOT / SNAPSHOT_REGISTER
    if path.is_file():
        data = path.read_bytes()
        require(hashlib.sha256(data).hexdigest() == SNAPSHOT_REGISTER_SHA, "snapshot register: bytes differ from the pinned ones")
        text = data.decode("utf-8")
        listed = sorted(key for key, v in AUDITED.items() if v[2] in text)
        require(listed == SNAPSHOT_REGISTERED, "the pinned Wave 14 manifest registers exactly four of the seven response digests")
        res["snapshot_register"] = {"registered": listed, "identified_by_brief_only": sorted(set(AUDITED) - set(listed))}
    else:
        res["snapshot_register"] = "absent"
    for name in LEAN_SHA:
        res["lean"][name] = "match" if lean(name) is not None else "absent"
    tree = ROOT / LEAN_DIR
    if tree.is_dir():
        names = sorted(p.name for p in tree.glob("*.lean"))
        h = hashlib.sha256()
        for name in names:
            h.update((name + " " + hashlib.sha256((tree / name).read_bytes()).hexdigest() + "\n").encode())
        require(len(names) == 41 and h.hexdigest() == LEAN_TREE_SHA, "the 41 Lean sources are the pinned ones")
        res["lean_tree"] = {"files": len(names), "digest": "match"}
    else:
        res["lean_tree"] = "absent"
    for name in KERNEL:
        res["kernel_modules"][name] = "match" if kernel(name) is not None else "absent"
    p13 = response("W13-P13")
    if p13 is not None:
        require(all(LEAN_SHA[n] in p13 for n in ("MordellPlaneCurves.lean", "EffectiveMordell.lean")),
                "W13-P13 quotes the pinned digests of the two Lean files it uses")
        rejects(mut, "W13-P13 quotes the digest of Module 75", KERNEL[MODULE_75][1] in p13)
        res["p13_quoted_digests"] = "archive and both Lean files match"
    path = ROOT / CLASSIFICATION
    if path.is_file():
        data = path.read_bytes()
        require(hashlib.sha256(data).hexdigest() == CLASSIFICATION_SHA, "classification report: bytes differ from the pinned ones")
        text = data.decode("utf-8")
        require(all(row in text for row in CLASSIFICATION_ROWS), "classification report: the five degree rows")
        require("still uses the independently replayed finite search" in text, "classification report: the stated caveat on the sextic upper bound")
        res["classification"] = "match"
    else:
        res["classification"] = "absent"
    # Path hygiene of the files this audit creates.
    own = Path(__file__).read_text(encoding="utf-8")
    require(not any(tok in own for tok in FORBIDDEN), "this script contains a machine path")
    created = [ROOT / REPORT] + sorted((ROOT / "wiki" / "inbox").glob("*_fable-w13-swarm-b_*.md"))
    for path in created:
        if path.is_file():
            text = path.read_text(encoding="utf-8")
            require(not any(tok in text for tok in FORBIDDEN), f"{path.name} contains a machine path")
    rejects(mut, "a line with a home-directory path passes the hygiene test", not any(tok in "see " + FORBIDDEN[0] + "x" for tok in FORBIDDEN))
    res["hygiene"] = {"forbidden_substrings": len(FORBIDDEN), "script": "clean"}
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Stage p09: the 1,029 smooth genus-four sextics C_s, f(s) = 7 s^3 - 7 s^2 + 1 = 0
# --------------------------------------------------------------------------
def f7(r):
    return 7 * r ** 3 - 7 * r ** 2 + 1


def f7_roots(p):
    return [r for r in range(p) if f7(r) % p == 0]


def sextic_points(p, r):
    """Number of F_p-points of C_s = {e_2 = s e_1^2, e_3 = (2s - 1) e_1^3} in P^3 for s = r."""
    k2 = (2 * r - 1) % p

    def on(e1, e2, e3):
        return (e2 - r * e1 * e1) % p == 0 and (e3 - k2 * e1 * e1 * e1) % p == 0

    cnt = 0
    for x1 in range(p):
        a1 = 1 + x1
        b1 = x1
        for x2 in range(p):
            a = a1 + x2
            b = b1 + a1 * x2
            c = b1 * x2
            for x3 in range(p):
                if on(a + x3, b + a * x3, c + b * x3):
                    cnt += 1
    for x2 in range(p):
        a = 1 + x2
        b = x2
        for x3 in range(p):
            if on(a + x3, b + a * x3, b * x3):
                cnt += 1
    for x3 in range(p):
        if on(1 + x3, x3, 0):
            cnt += 1
    if on(1, 0, 0):
        cnt += 1
    return cnt


def chi_table(p):
    sq = [0] * p
    for a in range(1, p):
        sq[a * a % p] = 1
    return [0] + [1 if sq[a] else -1 for a in range(1, p)]


def e0_points(p, r):
    """E_0: w^2 = Delta_s(u), the discriminant in z of z^4 - z^3 + s z^2 - (2s - 1) z + u."""
    ch = chi_table(p)
    c2 = (-128 * r * r - 240 * r + 165) % p
    c1 = (16 * r ** 4 + 412 * r ** 3 - 484 * r * r + 150 * r - 6) % p
    c0 = (-16 * r ** 5 - 268 * r ** 4 + 608 * r ** 3 - 491 * r * r + 174 * r - 23) % p
    return 1 + sum(1 + ch[(256 * u ** 3 + c2 * u * u + c1 * u + c0) % p] for u in range(p))


def e1_points(p, r):
    """E_1: the Jacobian y^2 = x^3 - 27 I x - 27 J of the transposition quartic."""
    ch = chi_table(p)
    inv_i = (8 * r - 3) ** 2 % p
    inv_j = 2 * (512 * r ** 3 + 7200 * r * r - 8856 * r + 2619) % p
    return 1 + sum(1 + ch[(x ** 3 - 27 * inv_i * x - 27 * inv_j) % p] for x in range(p))


def pdet(mat, p):
    """Determinant of a square matrix of polynomials over F_p."""
    n = len(mat)
    if n == 1:
        return mat[0][0]
    out = []
    for j in range(n):
        if not mat[0][j]:
            continue
        term = pmul(mat[0][j], pdet([row[:j] + row[j + 1:] for row in mat[1:]], p), p)
        out = padd(out, term if j % 2 == 0 else pscale(term, p - 1, p), p)
    return out


def pattern_data(p, r, pattern):
    """Singular points of C_s mod (p, s - r) with coordinates (1,1,1,v) or (1,1,v,v).

    A singular point has proportional gradients, so every coordinate is a root of one quadratic and
    at most two values occur.  Columns with equal coordinates have equal gradients, hence a single
    2 x 2 minor decides the rank.  Returns the degree of gcd(q, c), the common factor with that
    minor, and whether every singular point found is an ordinary node (bordered Hessian test)."""
    one = [1]
    var = [0, 1]
    xs = [one, one, one, var] if pattern == "31" else [one, one, var, var]

    def esum(k):
        tot = []
        for cmb in itertools.combinations(range(4), k):
            term = [1]
            for i in cmb:
                term = pmul(term, xs[i], p)
            tot = padd(tot, term, p)
        return tot

    e1, e2, e3 = esum(1), esum(2), esum(3)
    e1sq = pmul(e1, e1, p)
    q = padd(e2, pscale(e1sq, -r % p, p), p)
    c = padd(e3, pscale(pmul(e1sq, e1, p), -(2 * r - 1) % p, p), p)

    def dq(i):      # (1 - 2s) e_1 - x_i
        return padd(pscale(e1, (1 - 2 * r) % p, p), pscale(xs[i], p - 1, p), p)

    def dc(i):      # e_2 - x_i e_1 + x_i^2 - 3 (2s - 1) e_1^2
        t = padd(e2, pscale(pmul(xs[i], e1, p), p - 1, p), p)
        t = padd(t, pmul(xs[i], xs[i], p), p)
        return padd(t, pscale(e1sq, -3 * (2 * r - 1) % p, p), p)

    minor = padd(pmul(dq(0), dc(3), p), pscale(pmul(dq(3), dc(0), p), p - 1, p), p)
    g_on = pgcd(q, c, p)
    g = pgcd(g_on, minor, p) if minor else g_on
    if g:
        g = pscale(g, pow(g[-1], p - 2, p), p)
    node = None
    if len(g) > 1:
        node = False
        squarefree = len(pgcd(g, pderiv(g, p), p)) == 1
        for k in (3, 0):
            mu_q, mu_c = dq(k), dc(k)

            def hess(i, j):
                hq = [((1 - 2 * r) - (i == j)) % p]
                hc = pscale(e1, -6 * (2 * r - 1) % p, p)
                if i != j:
                    hc = padd(hc, padd(e1, pscale(padd(xs[i], xs[j], p), p - 1, p), p), p)
                return padd(pmul(mu_q, hc, p), pscale(pmul(mu_c, ptrim(hq), p), p - 1, p), p)

            border = [[]] + [dq(j) for j in (1, 2, 3)]
            rows = [border] + [[dq(i)] + [hess(i, j) for j in (1, 2, 3)] for i in (1, 2, 3)]
            test = pmul(mu_q, pdet(rows, p), p)
            if squarefree and test and len(pgcd(g, test, p)) == 1:
                node = True
                break
    return SimpleNamespace(on=len(g_on) - 1, sing=g, node=node)


def s4_data():
    perms = list(itertools.permutations(range(4)))

    def sign(g):
        return -1 if sum(1 for i in range(4) for j in range(i + 1, 4) if g[i] > g[j]) % 2 else 1

    def chi(g):          # sign-twisted permutation character = character on H^0(K_C)
        return sign(g) * sum(1 for i in range(4) if g[i] == i)

    def closure(gens):
        seen = {tuple(range(4))}
        todo = [tuple(range(4))]
        while todo:
            x = todo.pop()
            for g in gens:
                y = tuple(g[i] for i in x)
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        return seen

    def genus(gens):
        grp = closure(gens)
        tot = sum(chi(g) for g in grp)
        return Fraction(tot, len(grp)), len(grp)

    return perms, chi, genus


EULER_TABLE = [  # p, s mod p, #E_0, a_0, #E_1, a_1, a_C, #C
    (29, 2, 36, -6, 36, -6, -24, 54), (29, 7, 39, -9, 35, -5, -24, 54), (29, 21, 27, 3, 39, -9, -24, 54),
    (41, 23, 48, -6, 32, 10, 24, 18), (41, 25, 51, -9, 35, 7, 12, 30), (41, 35, 48, -6, 44, -2, -12, 54),
    (43, 11, 54, -10, 50, -6, -28, 72), (43, 37, 48, -4, 40, 4, 8, 36), (43, 39, 48, -4, 52, -8, -28, 72),
]


def stage_p09():
    res = {}
    mut = []
    s, y, m, k, t, x, u, X, c = sp.symbols("s y m k t x u X c")
    z1, z2, z3 = sp.symbols("z1 z2 z3")
    f = 7 * s ** 3 - 7 * s ** 2 + 1
    f_poly = sp.Poly(f, s, domain=sp.QQ)

    def modf(e):
        return sp.Poly(sp.expand(e), s, domain=sp.QQ).rem(f_poly).as_expr()

    # 1. Centred canonical form: x_i = z_i + y/4, sum z_i = 0.
    z4 = -z1 - z2 - z3
    zs = [z1, z2, z3, z4]
    xs = [zi + y / 4 for zi in zs]
    e1, e2, e3 = [sum(sp.Mul(*cmb) for cmb in itertools.combinations(xs, r)) for r in (1, 2, 3)]
    p2 = sum(zi ** 2 for zi in zs)
    p3 = sum(zi ** 3 for zi in zs)
    a_s = (3 - 8 * s) / 4
    b_s = 3 * (7 - 12 * s) / 8
    require(sp.expand(e1 - y) == 0 and sp.expand(e2 - s * e1 ** 2 + (p2 - a_s * y ** 2) / 2) == 0,
            "q_s = -(p_2 - A_s y^2)/2 with A_s = (3 - 8s)/4")
    require(sp.expand(e3 - (2 * s - 1) * e1 ** 3 - (p3 + b_s * y ** 3) / 3 + (y / 4) * (p2 - a_s * y ** 2)) == 0,
            "c_s = (p_3 + B_s y^3)/3 - (y/4)(p_2 - A_s y^2) with B_s = 3(7 - 12s)/8")
    rejects(mut, "the centred cubic with B_s = 3(7 - 12s)/4",
            sp.expand(e3 - (2 * s - 1) * e1 ** 3 - (p3 + 2 * b_s * y ** 3) / 3 + (y / 4) * (p2 - a_s * y ** 2)) == 0)
    # 2. The canonical quadric.
    quad = sp.Matrix(4, 4, lambda i, j: -s if i == j else (1 - 2 * s) / 2)
    require(sp.expand(quad.det() - (8 * s - 3) / 16) == 0, "det M_s = (8s - 3)/16")
    ones = sp.Matrix([1, 1, 1, 1])
    diff = sp.Matrix([1, -1, 0, 0])
    require((quad * ones - (sp.Rational(3, 2) - 4 * s) * ones).expand() == sp.zeros(4, 1)
            and (quad * diff + diff / 2).expand() == sp.zeros(4, 1), "eigenvalues 3/2 - 4s (once) and -1/2 (three times)")
    fv = lambda a: f.subs(s, a)
    require(fv(-1) < 0 < fv(0) and fv(sp.Rational(3, 8)) == sp.Rational(197, 512) and fv(sp.Rational(3, 5)) < 0 < fv(sp.Rational(3, 4)),
            "one real root below 3/8 and two above: the quadric is negative definite at two real places")
    rejects(mut, "all three real roots of f exceed 3/8", fv(-1) > 0)
    res["quadric"] = {"det": "(8s - 3)/16", "f(3/8)": "197/512", "real_places_without_points": 2,
                      "ruling_field": "K(sqrt(8s - 3)), a proper extension: 8s - 3 < 0 at one real place"}
    # 3. The modulus m = B_s^2 / A_s^3 and its cubic.
    mod_cubic = 7645373 * m ** 3 - 36518013 * m ** 2 - 58826817 * m - 862407
    got = sp.Poly(sp.resultant(f, m * (3 - 8 * s) ** 3 - 9 * (7 - 12 * s) ** 2, s), m)
    require(got.primitive()[1].as_expr() in (mod_cubic, -mod_cubic), "moduli cubic of m = 9(7 - 12s)^2/(3 - 8s)^3")
    coeffs = [7645373, -36518013, -58826817, -862407]
    witness = next(p for p in sp.primerange(5, 200) if coeffs[0] % p and all(sum(cf * pow(r, 3 - i, p) for i, cf in enumerate(coeffs)) % p for r in range(p)))
    require(sp.Poly(mod_cubic, m).is_irreducible, "the moduli cubic is irreducible over Q")
    vals = {name: mod_cubic.subs(m, v) for name, v in (("-1/3", sp.Rational(-1, 3)), ("-9/5", sp.Rational(-9, 5)), ("-5/81", sp.Rational(-5, 81)))}
    require(vals["-1/3"] == sp.Rational(388956952, 27) and vals["-9/5"] == sp.Rational(-7235039232, 125)
            and vals["-5/81"] == sp.Rational(1396590645248, 531441), "values of the moduli cubic at -1/3, -9/5, -5/81")
    rejects(mut, "the Bring value m = -9/5 is a root of the moduli cubic", vals["-9/5"] == 0)
    res["moduli_cubic"] = {"irreducible": True, "no_root_modulo": int(witness), "P(-1/3)": str(vals["-1/3"]), "P(-9/5)": str(vals["-9/5"]),
                           "P(-5/81)": str(vals["-5/81"])}
    # 4. Segre parametrisation and the branch form of a trigonal pencil.
    aa, bb, cc = z1 + z2, z1 + z3, z1 + z4
    require(sp.expand(p2 - aa ** 2 - bb ** 2 - cc ** 2) == 0 and sp.expand(p3 - 3 * aa * bb * cc) == 0, "p_2 = a^2 + b^2 + c^2 and p_3 = 3abc")
    require(sp.expand((t + x) ** 2 + (sp.I * (x - t)) ** 2 + (t * x - 1) ** 2 - (1 + t * x) ** 2) == 0, "Segre parametrisation of a^2 + b^2 + c^2 = w^2")
    f_k = k * (1 + t * x) ** 3 + 3 * sp.I * (x - t) * (x + t) * (t * x - 1)
    f1 = t ** 12 - 33 * t ** 8 - 33 * t ** 4 + 1
    f2 = t ** 2 * (t ** 4 - 1) ** 2
    p_k = k * f1 + 3 * sp.I * (3 * k ** 2 + 1) * f2
    require(sp.expand(sp.discriminant(f_k, x) + 108 * sp.I * p_k) == 0, "disc_x F_k = -108 i P_k")
    # 5. disc_t P_k = 2^52 3^16 k^6 (3k^2 - 1)^16.  With t = w tau, w^2 = i, P_k(w tau) is real and
    #    disc_t P_k = -disc_tau Q_k.  Both sides have degree <= 44 in k; 49 values prove the identity.
    c0 = 193865196655121704943616
    require(c0 == 2 ** 52 * 3 ** 16, "the constant is 2^52 3^16")

    def q_k(kv):
        co = [0] * 13
        co[12] += -kv
        co[8] += -33 * kv
        co[4] += 33 * kv
        co[0] += kv
        w = -3 * (3 * kv * kv + 1)
        co[10] += w
        co[6] += 2 * w
        co[2] += w
        return co[::-1]

    def disc_int(a):
        n = len(a) - 1
        d = [a[i] * (n - i) for i in range(n)]
        rows = [[0] * i + a + [0] * (n - 2 - i) for i in range(n - 1)] + [[0] * i + d + [0] * (n - 1 - i) for i in range(n)]
        val, rem = divmod(bareiss_det(rows), a[0])
        require(rem == 0, "the Sylvester determinant is divisible by the leading coefficient")
        return (-1) ** (n * (n - 1) // 2) * val

    discs = {kv: -disc_int(q_k(kv)) for kv in range(1, 50)}
    require(all(discs[kv] == c0 * kv ** 6 * (3 * kv * kv - 1) ** 16 for kv in discs), "disc_t P_k = 2^52 3^16 k^6 (3k^2 - 1)^16")
    direct = sp.discriminant(sp.Poly(p_k.subs(k, 1), t, extension=sp.I), t)
    require(sp.expand(direct) == c0 * 2 ** 16, "direct Gaussian discriminant at k = 1")
    rejects(mut, "the discriminant formula with exponent 15", discs[2] == c0 * 2 ** 6 * 11 ** 15)
    res["branch_form"] = {"disc_constant": "2^52 * 3^16", "k_values": len(discs), "repeated_roots_only_at": "k = 0 or 3k^2 = 1"}
    # 6. Fourth transvectant: which members of the tetrahedral pencil are icosahedral.
    xx, yy = sp.symbols("xx yy")

    def transv(fa, fb, r):
        return sp.expand(sum((-1) ** i * sp.binomial(r, i) * sp.diff(fa, xx, r - i, yy, i) * sp.diff(fb, xx, i, yy, r - i) for i in range(r + 1)))

    g1 = xx ** 12 - 33 * xx ** 8 * yy ** 4 - 33 * xx ** 4 * yy ** 8 + yy ** 12
    g2 = xx ** 2 * yy ** 2 * (xx ** 4 - yy ** 4) ** 2
    t4 = transv(g1 + c * g2, g1 + c * g2, 4)
    content = sp.gcd_list([sp.Poly(co, c).as_expr() for co in sp.Poly(t4, xx, yy).coeffs()])
    require(sp.expand(content - 38880 * (5 * c ** 2 - 484)) == 0 or sp.expand(content + 38880 * (5 * c ** 2 - 484)) == 0,
            "(F, F)_4 vanishes exactly for 5 c^2 = 484")
    klein = xx * yy * (xx ** 10 + 11 * xx ** 5 * yy ** 5 - yy ** 10)
    require(transv(klein, klein, 4) == 0, "control: Klein's icosahedral form has vanishing fourth transvectant")
    rejects(mut, "the octahedral edge form alone has vanishing fourth transvectant", transv(g1, g1, 4) == 0)
    cond = sp.expand(k ** 2 * (5 * (3 * sp.I * (3 * k ** 2 + 1) / k) ** 2 - 484))
    require(sp.expand(cond + 45 * (3 * k ** 2 + 1) ** 2 + 484 * k ** 2) == 0, "with c = 3i(3k^2 + 1)/k the condition is 45(3m + 1)^2 + 484 m = 0, m = k^2")
    ico = sp.expand(45 * (3 * m + 1) ** 2 + 484 * m)
    require(sp.expand(ico - (5 * m + 9) * (81 * m + 5)) == 0, "icosahedral parameters: (5m + 9)(81m + 5) = 0")
    rejects(mut, "m = -9/5 is the only icosahedral parameter", ico.subs(m, sp.Rational(-5, 81)) != 0)
    require(sp.resultant(f, 7 - 12 * s, s) == 13, "Res(f, 7 - 12s) = 13: B_s is never 0, so k = 0 is excluded")
    res["automorphisms"] = {"icosahedral_m": ["-9/5", "-5/81"], "octahedral_m": ["0", "-1/3"], "all_excluded_by": "irreducible moduli cubic and Res(f, 7 - 12s) = 13",
                            "response_tests_only": "-9/5", "group": "S_4"}
    # 7. S_4 acting on canonical differentials: character, quotient genera, ramification.
    perms, chi, genus = s4_data()
    classes = {"1": (0, 1, 2, 3), "(12)": (1, 0, 2, 3), "(12)(34)": (1, 0, 3, 2), "(123)": (1, 2, 0, 3), "(1234)": (1, 2, 3, 0)}
    require([chi(g) for g in classes.values()] == [4, -2, 0, 1, 0], "character of H^0(K_C): 4, -2, 0, 1, 0")
    quot = {name: genus(gens) for name, gens in (("(12)", [classes["(12)"]]), ("(12)(34)", [classes["(12)(34)"]]), ("(123)", [classes["(123)"]]),
                                                 ("(1234)", [classes["(1234)"]]), ("S_4", [classes["(12)"], classes["(1234)"]]),
                                                 ("A_4", [classes["(123)"], classes["(12)(34)"]]), ("S_3", [classes["(12)"], classes["(123)"]]),
                                                 ("V_4", [classes["(12)(34)"], (2, 3, 0, 1)]))}
    require({kk: (int(v[0]), v[1]) for kk, v in quot.items()} == {"(12)": (1, 2), "(12)(34)": (2, 2), "(123)": (2, 3), "(1234)": (1, 4), "S_4": (0, 24),
                                                                  "A_4": (1, 12), "S_3": (0, 6), "V_4": (1, 4)}, "quotient genera")
    fixed = {name: Fraction(6 - order * (2 * int(quot[name][0]) - 2), order - 1) for name, order in (("(12)", 2), ("(12)(34)", 2), ("(123)", 3))}
    require(fixed == {"(12)": 6, "(12)(34)": 2, "(123)": 0} and 6 - 4 * (2 * 1 - 2) == 2 * (4 - 1), "fixed points 6, 2, 0 and two points with e = 4")
    require(24 * (-2 + 3 * Fraction(1, 2) + Fraction(3, 4)) == 6, "signature (0; 2, 2, 2, 4)")
    rejects(mut, "without the sign twist C/S_4 still has genus zero", sum(sum(1 for i in range(4) if g[i] == i) for g in perms) == 0)
    res["s4_action"] = {"character": [4, -2, 0, 1, 0], "genera": {kk: int(v[0]) for kk, v in quot.items()}, "signature": "(0; 2, 2, 2, 4)"}
    # 8. Jacobian factors.
    quartic_z = sp.symbols("zz")
    delta = sp.expand(sp.discriminant(quartic_z ** 4 - quartic_z ** 3 + s * quartic_z ** 2 - (2 * s - 1) * quartic_z + u, quartic_z))
    claim = (256 * u ** 3 + (-128 * s ** 2 - 240 * s + 165) * u ** 2 + (16 * s ** 4 + 412 * s ** 3 - 484 * s ** 2 + 150 * s - 6) * u
             - 16 * s ** 5 - 268 * s ** 4 + 608 * s ** 3 - 491 * s ** 2 + 174 * s - 23)
    require(sp.expand(delta - claim) == 0, "Delta_s(u)")
    quartic = sp.expand((1 - X) * (1 + 3 * X - 4 * s * (X + 1) ** 2 + 4 * (2 * s - 1) * (X + 1) ** 3))
    a4, a3, a2, a1, a0 = sp.Poly(quartic, X).all_coeffs()
    inv_i = sp.expand(12 * a4 * a0 - 3 * a3 * a1 + a2 ** 2)
    inv_j = sp.expand(72 * a4 * a2 * a0 + 9 * a3 * a2 * a1 - 27 * a4 * a1 ** 2 - 27 * a0 * a3 ** 2 - 2 * a2 ** 3)
    j_half = 512 * s ** 3 + 7200 * s ** 2 - 8856 * s + 2619
    h = 32 * s ** 3 + 207 * s ** 2 - 270 * s + 81
    kap = 512 * s ** 3 - 31680 * s ** 2 + 36504 * s - 10611
    require(sp.expand(inv_i - (8 * s - 3) ** 2) == 0 and sp.expand(inv_j - 2 * j_half) == 0, "I = (8s - 3)^2 and J = 2(512 s^3 + 7200 s^2 - 8856 s + 2619)")
    require(sp.expand((8 * s - 3) ** 6 - j_half ** 2 + 1728 * (12 * s - 7) ** 2 * h) == 0, "(8s - 3)^6 - (J/2)^2 = -1728 (12s - 7)^2 h(s)")
    # the transposition quotient: sigma = x_1 + x_2, pi = x_1 x_2 on e_1 = 1
    sg, pi_ = sp.symbols("sg pi_")
    cubic_rel = (s - (1 - sg) * sg - pi_) * sg + (1 - sg) * pi_ - (2 * s - 1)
    pi_sol = sp.solve(cubic_rel, pi_)[0]
    num, den = sp.fraction(sp.together(sg ** 2 - 4 * pi_sol))
    require(sp.simplify(sp.cancel(num / den * (1 - 2 * sg) ** 2).subs(sg, 1 / (X + 1)) * (X + 1) ** 4 - quartic) == 0,
            "the transposition quotient is the double cover branched over the displayed quartic")
    cu = sp.Poly(claim, u).all_coeffs()
    b2, b4, b6 = 4 * cu[1], 2 * 256 * cu[2], 4 * 65536 * cu[3]
    c4 = sp.expand(b2 ** 2 - 24 * b4)
    c6 = sp.expand(-b2 ** 3 + 36 * b2 * b4 - 216 * b6)
    disc0 = sp.expand((c4 ** 3 - c6 ** 2) / 1728)
    require(sp.expand(c4 - 16 * (8 * s - 3) * kap) == 0 and sp.expand(disc0 + 2 ** 24 * (12 * s - 7) ** 2 * h ** 3) == 0,
            "c_4(E_0) = 16 (8s - 3) kappa and Delta(E_0) = -2^24 (12s - 7)^2 h^3")
    require(sp.expand(c4 ** 3 * 2 ** 12 * (12 * s - 7) ** 2 * h ** 3 + (8 * s - 3) ** 3 * kap ** 3 * disc0) == 0,
            "j(E_0) = -(8s - 3)^3 kappa^3 / (2^12 (12s - 7)^2 h^3)")
    require(sp.expand(1728 * 4 * inv_i ** 3 * (12 * s - 7) ** 2 * h + (8 * s - 3) ** 6 * (4 * inv_i ** 3 - inv_j ** 2)) == 0,
            "j(E_1) = -(8s - 3)^6 / ((12s - 7)^2 h)")
    rejects(mut, "j(E_0) and j(E_1) coincide as rational functions of s",
            sp.expand((8 * s - 3) ** 3 * kap ** 3 * h - 2 ** 12 * h ** 3 * (8 * s - 3) ** 6) == 0)
    require(sp.expand(3 * b_s ** 2 - a_s ** 3 - h / 4) == 0, "3 B_s^2 - A_s^3 = h/4")
    norms = {"7-12s": sp.resultant(f, 7 - 12 * s, s), "h": sp.resultant(f, h, s), "8s-3": sp.resultant(f, 8 * s - 3, s), "kappa": sp.resultant(f, kap, s)}
    require(norms == {"7-12s": 13, "h": 159823, "8s-3": -197, "kappa": 21078254539} and factorint(159823) == {181: 1, 883: 1}
            and factorint(21078254539) == {68767: 1, 306517: 1}, "norms 13, 181 * 883, -197, 68767 * 306517")
    f2_poly = sp.Poly(f, s, modulus=2)
    require(f2_poly.is_irreducible and all(sp.gcd(sp.Poly(g, s, modulus=2), f2_poly).degree() == 0 for g in (8 * s - 3, kap, 12 * s - 7, h)),
            "2 is inert and 8s - 3, kappa, 12s - 7, h are units there: v_2(j(E_0)) = -12, v_2(j(E_1)) = 0")
    # at the ramified prime (t) over 7, v(s) = -1 and a polynomial with 7-adic unit leading coefficient has v = -degree
    require(all(lead % 7 for lead in (8, 512, 12, 32)) and 3 * (-1) + 3 * (-3) - 2 * (-1) - 3 * (-3) == -1 and 6 * (-1) - 2 * (-1) - (-3) == -1,
            "v_t(j(E_0)) = -1 and v_t(j(E_1)) = -1")
    w = sp.symbols("w")
    require(sp.discriminant(w ** 3 - 7 * w + 7, w) == 49 and sp.expand(sp.resultant(f, w * s - 1, s) + w ** 3 - 7 * w + 7) == 0,
            "t = 1/s has minimal polynomial t^3 - 7t + 7 of discriminant 49")
    res["jacobian"] = {"j(E_0)": "-(8s-3)^3 kappa^3 / (2^12 (12s-7)^2 h^3)", "j(E_1)": "-(8s-3)^6 / ((12s-7)^2 h)",
                       "v_2": {"j(E_0)": -12, "j(E_1)": 0}, "norms": {kk: int(v) for kk, v in norms.items()}}
    # 9. Euler factors: #C(F_p) = p + 1 - a_0 - 3 a_1 at nine primes of degree one.
    for p, r, n0, tr0, n1, tr1, tr_c, n_c in EULER_TABLE:
        require(f7(r) % p == 0 and e0_points(p, r) == n0 and e1_points(p, r) == n1 and p + 1 - n0 == tr0 and p + 1 - n1 == tr1
                and tr0 + 3 * tr1 == tr_c and sextic_points(p, r) == n_c == p + 1 - tr_c, f"Euler row ({p}, {r})")
    rejects(mut, "#C(F_p) = p + 1 - a_0 - 2 a_1 at (29, 2)", 29 + 1 - (-6) - 2 * (-6) == 54)
    rejects(mut, "the three primes over 29 have equal traces on E_0", len({row[3] for row in EULER_TABLE if row[0] == 29}) == 1)
    res["euler_rows"] = len(EULER_TABLE)
    res["curve_counts"] = [row[7] for row in EULER_TABLE]
    # 10. Torsion.
    u0 = (-s ** 2 + 6 * s - 3) / 12
    require(sp.expand(modf(claim.subs(u, u0)) - modf(-3 * ((-1673 * s ** 2 + 1890 * s - 535) / 252) ** 2)) == 0,
            "Delta_s(u_0) = -3 ((-1673 s^2 + 1890 s - 535)/252)^2")
    require(modf((2 * claim * sp.diff(claim, u, 2) - sp.diff(claim, u) ** 2).subs(u, u0)) == 0, "u_0 is a root of the 3-division polynomial")
    orders = (36 * 36 ** 3, 51 * 35 ** 3)
    require(gcd(*orders) == 3 and orders == (1679616, 2186625), "gcd(#J(F_p), #J(F_q)) = gcd(36^4, 51 * 35^3) = 3")
    rejects(mut, "the two reduction orders are coprime", gcd(*orders) == 1)
    res["torsion"] = {"upper_bound": 3, "orders": list(orders),
                      "lower_bound": "C_3: the deck generator of the unramified cover C/V_4 -> C/A_4 is translation by a K-point of order 3 "
                                     "on Jac(C/V_4), and pullback to J(C) is injective on 3-torsion (pi_* pi^* = [4]); genera and fixed points in block 7"}
    # 11. Bad primes.  Singular points have at most two coordinate values; patterns 3+1 and 2+2.
    v = sp.symbols("v")
    pat = {}
    for name, pt in (("31", [1, 1, 1, v]), ("22", [1, 1, v, v])):
        pe = [sum(sp.Mul(*cmb) for cmb in itertools.combinations(pt, r)) for r in (1, 2, 3)]
        pat[name] = sp.resultant(sp.expand(pe[1] - s * pe[0] ** 2), sp.expand(pe[2] - (2 * s - 1) * pe[0] ** 3), v)
    require(sp.expand(pat["31"] + 2 * h) == 0 and sp.expand(pat["22"] + 8 * (12 * s - 7) ** 2) == 0, "pattern resultants -2 h(s) and -8 (12s - 7)^2")
    n31, n22 = sp.resultant(f, pat["31"], s), sp.resultant(f, pat["22"], s)
    require(n31 == -1278584 and factorint(n31) == {2: 3, 181: 1, 883: 1} and n22 == -86528 and factorint(n22) == {2: 9, 13: 2}, "norms -2^3 181 883 and -2^9 13^2")
    # infinite points of the two charts: (0,0,0,1) has q = -s, (0,0,1,1) needs 4s = 1 and 2s = 1
    #   and (0,0,1,1) has q = 1 - 4s, c = 8 - 16s, which generate an ideal containing 4
    require(abs(sp.resultant(f, s, s)) == 1 and sp.expand((8 - 16 * s) - 4 * (1 - 4 * s)) == 4,
            "the chart-infinity points are not on the curve at odd primes away from 7")
    bad = {}
    smooth = {}
    for p in (13, 181, 883, 197, 29, 41, 43):
        for r in f7_roots(p):
            d31, d22 = pattern_data(p, r, "31"), pattern_data(p, r, "22")
            if len(d31.sing) > 1 or len(d22.sing) > 1:
                bad[(p, r)] = (d31, d22)
            else:
                smooth.setdefault(p, []).append(r)
    require(sorted(bad) == [(13, 6), (181, 151), (883, 667)], "exactly one bad prime above each of 13, 181, 883")
    require(smooth == {13: [9, 12], 181: [54, 158], 883: [529, 571], 197: [11, 25, 162], 29: [2, 7, 21], 41: [23, 25, 35], 43: [11, 37, 39]},
            "smooth reduction at every other prime tested, including (197, s = 25) where 8s - 3 = 0")
    require((8 * 25 - 3) % 197 == 0, "at (197, s = 25) the quadric is a cone")
    d31, d22 = bad[(13, 6)]
    g = d22.sing
    require(len(d31.sing) == 1 and len(g) == 3 and g[0] == 1 and peval(g, 1, 13) and peval(g, 12, 13) and d22.node,
            "(13, s = 6): two reciprocal parameters on the 2+2 chart, six ordinary nodes")
    nodes = {"(13, s=6)": 6}
    for p, r in ((181, 151), (883, 667)):
        d31, d22 = bad[(p, r)]
        require(len(d22.sing) == 1 and len(d31.sing) == 2 and peval(d31.sing, 1, p) and d31.node, f"({p}, s = {r}): one parameter on the 3+1 chart, four ordinary nodes")
        nodes[f"({p}, s={r})"] = 4
    require(all(pow(r, -1, p) == tinv for p, r, tinv in ((13, 6, 11), (181, 151, 6), (883, 667, 372), (197, 25, 134))), "the ideals in t = 1/s: t = 11, 6, 372 and 134")
    rejects(mut, "(13, s = 9) is a bad prime", (13, 9) in bad)
    rejects(mut, "the cone prime (197, s = 25) is bad", (197, 25) in bad)
    # p = 2: [1:1:1:1] lies on the curve and both gradients are (1,1,1,1) there
    at_ones = [6 - 16 * s, 4 - 64 * (2 * s - 1), 4 * (1 - 2 * s) - 1, 6 - 4 + 1 - 48 * (2 * s - 1)]     # q, c, dq/dx_i, dc/dx_i
    require(all(sp.Poly(e, s, modulus=2).is_zero for e in at_ones[:2]) and all(sp.Poly(e - 1, s, modulus=2).is_zero for e in at_ones[2:]),
            "p = 2: [1:1:1:1] is on the curve and both gradients reduce to (1,1,1,1)")
    # p = 3, 5 (inert): both pattern resultants are units modulo (p, f)
    for p in (3, 5):
        fp = sp.Poly(f, s, modulus=p)
        require(fp.is_irreducible and all(sp.gcd(sp.Poly(pat[name], s, modulus=p), fp).degree() == 0 for name in pat), f"smooth reduction at the inert prime {p}")
    res["bad_primes"] = {"ideals": ["(2)", "(t) over 7", "(13, t - 11)", "(181, t - 6)", "(883, t - 372)"], "nodes": nodes,
                         "norms": {"3+1": int(n31), "2+2": int(n22)}, "cone_control": "(197, t - 134) smooth"}
    # 12. Literal interaction with FourTermEquation.lean.
    four = lean("FourTermEquation.lean")
    if four is not None:
        require("ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|)" in four[24] and "HeightLe 29 N c x" in four[27]
                and "7 ≤ N → N ≠ 8" in four[26], "FourTermEquation.lean:22-27")
        res["literal"] = "checked"
    else:
        res["literal"] = "sources absent"
    # 13. Cross-check with the post-pin audit of W14-P11, which lists (q; a_A, a_T; #C) by the ideal (p, t - t_0), t = 1/s.
    #     Its E_A = C/A_4 and E_T = C/<(12)> are E_0 and E_1 here.  Skipped when that report is absent.
    w14 = ROOT / W14_AUDIT
    if w14.is_file():
        text = w14.read_text(encoding="utf-8")
        rows = []
        for p, r, _, a0, _, a1, _, nc in EULER_TABLE:
            row = f"$({p},t-{pow(r, -1, p)})$ ${a0},{a1};{nc}$"
            require(row in text, f"the W14 audit lists {row}")
            rows.append(row)
        rejects(mut, "the W14 audit lists (29, t - 15) with the traces of (29, t - 25)", "$(29,t-15)$ $-9,-5;54$" in text)
        res["w14_cross_check"] = {"rows_matched": len(rows), "source": W14_AUDIT}
    else:
        res["w14_cross_check"] = "absent"
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Stage p11: space octics on the Fermat septic X_7
# --------------------------------------------------------------------------
PLUCKER_PAIRS = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))


def line_points(F, p, z):
    """Two spanning points of every line modulo p, with zeta = z."""
    def cv(w):
        return tuple(0 if x is None else (x[0] * pow(z, x[1], p)) % p for x in w)

    return [(cv(u), cv(v)) for u, v in F.le]


def plucker(u, v, p):
    return tuple((u[i] * v[j] - u[j] * v[i]) % p for i, j in PLUCKER_PAIRS)


def normalize(vec, p):
    for x in vec:
        if x:
            inv = pow(x, p - 2, p)
            return tuple((y * inv) % p for y in vec)
    return None


def reguli_through(F, l0, p, z):
    """All reguli {lines of one ruling of a quadric} with at least three Fermat lines, one of them l0.

    For each line l1 skew to l0, the lines skew to both are grouped by the class of their Pluecker
    vector modulo span(P(l0), P(l1)).  Reduction can only merge classes, never split them."""
    allmask = (1 << F.nl) - 1
    skew = [allmask & ~F.meet[i] & ~(1 << i) for i in range(F.nl)]
    pl = [plucker(u, v, p) for u, v in line_points(F, p, z)]
    out = {}
    p0 = pl[l0]
    for l1 in bits(skew[l0]):
        p1 = pl[l1]
        c0 = next(c for c in range(6) if p0[c])
        inv0 = pow(p0[c0], p - 2, p)
        q0 = tuple(x * inv0 % p for x in p0)
        q1 = tuple((x - p1[c0] * y) % p for x, y in zip(p1, q0))
        c1 = next(c for c in range(6) if q1[c])
        inv1 = pow(q1[c1], p - 2, p)
        q1 = tuple(x * inv1 % p for x in q1)
        q0 = tuple((x - q0[c1] * y) % p for x, y in zip(q0, q1))
        groups = {}
        for l2 in bits(skew[l0] & skew[l1]):
            v = pl[l2]
            a = v[c0]
            b = v[c1]
            groups.setdefault(normalize(tuple((x - a * y - b * yy) % p for x, y, yy in zip(v, q0, q1)), p), []).append(l2)
        for members in groups.values():
            fs = frozenset([l0, l1] + members)
            out[fs] = out.get(fs, 0) + 1
    return out, skew


def plucker_exact(F, idx):
    u, v = F.le[idx]
    out = []
    for a, b in PLUCKER_PAIRS:
        if u[a] is not None and v[b] is not None:
            out.append((u[a][0] * v[b][0], (u[a][1] + v[b][1]) % F.m))
        elif u[b] is not None and v[a] is not None:
            out.append((-u[b][0] * v[a][0], (u[b][1] + v[a][1]) % F.m))
        else:
            out.append(None)
    return out


def exactly_dependent(F, lines):
    """Four lines whose exact Pluecker vectors over Z[zeta] have rank < 4 (all 4 x 4 minors vanish)."""
    rows = [plucker_exact(F, i) for i in lines]
    return all(cyc_zero(cyc_det4([[r[c] for c in cols] for r in rows], F.m)) for cols in itertools.combinations(range(6), 4))


def label_action(m):
    """Permutations of the line labels induced by diag(zeta^e) and by coordinate permutations."""
    mm = m * m

    def canon(eqs):
        norm = {}
        for i, j, a in eqs:
            if i > j:
                i, j, a = j, i, -a
            norm[(i, j)] = a % m
        for pr, (first, second) in enumerate(PAIRINGS):
            if first in norm and second in norm:
                return pr * mm + m * norm[first] + norm[second]
        raise CheckFailure("not a line label")

    def eqs_of(idx):
        pr, r = divmod(idx, mm)
        a, b = divmod(r, m)
        (i, j), (k, l) = PAIRINGS[pr]
        return [(i, j, a), (k, l, b)]

    def act_perm(sigma):        # y_{sigma(i)} = x_i
        return [canon([(sigma[i], sigma[j], a) for i, j, a in eqs_of(idx)]) for idx in range(3 * mm)]

    def act_diag(e):            # y_i = zeta^{e_i} x_i
        return [canon([(i, j, a + e[i] - e[j]) for i, j, a in eqs_of(idx)]) for idx in range(3 * mm)]

    return act_perm, act_diag


def solve_transversal(pt, l1, l2, p):
    """The point of l1 on the line through pt that meets l1 and l2 (l1, l2 skew, pt on neither)."""
    mat = [[l1[0][r], l1[1][r], l2[0][r], l2[1][r], pt[r]] for r in range(4)]
    for c in range(4):
        piv = next(r for r in range(c, 4) if mat[r][c] % p)
        mat[c], mat[piv] = mat[piv], mat[c]
        inv = pow(mat[c][c], p - 2, p)
        mat[c] = [x * inv % p for x in mat[c]]
        for r in range(4):
            if r != c and mat[r][c]:
                f = mat[r][c]
                mat[r] = [(x - f * y) % p for x, y in zip(mat[r], mat[c])]
    return tuple((mat[0][4] * l1[0][r] + mat[1][4] * l1[1][r]) % p for r in range(4))


def residual_form(quadric, pts, p):
    """The residual (4,4) form of X_7 on a quadric carrying 3 + 3 Fermat lines.

    The quadric is parametrised by x(s, t) = (A0 + s A1) + t (B0 + s B1), where A0, A1 span one line
    of the first ruling and B0 + s B1 is the point of a second line on the transversal through
    A0 + s A1.  Returns psi[i][j] = coefficient of s^i t^j after removing the six lines."""
    rule_a = sorted(sorted(part) for part in quadric)[0]
    l0, l1, l2 = (pts[i] for i in rule_a)
    a0, a1 = l0
    b0 = solve_transversal(a0, l1, l2, p)
    b1 = solve_transversal(a1, l1, l2, p)
    b2 = solve_transversal(tuple((x + y) % p for x, y in zip(a0, a1)), l1, l2, p)
    sol = None
    for i in range(4):
        for j in range(i + 1, 4):
            det = (b0[i] * b1[j] - b0[j] * b1[i]) % p
            if det:
                inv = pow(det, p - 2, p)
                sol = ((b2[i] * b1[j] - b2[j] * b1[i]) * inv % p, (b0[i] * b2[j] - b0[j] * b2[i]) * inv % p)
                break
        if sol:
            break
    b0 = tuple(x * sol[0] % p for x in b0)
    b1 = tuple(x * sol[1] % p for x in b1)
    coef = [[] for _ in range(8)]
    for k in range(4):
        apow = [[1]]
        bpow = [[1]]
        for _ in range(7):
            apow.append(pmul(apow[-1], ptrim([a0[k], a1[k]]), p))
            bpow.append(pmul(bpow[-1], ptrim([b0[k], b1[k]]), p))
        for j in range(8):
            coef[j] = padd(coef[j], pscale(pmul(apow[7 - j], bpow[j], p), comb(7, j) % p, p), p)
    require(coef[0] == [] and coef[7] == [], "the lines t = 0 and t = infinity lie on X_7")
    t2 = next(t for t in range(1, p) if all(peval([peval(coef[j], s0, p) for j in range(1, 7)], t, p) == 0 for s0 in range(8)))
    quo = [None] * 5
    carry = coef[6]
    quo[4] = carry
    for j in range(4, 0, -1):
        carry = padd(coef[j + 1], pscale(carry, t2, p), p)
        quo[j - 1] = carry
    require(padd(coef[1], pscale(quo[0], t2, p), p) == [], "the third line of the first ruling divides the restriction")
    g = []
    for cpoly in quo:
        g = pgcd(g, cpoly, p) if g else ptrim(cpoly)
    q4 = [ptrim(pdivmod(cpoly, g, p)[0]) for cpoly in quo]
    require(max(len(cpoly) - 1 for cpoly in q4) == 4, "the residual has bidegree (4,4)")
    return [[(q4[j][i] if i < len(q4[j]) else 0) for j in range(5)] for i in range(5)]


def sing_free(psi, p, seed=1, tries=4):
    """True only if the (4,4) curve psi = 0 on P^1 x P^1 has no singular point over the closure of F_p.

    The four partial derivatives of the bihomogeneous form have bidegree (3,4) or (4,3); multiplying
    each by the two coordinates of the missing factor gives eight (4,4) forms whose common zeros are
    the singular points.  Three random combinations P1, P2, P3 are taken; a singular point makes
    Res_t(P1, P2) and Res_t(P1, P3) vanish at its s-coordinate (or drop in degree, if s is infinite).
    The resultants have degree <= 32 in s and are recovered from 33 values, so p must exceed 32."""
    require(p > 32, "sing_free needs 33 interpolation nodes")

    def ds(f):
        return [[(i + 1) * f[i + 1][j] % p for j in range(5)] for i in range(4)] + [[0] * 5]

    def dt(f):
        return [[(j + 1) * f[i][j + 1] % p for j in range(4)] + [0] for i in range(5)]

    def sh_s(f):
        return [[0] * 5] + [f[i][:] for i in range(4)]

    def sh_t(f):
        return [[0] + f[i][:4] for i in range(5)]

    def lin(a, f, b, g):
        return [[(a * f[i][j] + b * g[i][j]) % p for j in range(5)] for i in range(5)]

    fs, ft = ds(psi), dt(psi)
    fu1 = fs
    fu0 = lin(4, psi, -1, sh_s(fs))
    fv1 = ft
    fv0 = lin(4, psi, -1, sh_t(ft))
    require(not any(fu0[4]) and not any(fu1[4]) and not any(r[4] for r in fv0) and not any(r[4] for r in fv1), "partial derivatives drop one degree")
    forms = [fu0, sh_s(fu0), fu1, sh_s(fu1), fv0, sh_t(fv0), fv1, sh_t(fv1)]
    rng = random.Random(seed)
    xs = list(range(33))
    pw = [[pow(s0, i, p) for i in range(5)] for s0 in xs]

    def res(fa, fb):
        ys = []
        for row in pw:
            f = [sum(fa[i][j] * row[i] for i in range(5)) % p for j in range(5)]
            g = [sum(fb[i][j] * row[i] for i in range(5)) % p for j in range(5)]
            mat = [[0] * 8 for _ in range(8)]
            for r in range(4):
                for j in range(5):
                    mat[r][r + j] = f[4 - j]
                    mat[4 + r][r + j] = g[4 - j]
            ys.append(det_mod(mat, p))
        return interpolate(xs, ys, p)

    for _ in range(tries):
        combos = []
        for _ in range(3):
            cf = [rng.randrange(p) for _ in range(8)]
            combos.append([[sum(cf[k] * forms[k][i][j] for k in range(8)) % p for j in range(5)] for i in range(5)])
        r12 = res(combos[0], combos[1])
        r13 = res(combos[0], combos[2])
        both_deficient = len(r12) - 1 < 32 and len(r13) - 1 < 32
        if len(pgcd(r12, r13, p)) == 1 and not both_deficient:
            return True
    return False


def poly2_mul(a, b, p):
    out = {}
    for (i, j), x in a.items():
        for (k, l), yv in b.items():
            key = (i + k, j + l)
            out[key] = (out.get(key, 0) + x * yv) % p
    return {k: v for k, v in out.items() if v}


def poly2_add(a, b, p, cb=1):
    out = dict(a)
    for k, v in b.items():
        out[k] = (out.get(k, 0) + cb * v) % p
    return {k: v for k, v in out.items() if v}


def poly2_scale(a, c, p):
    return {k: v * c % p for k, v in a.items() if v * c % p}


def os_form(p, s):
    """The octic O_s = {q_s = r_s = 0} as a (4,4) form on the split quadric modulo p, or None when the
    quadric does not split over F_p.  Uses p_2 = (t + x)^2 - (x - t)^2 + (tx - 1)^2 = (1 + tx)^2."""
    require(f7(s) % p == 0, "s is a root of f modulo p")
    im = next((x for x in range(2, p) if x * x % p == p - 1), None)
    a_s = (3 - 8 * s) * pow(4, -1, p) % p
    w = next((x for x in range(1, p) if x * x % p == a_s), None)
    if im is None or w is None:
        return None
    half = pow(2, -1, p)
    quarter = pow(4, -1, p)
    a = {(1, 0): 1, (0, 1): 1}
    b = {(0, 1): im, (1, 0): (-im) % p}
    c = {(1, 1): 1, (0, 0): p - 1}
    y = poly2_scale({(0, 0): 1, (1, 1): 1}, pow(w, -1, p), p)

    def coord(sa, sb, sc):
        z = poly2_add(poly2_add(poly2_scale(a, sa % p, p), poly2_scale(b, sb % p, p), p), poly2_scale(c, sc % p, p), p)
        return poly2_add(poly2_scale(z, half, p), poly2_scale(y, quarter, p), p)

    xs = [coord(1, 1, 1), coord(1, -1, -1), coord(-1, 1, -1), coord(-1, -1, 1)]

    def esym(r):
        tot = {}
        for cmb in itertools.combinations(range(4), r):
            term = {(0, 0): 1}
            for k in cmb:
                term = poly2_mul(term, xs[k], p)
            tot = poly2_add(tot, term, p)
        return tot

    e1, e2, e3, e4 = esym(1), esym(2), esym(3), esym(4)
    require(e1 == y, "e_1 = y on the parametrised quadric")
    e1_2 = poly2_mul(e1, e1, p)
    require(poly2_add(e2, poly2_scale(e1_2, (-s) % p, p), p) == {}, "the parametrisation lies on q_s = 0")
    e1_4 = poly2_mul(e1_2, e1_2, p)
    r = poly2_add(poly2_add(poly2_mul(e1, e3, p), e4, p, cb=p - 1), poly2_scale(e1_4, s * (s - 1) % p, p), p)
    cs = poly2_add(e3, poly2_scale(poly2_mul(e1_2, e1, p), (-(2 * s - 1)) % p, p), p)
    p7 = {}
    for xx in xs:
        x2 = poly2_mul(xx, xx, p)
        x4 = poly2_mul(x2, x2, p)
        p7 = poly2_add(p7, poly2_mul(poly2_mul(x4, x2, p), xx, p), p)
    require(p7 == poly2_scale(poly2_mul(cs, r, p), 7, p), "on the quadric the septic is 7 c_s r_s")
    require(all(k[0] <= 4 and k[1] <= 4 for k in r), "r_s has bidegree (4,4)")
    return [[r.get((i, j), 0) for j in range(5)] for i in range(5)]


SIX_LINE_ORBITS = [1029, 1029, 1029, 1372, 1372, 1372, 2058, 2058, 2058]
PROFILES_THROUGH_L0 = {(3, 0): 2052, (3, 1): 2520, (3, 2): 504, (3, 3): 546, (4, 0): 72, (7, 7): 2}


def stage_p11():
    res = {}
    mut = []
    # 1. Line lattice of X_7.
    lb = lattice_basics(7, mut)
    F = lb.F
    G = F.gram
    require(lb.per_line == [26] and len(lb.basis) == 91 and lb.rank_sums == 38 and lb.rank_rel == 56 and lb.rank_rel - lb.rank_sums == 18,
            "26 meets per line, rank 91, 56 linear relations of which 18 come from (1)")
    minor = [[G[i][j] for j in lb.basis] for i in lb.basis]
    det = bareiss_det(minor)
    require(det == 7 ** 48, "determinant of the 91 x 91 basis minor is +7^48")
    smith = Counter(smith_valuations(G, 7, 6))
    require(dict(smith) == {0: 48, 1: 38, 2: 5} and 38 + 2 * 5 == 48, "Smith type 1^48 + 7^38 + 49^5; the basis lines span the line lattice")
    rejects(mut, "Smith type 1^48 + 7^48", dict(smith) == {0: 48, 1: 48})
    res["lattice"] = {"lines": F.nl, "meets_per_line": 26, "pairs_checked": lb.pairs, "rank": 91, "relations": 56, "from_(1)": 18,
                      "det_minor": "7^48", "smith": {"1": 48, "7": 38, "49": 5}}
    # 2. Numerical classes of an octic: K = 3H, D.H = 8.
    table = []
    for pa in range(10):
        d2 = 2 * pa - 26
        v2 = 448 - 49 * d2
        require(v2 == 1722 - 98 * pa and v2 % 49 == 7, "-(7D - 8H)^2 = 1722 - 98 p_a = 7 mod 49")
        table.append(v2)
    require(table == [1722, 1624, 1526, 1428, 1330, 1232, 1134, 1036, 938, 840], "the response's table")
    require(28 * 64 == 1792, "formula (2) at d = 8: 49 D^2 = 1792 - 7Q + S")
    rr = {pa: (10 - (16 + 1 - pa), 20 - (24 + 1 - pa), 35 - (32 + 1 - pa)) for pa in range(9)}
    require(all(v == (pa - 7, pa - 5, pa + 2) for pa, v in rr.items()) and 10 - 9 == 1, "h^0(I_C(2)) >= p_a - 7 (>= 1 for p_a = 9), h^0(I_C(3)) >= p_a - 5, h^0(I_C(4)) >= p_a + 2")
    types = {(a, 8 - a): (a - 1) * (7 - a) for a in range(1, 5)}
    require(types == {(1, 7): 0, (2, 6): 5, (3, 5): 8, (4, 4): 9} and 1 + 2 * 4 * (2 + 4 - 4) // 2 == 9, "octics on a quadric: p_a = 0, 5, 8, 9; on a cone p_a = 9")
    rejects(mut, "an octic of arithmetic genus 7 lies on a smooth quadric", 7 in types.values())
    res["numerics"] = {"minus_V2": table, "quadric_types": {f"({a},{b})": v for (a, b), v in types.items()}}
    # 3. The census sextic and its residual octic O_s.
    xv = sp.symbols("x0 x1 x2 x3")
    s = sp.symbols("s")
    el = [sp.Poly(sum(sp.Mul(*cmb) for cmb in itertools.combinations(xv, r)), *xv, s) for r in (1, 2, 3, 4)]
    e1, e2, e3, e4 = el
    ps = sp.Poly(s, *xv, s)
    fs = 7 * ps ** 3 - 7 * ps ** 2 + 1
    q_s = e2 - ps * e1 ** 2
    c_s = e3 - (2 * ps - 1) * e1 ** 3
    r_s = e1 * e3 - e4 + ps * (ps - 1) * e1 ** 4
    cof = (e1 ** 5 * ps ** 2 - 2 * e1 ** 5 * ps + e1 ** 5 + e1 ** 3 * e2 * ps - 2 * e1 ** 3 * e2 - e1 ** 2 * e3 * ps + 3 * e1 ** 2 * e3
           + e1 * e2 ** 2 - 2 * e1 * e4 - e2 * e3)
    p7 = sum((sp.Poly(xx, *xv, s) ** 7 for xx in xv), sp.Poly(0, *xv, s))
    require((p7 - 7 * c_s * r_s - fs * e1 ** 7 + 7 * q_s * cof).is_zero, "p_7 - 7 c_s r_s - f(s) e_1^7 = -7 q_s P_s")
    rejects(mut, "the same identity with r_s replaced by e_1 e_3 - e_4", (p7 - 7 * c_s * (e1 * e3 - e4) - fs * e1 ** 7 + 7 * q_s * cof).is_zero)
    a = sp.symbols("a")
    fa = 7 * s ** 3 - 7 * s ** 2 + 1
    r31 = sp.resultant(13 * a ** 3 - 15 * a ** 2 + 6 * a - 1, sp.expand(fa.subs(s, 3 * a - 6 * a ** 2)), a)
    r22 = [sp.resultant(4 * a ** 2 - 2 * a + sg, sp.expand(64 * fa.subs(s, sp.Rational(1, 4) + a - 2 * a ** 2)), a) for sg in (-1, 1)]
    require(r31 == -3464 and r22 == [3444736, 4096] and factorint(3464) == {2: 3, 433: 1} and factorint(3444736) == {2: 12, 29: 2},
            "pattern resultants -3464, 3444736, 4096")
    os_ok = {}
    for p, roots in ((41, (25, 35)), (197, (11,)), (337, (99, 235))):
        for r in roots:
            psi = os_form(p, r)
            require(psi is not None and sing_free(psi, p), f"O_s is smooth modulo ({p}, s - {r})")
            os_ok[f"({p}, {r})"] = "smooth"
    require(os_form(41, 23) is None, "at (41, s = 23) the quadric does not split over F_41")
    res["O_s"] = {"smooth_at": os_ok, "resultants": [int(r31)] + [int(v) for v in r22]}
    # 4. Reguli of Fermat lines.
    r29, skew = reguli_through(F, 0, 29, 7)
    r43, _ = reguli_through(F, 0, 43, 4)
    require(pow(7, 7, 29) == 1 and pow(4, 7, 43) == 1 and set(r29) == set(r43), "the same reguli through L_0 at 29 and at 43")
    require(all(v == len(kk) - 1 for kk, v in r29.items()), "a regulus with n lines is found from each of its n - 1 other lines")
    sizes = Counter(len(kk) for kk in r29)
    require(dict(sizes) == {3: 5622, 4: 72, 7: 2} and len(r29) == 5696, "5,696 = 5,622 + 72 + 2 reguli through L_0")
    big = [sorted(kk) for kk in r29 if len(kk) >= 4]
    require(len(big) == 74 and all(exactly_dependent(F, ls[:3] + [extra]) for ls in big for extra in ls[3:]),
            "every regulus with more than three lines is confirmed over Z[zeta_7]")
    small = [sorted(kk) for kk in r29 if len(kk) == 3][:50]
    neg = sum(exactly_dependent(F, ls + [extra]) for ls in small for extra in bits(skew[ls[0]] & skew[ls[1]] & skew[ls[2]])[:3])
    rejects(mut, "a fourth skew line outside a three-line regulus is exactly dependent on it", neg != 0)
    triples = 0
    for i in range(F.nl):
        for j in bits(skew[i] >> (i + 1) << (i + 1)):
            triples += bin(skew[i] & skew[j] >> (j + 1) << (j + 1)).count("1")
    require(triples == 287532 and sum((len(kk) - 1) * (len(kk) - 2) // 2 for kk in r29) == 3 * triples // F.nl == 5868, "287,532 skew triples")
    prof = Counter()
    six0 = []
    for fs_ in r29:
        ls = sorted(fs_)
        tm = F.meet[ls[0]] & F.meet[ls[1]] & F.meet[ls[2]]
        require(all((F.meet[l] & tm) == tm for l in ls), "every line of a regulus meets every common transversal")
        n2 = bin(tm).count("1")
        prof[(len(fs_), n2)] += 1
        if (len(fs_), n2) == (3, 3):
            six0.append((fs_, frozenset(bits(tm))))
    require(dict(prof) == PROFILES_THROUGH_L0, "ruling profiles (lines in the ruling of L_0, lines in the other ruling)")
    glob = {kk: Fraction(F.nl * v, kk[0]) for kk, v in prof.items()}
    one_sided = sum(v for kk, v in glob.items() if kk[1] <= 2)
    require(one_sided == 251370 and glob[(3, 3)] == 26754 and glob[(7, 7)] == 42 and one_sided + 13377 + 21 == 264768,
            "264,768 quadrics = 251,370 + 13,377 six-line + 21 fourteen-line")
    rejects(mut, "some quadric carries Fermat lines in a 4 + 2, 5 + 1 or 6 + 0 pattern", any(kk in prof for kk in ((4, 2), (5, 1), (6, 0), (4, 1), (4, 3))))
    seven = sorted(sorted(kk) for kk in r29 if len(kk) == 7)
    require(seven == [[8 * i for i in range(7)], sorted(7 * i + (-i) % 7 for i in range(7))], "the two seven-line reguli through L_0: x0 x3 = x1 x2 and x0 x2 = x1 x3")
    st, s0, s1, t0, t1, lam = sp.symbols("st s0 s1 t0 t1 lam")
    require(sp.expand((s0 * t0) ** 7 + (s1 * t1) ** 7 + (s0 * t1) ** 7 + (s1 * t0) ** 7 - (s0 ** 7 + s1 ** 7) * (t0 ** 7 + t1 ** 7)) == 0,
            "on x_i x_j = lambda x_k x_l the septic is (s0^7 + s1^7)(t0^7 + t1^7): fourteen lines and nothing else")
    res["reguli"] = {"through_L0": len(r29), "by_size": {str(kk): v for kk, v in sorted(sizes.items())}, "skew_triples": triples,
                     "profiles_through_L0": {f"({a_},{b_})": v for (a_, b_), v in sorted(prof.items())}, "quadrics": 264768,
                     "six_line": 13377, "fourteen_line": 21, "exact_confirmations": sum(len(ls) - 3 for ls in big)}
    # 5. Automorphism group acting on labels; orbits of the six-line quadrics.
    act_perm, act_diag = label_action(7)
    gens = [act_diag((1, 0, 0, 0)), act_diag((0, 1, 0, 0)), act_diag((0, 0, 1, 0)), act_perm((1, 0, 2, 3)), act_perm((1, 2, 3, 0))]
    for g in gens:
        require(sorted(g) == list(range(F.nl)) and all(((F.meet[i] >> j) & 1) == ((F.meet[g[i]] >> g[j]) & 1) for i in range(0, F.nl, 5) for j in range(F.nl)),
                "generators permute the lines and preserve incidence")
    pts29 = line_points(F, 29, 7)
    index29 = {normalize(plucker(u, v, 29), 29): i for i, (u, v) in enumerate(pts29)}
    require(len(index29) == F.nl, "147 distinct lines modulo 29")

    def image(idx, fn):
        u, v = pts29[idx]
        return index29[normalize(plucker(fn(u), fn(v), 29), 29)]

    require(all(image(i, lambda w: tuple(w[j] * pow(7, (1, 0, 0, 0)[j], 29) % 29 for j in range(4))) == gens[0][i] for i in range(F.nl))
            and all(image(i, lambda w: tuple(w[(1, 0, 2, 3).index(j)] for j in range(4))) == gens[3][i] for i in range(F.nl))
            and all(image(i, lambda w: tuple(w[(1, 2, 3, 0).index(j)] for j in range(4))) == gens[4][i] for i in range(F.nl)),
            "the label action agrees with the action on points modulo 29")
    elems = {tuple(range(F.nl))}
    todo = [tuple(range(F.nl))]
    rep = {0: tuple(range(F.nl))}
    while todo:
        xg = todo.pop()
        for g in gens:
            yg = tuple(g[i] for i in xg)
            if yg not in elems:
                elems.add(yg)
                todo.append(yg)
                rep.setdefault(yg[0], yg)
    require(len(elems) == 8232 == 7 ** 3 * 24 and len(rep) == F.nl, "group of order 8232, transitive on the 147 lines")
    quads = set()
    for i in range(F.nl):
        gi = rep[i]
        for ra, rb in six0:
            quads.add(frozenset((frozenset(gi[x] for x in ra), frozenset(gi[x] for x in rb))))
    require(len(quads) == 13377, "13,377 six-line quadrics")
    key = lambda q: sorted(sorted(part) for part in q)
    seen = set()
    reps = []
    orbit_sizes = []
    for q in sorted(quads, key=key):
        if q in seen:
            continue
        orb = {q}
        todo = [q]
        while todo:
            xq = todo.pop()
            for g in gens:
                yq = frozenset(frozenset(g[i] for i in part) for part in xq)
                if yq not in orb:
                    orb.add(yq)
                    todo.append(yq)
        seen |= orb
        reps.append(min(orb, key=key))
        orbit_sizes.append(len(orb))
    require(sorted(orbit_sizes) == SIX_LINE_ORBITS and sum(orbit_sizes) == 13377, "nine orbits: 3 x 1029, 3 x 1372, 3 x 2058")
    rejects(mut, "the six-line quadrics form a single orbit", len(orbit_sizes) == 1)
    res["six_line_quadrics"] = {"count": len(quads), "orbits": sorted(orbit_sizes), "group_order": len(elems),
                                "representatives": [key(q) for q in sorted(reps, key=key)]}
    # 6. Residual octics on the nine orbit representatives: smooth modulo 43, 71 and 113.
    smooth = {}
    for p, z in ((43, 4), (71, 20), (113, 16)):
        require(pow(z, 7, p) == 1 and z != 1, "z is a primitive seventh root of unity")
        pts = line_points(F, p, z)
        forms = [residual_form(q, pts, p) for q in reps]
        require(all(sing_free(psi, p) for psi in forms), f"all nine residual (4,4) curves are smooth modulo {p}")
        smooth[str(p)] = len(forms)
        if p == 43:
            nodal = [row[:] for row in forms[0]]
            nodal[0][0] = nodal[1][0] = nodal[0][1] = 0
            rejects(mut, "a (4,4) form made singular at the origin passes the smoothness test", sing_free(nodal, p))
    res["residual_octics"] = {"smooth_modulo": smooth, "genus": 9}
    # 7. Closure of the quadric stratum, given the pinned census of integral curves of degree <= 6:
    #    lines; no curves of degree 2, 3, 5; plane quartics; plane sextics and the 1,029 space sextics.
    #    A residual on an irreducible quadric has degree 6; its components are Fermat lines (each with
    #    multiplicity one) or one census sextic, of type (3,3) on its own smooth quadric.
    residual = {(a, 8 - a): (7 - a, a - 1) for a in range(1, 5)}
    require(residual == {(1, 7): (6, 0), (2, 6): (5, 1), (3, 5): (4, 2), (4, 4): (3, 3)}, "residual types")
    line_only = {kk: v for kk, v in residual.items() if not (v[0] >= 3 and v[1] >= 3)}
    require(sorted(line_only) == [(1, 7), (2, 6), (3, 5)] and all(v not in prof and v[::-1] not in prof for v in line_only.values()),
            "types (1,7), (2,6), (3,5) need 6+0, 5+1 or 4+2 Fermat lines on one quadric, which only the fourteen-line quadrics carry")
    total = 1029 + len(quads)
    require(total == 14406, "octics on quadrics: 1,029 residuals of census sextics and 13,377 residuals of six lines")
    res["quadric_stratum"] = {"integral_octics_on_quadrics": total, "all_smooth_of_genus": 9, "p_a_8": "does not occur", "p_a_9": "exactly these",
                              "depends_on": "pinned classification of integral curves of degree <= 6", "still_open": "non-quadric classes with p_a <= 7"}
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Stage p12: Newton identities for the (2,3) ansatz e_2 = a e_1^2, e_3 = b e_1^3 at p = 5, 7, 11, 13
# --------------------------------------------------------------------------
def stage_p12():
    res = {}
    mut = []
    a, b, q, u, v = sp.symbols("a b q u v")
    pw = [sp.Integer(4), sp.Integer(1), 1 - 2 * a, 1 - 3 * a + 3 * b]
    for n in range(4, 26):
        pw.append(sp.expand(pw[n - 1] - a * pw[n - 2] + b * pw[n - 3] - q * pw[n - 4]))
    c5 = 5 * a ** 2 - 5 * a * b - 5 * a + 5 * b + 1
    c7 = -7 * a ** 3 + 7 * a ** 2 * b + 14 * a ** 2 - 21 * a * b - 7 * a + 7 * b ** 2 + 7 * b + 1
    g11 = 4 * a ** 3 - 3 * a ** 2 * b - 10 * a ** 2 + 12 * a * b + 6 * a - 3 * b ** 2 - 5 * b - 1
    c11 = (-11 * a ** 5 + 11 * a ** 4 * b + 55 * a ** 4 - 110 * a ** 3 * b - 77 * a ** 3 + 66 * a ** 2 * b ** 2 + 165 * a ** 2 * b + 44 * a ** 2
           - 11 * a * b ** 3 - 110 * a * b ** 2 - 77 * a * b - 11 * a + 22 * b ** 3 + 33 * b ** 2 + 11 * b + 1)
    a13 = 6 * a ** 2 - 3 * a * b - 10 * a + 6 * b + 3
    b13 = (5 * a ** 4 - 4 * a ** 3 * b - 20 * a ** 3 + 30 * a ** 2 * b + 21 * a ** 2 - 12 * a * b ** 2 - 30 * a * b - 8 * a + b ** 3 + 10 * b ** 2 + 7 * b + 1)
    c13 = (13 * a ** 6 - 13 * a ** 5 * b - 91 * a ** 5 + 195 * a ** 4 * b + 182 * a ** 4 - 130 * a ** 3 * b ** 2 - 455 * a ** 3 * b - 156 * a ** 3
           + 26 * a ** 2 * b ** 3 + 390 * a ** 2 * b ** 2 + 364 * a ** 2 * b + 65 * a ** 2 - 130 * a * b ** 3 - 273 * a * b ** 2 - 117 * a * b - 13 * a
           + 13 * b ** 4 + 65 * b ** 3 + 52 * b ** 2 + 13 * b + 1)
    require(sp.expand(pw[5] - (-5 * q + c5)) == 0, "P_5 = -5q + c_5")
    require(sp.expand(pw[7] - (7 * (2 * a - b - 1) * q + c7)) == 0, "P_7 = 7(2a - b - 1) q + c_7")
    require(sp.expand(pw[11] - (-11 * (3 * a - b - 2) * q ** 2 + 11 * g11 * q + c11)) == 0, "P_11 = -11(3a - b - 2) q^2 + 11 g_11 q + c_11")
    require(sp.expand(pw[13] - (-13 * q ** 3 + 13 * a13 * q ** 2 - 13 * b13 * q + c13)) == 0, "P_13 = -13 q^3 + 13 A q^2 - 13 B q + C")
    rejects(mut, "P_7 has q-coefficient 7(2a - b)", sp.expand(pw[7] - (7 * (2 * a - b) * q + c7)) == 0)
    f7a = 7 * a ** 3 - 7 * a ** 2 + 1
    require(sp.expand(c7.subs(b, 2 * a - 1) - f7a) == 0 and sp.discriminant(f7a, a) == 49, "c_7(a, 2a - 1) = 7a^3 - 7a^2 + 1, discriminant 49")
    require(sp.groebner([2 * a - b - 1, c7], b, a, order="lex") == sp.groebner([b - 2 * a + 1, f7a], b, a, order="lex")
            and set(sp.groebner([2 * a - b - 1, c7], b, a, order="lex").exprs) == {b - 2 * a + 1, f7a},
            "I_7 = <b - 2a + 1, 7a^3 - 7a^2 + 1>")
    v11 = 22 * a ** 5 + 44 * a ** 3 - 220 * a ** 2 + 220 * a - 65
    require(sp.expand(g11.subs(b, 3 * a - 2) + (a - 1) * (5 * a ** 2 - 3)) == 0 and sp.expand(c11.subs(b, 3 * a - 2) - v11) == 0,
            "g_11(a, 3a - 2) = -(a - 1)(5a^2 - 3) and c_11(a, 3a - 2) = v_11")
    r11 = sp.resultant(-(a - 1) * (5 * a ** 2 - 3), v11, a)
    require(r11 == 5633 and factorint(5633) == {43: 1, 131: 1}, "Res = 5633 = 43 * 131")
    require(list(sp.groebner([3 * a - b - 2, g11, c11], b, a, order="lex").exprs) == [1], "I_11 = (1)")
    rejects(mut, "I_7 is the unit ideal", list(sp.groebner([2 * a - b - 1, c7], b, a, order="lex").exprs) == [1])
    leads = {}
    for mm in range(1, 7):
        pol = sp.Poly(pw[4 * mm + 1], q)
        require(pol.degree() == mm and pol.LC() == (-1) ** mm * (4 * mm + 1), "leading q-coefficient of P_{4m+1} is (-1)^m (4m + 1)")
        leads[str(4 * mm + 1)] = int(pol.LC())
    require(sp.Poly(pw[7], q).degree() == 1 and sp.Poly(pw[11], q).degree() == 2, "q-degrees at 7 and 11")
    r31 = sp.resultant(8 * v ** 3 - 15 * v ** 2 + 6 * v - 1, sp.expand(7 * (3 * v - 6 * v ** 2) ** 3 - 7 * (3 * v - 6 * v ** 2) ** 2 + 1), v)
    require(r31 == -1278584 and factorint(r31) == {2: 3, 181: 1, 883: 1}, "3+1 resultant -1278584 = -2^3 181 883")
    require([2 * 3 * p for p in (5, 7, 11, 13)] == [30, 42, 66, 78], "proper intersection lengths 6p")
    res["ideals"] = {"5": "(1), unit -5", "7": "<b - 2a + 1, 7a^3 - 7a^2 + 1>", "11": "(1), Res = 5633 = 43 * 131", "13": "(1), unit -13"}
    res["leading_coefficients"] = leads
    # the plane e_1 = 0
    e2, e3, e4 = sp.symbols("e2 e3 e4")
    qs = [sp.Integer(4), sp.Integer(0), -2 * e2, 3 * e3]
    for n in range(4, 14):
        qs.append(sp.expand(-e2 * qs[n - 2] + e3 * qs[n - 3] - e4 * qs[n - 4]))
    resid = {5: e2, 7: e2 ** 2 - e4, 11: e2 ** 4 - 3 * e2 ** 2 * e4 - e2 * e3 ** 2 + e4 ** 2,
             13: e2 ** 5 - 4 * e2 ** 3 * e4 - 2 * e2 ** 2 * e3 ** 2 + 3 * e2 * e4 ** 2 + e3 ** 2 * e4}
    signs = {5: -5, 7: 7, 11: 11, 13: -13}
    require(all(sp.expand(qs[p] - signs[p] * e3 * resid[p]) == 0 for p in resid), "on e_1 = 0: P_p = +-p e_3 R_p")
    rejects(mut, "on e_1 = 0 the septic is 7 e_3 e_2^2", sp.expand(qs[7] - 7 * e3 * e2 ** 2) == 0)
    x0, x1, x2 = sp.symbols("x0 x1 x2")
    x3 = -x0 - x1 - x2
    e3_plane = x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3
    require(sp.expand(e3_plane + (x0 + x1) * (x0 + x2) * (x1 + x2)) == 0, "e_3 = -(x0 + x1)(x0 + x2)(x1 + x2) on the plane: three Fermat lines")
    table = {}
    for p, rp in resid.items():
        on_line = sp.expand(rp.subs({e2: -u ** 2 - v ** 2, e3: 0, e4: u ** 2 * v ** 2}))
        ratio = sp.cancel(on_line / sp.cancel((u ** (p - 1) - v ** (p - 1)) / (u ** 2 - v ** 2)))
        require(ratio in (1, -1), "R_p meets each of the three lines in the p - 3 points u^(p-1) = v^(p-1), u^2 != v^2")
        genus = (p - 4) * (p - 5) // 2
        require(2 * genus - 2 - (p - 4) * (p - 3) == -2 * (p - 3), "adjunction: R_p^2 = -2(p - 3)")
        table[str(p)] = {"degree": p - 3, "genus": genus, "self_intersection": -2 * (p - 3), "diagonal_orbit": p ** 3}
    require(table == {"5": {"degree": 2, "genus": 0, "self_intersection": -4, "diagonal_orbit": 125},
                      "7": {"degree": 4, "genus": 3, "self_intersection": -8, "diagonal_orbit": 343},
                      "11": {"degree": 8, "genus": 21, "self_intersection": -16, "diagonal_orbit": 1331},
                      "13": {"degree": 10, "genus": 36, "self_intersection": -20, "diagonal_orbit": 2197}}, "the response's table of plane residuals")
    res["plane_residuals"] = table
    # novelty: the ideal result equals the preflight control registered in the manifest
    path = ROOT / MANIFEST
    if path.is_file():
        text = path.read_text(encoding="utf-8")
        require(hashlib.sha256(text.encode("utf-8")).hexdigest() == MANIFEST_SHA, "manifest bytes")
        require("unit ideals at exponents 5, 11 and 13" in text, "the manifest's preflight already records the four ideals")
        res["novelty"] = "the ideal classification is the manifest's preflight control"
    else:
        res["novelty"] = "manifest absent"
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Stage x5: line-nef classes on the Fermat quintic by an exact grid join
# --------------------------------------------------------------------------
@functools.lru_cache(maxsize=None)
def x5_lattice():
    F = fermat(5)
    G = F.gram
    basis = rank_basis_mod(G, BIG_PRIME)
    gb = [[G[i][j] for j in basis] for i in basis]
    inv = inverse_frac(gb)
    den = 1
    for row in inv:
        for x in row:
            den = den * x.denominator // gcd(den, x.denominator)
    w = [[int(x * den) for x in row] for row in inv]
    checks = []
    ranks = []
    for g in range(3):
        rk, ns = nullspace_mod([row[25 * g:25 * g + 25] for row in G], 5, 25)
        ranks.append(rk)
        checks.append(ns)
    return SimpleNamespace(F=F, basis=basis, gb=gb, den=den, w=w, checks=checks, ranks=ranks)


def in_lattice(n, L):
    """n = (D.L_i) for a class D of the rational span: D is integral exactly when den * Gram^{-1} n_B = 0 mod den."""
    nb = [n[i] for i in L.basis]
    for row in L.w:
        if sum(x * y for x, y in zip(row, nb)) % L.den:
            return False
    return True


def compositions(d, parts):
    rows = []

    def comp(k, left, cur):
        if k == parts - 1:
            rows.append(tuple(cur + [left]))
            return
        for x in range(left + 1):
            comp(k + 1, left - x, cur + [x])

    comp(0, d, [])
    return rows


def grids_with_checks(d, chk):
    """All 5 x 5 matrices of non-negative integers with every row and column sum d on which the mod-5
    functionals chk vanish.  Rows 0, 1 are matched against rows 2, 3, 4 through a table keyed by the
    missing column sums and the packed syndrome (5 bits per functional)."""
    rows = compositions(d, 5)
    nchk = len(chk)
    contrib = [[sum((sum(h[5 * k + j] * r[j] for j in range(5)) % 5) << (5 * i) for i, h in enumerate(chk)) for r in rows] for k in range(5)]

    def canon(x, negate):
        out = 0
        for i in range(nchk):
            val = (x >> (5 * i)) & 31
            out |= ((-val if negate else val) % 5) << (5 * i)
        return out

    bottom = defaultdict(list)
    rng = range(len(rows))
    for i2 in rng:
        r2 = rows[i2]
        c2 = contrib[2][i2]
        for i3 in rng:
            r3 = rows[i3]
            s3 = (r2[0] + r3[0], r2[1] + r3[1], r2[2] + r3[2], r2[3] + r3[3], r2[4] + r3[4])
            if max(s3) > d:
                continue
            c3 = c2 + contrib[3][i3]
            for i4 in rng:
                r4 = rows[i4]
                s4 = (s3[0] + r4[0], s3[1] + r4[1], s3[2] + r4[2], s3[3] + r4[3], s3[4] + r4[4])
                if max(s4) > d:
                    continue
                bottom[(s4, canon(c3 + contrib[4][i4], False))].append(r2 + r3 + r4)
    out = []
    for i0 in rng:
        r0 = rows[i0]
        for i1 in rng:
            r1 = rows[i1]
            s1 = (r0[0] + r1[0], r0[1] + r1[1], r0[2] + r1[2], r0[3] + r1[3], r0[4] + r1[4])
            if max(s1) > d:
                continue
            key = (tuple(d - x for x in s1), canon(contrib[0][i0] + contrib[1][i1], True))
            for bot in bottom.get(key, ()):
                out.append(r0 + r1 + bot)
    return out


def nef_classes(d, targets, L, stats):
    """Classes D of the line lattice of X_5 with D.H = d, D.L >= 0 on all 75 lines and D^2 in targets.

    The three 5 x 5 grids A, B, C of intersection numbers have all line sums d and satisfy
    A^-_r + B^-_r = A^+_r + C^-_r = B^+_r + C^+_r = 2d.  For every pair (A, B) the grid C is looked up
    by its two diagonal-sum vectors and by two fixed linear functionals of the lattice condition;
    D^2 comes from formula (2) and survivors are tested exactly with in_lattice."""
    m = 5
    den = L.den
    per = [grids_with_checks(d, L.checks[g]) for g in range(3)]
    stats["per_grid"] = [len(x) for x in per]
    rng = random.Random(20261211)
    combos = [[rng.randrange(den) for _ in L.w] for _ in range(2)]
    funcs = [[sum(cf * L.w[r][j] for r, cf in enumerate(cmb)) % den for j in range(len(L.basis))] for cmb in combos]
    pos = {g: [(j, L.basis[j] - 25 * g) for j in range(len(L.basis)) if L.basis[j] // 25 == g] for g in range(3)}

    def code(mt, g):
        return [sum(f[j] * mt[k] for j, k in pos[g]) % den for f in funcs]

    add = [[((x // den + y // den) % den) * den + (x % den + y % den) % den for y in range(den * den)] for x in range(den * den)]
    ids_m = {}
    ids_p = {}
    by_c = {}
    count_c = Counter()
    for mt in per[2]:
        dm, dp = diag_sums(mt, m)
        key = ids_m.setdefault(dm, len(ids_m)) * 100000 + ids_p.setdefault(dp, len(ids_p))
        c1, c2 = code(mt, 2)
        by_c.setdefault(key, {}).setdefault(((-c1) % den) * den + (-c2) % den, []).append((sum(x * x for x in mt), mt))
        count_c[key] += 1
    by_b = defaultdict(list)
    for mt in per[1]:
        dm, dp = diag_sums(mt, m)
        need = ids_p.get(tuple(2 * d - x for x in dp))
        if need is None:
            continue
        c1, c2 = code(mt, 1)
        by_b[dm].append((need, sum(x * x for x in mt), sum((x - d) ** 2 for x in dp), c1 * den + c2, mt))
    found = {t: [] for t in targets}
    pairs = triples = survivors = 0
    const = 4 * m * d * d
    for mt in per[0]:
        am, ap = diag_sums(mt, m)
        lst = by_b.get(tuple(2 * d - x for x in am))
        need = ids_m.get(tuple(2 * d - x for x in ap))
        if not lst or need is None:
            continue
        need *= 100000
        qa = sum(x * x for x in mt)
        s_a = sum((x - d) ** 2 for x in am) + sum((x - d) ** 2 for x in ap)
        c1, c2 = code(mt, 0)
        row = add[c1 * den + c2]
        for need_p, qb, s_b, xb, mb in lst:
            key = need + need_p
            bucket = by_c.get(key)
            if bucket is None:
                continue
            pairs += 1
            triples += count_c[key]
            hit = bucket.get(row[xb])
            if hit:
                for qc, mc in hit:
                    survivors += 1
                    num = const - m * (qa + qb + qc) + s_a + s_b
                    if num % (m * m) == 0 and num // (m * m) in found:
                        n = mt + mb + mc
                        if in_lattice(n, L):
                            found[num // (m * m)].append(n)
    stats.update(pairs=pairs, triples=triples, survivors=survivors)
    return found


def x5_conic_vector(F):
    """Intersection numbers of the conic {e_1 = 0, e_2 = 0} on X_5 with the 75 lines, over Z[zeta_5]."""
    m = 5

    def zmul(x, y):
        out = [0] * m
        for i, xv in enumerate(x):
            if xv:
                for j, yv in enumerate(y):
                    if yv:
                        out[(i + j) % m] += xv * yv
        return out

    def zadd(x, y):
        return [p + q for p, q in zip(x, y)]

    def zneg(x):
        return [-p for p in x]

    def zeta(e):
        out = [0] * m
        out[e % m] = 1
        return out

    one = zeta(0)
    out = []
    for idx in range(F.nl):
        a, b = divmod(idx % 25, 5)
        if a == 0 and b == 0:
            out.append(2)       # the line lies in the plane e_1 = 0
            continue
        lam = zadd(one, zneg(zeta(b)))
        mu = zneg(zadd(one, zneg(zeta(a))))
        xi, xj, xk, xl = zneg(zmul(zeta(a), lam)), lam, zneg(zmul(zeta(b), mu)), mu
        require(cyc_zero(zadd(zadd(xi, xj), zadd(xk, xl))), "the chosen point of the line has e_1 = 0")
        e2 = zadd(zadd(zmul(xi, xj), zmul(xk, xl)), zmul(zadd(xi, xj), zadd(xk, xl)))
        out.append(1 if cyc_zero(e2) else 0)
    return out


def stage_x5():
    res = {}
    mut = []
    lb = lattice_basics(5, mut)
    L = x5_lattice()
    F = L.F
    G = F.gram
    require(lb.per_line == [18] and len(L.basis) == 37 and lb.rank_rel == 38 and bareiss_det(L.gb) == 5 ** 12 and L.den == 25,
            "75 lines, 18 meets each, rank 37, basis minor of determinant 5^12, inverse with denominator 25")
    require(all(in_lattice(G[i], L) for i in range(F.nl)), "the 37 basis lines span the whole line lattice: discriminant 5^12")
    require(L.ranks == [13, 13, 13] and [len(c) for c in L.checks] == [12, 12, 12], "each 75 x 25 block has rank 13 modulo 5: twelve parity checks per grid")
    rejects(mut, "a vector with one entry of a line vector raised by 1 is in the lattice", in_lattice([G[0][0] + 1] + G[0][1:], L))
    res["lattice"] = {"lines": 75, "meets_per_line": 18, "rank": 37, "det": "5^12", "inverse_denominator": 25, "parity_checks_per_grid": 12}

    def dot2(n1, d1, n2, d2):
        """25 D.D' from formula (2)."""
        return 20 * d1 * d2 - 5 * sum(x * y for x, y in zip(n1, n2)) + sum(x * y for x, y in zip(shape_vector(n1, 5, d1), shape_vector(n2, 5, d2)))

    # conics: the diagonal orbit of {e_1 = e_2 = 0}
    n0 = x5_conic_vector(F)
    require(dict(Counter(n0)) == {0: 48, 1: 24, 2: 3} and all(sum(n0[25 * g + 5 * i + j] for j in range(5)) == 2 == sum(n0[25 * g + 5 * j + i] for j in range(5))
                                                                for g in range(3) for i in range(5)),
            "the conic meets 24 lines once and contains two points of each of the 3 lines in its plane; all line sums are 2")
    _, act_diag = label_action(5)
    conics = set()
    for e in itertools.product(range(5), repeat=3):
        g = act_diag((0,) + e)
        nv = [0] * F.nl
        for i in range(F.nl):
            nv[g[i]] = n0[i]
        conics.add(tuple(nv))
    conics = sorted(conics)
    require(len(conics) == 125 and all(dot2(c, 2, c, 2) == -100 and in_lattice(c, L) for c in conics), "125 conic classes, each of square -4 and in the lattice")
    # enumeration
    stats = {}
    out = {}
    for d, targets in ((2, (-4,)), (3, (-3, -5)), (4, (0, -4, -6))):
        st = {}
        out[d] = nef_classes(d, targets, L, st)
        stats[str(d)] = st
    require(stats["2"]["per_grid"] == [80, 80, 80] and stats["3"]["per_grid"] == [670, 670, 670] and stats["4"]["per_grid"] == [5015, 5015, 5015],
            "grids passing the parity checks: 80, 670, 5,015")
    require(stats["3"]["triples"] == 0, "degree 3: no triple of grids satisfies the linear relations, so there is no line-nef class at all")
    require(stats["4"]["triples"] == 14068000 and stats["2"]["triples"] == 15625, "compatible triples: 15,625 and 14,068,000")
    counts = {f"({d},{t})": len(v) for d in out for t, v in out[d].items()}
    require(counts == {"(2,-4)": 125, "(3,-3)": 0, "(3,-5)": 0, "(4,0)": 75, "(4,-4)": 4750, "(4,-6)": 1500}, "line-nef classes")
    nef = {kk: {tuple(n) for n in v} for kk, v in ((f"({d},{t})", out[d][t]) for d in out for t in out[d])}
    require(all(len(nef[kk]) == counts[kk] for kk in counts), "no class is listed twice")
    require(nef["(2,-4)"] == set(conics), "the 125 nef classes of type (2,-4) are exactly the conics")
    planes = {tuple(1 - G[i][j] for j in range(F.nl)) for i in range(F.nl)}
    require(nef["(4,0)"] == planes and len(planes) == 75, "the 75 nef classes of type (4,0) are exactly H - L")
    pair = Counter()
    sums = {1: set(), 2: set()}
    for i in range(125):
        ci = conics[i]
        for j in range(i + 1, 125):
            val, rem = divmod(dot2(ci, 2, conics[j], 2), 25)
            require(rem == 0, "intersection numbers of conics are integers")
            pair[val] += 1
            if val in sums:
                sums[val].add(tuple(x + y for x, y in zip(ci, conics[j])))
    require(dict(pair) == {0: 3750, 1: 1500, 2: 2500} and len(sums[1]) == 1500 and len(sums[2]) == 2500, "conic pairs: 3,750 disjoint, 1,500 meeting once, 2,500 meeting twice")
    require(sums[2] <= nef["(4,-4)"] and len(nef["(4,-4)"] - sums[2]) == 2250, "2,500 of the 4,750 classes of type (4,-4) are sums of two conics; 2,250 remain")
    require(sums[1] == nef["(4,-6)"], "every nef class of type (4,-6) is C_1 + C_2 with C_1.C_2 = 1: no integral curve has such a class")
    rejects(mut, "some nef class of type (4,-6) is not a sum of two conics", bool(nef["(4,-6)"] - sums[1]))
    rejects(mut, "the sums of two conics meeting twice exhaust type (4,-4)", sums[2] == nef["(4,-4)"])
    # other decompositions of a class of type (4,-4): conic + two lines, four lines
    cand = 0
    for cv in conics:
        for l1 in range(F.nl):
            for l2 in range(l1 + 1, F.nl):
                gg = G[l1][l2]
                if cv[l1] - 3 + gg >= 0 and cv[l2] - 3 + gg >= 0:
                    cand += 1
                    require(cv[l1] == 2 and cv[l2] == 2 and gg == 1 and -4 - 3 - 3 + 2 * (2 + 2 + 1) == 0, "a nef conic + two lines has square 0")
    require(cand == 375 and all(max(cv) - 6 < 0 for cv in conics), "375 nef classes conic + two lines, all of square 0; a doubled line is never nef")
    cliques = 0
    for i in range(F.nl):
        for j in bits(F.meet[i] >> (i + 1) << (i + 1)):
            for k in bits(F.meet[i] & F.meet[j] >> (j + 1) << (j + 1)):
                cliques += bin(F.meet[i] & F.meet[j] & F.meet[k] >> (k + 1) << (k + 1)).count("1")
    require(-3 * 2 + 2 < 0 and 4 * (-3) + 2 * 6 == 0 and cliques > 0, "a nef sum of four lines consists of four distinct pairwise meeting lines and has square 0")
    require(1 + comb(4, 3) == 5 and 5 + (-4 - 4) // 2 == 1 and (5 - 4, 5 - 2 * 4 - 4) == (1, -7), "chi(O(D)) = 1 and H - D is not effective: each class is effective")
    res["nef_classes"] = counts
    res["search"] = stats
    res["conics"] = {"count": 125, "pair_intersections": {str(kk): v for kk, v in sorted(pair.items())}}
    res["type_(4,-4)"] = {"sums_of_two_conics": 2500, "integral": 2250, "conic_plus_two_lines_nef": cand, "four_line_cliques": cliques}
    res["type_(4,-6)"] = {"nef": 1500, "all_sums_of_two_conics_meeting_once": True, "integral": 0}
    res["degree_3"] = "no line-nef class: no integral cubic"
    res["depends_on"] = "Pic(X_5) is the line lattice (Degtyarev)"
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Stage p13: R8, the response's Lean text and the recorded kernel replay
# --------------------------------------------------------------------------
P13_HEADER = '''import Mathlib
import MordellPlaneCurves
import EffectiveMordell
import DirectArrow_W11_R8_Unconditional_Complete

/-!
Replay of the Lean declarations printed in the W13-P13 response (sections 9.1-9.5).
The two `abbrev`s are the prompt's obligations; every theorem body is the response's text.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open EffectiveMordell.Arithmetic
open EffectiveMordell.Arithmetic.PlaneModel
open IntermediateField
open scoped WithZero

abbrev Realization13 : Prop :=
  ∀ (K : Type) [Field K] [Algebra AlgebraicNumbers K] (t : K),
    Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ K →
    ∀ g : ℕ, 2 ≤ g → Genus K g →
    ∃ C : SmoothCurve AlgebraicNumbers, Nonempty (K ≃ₐ[AlgebraicNumbers] C.field)

abbrev Comparison13 : Prop :=
  ∀ (C : SmoothCurve AlgebraicNumbers) (t : C.field),
    Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ C.field →
    ((∃ g : ℕ, 2 ≤ g ∧ Genus C.field g) ↔ 2 ≤ C.genus)

'''
P13_NAMES = ["genus_unique_of_place", "realization13_of_normalization", "comparison13_of_rr", "plane_of_mordell", "W13P13.r8_native"]
P13_COMPOSE = '''theorem W13P13.r8_of_three_interfaces
    (hmodel :
      ∀ (K : Type) [Field K] [Algebra AlgebraicNumbers K] (t : K),
        Transcendental AlgebraicNumbers t →
        FiniteDimensional AlgebraicNumbers⟮t⟯ K →
        ∃ C : SmoothCurve AlgebraicNumbers,
          Nonempty (K ≃ₐ[AlgebraicNumbers] C.field))
    (hplace :
      ∀ C : SmoothCurve AlgebraicNumbers,
        Nonempty (Place C.field))
    (hRR :
      ∀ (C : SmoothCurve AlgebraicNumbers)
        (D : Place C.field →₀ ℤ),
        2 * (C.genus : ℤ) - 1 ≤ D.degree →
        (Module.finrank AlgebraicNumbers
            (Submodule.span AlgebraicNumbers
              {f : C.field |
                ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ)
          + (C.genus : ℤ) = D.degree + 1) :
    MordellPlaneCurves.Statement → EffectiveMordell.Statement :=
  W13P13.r8_native (realization13_of_normalization hmodel) (comparison13_of_rr hplace hRR)

'''
P13_OLD = ["  · simpa using (le_trans (le_max_left _ _) hm)\n", "  · simpa using (le_trans (le_max_right _ _) hm)\n"]
P13_NEW = ["  · exact le_trans (le_max_left _ _) hm\n", "  · exact le_trans (le_max_right _ _) hm\n"]
P13_FILES = {
    "W13P13ReplayVerbatim.lean": (4134, "b0d9673f20fa51b7e5728241365d18938a3e24c20357570b403403beab4c85c2"),
    "W13P13ReplayRepaired.lean": (5106, "7947ea06c8e7d41925210a5d0d6554df1c16a5dd9f03ea23db12b4a836709f83"),
}
# Recorded results of `tools/lean_4341_toolkit.py verify-all` (Lean 4.34.1) on Module 75 and on the two
# files above, run during this audit.  They are constants here: this script does not run Lean.
P13_TOOLKIT_SHA = "ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9"
P13_RECEIPTS = {
    "DirectArrow_W11_R8_Unconditional_Complete": {
        "result": "PASS", "compile_s": 12.871, "replay_s": 5.432, "axiom_audit_s": 9.823, "errors": 0, "theorems_audited": 88,
        "stored_decls_audited": 95, "positive_controls": 2, "nonstandard_axioms": [],
        "olean_sha256": "24686b8799c8d3a7d8bfe0735f35cd1211e140baf0817e9d7735e10efbae818d"},
    "W13P13ReplayVerbatim": {
        "result": "FAIL", "compile_s": 3.979, "exit_code": 1, "errors": 2, "error_positions": ["125:4", "126:4"],
        "error": "Type mismatch after simplification: Real.linearOrder.toLE on MordellPlaneCurves.AbcStatement.absoluteLogHeight "
                 "against Real.instLE on EffectiveMordell.AbcStatement.absoluteLogHeight",
        "depend_on_sorryAx": ["plane_of_mordell", "W13P13.r8_native"]},
    "W13P13ReplayRepaired": {
        "result": "PASS", "compile_s": 4.093, "replay_s": 4.142, "axiom_audit_s": 8.142, "errors": 0, "theorems_audited": 8,
        "stored_decls_audited": 10, "positive_controls": 2, "nonstandard_axioms": [],
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "olean_sha256": "65fb0192302d85afc980fb289e7300b35dbdd4dea5a300ab5c20f6f7df4f92b4"},
}


def p13_sources(text):
    """The two replay files: the response's five Lean blocks verbatim, and the same with two tactic
    lines changed from `simpa using` to `exact` plus one composed theorem."""
    blocks = re.findall(r"```lean\n(.*?)```", text, flags=re.S)
    picked = []
    for name in P13_NAMES:
        hits = [blk for blk in blocks if blk.startswith("theorem " + name + "\n")]
        require(len(hits) == 1, f"exactly one Lean block for {name}")
        picked.append(hits[0].rstrip("\n") + "\n\n")
    footer = "".join(f"#print axioms {name}\n" for name in P13_NAMES)
    verbatim = P13_HEADER + "".join(picked) + footer
    fixed = list(picked)
    for old, new in zip(P13_OLD, P13_NEW):
        require(fixed[3].count(old) == 1, "the tactic line occurs once in plane_of_mordell")
        fixed[3] = fixed[3].replace(old, new)
    repaired = P13_HEADER + "".join(fixed) + P13_COMPOSE + footer + "#print axioms W13P13.r8_of_three_interfaces\n"
    return verbatim, repaired


def emit_lean(out_dir):
    text = response("W13-P13")
    require(text is not None, "the W13-P13 response is needed to rebuild the Lean sources")
    out_dir.mkdir(parents=True, exist_ok=True)
    for name, src in zip(P13_FILES, p13_sources(text)):
        data = src.encode("utf-8")
        require((len(data), hashlib.sha256(data).hexdigest()) == P13_FILES[name], f"{name}: rebuilt bytes differ from the replayed ones")
        (out_dir / name).write_bytes(data)
        print(f"{name} {len(data)} {hashlib.sha256(data).hexdigest()}")
    return 0, {"emitted": sorted(P13_FILES)}


def stage_p13():
    res = {}
    mut = []
    text = response("W13-P13")
    if text is not None:
        verbatim, repaired = p13_sources(text)
        for name, src in zip(P13_FILES, (verbatim, repaired)):
            data = src.encode("utf-8")
            require((len(data), hashlib.sha256(data).hexdigest()) == P13_FILES[name], f"{name}: rebuilt bytes differ from the replayed ones")
        lines = verbatim.split("\n")
        require(P13_OLD[0].strip() in lines[124] and P13_OLD[1].strip() in lines[125], "the two compile errors sit on the response's two `simpa using` lines")
        undone = repaired.replace(P13_COMPOSE, "").replace("#print axioms W13P13.r8_of_three_interfaces\n", "")
        for old, new in zip(P13_OLD, P13_NEW):
            undone = undone.replace(new, old)
        require(undone == verbatim, "the repair changes two tactic lines and adds one composed theorem, nothing else")
        rejects(mut, "the repaired source has the digest of the verbatim one", hashlib.sha256(repaired.encode("utf-8")).hexdigest() == P13_FILES["W13P13ReplayVerbatim.lean"][1])
        require("No Lean toolchain is installed in the current container" in text, "the response itself reports that it did not run Lean")
        res["sources"] = {name: {"bytes": size, "sha256": sha} for name, (size, sha) in P13_FILES.items()}
        prompt = ROOT / PROMPT_DIR / AUDITED["W13-P13"][3]
        if prompt.is_file():
            ptxt = prompt.read_text(encoding="utf-8")
            body = [ln.strip() for ln in P13_HEADER.split("abbrev Realization13")[1].split("\n") if ln.strip()]
            require(all(ln in ptxt for ln in body), "the two abbreviations are the prompt's obligations")
            res["obligations"] = "match the prompt"
    else:
        res["sources"] = "response absent"
    m75 = kernel(MODULE_75)
    if m75 is not None:
        require(m75[19] == "namespace W11R8" and m75[1062] == "theorem planeGenus_iff_realization_and_comparison :"
                and "∀ g : ℕ, 2 ≤ g → Genus K g →" in m75[1066] and "((∃ g : ℕ, 2 ≤ g ∧ Genus C.field g) ↔ 2 ≤ C.genus))" in m75[1070],
                "Module 75 states planeGenus <-> Realization and Comparison")
        res["module_75"] = "theorem located"
    else:
        res["module_75"] = "absent"
    tool = ROOT / "tools" / "lean_4341_toolkit.py"
    res["toolkit"] = "match" if tool.is_file() and hashlib.sha256(tool.read_bytes()).hexdigest() == P13_TOOLKIT_SHA else "absent or changed"
    rec = P13_RECEIPTS
    require(rec["W13P13ReplayVerbatim"]["result"] == "FAIL" and rec["W13P13ReplayVerbatim"]["errors"] == 2
            and rec["W13P13ReplayRepaired"]["result"] == "PASS" and rec["W13P13ReplayRepaired"]["nonstandard_axioms"] == []
            and rec["DirectArrow_W11_R8_Unconditional_Complete"]["result"] == "PASS", "recorded replay: verbatim fails, repaired passes, Module 75 passes")
    res["recorded_replay"] = {kk: {"result": v["result"], "errors": v["errors"]} for kk, v in rec.items()}
    res["kernel_status"] = {"R8 from three geometric interfaces": "kernel-checked (repaired text)",
                            "the three interfaces (normalisation model, a place on every curve, Riemann-Roch from degree 2g - 1)": "not formalised",
                            "R8 closed in the kernel": "OPEN"}
    # the prompt's SymPy starter
    x = sp.symbols("x")
    f = sp.Poly(x ** 5 - x + 1, x)
    require(sp.gcd(f, f.diff()).degree() == 0, "x^5 - x + 1 is squarefree")
    poles = []
    for n in range(3, 13):
        poles = [2 * j for j in range(n // 2 + 1)] + [5 + 2 * j for j in range(max(0, (n - 5) // 2 + 1))]
        require(len(poles) + 2 == n + 1, "dim L(n infinity) = n - 1 on a genus-two curve, n >= 3")
    require(sorted(poles) == [0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12], "non-gaps of <2, 5> through 12")
    require(all(len(range(2, n + 1)) == (n - 2) + 1 for n in range(2, 9)), "L(n[infinity] - 2[0]) on P^1 has basis x^2, ..., x^n")
    rejects(mut, "the semigroup <2, 5> has three gaps", len([n for n in range(13) if n not in poles]) == 3)
    rejects(mut, "x^5 - x + 1 has a repeated factor modulo every prime below 30",
            all(sp.gcd(sp.Poly(x ** 5 - x + 1, x, modulus=p), sp.Poly(5 * x ** 4 - 1, x, modulus=p)).degree() > 0 for p in sp.primerange(2, 30)))
    res["starter"] = {"non_gaps": sorted(poles), "gaps": [1, 3]}
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Stage p14: signed integer polynomial bijections
# --------------------------------------------------------------------------
# Integer polynomials in two variables are dicts {(i, j): coefficient of X^i Y^j}.
def bp_eval(P, x, y):
    return sum(c * x ** i * y ** j for (i, j), c in P.items())


def bp_grad(P, x, y):
    gx = sum(c * i * x ** (i - 1) * y ** j for (i, j), c in P.items() if i)
    gy = sum(c * j * x ** i * y ** (j - 1) for (i, j), c in P.items() if j)
    return gx, gy


def bp_hess(P, x, y):
    hxx = sum(c * i * (i - 1) * x ** (i - 2) * y ** j for (i, j), c in P.items() if i > 1)
    hxy = sum(c * i * j * x ** (i - 1) * y ** (j - 1) for (i, j), c in P.items() if i and j)
    hyy = sum(c * j * (j - 1) * x ** i * y ** (j - 2) for (i, j), c in P.items() if j > 1)
    return hxx, hxy, hyy


def bp_add(P, Q):
    out = dict(P)
    for k, c in Q.items():
        out[k] = out.get(k, 0) + c
    return {k: c for k, c in out.items() if c}


def bp_mul(P, Q):
    out = {}
    for (i, j), c in P.items():
        for (k, l), d in Q.items():
            out[(i + k, j + l)] = out.get((i + k, j + l), 0) + c * d
    return {k: c for k, c in out.items() if c}


def bp_subst(P, X, Y):
    """P(X, Y) for polynomials X and Y."""
    out = {}
    powers = {0: ({(0, 0): 1}, {(0, 0): 1})}
    for n in range(1, 1 + max(max(i, j) for i, j in P)):
        powers[n] = (bp_mul(powers[n - 1][0], X), bp_mul(powers[n - 1][1], Y))
    for (i, j), c in P.items():
        out = bp_add(out, bp_mul({(0, 0): c}, bp_mul(powers[i][0], powers[j][1])))
    return out


def bp_degrees(P):
    return max(i for i, _ in P), max(j for _, j in P), max(i + j for i, j in P)


def high_degrees(P):
    """The class of Module 89: both partial degrees at least two, total degree at least three."""
    dx, dy, dt = bp_degrees(P)
    return dx >= 2 and dy >= 2 and dt >= 3


def low_degree(P):
    """The hypothesis of the kernel-checked collision lemma of Module 86."""
    dx, dy, dt = bp_degrees(P)
    return dx <= 1 or dy <= 1 or dt <= 2


def pell(D, max_steps=100000):
    """Least solution of U^2 - D V^2 = 1 with V > 0, for a positive nonsquare D."""
    a0 = isqrt(D)
    require(D > 0 and a0 * a0 != D, "Pell needs a positive nonsquare")
    m, d, a = 0, 1, a0
    h1, h0, k1, k0 = a0, 1, 1, 0
    for _ in range(max_steps):
        if h1 * h1 - D * k1 * k1 == 1:
            return h1, k1
        m = d * a - m
        d = (D - m * m) // d
        a = (a0 + m) // d
        h1, h0 = a * h1 + h0, h1
        k1, k0 = a * k1 + k0, k1
    raise CheckFailure("continued fraction did not close")


def hessian_degenerate(P):
    """det Hess of the cubic part vanishes identically (then the cubic part is a cube of a linear form)."""
    h30, h21, h12, h03 = (P.get(k, 0) for k in ((3, 0), (2, 1), (1, 2), (0, 3)))
    return 3 * h30 * h12 == h21 * h21 and 9 * h30 * h03 == h21 * h12 and 3 * h21 * h03 == h12 * h12


def collision_nondegenerate(P, box=5, pell_only=False):
    """Case 1 of the response: a base point p with v = J grad P(p), Q = D_v H indefinite and Hess P(p) v != 0;
    if H(v) = 0 the points p + v and p - v collide; otherwise a direction u with D = -Q(u) H(v) > 0 not a
    square and beta = u^T Hess P(p) v != 0, and a Pell solution.  `pell_only` skips base points with H(v) = 0."""
    H = {k: c for k, c in P.items() if k[0] + k[1] == 3}
    best = None
    (ax, ay), (bx, by), (cx, cy) = bp_grad(H, 1, 0), bp_grad(H, 0, 1), bp_grad(H, 1, 1)
    for px in range(-box, box + 1):
        for py in range(-box, box + 1):
            gx, gy = bp_grad(P, px, py)
            v = (gy, -gx)
            if v == (0, 0):
                continue
            qa = v[0] * ax + v[1] * ay
            qc = v[0] * bx + v[1] * by
            qb = v[0] * cx + v[1] * cy - qa - qc
            if qb * qb - 4 * qa * qc <= 0:
                continue
            hxx, hxy, hyy = bp_hess(P, px, py)
            w = (hxx * v[0] + hxy * v[1], hxy * v[0] + hyy * v[1])
            if w == (0, 0):
                continue
            c = bp_eval(H, v[0], v[1])
            if c == 0:
                if pell_only:
                    continue
                return {"kind": "H(v) = 0", "D": 0, "z1": (px + v[0], py + v[1]), "z2": (px - v[0], py - v[1])}
            for ux in range(-box, box + 1):
                for uy in range(-box, box + 1):
                    a = qa * ux * ux + qb * ux * uy + qc * uy * uy
                    D = -a * c
                    if D <= 0 or (best is not None and D >= best[0]):
                        continue
                    beta = ux * w[0] + uy * w[1]
                    if beta != 0 and isqrt(D) ** 2 != D:
                        best = (D, (px, py), v, (ux, uy), a, beta, c)
    require(best is not None, "a Pell datum exists in the search box")
    D, p, v, u, a, beta, c = best
    U, V = pell(D)
    s, t = -beta * c * V * V, beta * U * V
    require(t != 0 and a * s * s + beta * s + c * t * t == 0, "the Pell point lies on a s^2 + beta s + c t^2 = 0")
    z1 = (p[0] + s * u[0] + t * v[0], p[1] + s * u[1] + t * v[1])
    z2 = (p[0] + s * u[0] - t * v[0], p[1] + s * u[1] - t * v[1])
    return {"kind": "Pell", "D": D, "z1": z1, "z2": z2}


def collision_normal_form(A, b0, b1, C):
    """Case 2 after the unimodular change: P = A Y^2 + (b1 X + b0) Y + C(X); C is a coefficient list."""
    def Cx(x):
        return sum(c * x ** i for i, c in enumerate(C))
    if b0 == 0:
        return (0, 1), (0, -1)
    if A == 0:
        num = Cx(b0) - Cx(0)
        require(num % b0 == 0, "b0 divides C(b0) - C(0)")
        return (b0, 0), (0, num // b0)

    def E(x):
        return 4 * A * Cx(x) - (b1 * x + b0) ** 2
    x0 = 8 * A * b0
    num = E(x0) - E(0)
    require(num % x0 == 0 and (b1 * x0) % (2 * A) == 0, "the two quotients of the response are integers")
    z = num // x0
    return (x0, -z - (b1 * x0) // (2 * A)), (0, z)


def collision_degenerate(P):
    """Case 2 in full: find the primitive linear form whose cube is the cubic part, complete it to a
    unimodular basis, read off the normal form, and pull the two points back."""
    h30, h21 = P.get((3, 0), 0), P.get((2, 1), 0)
    if h30:
        g = gcd(3 * h30, h21)
        al, be = 3 * h30 // g, h21 // g
    else:
        al, be = 0, 1
    # (ga, de) with al * de - be * ga = 1
    ga, de = None, None
    for cand in range(-abs(al) - abs(be) - 1, abs(al) + abs(be) + 2):
        if al and (1 + be * cand) % al == 0:
            ga, de = cand, (1 + be * cand) // al
            break
        if not al and be * cand == -1:
            ga, de = cand, 0
            break
    require(ga is not None and al * de - be * ga == 1, "the linear form extends to a unimodular basis")
    # X = de X' - be Y',  Y = -ga X' + al Y'
    Q = bp_subst(P, {(1, 0): de, (0, 1): -be}, {(1, 0): -ga, (0, 1): al})
    require(all(j <= 2 and (j < 2 or i == 0) and (j < 1 or i <= 1) for (i, j) in Q), "normal form A Y^2 + (b1 X + b0) Y + C(X)")
    C = [Q.get((i, 0), 0) for i in range(4)]
    require(C[3] != 0, "the cubic part became kappa X^3")
    w1, w2 = collision_normal_form(Q.get((0, 2), 0), Q.get((0, 1), 0), Q.get((1, 1), 0), C)
    back = lambda w: (de * w[0] - be * w[1], -ga * w[0] + al * w[1])
    return {"kind": "cube", "D": 0, "z1": back(w1), "z2": back(w2)}


def cubic_collision(P, pell_only=False):
    require(bp_degrees(P)[2] == 3, "total degree three")
    out = collision_degenerate(P) if hessian_degenerate(P) else collision_nondegenerate(P, pell_only=pell_only)
    require(out["z1"] != out["z2"] and bp_eval(P, *out["z1"]) == bp_eval(P, *out["z2"]), "two distinct lattice points with equal values")
    return out


NAMED_CUBICS = {
    "X^3 + Y^3 + X + 2Y^2": {(3, 0): 1, (0, 3): 1, (1, 0): 1, (0, 2): 2},
    "X^3 - 3XY^2 + Y + 5": {(3, 0): 1, (1, 2): -3, (0, 1): 1, (0, 0): 5},
    "X^2Y + XY^2 + X - Y^2": {(2, 1): 1, (1, 2): 1, (1, 0): 1, (0, 2): -1},
    "2X^3 + X^2Y - 3XY^2 + 7Y^3 - X^2 + 4XY + 5X - 11Y + 3": {(3, 0): 2, (2, 1): 1, (1, 2): -3, (0, 3): 7, (2, 0): -1, (1, 1): 4,
                                                             (1, 0): 5, (0, 1): -11, (0, 0): 3},
    "2X^3 + 3Y^3 + XY + 6X": {(3, 0): 2, (0, 3): 3, (1, 1): 1, (1, 0): 6},
    "X + (X + Y)^3": {(1, 0): 1, (3, 0): 1, (2, 1): 3, (1, 2): 3, (0, 3): 1},
    "(2X + 3Y)^3 + XY + X": {(3, 0): 8, (2, 1): 36, (1, 2): 54, (0, 3): 27, (1, 1): 1, (1, 0): 1},
}
NEWTON_F = {(0, 1): 1, (0, 2): 6, (0, 3): 6, (1, 0): 2, (1, 1): 6, (1, 2): 6, (2, 0): 6, (2, 1): 6, (3, 0): 6}
NEWTON_G = {(0, 1): 9, (0, 2): 47, (0, 3): 84, (0, 4): 48, (1, 0): 6, (1, 1): 9, (1, 2): 12, (2, 0): 43, (2, 1): 12, (2, 2): 16,
            (3, 0): 84, (4, 0): 48}


def newton_table(fn, m, n):
    out = {}
    for i in range(m + 1):
        for j in range(n + 1):
            c = sum((-1) ** (i - k + j - l) * comb(i, k) * comb(j, l) * fn(k, l) for k in range(i + 1) for l in range(j + 1))
            if c and (i, j) != (0, 0):
                out[(i, j)] = c
    return out


def stage_p14():
    res = {}
    mut = []
    # 1. the odd-part identity behind the Pell construction, for the generic cubic
    cs = sp.symbols("c30 c21 c12 c03 c20 c11 c02 c10 c01 c00")
    X, Y, p1, p2, u1, u2, sv, tv = sp.symbols("X Y p1 p2 u1 u2 s t")
    mon = [(3, 0), (2, 1), (1, 2), (0, 3), (2, 0), (1, 1), (0, 2), (1, 0), (0, 1), (0, 0)]
    Pe = sum(c * X ** i * Y ** j for c, (i, j) in zip(cs, mon))
    He = sum(c * X ** i * Y ** j for c, (i, j) in zip(cs[:4], mon[:4]))
    ev = lambda expr, a, b: expr.subs({X: a, Y: b}, simultaneous=True)
    v1, v2 = ev(sp.diff(Pe, Y), p1, p2), -ev(sp.diff(Pe, X), p1, p2)
    a = v1 * ev(sp.diff(He, X), u1, u2) + v2 * ev(sp.diff(He, Y), u1, u2)
    hxx, hxy, hyy = [ev(sp.diff(Pe, *d), p1, p2) for d in ((X, X), (X, Y), (Y, Y))]
    beta = u1 * (hxx * v1 + hxy * v2) + u2 * (hxy * v1 + hyy * v2)
    c = ev(He, v1, v2)
    gens = cs + (p1, p2, u1, u2, sv, tv)
    odd = ev(Pe, p1 + sv * u1 + tv * v1, p2 + sv * u2 + tv * v2) - ev(Pe, p1 + sv * u1 - tv * v1, p2 + sv * u2 - tv * v2)
    require(sp.Poly(odd - 2 * tv * (a * sv ** 2 + beta * sv + c * tv ** 2), *gens).is_zero,
            "P(p + s u + t v) - P(p + s u - t v) = 2 t (a s^2 + beta s + c t^2) for v = J grad P(p)")
    rejects(mut, "the odd part is 2 t (a s^2 + beta s - c t^2)", sp.Poly(odd - 2 * tv * (a * sv ** 2 + beta * sv - c * tv ** 2), *gens).is_zero)
    U, V, a_, b_, c_ = sp.symbols("U V a beta c")
    require(sp.expand((a_ * (-b_ * c_ * V ** 2) ** 2 + b_ * (-b_ * c_ * V ** 2) + c_ * (b_ * U * V) ** 2)
                      - b_ ** 2 * c_ * V ** 2 * (U ** 2 - (-a_ * c_) * V ** 2 - 1)) == 0, "the Pell substitution s = -beta c V^2, t = beta U V")
    res["odd_part_identity"] = "generic cubic, 16 variables"
    # 2. Hessian of a binary cubic: identically zero iff three coefficient relations
    hs = sp.symbols("h30 h21 h12 h03")
    Hs = hs[0] * X ** 3 + hs[1] * X ** 2 * Y + hs[2] * X * Y ** 2 + hs[3] * Y ** 3
    dets = sp.Poly(sp.diff(Hs, X, 2) * sp.diff(Hs, Y, 2) - sp.diff(Hs, X, Y) ** 2, X, Y)
    require(dets.as_dict() == {(2, 0): 4 * (3 * hs[0] * hs[2] - hs[1] ** 2), (1, 1): 4 * (9 * hs[0] * hs[3] - hs[1] * hs[2]),
                               (0, 2): 4 * (3 * hs[1] * hs[3] - hs[2] ** 2)}, "det Hess of a binary cubic")
    # 3. explicit collisions
    named = {}
    for name, P in NAMED_CUBICS.items():
        out = cubic_collision(P, pell_only=True)
        named[name] = {"kind": out["kind"], "D": out["D"], "digits": len(str(abs(out["z1"][0]))), "first_hit": cubic_collision(P)["kind"]}
        shifted = (out["z1"][0] + 1, out["z1"][1])
        rejects(mut, f"{name}: the first point moved by (1, 0) still collides", bp_eval(P, *shifted) == bp_eval(P, *out["z2"]))
    require([named[n]["kind"] for n in NAMED_CUBICS] == ["Pell"] * 5 + ["cube"] * 2, "five nondegenerate and two degenerate examples")
    res["named_cubics"] = named
    rng = random.Random(20261211)
    kinds = Counter()
    while sum(kinds.values()) < 60:
        P = {k: rng.randint(-4, 4) for k in mon}
        P = {k: c for k, c in P.items() if c}
        if not P or bp_degrees(P)[2] != 3:
            continue
        kinds[cubic_collision(P)["kind"]] += 1
    for _ in range(60):
        al, be = rng.randint(-5, 5), rng.randint(-5, 5)
        if gcd(al, be) != 1:
            al, be = 1, be
        lin = {(1, 0): al, (0, 1): be}
        lin = {k: c for k, c in lin.items() if c}
        P = bp_mul({(0, 0): rng.choice([-3, -2, -1, 1, 2, 5])}, bp_mul(lin, bp_mul(lin, lin)))
        P = bp_add(P, {k: c for k, c in {k: rng.randint(-6, 6) for k in mon[4:]}.items() if c})
        require(hessian_degenerate(P), "constructed with a cube as cubic part")
        kinds[cubic_collision(P)["kind"]] += 1
    res["random_cubics"] = dict(sorted(kinds.items()))
    require(sum(kinds.values()) == 120 and kinds["cube"] >= 60 and kinds["Pell"] > 0 and kinds["H(v) = 0"] > 0,
            "120 random cubics, every one with a verified collision, all three branches used")
    sub = Counter()
    for _ in range(600):
        A = rng.choice([0, 0, rng.randint(-9, 9)])
        b0 = rng.choice([0, rng.randint(-9, 9), rng.randint(-9, 9)])
        b1 = rng.randint(-9, 9)
        C = [rng.randint(-20, 20) for _ in range(3)] + [rng.choice([-5, -3, -2, -1, 1, 2, 3, 4, 7])]
        Pf = lambda x, y: A * y * y + (b1 * x + b0) * y + sum(cc * x ** i for i, cc in enumerate(C))
        z1, z2 = collision_normal_form(A, b0, b1, C)
        require(z1 != z2 and Pf(*z1) == Pf(*z2), "normal-form collision")
        sub["b0 = 0" if b0 == 0 else ("A = 0" if A == 0 else "A b0 != 0")] += 1
    require(len(sub) == 3, "all three subcases of the normal form occur")
    res["normal_form_instances"] = dict(sorted(sub.items()))
    # 4. the two controls
    F = lambda x, y: x + (x + y) ** 3
    u = lambda t: 2 * t * t + t
    G = lambda x, y: ((u(x) + u(y)) * (u(x) + u(y) + 1)) // 2 + u(y)
    require(all(F(r - t ** 3, t - r + t ** 3) == r for r in range(-30, 31) for t in range(-6, 7)), "F is onto, each fibre infinite")
    require(F(0, 0) == F(-1, 2) == 0, "F(0, 0) = F(-1, 2)")
    rejects(mut, "F is injective on [-3, 3]^2", len({F(x, y) for x in range(-3, 4) for y in range(-3, 4)}) == 49)
    require(all(u(a_) - u(b_) == (a_ - b_) * (2 * (a_ + b_) + 1) for a_ in range(-20, 21) for b_ in range(-20, 21)), "u(a) - u(b) = (a - b)(2(a + b) + 1)")
    require(sorted(u(t) for t in range(-20, 21)) == [n * (n + 1) // 2 for n in range(41)], "u maps Z onto the triangular numbers")
    box = [G(i, j) for i in range(-4, 5) for j in range(-4, 5)]
    require((len(set(box)), min(box), max(box)) == (81, 0, 2664), "G on [-4, 4]^2: 81 values, minimum 0, maximum 2664")
    big = [G(i, j) for i in range(-30, 31) for j in range(-30, 31)]
    require(len(set(big)) == len(big) and min(big) == 0, "G is injective and nonnegative on [-30, 30]^2")
    # G >= u(x) + u(y), so the value 3 would need |x|, |y| <= 1
    rejects(mut, "G takes the value 3", any(G(x, y) == 3 for x in range(-2, 3) for y in range(-2, 3)))
    nf, ng = newton_table(F, 3, 3), newton_table(G, 4, 4)
    require(nf == NEWTON_F and ng == NEWTON_G, "Newton coefficients of F and G as printed")
    require(functools.reduce(gcd, nf.values()) == 1 and functools.reduce(gcd, ng.values()) == 1, "both fixed-difference gcds are 1")
    require(all(len({G(0, k) for k in range(M + 1)}) == M + 1 for M in range(1, 60)), "G(0, 0), ..., G(0, M) are distinct")
    res["controls"] = {"G_box": [81, 0, 2664], "newton_terms": [len(nf), len(ng)], "leading_form_of_G": "2 (X^2 + Y^2)^2"}
    Gp = bp_subst({(2, 0): Fraction(1, 2), (1, 1): 1, (0, 2): Fraction(1, 2), (1, 0): Fraction(1, 2), (0, 1): Fraction(3, 2)},
                  {(2, 0): 2, (1, 0): 1}, {(0, 2): 2, (0, 1): 1})
    require(bp_degrees(Gp) == (4, 4, 4) and {k: c for k, c in Gp.items() if sum(k) == 4} == {(4, 0): 2, (2, 2): 4, (0, 4): 2},
            "G has all three degrees 4 and leading form 2 (X^2 + Y^2)^2")
    require(all(bp_eval(Gp, x, y) == G(x, y) for x in range(-3, 4) for y in range(-3, 4)), "G as a polynomial")
    # 5. what the kernel modules cover
    first = NAMED_CUBICS["X^3 + Y^3 + X + 2Y^2"]
    shears = [{(0, 1): t} for t in range(-60, 61)] + [{(0, 2): 1}, {(0, 2): 1, (0, 1): 1}, {(0, 3): 2, (0, 0): 5}]
    sheared = [bp_subst(first, bp_add({(1, 0): 1}, sh), {(0, 1): 1}) for sh in shears]
    require(all(high_degrees(Q) and not low_degree(Q) for Q in sheared),
            "X^3 + Y^3 + X + 2Y^2 stays in the class left open by Module 89 under these shears")
    require(bp_degrees(sheared[59]) == (3, 2, 3), "at the linear shear t = -1 the Y-degree drops to two, not below")
    Fd = NAMED_CUBICS["X + (X + Y)^3"]
    require(low_degree(bp_subst(Fd, {(1, 0): 1, (0, 1): -1}, {(0, 1): 1})), "the control F is already excluded by a linear shear")
    rejects(mut, "the collision lemma of Module 86 applies to X^3 + Y^3 + X + 2Y^2 directly", low_degree(first))
    m86, m89 = kernel(MODULE_86), kernel(MODULE_89)
    if m86 is not None and m89 is not None:
        require("f.degreeOf 0 ≤ 1 ∨ f.degreeOf 1 ≤ 1 ∨ f.totalDegree ≤ 2 →" in m86[36] and m86[267].startswith("theorem collision_of_low_degree : TargetCollision"),
                "Module 86: collisions for low degree")
        require("2 ≤ f.degreeOf 0 ∧ 2 ≤ f.degreeOf 1 ∧ 3 ≤ f.totalDegree" in m89[370]
                and m89[376].startswith("theorem noIntPairing_iff_shearRestricted")
                and m89[421].startswith("theorem noIntPairing_iff_polynomialShearRestricted"), "Module 89: the two shear reductions")
        res["kernel_modules"] = "anchors located"
    else:
        res["kernel_modules"] = "absent"
    res["kernel_coverage"] = {"total degree <= 2, or a partial degree <= 1 after a polynomial shear": "kernel-checked (Modules 86 and 89)",
                              "total degree exactly 3": "paper proof, reproduced here on 127 cubics; not in the kernel",
                              "total degree >= 4": "OPEN"}
    fp = lean("FueterPolyaConjecture.lean")
    if fp is not None:
        require(fp[27] == "def NoIntPairing : Prop := ∀ f : BinaryPolynomial, ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ))",
                "NoIntPairing, literally")
        require([ln.strip() for ln in fp[267:271]] == ["def IntegerStatement : Prop :=", "Arithmetic.Deduction.BinaryValues.PairingUnique ∧",
                                                       "Arithmetic.Deduction.BinaryValues.NotOntoNat ∧", "Arithmetic.Deduction.BinaryValues.NoIntPairing"],
                "the three integer leaves")
        require("NoRatPairing ∧" in fp[273] and "RatInjective (24 + 2 * A)" in fp[274] and fp[280].strip() == "IntegerStatement ∧ RationalCase",
                "the two rational leaves and the statement")
        res["leaves"] = {"PairingUnique": "conditional (paper)", "NotOntoNat": "from FewIfBelow (paper)", "NoIntPairing": "OPEN",
                         "NoRatPairing": "conditional (paper)", "RatInjective": "conditional (paper)"}
    else:
        res["leaves"] = "absent"
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Stage p15: relative abc, Vojta, Szpiro and the abelian height file
# --------------------------------------------------------------------------
P15_LITERAL = {
    "AbcInequalityRelative.lean": {
        28: "C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)",
        36: "RelativeForm.RelativeAt r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))",
        54: "def SlopeTwoExplicit : Prop := SlopeTwoWith (fun t => 2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)",
        57: "SlopeOneWith (fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))",
    },
    "AbcInequalityFields.lean": {
        32: "| 0, x => x",
        33: "| h + 1, x => 2 ^ tower h x",
        58: "SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)",
        68: "SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)",
        77: "(1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x + (tower 2 (2 ^ 16 * (t + 2)) : ℕ) *",
    },
    "VojtaConjecture.lean": {
        80: "| .inl _ => 0",
        81: "| .inr v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)",
        186: "def truncatedCount : ℝ := (∑ᶠ (w : Place F) (_ : ∀ v ∈ S, ¬ w.LiesOver v), min (l F P w) w.logNorm) / finrank k F",
        252: "def fiveExponentials (b : ℕ) : ℕ := AbcStatement.tower 5 (10 ^ 16 * (b + 1) ^ 5)",
        262: "def threeFold (b j : ℕ) : ℕ := AbcStatement.tower 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))",
        325: "lD.truncatedCount P S / finrank ℚ k + ε * (lA.height P / finrank ℚ k) + err",
        328: "(8 + ε) * Real.log (N : ℕ) + 2 * (Real.log 2 + ∑ v ∈ S, v.logNorm)",
        343: "Inequality lK lD lA S ε P (logRoot F + (B + weilTerm S ε N))) ∧",
        345: "(2 ^ B * (B + weilTerm S ε N) * Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot F)))",
        376: "def vojtaExplicit : Prop := VojtaExplicitWith fiveExponentials threeFold",
    },
    "SzpiroConjecture.lean": {
        21: "def integerConstant (n : ℕ) : ℕ := tower 3 (12 * n + 90)",
        23: "def sharpConstant (d n : ℕ) : ℕ := tower (100 * (d + 1)) (d + n)",
        79: "def szpiroIndex (m : ℕ) : ℕ := 36 * m + 40",
        85: "(6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m",
        87: "def szpiroFieldSharpConst (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * C d (szpiroIndex m) + 72",
        171: "6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))",
        176: "Corollaries.SzpiroFieldSharpWith (Corollaries.szpiroFieldSharpConst Arithmetic.ExplicitConstantsForm.sharpConstant)",
        184: "(B : ℝ) (_hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))",
        186: "((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12",
    },
    "AbcInequalityRationals.lean": {
        40: "def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)",
    },
    "HeightConjecture.lean": {
        304: "Arithmetic.AbelianHeights.Semiabelian.StableHeightWith (fun g n d => ack 28 (g + n + d + 5)) ∧",
        305: "Arithmetic.AbelianHeights.Dual.StableNeronHeightWith (fun g n d => ack 28 (g + n + d + 5)) ∧",
        306: "Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable ∧",
        307: "Arithmetic.AbelianHeights.Semiabelian.SlopeSharp ∧",
        308: "Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies",
    },
}


def literal_lines(table, log):
    """Check that each listed line of each pinned Lean source contains the given text literally."""
    out = {}
    for name, rows in table.items():
        src = lean(name)
        if src is None:
            out[name] = "absent"
            continue
        for ln, text in rows.items():
            require(text in src[ln], f"{name} line {ln} does not contain the quoted text")
        rejects(log, f"{name}: the first quoted text also sits one line lower", rows[min(rows)] in src[min(rows) + 1])
        out[name] = len(rows)
    return out


def abc_H(r, n):
    return factorial(r + 3) ** 160 * (n + 2) ** 2


def below_tower2(n, x):
    """n < 2^(2^x), decided by bit lengths."""
    return n.bit_length() <= 2 ** x


def eq9_defect(a, b):
    """For x = a/b in lowest terms the truncated count of [0] + [1] + [oo] with S empty is
    log rad(a b (a - b)) + min(0, log(max(|a|,|b|)^3 / |a b (a - b)|)).  Returns (radical, archimedean ratio)."""
    rad = 1
    for q in factorint(abs(a * b * (a - b))):
        rad *= q
    return rad, Fraction(max(abs(a), abs(b)) ** 3, abs(a * b * (a - b)))


def stage_p15():
    res = {}
    mut = []
    res["literal_lines"] = literal_lines(P15_LITERAL, mut)
    tower = lambda h, x: x if h == 0 else 2 ** tower(h - 1, x)
    require([tower(h, 0) for h in range(6)] == [0, 1, 2, 4, 16, 65536], "tower recursion")
    # --- I. relative abc: the comparisons of exponents behind sections 1-7
    require(all(factorial(d + 3) ** (80 * (d + 1)) * (n + 2) ** (d + 1) >= abc_H(d, n) for d in range(1, 9) for n in range(9)),
            "the all-degrees inner exponent dominates the fixed-degree one for d >= 1")
    require([d for d in range(9) if 80 * (d + 1) == 160 and d + 1 == 2] == [1], "the two inner exponents agree only at d = 1")
    require(factorial(3) ** 80 * 2 < abc_H(0, 0), "and the domination fails at d = 0")
    require(24 ** 160 > 2 ** 16, "H(1, n) = 24^160 (n + 2)^2 > 2^16 (n + 2): C(1, n) > M_n and E(1, n) > e_n")
    require(log(5) / 2 < 1 and 1 + log(2) < 2, "D_k < 1 and 1 + log 2 < 2 for k = Q(sqrt 5)")
    require(all(abc_H(4, n) > abc_H(2, n) + 2 for n in range(60)) and factorial(7) ** 160 - factorial(5) ** 160 > 2, "H_4 > H_2 + 2")
    rejects(mut, "H(4, n) <= H(2, n) + 2 for some n < 60", any(abc_H(4, n) <= abc_H(2, n) + 2 for n in range(60)))
    require(all(2 ** 16 * (n + 2) > 13 + (n + 2).bit_length() for n in range(200)), "M_n > B_n in the slope-one clause")
    require(2 ** 13 * 2 == 16384 and 2 ** 16384 > 2 ** 60, "e_0 = 2^16384 exceeds the slope-two exponent 2^60")
    require(all(Fraction(r * L + N, r * b) == Fraction(L, b) + Fraction(N, r * b) for r in (2, 3) for b in (1, 2, 6) for L in (5, 12) for N in (0, 7)),
            "D_F = D_k + Delta_{F/k}")
    require(abc_H(2, 40) == factorial(5) ** 160 * 42 ** 2 and all((abc_H(r * b, 3) == abc_H(r, 3)) == (b == 1) for r in (1, 2) for b in (1, 2, 3)),
            "the two SymPy starter checks")
    # discriminants of Q(sqrt 5, sqrt q) by the conductor-discriminant formula: Delta_{F/k} - (log q)/2 is 0 or log 2
    extra = {}
    for q in (3, 7, 13, 17):
        dq = q if q % 4 == 1 else 4 * q
        d5q = 5 * q if (5 * q) % 4 == 1 else 20 * q
        disc = 5 * dq * d5q
        extra[q] = Fraction(disc, 25 * q * q)
        require(extra[q] in (1, 16), "disc Q(sqrt 5, sqrt q) = 25 q^2 or 400 q^2")
    res["relative_different"] = {str(q): ("0" if v == 1 else "log 2") for q, v in extra.items()}
    xs = sp.symbols("x")
    for p in (3, 5, 7, 11):
        require(abs(sp.discriminant(sp.cyclotomic_poly(p, xs), xs)) == p ** (p - 2), "|disc Q(zeta_p)| = p^(p - 2)")
    res["relative_abc"] = {"k = Q": "equal to the fixed-degree Fields clause", "k = F": "implied by the all-degrees Fields clause",
                           "from Fields, Vojta or both": "OPEN"}
    # --- II. Vojta on P^1 minus three points
    require(all(1 / (1 - Fraction(1, s + 2)) == 1 + Fraction(1, s + 1) and (s + 2) == 1 / Fraction(1, s + 2) for s in range(400)), "epsilon = 1/(s + 2) gives slope 1 + 1/(s + 1)")
    rejects(mut, "epsilon = 1/(s + 1) gives slope 1 + 1/(s + 1)", any(1 / (1 - Fraction(1, s + 1)) == 1 + Fraction(1, s + 1) for s in range(1, 50)))
    rad, arch = eq9_defect(-1, 1)
    require((rad, arch) == (2, Fraction(1, 2)) and rad * arch == 1, "at x = -1: rad = log 2 but the truncated count is log 2 + log(1/2) = 0")
    rejects(mut, "equation (9) is an equality at x = -1", arch >= 1)
    rejects(mut, "equation (9) fails at x = 2", eq9_defect(2, 1)[1] < 1)
    fails = total = 0
    for a in range(-40, 41):
        for b in range(1, 41):
            if a in (0, b) or gcd(a, b) != 1:
                continue
            total += 1
            bad = eq9_defect(a, b)[1] < 1
            pp = -a
            require(bad == (a < 0 and pp * pp - pp * b - b * b < 0 < pp * pp + pp * b - b * b),
                    "(9) fails exactly for -(1 + sqrt 5)/2 < x < -(sqrt 5 - 1)/2")
            fails += bad
    res["equation_9"] = {"x = -1": "truncated count 0 < rad = log 2", "fractions_tested": total, "strict_inequality": fails,
                         "criterion": "max(|a|,|b|)^3 < |a b (a - b)|", "effect": "none: only the inequality count <= rad is used"}
    require(fails > 0 and fails < total, "equality holds for some x and fails for others")
    # --- III. Szpiro: the tower comparisons (23) and (24), with exact integers
    for d in (1, 2, 3, 5, 8, 13, 21):
        for s in (40, 41, 76, 400):
            require(below_tower2(abc_H(d, s), d + s), "(23): H(d, s) < 2^(2^(d + s)), hence C(d, s) < tower_4(d + s)")
    require(all(factorial(d + 3) < 2 ** ((d + 3) ** 2) for d in range(1, 80)) and all((d + 3) ** 2 <= 2 ** (d + 3) for d in range(1, 400)),
            "(d + 3)! < 2^((d + 3)^2) and (d + 3)^2 <= 2^(d + 3)")
    require(all(160 * 2 ** (d + 3) + 2 * (s + 2) <= 2 ** (d + s) for d in range(1, 60) for s in range(40, 100)),
            "log2 H(d, s) < 160 (d + 3)^2 + 2 (s + 2) <= 160 2^(d + 3) + 2 (s + 2) <= 2^(d + s)")
    rejects(mut, "(23) with one level less: H(1, 40) < 2^41", abc_H(1, 40) < 2 ** 41)
    slack = None
    for g0 in (3, 10, 100):
        a0 = 10 ** 16 * (g0 + 1) ** 5
        for d in (1, 2, 3, 10, 100, 10 ** 4):
            for s in (40, 41, 76, 10 ** 3, 10 ** 6):
                x = d + s
                c = 2 * 10 ** 15 * (g0 + d + 1) ** 5
                L = (s + 4).bit_length()
                require(s + 4 < 2 ** L and L <= 2 ** L, "(s + 4)^(2^c) < 2^(L 2^c) <= 2^(2^(c + L)): B < tower_5(c + L)")
                top = max(c + L, a0 + 1) + 1
                require(g0 != 3 or max(c + L, a0 + 2) < 10 ** 17 * (x + 4) ** 5, "the response's cruder bound by P = 10^17 (x + 4)^5")
                require(top.bit_length() <= 52 + 5 * x, "the tower argument of K_V is below 2^(52 + 5 x)")
                slack = 52 + 5 * x - top.bit_length() if slack is None else min(slack, 52 + 5 * x - top.bit_length())
    require(all(52 + 5 * x <= 2 ** x for x in range(9, 3000)), "52 + 5 x <= 2^x from x = 9 on (the gap doubles afterwards)")
    require((10 ** 17 * 45 ** 5).bit_length() <= 2 ** 41, "the response's P = 10^17 (x + 4)^5 is below tower_3(x) at x = 41")
    res["tower_chains"] = {"(23)": "C(d, s) < tower_4(d + s) <= tower_{100(d + 1)}(d + s)",
                           "(24)": "K_V(d, s) <= tower_5(top) < tower_7(d + s) <= tower_{100(d + 1)}(d + s)",
                           "data_complexities_tested": [3, 10, 100], "smallest_bit_slack": slack}
    require(all(Fraction(6) + Fraction(6, 36 * m + 41) <= 6 + Fraction(1, m + 1) and (36 * m + 41) - 6 * (m + 1) == 30 * m + 35 for m in range(3000)),
            "6 (1 + 1/(36 m + 41)) <= 6 + 1/(m + 1)")
    rejects(mut, "the index 5 m + 4 would also give slope 6 + 1/(m + 1)", all(Fraction(6, 5 * m + 5) <= Fraction(1, m + 1) for m in range(10)))
    for n in range(40):
        eps = Fraction(1, n + 6)
        require(12 * (n + 5) + 90 == 12 * n + 150 and Fraction(1, (n + 5) + 1) == eps and 5 * eps < 1, "the rational clause at n uses abc at q = n + 5")
        require(12 * Fraction(1, 2 * (1 - 5 * eps)) == Fraction(6, 1 - 5 * eps) and 1 - Fraction(5, 6) * (1 + eps) == (1 - 5 * eps) / 6,
                "sizeRoot^12 is the bound (27)")
    require(24 ** 160 * 49 > 2 ** 150 and (24 ** 160 * 4).bit_length() < 2 ** 64, "tower_2(24^160 49) exceeds tower_3(150); C(1, 0) is below G_0")
    rejects(mut, "the printed relative constant C(1, 0) is at least G_0", (24 ** 160 * 4).bit_length() > 2 ** 64)
    res["szpiro"] = {"OverField from the fixed-degree slice or from Vojta": "numerical part exact; local Tate-Ogg step (21) on paper",
                     "OverRationals from rational abc for q >= 5": "exponent algebra exact; divisibility (26) on paper",
                     "new whole-file arrow": "VojtaConjecture + AbcInequalityRationals -> SzpiroConjecture (paper)"}
    # --- IV. the Legendre family
    lam = sp.symbols("lam")
    a2, a4 = -(1 + lam), lam
    c4 = 16 * a2 ** 2 - 48 * a4
    disc = 16 * a4 ** 2 * (a2 ** 2 - 4 * a4)
    require(sp.cancel(c4 ** 3 / disc - 256 * (lam ** 2 - lam + 1) ** 3 / (lam ** 2 * (lam - 1) ** 2)) == 0, "j of y^2 = x (x - 1)(x - lambda)")
    proxy = {}
    for m in range(4, 61):
        num, den = (2 ** (2 * m) - 2 ** m + 1) ** 3, 2 ** (2 * m - 8) * (2 ** m - 1) ** 2
        require(gcd(2 ** (2 * m) - 2 ** m + 1, 2 ** m * (2 ** m - 1)) == 1 and Fraction(2 ** 8 * (2 ** (2 * m) - 2 ** m + 1) ** 3, 2 ** (2 * m) * (2 ** m - 1) ** 2) == Fraction(num, den),
                "reduced form of j_m")
        require(abs(log(max(num, den)) - 6 * m * log(2)) < 1, "h(j_m) = 6 m log 2 + O(1)")
        if m in (5, 8, 10, 12, 16, 20, 24):
            rad = 1
            for q in factorint(2 * (2 ** m - 1)):
                rad *= q
            proxy[m] = log(max(num, den)) / (12 * log(rad))
    require(min(proxy, key=proxy.get) == 5 and max(proxy, key=proxy.get) == 20 and round(proxy[5], 3) == 0.418 and round(proxy[20], 3) == 0.535,
            "the proxy lies between 0.418 (m = 5) and 0.535 (m = 20)")
    rejects(mut, "the proxy is smallest at m = 24", min(proxy, key=proxy.get) == 24)
    require(all(g * (Fraction(1, 2) + Fraction(1, g * (n + 1))) == Fraction(g, 2) + Fraction(1, n + 1) for g in range(1, 9) for n in range(9)),
            "delta = 1/(g (n + 1)) on each factor gives slope g/2 + 1/(n + 1)")
    res["legendre_proxy"] = {str(m): round(v, 4) for m, v in proxy.items()}
    res["height_file"] = {"DegreeIsStable, SlopeSharp, AllVarietiesOccurInFamilies": "paper arguments, not formalised",
                          "StableHeightWith for all abelian varieties": "OPEN"}
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Stage p16: torsion, Galois images and small plane models
# --------------------------------------------------------------------------
P16_LITERAL = {
    "TorsionConjecture.lean": {
        43: "def bound (g d : ℕ) : ℕ := (ack 6 (g + 9) * d) ^ ack 6 (g + 9)",
        68: "def IsCM (x : Algebraic) : Prop := ∃ y, ∀ e : Algebraic →+* ℂ, e y = starRingEnd ℂ (e x)",
        83: "TorsionPoints.TorsionCM (TorsionPoints.bound g d) A",
        86: "Torsion ∧ TorsionPoints.CMFieldProperties",
    },
    "SerreUniformityQuestion.lean": {
        31: "∀ g : SL(2, ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)",
        35: "∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)",
        103: "c * finrank ℚ F ^ 4 < p → ContainsSpecialLinear W p ∧ (¬(p : ℤ) ∣ discr F → Full W p)",
        106: "LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧",
        109: "SerreUniformityRatAbove (2 ^ 2 ^ 161)",
    },
    "EffectiveShafarevich.lean": {
        26: "adjoin F (Set.range z) = ⊤ ∧ Irreducible G ∧",
        27: "MvPolynomial.aeval z G = 0 ∧ G.totalDegree ≤ n ∧ ∑ m ∈ G.support, absoluteLogHeight (G.coeff m) ≤ B",
        30: "1 + (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log |(discr F : ℝ)|",
        95: "HasPlaneModel F C.field (8 * C.genus - 8) (A (C.genus + finrank ℚ F) * conductorSize F S)",
        100: "Arithmetic.SmoothCurve.SmallModel (fun b => ack 28 (b + 5))",
    },
    "ShafarevichVarieties.lean": {
        47: "1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)|",
        219: "κ = (2 * finrank ℚ K) ^ G (N + d) →",
        224: "∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * cond S) ∧",
    },
    "LangSilvermanConjecture.lean": {
        353: "T c ((2 * finrank ℚ K) ^ ack 32 A.dim)",
        358: "Module.rank ℤ Γ ≤ r →",
        359: "{P ∈ Γ | c.canon P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)",
    },
}


def m2_mul(A, B, p):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) % p for j in range(2)) for i in range(2))


def m2_act(A, v, p):
    return tuple(sum(A[i][k] * v[k] for k in range(2)) % p for i in range(2))


def m2_det(A, p):
    return (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % p


def cartan(p, delta):
    """The matrices [[a, delta b], [b, a]] with (a, b) != (0, 0) that are invertible modulo p."""
    out = set()
    for a in range(p):
        for b in range(p):
            A = ((a, delta * b % p), (b, a))
            if m2_det(A, p):
                out.add(A)
    return out


def stage_p16():
    res = {}
    mut = []
    res["literal_lines"] = literal_lines(P16_LITERAL, mut)
    # --- the non-split Cartan subgroup
    table = {}
    for p in (5, 7, 11, 13):
        delta = next(d for d in range(2, p) if all(a * a % p != d for a in range(p)))
        C = cartan(p, delta)
        require(len(C) == p * p - 1 and all(m2_mul(A, B, p) in C for A in C for B in C), "a group of order p^2 - 1")
        vecs = [(x, y) for x in range(p) for y in range(p)]
        require({m2_det(A, p) for A in C} == set(range(1, p)), "the determinant is onto")
        require([v for v in vecs if all(m2_act(A, v, p) == v for A in C)] == [(0, 0)], "no nonzero common fixed vector")
        require(len({m2_act(A, (1, 0), p) for A in C}) == p * p - 1, "simply transitive on the nonzero vectors")
        norm1 = [A for A in C if m2_det(A, p) == 1]
        require(len(norm1) == p + 1 and [v for v in vecs if all(m2_act(A, v, p) == v for A in norm1)] == [(0, 0)],
                "the norm-one subgroup has order p + 1 and fixes only zero")
        require(p * p - 1 < p * (p * p - 1), "its order is below that of SL_2")
        table[p] = [delta, len(C), len(norm1)]
        # the two unipotents fix only zero; commutators with diag(1, -1) give every unipotent
        up, lo, cc = ((1, 1), (0, 1)), ((1, 0), (1, 1)), ((1, 0), (0, p - 1))
        require([v for v in vecs if m2_act(up, v, p) == v and m2_act(lo, v, p) == v] == [(0, 0)], "SL_2 has no nonzero fixed vector")
        ups, los = set(), set()
        for t in range(p):
            u, ui = ((1, t), (0, 1)), ((1, -t % p), (0, 1))
            l, li = ((1, 0), (t, 1)), ((1, 0), (-t % p, 1))
            comm = m2_mul(m2_mul(u, cc, p), m2_mul(ui, cc, p), p)
            require(comm == ((1, 2 * t % p), (0, 1)), "[u(t), diag(1, -1)] = u(2t)")
            ups.add(comm)
            los.add(m2_mul(m2_mul(l, cc, p), m2_mul(li, cc, p), p))
        require(len(ups) == p and los == {((1, 0), (t, 1)) for t in range(p)}, "the commutators are all upper and all lower unipotents")
    gl5 = [((a, b), (c, d)) for a, b, c, d in itertools.product(range(5), repeat=4) if (a * d - b * c) % 5]
    sl5 = {A for A in gl5 if m2_det(A, 5) == 1}
    require((len(gl5), len(sl5), len(cartan(5, 2))) == (480, 120, 24), "orders 480, 120 and 24 at p = 5")
    rejects(mut, "the Cartan subgroup at 5 contains SL_2(F_5)", sl5 <= cartan(5, 2))
    rejects(mut, "the square delta = 4 also gives 24 invertible matrices at 5", len(cartan(5, 4)) == 24)
    require(all(len([A for A in itertools.product(itertools.product(range(p), repeat=2), repeat=2) if m2_det(A, p)]) == (p * p - 1) * (p * p - p) for p in (3, 5, 7)),
            "|GL_2(F_p)| = (p^2 - 1)(p^2 - p)")
    res["cartan"] = {str(p): {"delta": v[0], "order": v[1], "norm_one": v[2]} for p, v in table.items()}
    # --- modular curves
    primes = [p for p in range(5, 200) if all(p % q for q in range(2, isqrt(p) + 1))]
    require(all((p - 5) * (p - 7) % 24 == 0 and (p * p - 1) * (p - 6) % 24 == 0 for p in primes), "both genus formulas are integers")
    g1 = lambda p: (p - 5) * (p - 7) // 24
    gx = lambda p: 1 + (p * p - 1) * (p - 6) // 24
    require([g1(p) for p in (5, 7, 11, 13, 17)] == [0, 0, 1, 2, 5] and min(p for p in primes if g1(p) >= 2) == 13, "g(X_1(p)) reaches two at p = 13")
    require([gx(p) for p in (5, 7, 11)] == [0, 3, 26], "g(X(p)) at 5, 7, 11")
    rejects(mut, "g(X_1(11)) is at least two", g1(11) >= 2)
    require(all(len([1 for i in range(k + 1) for j in range(k + 1 - i)]) == comb(k + 2, 2) for k in range(14)), "monomials of degree at most kappa")
    require(all((d - 1) * (1 + D) >= 0 and d * (1 + Fraction(s, d) + D) - (1 + s + D) == (d - 1) * (1 + D)
                for d in range(1, 7) for s in (0, Fraction(7, 3), 11) for D in (0, Fraction(5, 2), 9)), "cond_V <= [F : Q] cond_E")
    # --- the genus-two test curve y^2 + (x^3 + x^2 + x + 1) y = -x^2 - x
    x, y = sp.symbols("x y")
    h = x ** 3 + x ** 2 + x + 1
    f = sp.Poly(sp.expand(h ** 2 - 4 * (x ** 2 + x)), x)
    require(f.all_coeffs() == [1, 2, 3, 4, -1, -2, 1], "the completed-square sextic")
    require(sp.expand((2 * y + h) ** 2 - f.as_expr() - 4 * (y ** 2 + h * y + x ** 2 + x)) == 0, "u = 2y + h gives u^2 = f on the curve")
    disc = int(sp.discriminant(f.as_expr(), x))
    require(disc == 1134592 == 2 ** 12 * 277, "disc f = 2^12 277")
    require(f.eval(-1) == 0 and f.diff().eval(-1) == 4, "x = -1 is a simple root of f, so f is not a square")
    G = sp.Poly(y ** 2 + h * y + x ** 2 + x, x, y)
    require(sorted(G.coeffs()) == [1] * 7 and G.total_degree() == 4 <= 8 * 2 - 8, "seven coefficients 1, total degree 4 <= 8g - 8")
    rejects(mut, "the plane model has total degree above 8", G.total_degree() > 8)
    rejects(mut, "the sextic f is a square", all(m % 2 == 0 for _, m in f.sqf_list()[1]))
    # smoothness of the integral model away from 277: odd primes by disc f, the prime 2 directly
    require(pmul(pmul([1, 1], [1, 1], 2), [1, 1], 2) == [1, 1, 1, 1] and peval(pderiv([1, 1, 1, 1], 2), 1, 2) == 0,
            "modulo 2: h = (x + 1)^3 and h'(1) = 0, so h = 0 and h' y = 1 have no common solution")
    require(peval([1, 1, 1, 1], 0, 2) == 1, "modulo 2 at infinity: the reversed h has constant term 1, both points are smooth")
    require(factorint(disc) == {2: 12, 277: 1}, "no odd prime other than 277 divides disc f")
    res["test_curve"] = {"disc_f": "2^12 * 277", "coefficients": 7, "total_degree": 4, "height_sum": 0,
                         "conductor_size": "1 + log 277", "bound": "ack 28 8 * (1 + log 277)", "smooth_model": "over Z[1/277]",
                         "torsion_bound": "(ack 6 11) ^ (ack 6 11)"}
    require(2 + 1 + 5 == 8 and 2 + 9 == 11, "arguments of the two Ackermann constants")
    res["directions"] = {k: "OPEN" for k in ("T -> G", "G -> T", "T -> E", "E -> T", "G -> E", "E -> G")}
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Stage graph: the 41 statement files and the 12 working Horn rules
# --------------------------------------------------------------------------
# "<file stem>:<line of `def Statement : Prop :=`>"
GRAPH_ANCHORS = """AbcInequalityFields:82 AbcInequalityRationals:46 AbcInequalityRelative:67 ArtinHolomorphy:57 BogomolovMiyaokaYau:320
BombieriLangConjecture:223 BombieriLangHeights:424 BombieriLangHypersurface:190 ClassGroupsAndFields:137 DedekindConjecture:22
EffectiveFaltings:119 EffectiveFaltingsCosets:428 EffectiveMordell:106 EffectiveMordellSharp:121 EffectiveRidout:50 EffectiveRoth:24
EffectiveShafarevich:99 EffectiveSubspace:72 ErdosSzemeredi:60 ExtendedRiemannHypothesis:8 FourTermEquation:34
FueterPolyaConjecture:279 FueterPolyaExplicit:16 HeightConjecture:303 LangSilvermanConjecture:376 MordellPlaneCurves:67
PolynomialValues:53 SerreUniformityQuestion:105 ShafarevichVarieties:240 SharpMordellConjecture:782 SkolemPositivity:201
SkolemProblem:172 SzpiroConjecture:188 SzpiroConjectureSharp:249 TorsionConjecture:85 UniformBombieriLang:99
UniformMordellCount:70 UniformMordellCountSharp:113 VojtaConjecture:384 ZilberPinkConjecture:310 ZilberPinkHeights:392""".split()
GRAPH_RULES = """AbcInequalityRelative>AbcInequalityFields EffectiveMordell>MordellPlaneCurves MordellPlaneCurves>EffectiveMordell
SzpiroConjectureSharp>SzpiroConjecture EffectiveFaltingsCosets>EffectiveFaltings UniformMordellCountSharp>UniformMordellCount
ArtinHolomorphy>DedekindConjecture EffectiveSubspace>EffectiveRidout EffectiveSubspace>FueterPolyaExplicit
UniformBombieriLang>UniformMordellCount BombieriLangHeights+BombieriLangConjecture>BombieriLangHypersurface
AbcInequalityFields+AbcInequalityRationals>SzpiroConjectureSharp""".split()
R8 = "MordellPlaneCurves>EffectiveMordell"
R10 = "EffectiveSubspace>FueterPolyaExplicit"
ARROW_P15 = "VojtaConjecture+AbcInequalityRationals>SzpiroConjecture"
ARROW_P14 = "PolynomialValues+BombieriLangConjecture+EffectiveSubspace>FueterPolyaConjecture"
ARROW_P16 = "ShafarevichVarieties+LangSilvermanConjecture+ZilberPinkConjecture+ZilberPinkHeights>EffectiveShafarevich"
TGE = {"T": "TorsionConjecture", "G": "SerreUniformityQuestion", "E": "EffectiveShafarevich"}


def horn_parse(rules):
    return [(frozenset(a.split("+")), b) for a, b in (r.split(">") for r in rules)]


def horn_closure(start, rules):
    reached = set(start)
    while True:
        nxt = reached | {b for a, b in rules if a <= reached}
        if nxt == reached:
            return reached
        reached = nxt


def horn_analyse(names, rule_strings):
    """Number of unary strongly connected classes, and the minimum size of a generating set.

    A vertex that is the head of no rule lies in every generating set.  The other vertices are few, so the
    smallest set X of them with closure(never-heads + X) = all vertices is found by exhaustive search over
    subsets of increasing size.  The result is therefore the exact minimum, not a bound."""
    rules = horn_parse(rule_strings)
    require(all(a <= names and b in names for a, b in rules), "every rule uses known vertices")
    unary = defaultdict(set)
    for a, b in rules:
        if len(a) == 1:
            unary[next(iter(a))].add(b)

    def reach(v):
        seen, todo = {v}, [v]
        while todo:
            for w in unary[todo.pop()]:
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
        return seen
    R = {v: reach(v) for v in names}
    classes = {frozenset(w for w in names if w in R[v] and v in R[w]) for v in names}
    never_head = names - {b for _, b in rules}
    rest = sorted(names - never_head)
    for k in range(len(rest) + 1):
        for extra in itertools.combinations(rest, k):
            gens = never_head | set(extra)
            if horn_closure(gens, rules) == names:
                return len(classes), len(gens), gens
    raise CheckFailure("unreachable: all vertices together generate")


def prompt_rules(text):
    block = re.search(r"working rules.*?```text\n(.*?)```", text, flags=re.S)
    require(block is not None, "the rule block of the W13-P16 prompt")
    out = []
    for line in block.group(1).strip().split("\n"):
        if "⇄" in line:
            a, b = [t.strip() for t in line.split("⇄")]
            out += [f"{a}>{b}", f"{b}>{a}"]
        else:
            a, b = [t.strip() for t in line.split("→")]
            out.append("+".join(t.strip() for t in a.split("+")) + ">" + b)
    return out


def stage_graph():
    res = {}
    mut = []
    names = {tok.split(":")[0] for tok in GRAPH_ANCHORS}
    require(len(names) == 41 == len(GRAPH_ANCHORS) and len(GRAPH_RULES) == 12, "41 vertices and 12 rules")
    tree = ROOT / LEAN_DIR
    if tree.is_dir():
        require({p.stem for p in tree.glob("*.lean")} == names, "the vertices are the 41 archive file names")
        for tok in GRAPH_ANCHORS:
            stem, ln = tok.split(":")
            lines = (tree / (stem + ".lean")).read_text(encoding="utf-8").split("\n")
            require(lines[int(ln) - 1].startswith("def Statement : Prop :="), f"{stem}: `def Statement` is not at line {ln}")
        res["statement_anchors"] = 41
    else:
        res["statement_anchors"] = "absent"
    prompt = ROOT / PROMPT_DIR / AUDITED["W13-P16"][3]
    if prompt.is_file():
        ptxt = prompt.read_text(encoding="utf-8")
        require(sorted(prompt_rules(ptxt)) == sorted(GRAPH_RULES), "the rules are those of the W13-P16 prompt")
        require("The minimum is 31 with these Horn rules." in ptxt, "the prompt states the minimum")
        res["rules"] = "match the prompt"
    else:
        res["rules"] = "prompt absent"
    n_classes, minimum, gens = horn_analyse(names, GRAPH_RULES)
    require((n_classes, minimum) == (40, 31), "40 unary classes, minimum generating set 31")
    res["base"] = {"unary_classes": n_classes, "minimum_generators": minimum}
    text = response("W13-P16")
    if text is not None:
        blocks = re.findall(r"```text\n(.*?)```", text.split("# 7. Closure calculation")[1], flags=re.S)
        listed, omitted = (set(b.split()) for b in blocks[:2])
        require(listed == gens and omitted == names - gens and len(omitted) == 10, "the response's 31 generators and 10 derived vertices")
        res["response_generators"] = "equal to the computed set"
    scenarios = {
        "P15 paper arrow (Vojta + rational abc -> Szpiro)": GRAPH_RULES + [ARROW_P15],
        "without R8 (MordellPlaneCurves -> EffectiveMordell)": [r for r in GRAPH_RULES if r != R8],
        "without R10 (EffectiveSubspace -> FueterPolyaExplicit)": [r for r in GRAPH_RULES if r != R10],
        "hypothetical P14 arrow (needs NoIntPairing)": GRAPH_RULES + [ARROW_P14],
        "hypothetical P16 arrow (four companions -> EffectiveShafarevich)": GRAPH_RULES + [ARROW_P16],
        "both hypothetical arrows": GRAPH_RULES + [ARROW_P14, ARROW_P16],
        "hypothetical Fields + Vojta -> Relative": GRAPH_RULES + ["AbcInequalityFields+VojtaConjecture>AbcInequalityRelative"],
    }
    for a, b in itertools.permutations("TGE", 2):
        scenarios[f"hypothetical {a} -> {b}"] = GRAPH_RULES + [f"{TGE[a]}>{TGE[b]}"]
    got = {label: list(horn_analyse(names, rules)[:2]) for label, rules in scenarios.items()}
    expected = {
        "P15 paper arrow (Vojta + rational abc -> Szpiro)": [40, 31],
        "without R8 (MordellPlaneCurves -> EffectiveMordell)": [41, 31],
        "without R10 (EffectiveSubspace -> FueterPolyaExplicit)": [40, 32],
        "hypothetical P14 arrow (needs NoIntPairing)": [40, 30],
        "hypothetical P16 arrow (four companions -> EffectiveShafarevich)": [40, 30],
        "both hypothetical arrows": [40, 29],
        "hypothetical Fields + Vojta -> Relative": [40, 31],
    }
    expected.update({f"hypothetical {a} -> {b}": [40, 30] for a, b in itertools.permutations("TGE", 2)})
    require(got == expected, f"scenario table: {got}")
    res["scenarios"] = got
    rejects(mut, "the P15 paper arrow lowers the minimum", got["P15 paper arrow (Vojta + rational abc -> Szpiro)"][1] < 31)
    rejects(mut, "R8 is needed for the minimum 31", got["without R8 (MordellPlaneCurves -> EffectiveMordell)"][1] != 31)
    rejects(mut, "thirty of the 31 generators already generate", any(horn_closure(gens - {v}, horn_parse(GRAPH_RULES)) == names for v in gens))
    rejects(mut, "SzpiroConjecture is a generator", "SzpiroConjecture" in gens)
    res["proved_in_this_batch"] = {"new whole-file arrows": [ARROW_P15.replace(">", " -> ").replace("+", " + ") + " (paper)"],
                                   "minimum_after": 31}
    res["mutations_rejected"] = len(mut)
    return res


# --------------------------------------------------------------------------
# Driver
# --------------------------------------------------------------------------
STAGES = [
    ("custody", stage_custody),
    ("p09", stage_p09),
    ("p11", stage_p11),
    ("p12", stage_p12),
    ("x5", stage_x5),
    ("p13", stage_p13),
    ("p14", stage_p14),
    ("p15", stage_p15),
    ("p16", stage_p16),
    ("graph", stage_graph),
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
    """Round floats to eight significant digits so that the result digest does not depend on the last bits."""
    if isinstance(obj, float):
        return float(f"{obj:.8g}")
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
    parser.add_argument("--emit-lean", type=Path, default=None, metavar="DIR")
    args = parser.parse_args(argv)
    if args.selftest:
        return selftest()
    if args.emit_lean is not None:
        return emit_lean(args.emit_lean)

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
        # A negative control: a stage that fails must raise, not pass.
        try:
            require(False, "deliberate failure")
        except CheckFailure:
            failed = True
        else:
            failed = False
        require(failed, "require() must raise on a false claim")
    print("CHECKPOINT_RESUME_ROUNDTRIP_OK")
    return 0, {"selftest": "ok"}


if __name__ == "__main__":
    try:
        code, _ = run()
    except (CheckFailure, TimeoutError) as exc:
        print(f"FAIL: {SCRIPT_NAME} | {type(exc).__name__}: {exc}", file=sys.stderr)
        sys.exit(1)
    sys.exit(code)
