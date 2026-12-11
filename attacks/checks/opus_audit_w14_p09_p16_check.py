#!/usr/bin/env python3
"""Cross-family audit verifier for the Wave 14 5.6 Pro Swarm B responses
W14-P09, P11, P12, P13, P14, P15 and P16 (research pin 3cc066b).

Report: attacks/wave-14/opus_audit_w14_p09_p16_swarm.md

    SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B \
        attacks/checks/opus_audit_w14_p09_p16_check.py \
        [--stage NAME ...] [--checkpoint FILE [--resume]] [--selftest] [--list]

Every stage runs under signal.alarm(15).  The default stages finish in well
under 30 s; they include p09_census5, which replicates the degree-nine
D = 2H - R census in 36 checkpointable chunks plus an aggregate check.
One optional stage is not in the default set:

* p14_lean     compiles the P14 Lean snippets (verbatim, then with the
               snippet-4 fix) with a local Lean 4.34.1 toolchain located
               through tools/lean_4341_toolkit.py (overrides: LEAN4341_BIN,
               LEAN4341_WORK_DIR); skipped when no toolchain is present.
               One compile per stage.  Import loading dominates: a few
               seconds with a warm olean cache, 30-50 s on a cold cache or a
               loaded host, which exceeds the alarm; rerun with
               --checkpoint/--resume.

Exit status 0 iff every selected stage passes.  The checkpoint stores stage
summaries only (no paths); --resume skips stages already passed for the same
script and inputs.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
import re
import signal
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PIN = "3cc066b"
ALARM = 15
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"

RESPONSES = {
    "P09": (22527, "65525a4e787b309ad3fc8f09f461dba7fc29e5cd6c325bb93a47132893569884"),
    "P11": (20516, "02e1e9540244fbb2383866eaabf80ec28e1b0c2644f3f21b4b5c1ce278e85f84"),
    "P12": (19498, "df33d5b68b401ae4333735fc57abc214ba68a49495ce5bbbe8bc571f7f5c528b"),
    "P13": (28589, "b4a644a410a75f8731cfbec51f1e39eb74f7a7bc17e05649c4976e78bf2f841e"),
    "P14": (11592, "d87bdc161e86959f45a96fcafa4b076869d2ae13daa06893ed3b71d46010244e"),
    "P15": (23250, "f4227ad552d3f3c027efd01992102ed2bfba2adfd3db9b8d9f8b0622c9aeb8d4"),
    "P16": (27448, "1d72c92da855ef2145b6a7aa8be35248a8dec619e70713914368061013a5993b"),
}
PROMPTS = {
    "P09": ("septic_nonics_decics_low_genus", 4436,
            "98f3402e3f9a0ae332f977cdc69536523200bc302cc2200d7c1f1fd1a5d705ed"),
    "P11": ("genus_four_local_factors_all_primes_to_100", 5007,
            "382a320aca682167d45c86ed3146174c00ff6d8353bdd3e8824652ecf23576da"),
    "P12": ("four_term_equation_parametrizations_and_heights", 5116,
            "0609113fbe378d35ac13301351d6f920afd882256775a42fd446f7cfa2c6d37d"),
    "P13": ("tricanonical_quadratic_covers_over_the_ground_field", 5651,
            "e8b0c11bf8152acdac092754c289ba91d14fdcdfa381df6dd37b640a78eb94e7"),
    "P14": ("complete_three_file_conjunct_and_helper_audit", 5892,
            "c69a8442c1cacb8078d67d6069bcf31e9a1ebdcbf907fb8d7ca30eb69866676b"),
    "P15": ("signed_pairing_newton_corner_and_thin_branches", 6030,
            "c84522c72e6a6a36c9180777c318a1648060b4f4a4074689187a98a02952b7fa"),
    "P16": ("skolem_explicit_cutoffs_and_dominations", 6727,
            "2548fe1228ca3e6919d363dd042beaee663d3f56b185ca943bf63f46ffb71d8f"),
}
MODULES = {
    "M73": ("attacks/lean_direct/DirectArrow_W10_SkolemPositivity_SkolemProblem.lean", 61011,
            "67f341a48121f8362f2953c88c5b1c8cce589e7b3a294efdba167239bfcd0da2"),
    "M84": ("attacks/lean_direct/DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean", 52459,
            "ff482a31fe9ac391b9386f4a3b5a589aa78654e6a0511e0cda36ff2ea859bd45"),
    "M86": ("attacks/lean_direct/DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean", 23060,
            "94075b7f6dc332f009cc62496ba51ae30bf976b182057f8c6daab26b4f74d4e4"),
}
ARCHIVE3 = {  # P14 starter inventory: lines, lexical declarations, SHA-256
    "BombieriLangHeights": (428, 66, "4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d"),
    "HeightConjecture": (312, 47, "0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1"),
    "ZilberPinkHeights": (397, 79, "0afd981ec05554a46e72ee968bbe6fb37c12c1820c3668d79bf3634ffbb1bf66"),
}
STATEMENTS = ROOT / "statements_only" / "statements_only"
CACHE: dict = {}


class TimeoutStage(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def sha_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def resp_path(key: str) -> Path:
    return ROOT / "attacks" / "wave-14" / "web_ui_outputs" / f"prompt_w14_{key.lower()}_response.md"


def prompt_path(key: str) -> Path:
    slug = PROMPTS[key][0]
    return ROOT / "attacks" / "wave-14" / "web_ui_prompts" / f"prompt_w14_{key.lower()}_56pro_{slug}.md"


def response_text(key: str) -> str:
    raw = resp_path(key).read_bytes()
    check(sha_bytes(raw) == RESPONSES[key][1], f"{key} response digest drifted")
    return raw.decode()


def expect_failure(fn, *args, **kwargs) -> bool:
    try:
        fn(*args, **kwargs)
    except AssertionError:
        return True
    return False


# ---------------------------------------------------------------- finite fields
class GF:
    """F_{p^k} = F_p[a]/(mod); mod is monic, listed low -> high; elements are k-tuples."""

    def __init__(self, p: int, mod):
        self.p, self.k = p, len(mod) - 1
        self.mod = [c % p for c in mod]
        self.q = p ** self.k
        self.zero = (0,) * self.k
        self.one = (1,) + (0,) * (self.k - 1)

    def c(self, n):
        return (n % self.p,) + (0,) * (self.k - 1)

    def add(self, x, y):
        p = self.p
        return tuple((a + b) % p for a, b in zip(x, y))

    def sub(self, x, y):
        p = self.p
        return tuple((a - b) % p for a, b in zip(x, y))

    def neg(self, x):
        p = self.p
        return tuple((-a) % p for a in x)

    def mul(self, x, y):
        k, p, mod = self.k, self.p, self.mod
        if k == 1:
            return ((x[0] * y[0]) % p,)
        prod_ = [0] * (2 * k - 1)
        for i, a in enumerate(x):
            if a:
                for j, b in enumerate(y):
                    if b:
                        prod_[i + j] += a * b
        for d in range(2 * k - 2, k - 1, -1):
            cd = prod_[d] % p
            if cd:
                for i in range(k):
                    prod_[d - k + i] -= cd * mod[i]
        return tuple(v % p for v in prod_[:k])

    def pow(self, x, e):
        r = self.one
        while e:
            if e & 1:
                r = self.mul(r, x)
            x = self.mul(x, x)
            e >>= 1
        return r

    def inv(self, x):
        check(x != self.zero, "inverse of zero")
        return self.pow(x, self.q - 2)

    def chi(self, x):
        if x == self.zero:
            return 0
        return 1 if self.pow(x, (self.q - 1) // 2) == self.one else -1

    def elements(self):
        return product(range(self.p), repeat=self.k)

    def sqrt(self, x, rng):
        if x == self.zero:
            return x
        m, e = self.q - 1, 0
        while m % 2 == 0:
            m //= 2
            e += 1
        while True:
            z = tuple(rng.randrange(self.p) for _ in range(self.k))
            if self.chi(z) == -1:
                break
        c, r, t, M = self.pow(z, m), self.pow(x, (m + 1) // 2), self.pow(x, m), e
        while t != self.one:
            i, t2 = 0, t
            while t2 != self.one:
                t2 = self.mul(t2, t2)
                i += 1
            b = c
            for _ in range(M - i - 1):
                b = self.mul(b, b)
            r, c = self.mul(r, b), self.mul(b, b)
            t, M = self.mul(t, c), i
        return r

    def poly(self, coeffs, x):  # coeffs low -> high, already field elements
        acc = self.zero
        for c in reversed(coeffs):
            acc = self.add(self.mul(acc, x), c)
        return acc


def irreducible_by_trial(p, mod):
    """Trial division by every monic polynomial of degree <= deg/2 over F_p."""
    k = len(mod) - 1

    def rem(a, b):
        a = [x % p for x in a]
        inv = pow(b[-1], p - 2, p)
        while len(a) >= len(b) and any(a):
            if a[-1] == 0:
                a.pop()
                continue
            f = a[-1] * inv % p
            sh = len(a) - len(b)
            for i, bi in enumerate(b):
                a[sh + i] = (a[sh + i] - f * bi) % p
            a.pop()
        return a

    for d in range(1, k // 2 + 1):
        for low in product(range(p), repeat=d):
            if not any(rem(list(mod), list(low) + [1])):
                return False
    return True


def synth_div(F, P, r):
    n = len(P) - 1
    Q = [None] * n
    acc = P[n]
    for i in range(n - 1, -1, -1):
        Q[i] = acc
        acc = F.add(P[i], F.mul(acc, r))
    return Q, acc


def count_cs(F, s):
    """Projective #C_s(F_q), C_s: e2 = s e1^2, e3 = (2s-1) e1^3, via the S4-quotient u = e4/e1^4."""
    tsm1 = F.sub(F.add(s, s), F.one)
    groups: dict = {}
    for z in F.elements():
        z2 = F.mul(z, z)
        z3 = F.mul(z2, z)
        v = F.sub(F.add(F.sub(F.mul(z3, z), z3), F.mul(s, z2)), F.mul(tsm1, z))
        groups.setdefault(v, []).append(z)
    total = 0
    for v, roots in groups.items():
        poly = [F.neg(v), F.neg(tsm1), s, F.neg(F.one), F.one]
        mults = []
        for r in roots:
            m, P = 0, poly
            while len(P) > 1:
                Q, rem = synth_div(F, P, r)
                if rem != F.zero:
                    break
                m, P = m + 1, Q
            mults.append(m)
        if sum(mults) == 4:
            n = 24
            for m in mults:
                n //= factorial(m)
            total += n
    if F.p == 2:
        total += 1  # e1 = 0 forces x1 = x2 = x3 = x4 in characteristic two
    else:
        total += 6 if F.chi(F.c(-1)) == 1 else 0
    return total


def count_xy_loop(p, s):
    """The P11 prompt's starter count over F_p (odd p), including the e1 = 0 points."""
    sq = [False] * p
    for i in range(1, p):
        sq[i * i % p] = True
    cnt = 6 if p % 4 == 1 else 0
    for x in range(p):
        for y in range(p):
            h = (1 - x - y) % p
            k = (s - x * y - (x + y) * h) % p
            if (x * y * h + (x + y) * k - 2 * s + 1) % p == 0:
                D = (h * h - 4 * k) % p
                cnt += 1 if D == 0 else (2 if sq[D] else 0)
    return cnt


# E_A : w^2 = disc_z(z^4 - z^3 + s z^2 - (2s-1) z + u) = 256u^3 + c2 u^2 + c1 u + c0
GA = {0: [-23, 174, -491, 608, -268, -16], 1: [-6, 150, -484, 412, 16], 2: [165, -240, -128], 3: [256]}
# E_T : Y^2 = (1-X)[1+3X-4s(X+1)^2+4(2s-1)(X+1)^3], low -> high in X, each coefficient a poly in s
FT = [[-3, 4], [-6, 12], [-3, 4], [8, -12], [4, -8]]
# X = 1 + 1/xi turns E_T into eta^2 = h3 xi^3 + h2 xi^2 + h1 xi + h0
HT = {3: [28, -48], 2: [45, -80], 1: [24, -44], 0: [4, -8]}


def spoly(F, coeffs, s):
    return F.poly([F.c(c) for c in coeffs], s)


def ea_coeffs(F, s):
    return [spoly(F, GA[i], s) for i in range(4)]


def ft_coeffs(F, s):
    return [spoly(F, c, s) for c in FT]


def trace_EA_sum(F, s):
    c = ea_coeffs(F, s)
    return -sum(F.chi(F.poly(c, u)) for u in F.elements())


def trace_ET_sum(F, s):
    f = ft_coeffs(F, s)
    return -sum(F.chi(F.poly(f, X)) for X in F.elements()) - F.chi(f[4])


class EC:
    """y^2 = x^3 + a2 x^2 + a4 x + a6 over an odd-characteristic GF."""

    def __init__(self, F, a2, a4, a6):
        self.F, self.a2, self.a4, self.a6 = F, a2, a4, a6

    def rhs(self, x):
        F = self.F
        return F.add(F.mul(F.add(F.mul(F.add(x, self.a2), x), self.a4), x), self.a6)

    def add(self, P, Q):
        F = self.F
        if P is None:
            return Q
        if Q is None:
            return P
        (x1, y1), (x2, y2) = P, Q
        if x1 == x2:
            if F.add(y1, y2) == F.zero:
                return None
            num = F.add(F.add(F.mul(F.c(3), F.mul(x1, x1)), F.mul(F.c(2), F.mul(self.a2, x1))), self.a4)
            lam = F.mul(num, F.inv(F.mul(F.c(2), y1)))
        else:
            lam = F.mul(F.sub(y2, y1), F.inv(F.sub(x2, x1)))
        x3 = F.sub(F.sub(F.sub(F.mul(lam, lam), self.a2), x1), x2)
        return (x3, F.sub(F.mul(lam, F.sub(x1, x3)), y1))

    def neg(self, P):
        return None if P is None else (P[0], self.F.neg(P[1]))

    def mul(self, n, P):
        if n < 0:
            n, P = -n, self.neg(P)
        R = None
        while n:
            if n & 1:
                R = self.add(R, P)
            P = self.add(P, P)
            n >>= 1
        return R

    def random_point(self, rng):
        F = self.F
        while True:
            x = tuple(rng.randrange(F.p) for _ in range(F.k))
            v = self.rhs(x)
            if v != F.zero and F.chi(v) == 1:
                return (x, F.sqrt(v, rng))


def trace_candidates(E, P, q):
    """All a with |a| <= 2 sqrt(q) and (q + 1 - a) P = O, by baby-step giant-step.

    Returns None when P has order below the baby-step range (the caller retries)."""
    B = isqrt(4 * q)
    lo, hi = -B, B
    m = isqrt(hi - lo + 1) + 1
    baby, R = {}, None
    for j in range(m):
        if R in baby:
            return None
        baby[R] = j
        R = E.add(R, P)
    step = E.neg(E.mul(m, P))
    G = E.mul(q + 1 - lo, P)  # G_i = (q + 1 - lo - i m) P;  a = lo + i m + j  iff  G_i = j P
    found, i = set(), 0
    while lo + i * m <= hi:
        j = baby.get(G)
        if j is not None and lo + i * m + j <= hi:
            found.add(lo + i * m + j)
        G = E.add(G, step)
        i += 1
    return found


def inert_traces(F, s, rng, rounds=4):
    c = ea_coeffs(F, s)
    EA = EC(F, c[2], F.mul(F.c(256), c[1]), F.mul(F.c(65536), c[0]))
    h = {i: spoly(F, HT[i], s) for i in HT}
    check(h[3] != F.zero, "E_T transform degenerate")
    ET = EC(F, h[2], F.mul(h[1], h[3]), F.mul(h[0], F.mul(h[3], h[3])))
    out = []
    for E in (EA, ET):
        cand, used, tries = None, 0, 0
        while used < rounds and tries < 6 * rounds:
            tries += 1
            cs = trace_candidates(E, E.random_point(rng), F.q)
            if cs is None:
                continue
            cand = cs if cand is None else cand & cs
            used += 1
        check(cand is not None, "no usable random point")
        out.append(cand)
    return out


# ---------------------------------------------------------------- P11 table
P11_GOOD = [
    ("(3)", 3, None, -8, 8, 12), ("(5)", 5, None, -18, 6, 126), ("(11)", 11, None, -60, 12, 1356),
    ("(13,t-3)", 13, 3, -4, 4, 6), ("(13,t-12)", 13, 12, -4, 0, 18),
    ("(17)", 17, None, -93, -69, 5214), ("(19)", 19, None, -91, 29, 6864), ("(23)", 23, None, 78, 94, 11808),
    ("(29,t-15)", 29, 15, -6, -6, 54), ("(29,t-18)", 29, 18, 3, -9, 54), ("(29,t-25)", 29, 25, -9, -5, 54),
    ("(31)", 31, None, 8, 100, 29484), ("(37)", 37, None, 362, 154, 49830),
    ("(41,t-23)", 41, 23, -9, 7, 30), ("(41,t-25)", 41, 25, -6, 10, 18), ("(41,t-34)", 41, 34, -6, -2, 54),
    ("(43,t-4)", 43, 4, -10, -6, 72), ("(43,t-7)", 43, 7, -4, 4, 36), ("(43,t-32)", 43, 32, -4, -8, 72),
    ("(47)", 47, None, -240, 424, 102792), ("(53)", 53, None, 63, -213, 149454),
    ("(59)", 59, None, -600, 476, 204552), ("(61)", 61, None, 542, 186, 225882),
    ("(67)", 67, None, -190, 482, 299508),
    ("(71,t-33)", 71, 33, -6, -14, 120), ("(71,t-48)", 71, 48, 6, -2, 72), ("(71,t-61)", 71, 61, 15, -5, 72),
    ("(73)", 73, None, -901, 443, 388590), ("(79)", 79, None, 536, -1140, 495924),
    ("(83,t-41)", 83, 41, -12, 0, 96), ("(83,t-47)", 83, 47, -9, 7, 72), ("(83,t-78)", 83, 78, 12, -4, 84),
    ("(89)", 89, None, 210, -258, 705534),
    ("(97,t-5)", 97, 5, 2, 10, 66), ("(97,t-11)", 97, 11, -1, -1, 102), ("(97,t-81)", 97, 81, 8, 0, 90),
]
P11_BAD = {"(2)": (8, 13, "(1+T)(1+T+8T^2)^3"), "(7,t)": (7, 57, "1-T"), "(13,t-11)": (13, 42, "(1-T)(1+T)^3")}


def parse_factor(s):
    """'(1+8T+27T^2)(1-8T+27T^2)^3' -> coefficient list (ascending in T)."""
    s = s.replace(" ", "")
    groups = re.findall(r"\(([^()]*)\)(?:\^(\d+))?", s) or [(s, "")]
    total = [1]
    for body, exp in groups:
        coeffs = [0, 0, 0]
        for sign, num, var, pw in re.findall(r"([+-]?)(\d*)(T?)(?:\^(\d+))?", body):
            if not (num or var):
                continue
            val = int(num) if num else 1
            val = -val if sign == "-" else val
            deg = (int(pw) if pw else 1) if var else 0
            coeffs[deg] += val
        for _ in range(int(exp) if exp else 1):
            total = polymul(total, coeffs)
    while len(total) > 1 and total[-1] == 0:
        total.pop()
    return total


def polymul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def p11_parse_table():
    text = response_text("P11")
    rows = {}
    pat = re.compile(r"^\| \\\(\((.*?)\)\\\) \| (\d+) \| (good|bad) \| (.*?) \| (.*?) \| (\d+) \| \\\((.*?)\\\) \|$")
    for line in text.splitlines():
        m = pat.match(line)
        if m:
            lab = "(" + m.group(1).replace(" ", "") + ")"
            num = lambda z: None if "—" in z else int(z.replace("\\(", "").replace("\\)", ""))
            rows[lab] = (int(m.group(2)), m.group(3), num(m.group(4)), num(m.group(5)), int(m.group(6)), m.group(7))
    return rows


def check_p11_row_claims(rows, good=P11_GOOD):
    check(len(rows) == 39, f"P11 table has {len(rows)} rows")
    for lab, p, a, aA, aT, cnt in good:
        q = p if a is not None else p ** 3
        check(lab in rows, f"row {lab} missing")
        rq, status, raA, raT, rcnt, fac = rows[lab]
        check((rq, status, raA, raT, rcnt) == (q, "good", aA, aT, cnt), f"{lab} transcription")
        check(cnt == q + 1 - aA - 3 * aT, f"{lab} count != q+1-aA-3aT")
        expect = polymul([1, -aA, q], polymul([1, -aT, q], polymul([1, -aT, q], [1, -aT, q])))
        check(parse_factor(fac) == expect, f"{lab} displayed factor")
        check(aA * aA <= 4 * q and aT * aT <= 4 * q, f"{lab} Hasse")
    for lab, (q, cnt, fac) in P11_BAD.items():
        rq, status, raA, raT, rcnt, rfac = rows[lab]
        check((rq, status, rcnt) == (q, "bad", cnt) and parse_factor(rfac) == parse_factor(fac), f"{lab} bad row")


# ---------------------------------------------------------------- stages: custody
def stage_sha():
    out = {"responses": {}, "prompts": {}, "modules": {}, "archive": {}}
    for key, (size, digest) in RESPONSES.items():
        raw = resp_path(key).read_bytes()
        check(len(raw) == size and sha_bytes(raw) == digest, f"{key} response custody")
        check(TAR_SHA.encode() in raw, f"{key} does not cite the TAR digest")
        out["responses"][key] = digest
    for key, (_, size, digest) in PROMPTS.items():
        raw = prompt_path(key).read_bytes()
        check(len(raw) == size and sha_bytes(raw) == digest, f"{key} prompt custody")
        out["prompts"][key] = digest
    for key, (rel, size, digest) in MODULES.items():
        raw = (ROOT / rel).read_bytes()
        check(len(raw) == size and sha_bytes(raw) == digest, f"{key} module custody")
        out["modules"][key] = digest
    for name, (lines, _, digest) in ARCHIVE3.items():
        raw = (STATEMENTS / f"{name}.lean").read_bytes()
        check(sha_bytes(raw) == digest and len(raw.decode().splitlines()) == lines, f"{name} custody")
        out["archive"][name] = digest
    with tempfile.TemporaryDirectory() as td:  # mutation control: one flipped bit must be detected
        mutated = bytearray(resp_path("P11").read_bytes())
        mutated[100] ^= 1
        (Path(td) / "copy.md").write_bytes(bytes(mutated))
        check(sha_bytes((Path(td) / "copy.md").read_bytes()) != RESPONSES["P11"][1], "bit flip undetected")
    out["mutation_bitflip_detected"] = True
    return out


# ---------------------------------------------------------------- stages: P11
def stage_p11_sym():
    import sympy as sp
    s, u, z, X, R, t = sp.symbols("s u z X R t")
    out = {}
    quart = z**4 - z**3 + s * z**2 - (2 * s - 1) * z + u
    gA = sp.expand(sp.discriminant(quart, z))
    claimed = sum(sum(c * s**j for j, c in enumerate(GA[i])) * u**i for i in GA)
    check(sp.expand(gA - claimed) == 0, "E_A cubic != disc_z")
    fT = sp.expand((1 - X) * (1 + 3 * X - 4 * s * (X + 1)**2 + 4 * (2 * s - 1) * (X + 1)**3))
    check(sp.expand(fT - sum(sum(c * s**j for j, c in enumerate(FT[i])) * X**i for i in range(5))) == 0, "E_T coeffs")
    U, V = 12 * s - 7, 32 * s**3 + 207 * s**2 - 270 * s + 81
    check(sp.expand(sp.discriminant(gA, u) + 16 * U**2 * V**3) == 0, "disc(E_A) != -16 U^2 V^3")
    check(sp.expand(sp.discriminant(fT, X) + 256 * U**2 * V) == 0, "disc(E_T) != -256 U^2 V")
    xi = sp.symbols("xi")
    G = sp.expand(xi**3 * (1 + 3 * X - 4 * s * (X + 1)**2 + 4 * (2 * s - 1) * (X + 1)**3).subs(X, 1 + 1 / xi))
    check(all(sp.expand(-G.coeff(xi, i) - sum(c * s**j for j, c in enumerate(HT[i]))) == 0 for i in range(4)),
          "E_T Weierstrass transform")
    # E_T quotient: with h = c + d = 1, cd = m forced by the cubic, Y = (X-1)(c-d)
    m = ((2 * s - 1) * (X + 1)**3 - s * (X + 1)**2 + X) / (X - 1)
    check(sp.simplify((X - 1)**2 * (1 - 4 * m) - fT) == 0, "E_T substitution identity")
    a, c, d, x2 = sp.symbols("a c d x2")
    x1 = a - x2
    bb = x1 * x2
    e1_, e2_ = x1 + x2 + c + d, x1 * x2 + (x1 + x2) * (c + d) + c * d
    e3_ = x1 * x2 * (c + d) + (x1 + x2) * c * d
    check(sp.expand(e2_ - s * e1_**2 - (bb + a * (c + d) + c * d - s * (a + c + d)**2)) == 0
          and sp.expand(e3_ - (2 * s - 1) * e1_**3 - (bb * (c + d) + a * c * d - (2 * s - 1) * (a + c + d)**3)) == 0,
          "transposition quotient equations")
    # C_s lies on X_7 exactly when 7s^3 - 7s^2 + 1 = 0
    E1, E4 = sp.symbols("E1 E4")
    ee = {1: E1, 2: s * E1**2, 3: (2 * s - 1) * E1**3, 4: E4}
    pw = {}
    for k in range(1, 8):
        val = (-1)**(k - 1) * k * ee.get(k, 0)
        for i in range(1, k):
            val += (-1)**(i - 1) * ee.get(i, 0) * pw[k - i]
        pw[k] = sp.expand(val)
    mpoly = 7 * s**3 - 7 * s**2 + 1
    p7 = sp.Poly(pw[7], E1, E4)
    check(all(sp.rem(cf, mpoly, s) == 0 for cf in p7.coeffs()), "C_s not on X_7")
    g7 = sp.gcd_list(list(p7.coeffs()))
    check(sp.Poly(g7, s).monic() == sp.Poly(mpoly, s).monic(), "7s^3-7s^2+1 is exactly the containment condition")
    out["C_s_on_X7"] = True
    # moduli invariant
    res = sp.Poly(sp.resultant(mpoly, R * (8 * s - 3)**3 + 9 * (12 * s - 7)**2, s), R)
    claimed_R = sp.Poly(7645373 * R**3 - 36518013 * R**2 - 58826817 * R - 862407, R)
    check(sp.Poly(-res.as_expr(), R) == claimed_R or res == claimed_R, "R minimal polynomial")
    check(sp.Poly(claimed_R, R).is_irreducible, "R polynomial reducible")
    fr = lambda x: Fraction(x)
    m_at = lambda v: 7 * v**3 - 7 * v**2 + 1
    r_at = lambda v: 7645373 * v**3 - 36518013 * v**2 - 58826817 * v - 862407
    Rfun = lambda v: -9 * (12 * v - 7)**2 / (8 * v - 3)**3
    labels = {"M_minus": ((fr("-0.328"), fr("-0.327")), (fr("6.051"), Fraction(1513, 250))),
              "M_middle": ((fr("0.591"), Fraction(74, 125)), (Fraction(-3, 200), Fraction(-7, 500))),
              "M_high": ((Fraction(92, 125), fr("0.737")), (Fraction(-63, 50), fr("-1.259")))}
    roots = {}
    for lab, ((s0, s1), (r0, r1)) in labels.items():
        check(m_at(s0) * m_at(s1) < 0 and r_at(r0) * r_at(r1) < 0, f"{lab} isolating intervals")
        lo, hi = s0, s1
        for _ in range(80):
            mid = (lo + hi) / 2
            lo, hi = (lo, mid) if m_at(lo) * m_at(mid) <= 0 else (mid, hi)
        check(r0 < Rfun(lo) < r1 and r0 < Rfun(hi) < r1, f"{lab} R value outside interval")
        roots[lab] = float(lo)
    check(r_at(Fraction(-9, 5)) != 0 and Rfun(Fraction(1)) == Fraction(-9, 5), "Bring exclusion")
    # canonical quadric: determinant, eigenvalues, signature
    Q = sp.Matrix(4, 4, lambda i, j: -s if i == j else (1 - 2 * s) / 2)
    check(sp.simplify(Q.det() - (8 * s - 3) / 16) == 0, "det Q")
    ev = Q.eigenvals()
    check(ev.get(sp.Rational(-1, 2)) == 3 and any(sp.simplify(k - (3 - 8 * s) / 2) == 0 for k in ev), "eigenvalues")
    sig = {lab: (3 - 8 * v) / 2 > 0 for lab, v in roots.items()}
    check(sig == {"M_minus": True, "M_middle": False, "M_high": False}, "signatures")
    # O_K = Z[t], Galois action, prime ideals, norms
    mt = t**3 - 7 * t + 7
    check(sp.discriminant(mt, t) == 49, "disc 49")
    tau = 14 - 5 * t - 3 * t**2
    check(sp.rem(sp.expand(mt.subs(t, tau)), mt, t) == 0, "tau is an automorphism")
    tau3 = sp.rem(sp.expand(tau.subs(t, sp.rem(sp.expand(tau.subs(t, tau)), mt, t))), mt, t)
    check(sp.expand(tau3 - t) == 0, "tau has order 3")
    tn = {lab: 1 / v for lab, v in roots.items()}
    tv = lambda v: 14 - 5 * v - 3 * v * v
    check(abs(tv(tn["M_minus"]) - tn["M_high"]) < 1e-9 and abs(tv(tn["M_high"]) - tn["M_middle"]) < 1e-9,
          "tau: minus -> high -> middle")
    cycles = {13: (3, 11, 12), 29: (15, 18, 25), 41: (23, 34, 25), 43: (4, 32, 7), 71: (33, 61, 48),
              83: (41, 78, 47), 97: (5, 11, 81)}
    f_counts = {1: 0, 3: 0}
    split = []
    for p in sp.primerange(2, 101):
        rts = [r for r in range(p) if (r**3 - 7 * r + 7) % p == 0]
        if p == 7:
            check(rts == [0], "7 ramified")
            f_counts[1] += 1
        elif rts:
            check(len(rts) == 3 and p % 7 in (1, 6), f"split {p}")
            f_counts[1] += 3
            split.append(p)
            a0, a1, a2 = cycles[p]
            check(sorted(cycles[p]) == rts and (14 - 5 * a0 - 3 * a0 * a0) % p == a1
                  and (14 - 5 * a1 - 3 * a1 * a1) % p == a2, f"cycle {p}")
        else:
            check(p % 7 not in (1, 6), f"inert {p}")
            f_counts[3] += 1
    check(f_counts == {1: 22, 3: 17} and len(split) == 7, "residue-degree census 22 + 17 = 39")

    def norm(coeffs):  # N_{K/Q}(c0 + c1 t + c2 t^2) as det of multiplication
        M = sp.zeros(3, 3)
        for j in range(3):
            prod_ = sp.rem(sp.expand(sum(cf * t**i for i, cf in enumerate(coeffs)) * t**j), mt, t)
            for i in range(3):
                M[i, j] = sp.Poly(prod_, t).coeff_monomial(t**i)
        return M.det()

    nU_num, nt = norm([12, -7, 0]), norm([0, 1, 0])
    nV_num = norm([535, -774, 270])
    check(nU_num == 13 and nt == -7, "N(12-7t) = 13, N(t) = -7")
    out["N(U)"] = str(sp.Rational(nU_num, nt))
    out["N(V)"] = str(sp.Rational(-nV_num, nt**3))
    out["N(270t^2-774t+535)"] = int(nV_num)
    check(abs(nV_num) == 181 * 883, "numerator norm of V")
    for p, a in ((181, 6), (883, 372)):
        sv = pow(a, -1, p)
        check((a**3 - 7 * a + 7) % p == 0 and (32 * sv**3 + 207 * sv**2 - 270 * sv + 81) % p == 0
              and (12 * sv - 7) % p != 0, f"V vanishes at ({p},t-{a})")
    sv = pow(134, -1, 197)
    check((134**3 - 7 * 134 + 7) % 197 == 0 and (8 * sv - 3) % 197 == 0
          and (12 * sv - 7) % 197 and (32 * sv**3 + 207 * sv**2 - 270 * sv + 81) % 197, "(197,t-134)")
    out.update({"R_poly": "7645373R^3-36518013R^2-58826817R-862407", "f1_f3": [22, 17],
                "seeds_s": roots, "disc_EA": "-16U^2V^3", "disc_ET": "-256U^2V"})
    return out


def stage_p11_split():
    rows = p11_parse_table()
    check_p11_row_claims(rows)
    out = {}
    for lab, p, a, aA, aT, cnt in P11_GOOD:
        if a is None:
            continue
        F = GF(p, [0, 1])
        s = F.c(pow(a, -1, p))
        got = (trace_EA_sum(F, s), trace_ET_sum(F, s), count_xy_loop(p, s[0]), count_cs(F, s))
        check(got == (aA, aT, cnt, cnt), f"{lab}: computed {got}")
        out[lab] = list(got[:3])
    check(len(out) == 20, "20 good split rows")
    check(pow(25, -1, 29) == 7, "control row (29,t-25) has s = 7")
    out["control_29_s7"] = "(1+9T+29T^2)(1+5T+29T^2)^3"
    for sv, cnt in ((7, 72), (28, 120), (37, 72)):
        check(count_xy_loop(71, sv) == cnt, "prompt starter counts at 71")
    return out


def stage_p11_inert():
    rng = random.Random(20261211)
    out = {}
    for lab, p, a, aA, aT, cnt in P11_GOOD:
        if a is not None:
            continue
        mod = [7, -7, 0, 1]
        check(all((r**3 - 7 * r + 7) % p for r in range(p)), f"{lab} not inert")
        F = GF(p, mod)
        s = F.inv((0, 1, 0))
        check(s == F.sub(F.one, F.mul(F.inv(F.c(7)), F.mul((0, 1, 0), (0, 1, 0)))), "s = 1 - a^2/7")
        cA, cT = inert_traces(F, s, rng)
        rec = {"bsgs_aA": sorted(cA), "bsgs_aT": sorted(cT)}
        check(aA in cA and aT in cT, f"{lab}: claimed traces fail the order test")
        if F.q <= 1331:  # direct character sums resolve any BSGS ambiguity (it occurs at q = 27)
            dA, dT = trace_EA_sum(F, s), trace_ET_sum(F, s)
            check((dA, dT) == (aA, aT), f"{lab}: direct traces {(dA, dT)}")
            rec["direct"] = [dA, dT]
        else:
            check(cA == {aA} and cT == {aT}, f"{lab}: traces not unique {cA} {cT}")
        if F.q <= 4913:
            n = count_cs(F, s)
            check(n == cnt, f"{lab}: direct curve count {n}")
            rec["count"] = n
        out[lab] = rec
    check(len(out) == 16, "16 good inert rows")
    return out


def newton_lpoly(q, counts):
    s = [q**j + 1 - n for j, n in enumerate(counts, 1)]
    c = [1]
    for k in range(1, 5):
        acc = -sum(c[k - i] * s[i - 1] for i in range(1, k + 1))
        check(acc % k == 0, "Newton division")
        c.append(acc // k)
    full = c + [0] * 4
    for i in range(5, 9):
        full[i] = q**(i - 4) * c[8 - i]
    return s, full


def stage_p11_deg4(counts=(6, 210, 2382, 29514), claimed=(1, -8, 52, -184, 758, -2392, 8788, -17576, 28561)):
    fields = {1: [0, 1], 2: [-2, 0, 1], 3: [1, 0, 4, 1], 4: [1, 0, 0, 1, 1]}
    got = []
    for j, mod in fields.items():
        check(j == 1 or irreducible_by_trial(13, mod), f"F_13^{j} modulus reducible")
        F = GF(13, mod)
        got.append(count_cs(F, F.c(9)))
    check(got[0] == count_xy_loop(13, 9), "two methods disagree over F_13")
    check(tuple(got) == tuple(counts), f"counts {got}")
    s, L = newton_lpoly(13, got)
    check(s == [8, -40, -184, -952], f"power sums {s}")
    expect = polymul([1, 4, 13], polymul([1, -4, 13], polymul([1, -4, 13], [1, -4, 13])))
    check(L == expect == list(claimed), f"L-polynomial {L}")
    return {"counts": got, "power_sums": s, "L": L}


class KQ:
    """Q[t]/(t^3 - 7t + 7) with Fraction coefficients."""

    @staticmethod
    def mul(x, y):
        c = [Fraction(0)] * 5
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                c[i + j] += a * b
        c[2] += 7 * c[4]
        c[1] -= 7 * c[4]
        c[1] += 7 * c[3]
        c[0] -= 7 * c[3]
        return (c[0], c[1], c[2])

    @staticmethod
    def add(*xs):
        return tuple(sum(v[i] for v in xs) for i in range(3))

    @staticmethod
    def sc(k, x):
        return tuple(Fraction(k) * v for v in x)


def v7(fr: Fraction):
    if fr == 0:
        return None
    n, d, v = fr.numerator, fr.denominator, 0
    while n % 7 == 0:
        n //= 7
        v += 1
    while d % 7 == 0:
        d //= 7
        v -= 1
    return v


def vP(x):
    return min(3 * v7(a) + i for i, a in enumerate(x) if a != 0)


def weierstrass_invariants(a2, a4, a6):
    M, A = KQ.mul, KQ.add
    b2, b4, b6 = KQ.sc(4, a2), KQ.sc(2, a4), KQ.sc(4, a6)
    b8 = A(KQ.sc(4, M(a2, a6)), KQ.sc(-1, M(a4, a4)))
    c4 = A(M(b2, b2), KQ.sc(-24, b4))
    c6 = A(KQ.sc(-1, M(b2, M(b2, b2))), KQ.sc(36, M(b2, b4)), KQ.sc(-216, b6))
    disc = A(KQ.sc(-1, M(M(b2, b2), b8)), KQ.sc(-8, M(b4, M(b4, b4))), KQ.sc(-27, M(b6, b6)),
             KQ.sc(9, M(b2, M(b4, b6))))
    return c4, c6, disc


def proj_points(F):
    for x, y in product(F.elements(), repeat=2):
        yield (F.one, x, y)
    for y in F.elements():
        yield (F.zero, F.one, y)
    yield (F.zero, F.zero, F.one)


def bad_2():
    mods = {8: [1, 1, 0, 1], 64: [1, 1, 0, 0, 0, 0, 1], 512: [1, 0, 0, 0, 1, 0, 0, 0, 0, 1]}
    counts = {}
    for q, mod in mods.items():
        check(irreducible_by_trial(2, mod), f"F_{q} modulus reducible")
        F = GF(2, mod)
        alpha = next(x for x in F.elements() if F.add(F.add(F.pow(x, 3), x), F.one) == F.zero)
        s = F.add(F.one, F.mul(alpha, alpha))
        if q == 8:
            check(F.mul(s, alpha) == F.one, "s = 1 + alpha^2 = 1/alpha")
            e1zero = 0
            for x0, x1, x2 in proj_points(F):
                pt = (x0, x1, x2, F.add(F.add(x0, x1), x2))
                e2 = e3 = F.zero
                for i, j in combinations(range(4), 2):
                    e2 = F.add(e2, F.mul(pt[i], pt[j]))
                for i, j, k in combinations(range(4), 3):
                    e3 = F.add(e3, F.mul(F.mul(pt[i], pt[j]), pt[k]))
                e1zero += (e2 == F.zero and e3 == F.zero)
            check(e1zero == 1, "char-2 e1 = 0 locus is the single point [1:1:1:1]")
        counts[q] = count_cs(F, s)
        if q in (8, 64):
            tsm1, cub = F.sub(F.add(s, s), F.one), 0
            for a_, c_, d_ in proj_points(F):
                e1 = F.add(F.add(a_, c_), d_)
                cd, h = F.mul(c_, d_), F.add(c_, d_)
                b_ = F.sub(F.sub(F.mul(s, F.mul(e1, e1)), F.mul(a_, h)), cd)
                val = F.sub(F.add(F.mul(b_, h), F.mul(a_, cd)), F.mul(tsm1, F.mul(e1, F.mul(e1, e1))))
                cub += val == F.zero
            counts[f"ET_cubic_{q}"] = cub
    check(counts[8] == 13 and counts[64] == 109 and counts[512] == 445, f"(2) counts {counts}")
    check(counts["ET_cubic_8"] == 10 and counts["ET_cubic_64"] == 80, "(2) E_T plane cubic counts 10 / 80")
    return counts


def bad_13(et_split_claim=False):
    p, s = 13, 6
    check(pow(11, -1, p) == s and (12 * s - 7) % p == 0 and (32 * s**3 + 207 * s**2 - 270 * s + 81) % p, "U = 0 != V")
    gA = [sum(c * s**j for j, c in enumerate(GA[i])) % p for i in range(4)]
    check(gA == [x % p for x in polymul([0, -4], polymul([-4, 1], [-4, 1]))], "E_A mod 13 = -4u(u-4)^2")
    fT = [sum(c * s**j for j, c in enumerate(FT[i])) % p for i in range(5)]
    check(fT == [x % p for x in polymul([-5], polymul([-1, 1], polymul([-1, 1], [1, -6, 1])))],
          "E_T mod 13 = -5(X-1)^2(X^2-6X+1)")
    sq = {i * i % p for i in range(1, p)}
    ea_split = (-4 * 4) % p in sq
    et_split = (-5 * (1 - 6 + 1)) % p in sq
    check(ea_split and et_split == et_split_claim, "(13,t-11): E_A split I2, E_T nonsplit I2")
    check(count_xy_loop(p, s) == 42, "(13,t-11) special-fibre count 42")
    return {"count": 42, "E_A": "split I2", "E_T": "nonsplit I2", "P(T)": "(1-T)(1+T)^3"}


def bad_7(ea_split_claim=True):
    tinv = (Fraction(1), Fraction(0), Fraction(-1, 7))
    check(KQ.mul(tinv, (0, 1, 0)) == (1, 0, 0), "t^-1 = (7 - t^2)/7")

    def spow(coeffs):
        acc, pw = (Fraction(0),) * 3, (Fraction(1), Fraction(0), Fraction(0))
        for cf in coeffs:
            acc = KQ.add(acc, KQ.sc(cf, pw))
            pw = KQ.mul(pw, tinv)
        return acc

    c = [spow(GA[i]) for i in range(4)]
    invA = weierstrass_invariants(c[2], KQ.sc(256, c[1]), KQ.sc(65536, c[0]))
    vA = tuple(vP(x) for x in invA)
    h = {i: spow(HT[i]) for i in HT}
    invT = weierstrass_invariants(h[2], KQ.mul(h[1], h[3]), KQ.mul(h[0], KQ.mul(h[3], h[3])))
    vT = tuple(vP(x) for x in invT)
    check(vA == (-4, -6, -11), f"E_A valuations {vA}")
    kT = (vT[0] - 2) // 4
    check(vT == (2 + 4 * kT, 3 + 6 * kT, 7 + 12 * kT), f"E_T valuations {vT} not of type I1*")
    t6 = (Fraction(1), Fraction(0), Fraction(0))
    for _ in range(6):
        t6 = KQ.mul(t6, (0, 1, 0))
    c6s = KQ.mul(t6, invA[1])
    check(vP(c6s) == 0, "scaled c6 is a unit")
    res = int((-c6s[0]).numerator * pow((-c6s[0]).denominator, -1, 7) % 7)
    check((res in {1, 2, 4}) == ea_split_claim, "(7,t): E_A split multiplicative")
    return {"E_A_vals": vA, "E_T_vals": vT, "minus_c6_residue": res, "P(T)": "1-T"}


def stage_p11_bad():
    return {"(2)": bad_2(), "(13,t-11)": bad_13(), "(7,t)": bad_7()}


# ---------------------------------------------------------------- P09 lattice
FAMS = {"A": ((0, 1), (2, 3)), "B": ((0, 2), (1, 3)), "C": ((0, 3), (1, 2))}
LINES = [(f, a, b) for f in "ABC" for a in range(7) for b in range(7)]
IDX = {L: i for i, L in enumerate(LINES)}
PERMS4 = []
for _perm in permutations(range(4)):
    _inv = sum(1 for i in range(4) for j in range(i + 1, 4) if _perm[i] > _perm[j])
    PERMS4.append((_perm, -1 if _inv % 2 else 1))


def line_rows(L):
    fam, a, b = L
    (i, j), (k, l) = FAMS[fam]
    r1, r2 = [None] * 4, [None] * 4
    r1[i], r1[j] = 0, a % 7
    r2[k], r2[l] = 0, b % 7
    return r1, r2


def det_is_zero(rows):
    counts = [0] * 7
    for perm, sg in PERMS4:
        e = 0
        for r, c in enumerate(perm):
            x = rows[r][c]
            if x is None:
                break
            e += x
        else:
            counts[e % 7] += sg
    return len(set(counts)) == 1


def meets_geometric(L, M):
    return det_is_zero(list(line_rows(L)) + list(line_rows(M)))


def meets_rule(L, M, rule_ab=lambda a, b, c, d: (a + d - b - c) % 7 == 0):
    (f, a, b), (g, c, d) = sorted([L, M])
    if f == g:
        return a == c or b == d
    if (f, g) == ("A", "B"):
        return rule_ab(a, b, c, d)
    if (f, g) == ("A", "C"):
        return (a + b + d - c) % 7 == 0
    return (a + b - c - d) % 7 == 0


def gram(rule=None):
    n = len(LINES)
    G = [[0] * n for _ in range(n)]
    for i in range(n):
        G[i][i] = -5
        for j in range(i + 1, n):
            m = meets_geometric(LINES[i], LINES[j]) if rule is None else meets_rule(LINES[i], LINES[j], rule)
            G[i][j] = G[j][i] = 1 if m else 0
    return G


def rank_mod(M, P, track=False):
    A = [[x % P for x in row] for row in M]
    ids = list(range(len(A)))
    n, m, r = len(A), len(A[0]), 0
    for c in range(m):
        pr = next((i for i in range(r, n) if A[i][c]), None)
        if pr is None:
            continue
        A[r], A[pr] = A[pr], A[r]
        ids[r], ids[pr] = ids[pr], ids[r]
        inv = pow(A[r][c], P - 2, P)
        rowr = [(x * inv) % P for x in A[r]]
        A[r] = rowr
        for i in range(r + 1, n):
            f = A[i][c]
            if f:
                A[i] = [(x - f * y) % P for x, y in zip(A[i], rowr)]
        r += 1
        if r == n:
            break
    return (r, sorted(ids[:r])) if track else r


def bareiss_det(M):
    A = [row[:] for row in M]
    n, sign, prev = len(A), 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if A[i][k]), None)
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        akk, rowk = A[k][k], A[k]
        for i in range(k + 1, n):
            rowi, aik = A[i], A[i][k]
            for j in range(k + 1, n):
                rowi[j] = (rowi[j] * akk - aik * rowk[j]) // prev
        prev = akk
    return sign * A[n - 1][n - 1]


def local_snf_counts(M, p, K):
    mod = p**K
    A = [[x % mod for x in row] for row in M]
    n, m = len(A), len(A[0])
    counts, r, level = {}, 0, 0
    while r < min(n, m) and level < K:
        pl = p**level
        found = None
        for i in range(r, n):
            row = A[i]
            for j in range(r, m):
                x = row[j]
                if x and (x // pl) % p:
                    found = (i, j)
                    break
            if found:
                break
        if found is None:
            if all(A[i][j] == 0 for i in range(r, n) for j in range(r, m)):
                break
            level += 1
            continue
        i, j = found
        A[r], A[i] = A[i], A[r]
        if j != r:
            for row in A:
                row[r], row[j] = row[j], row[r]
        modl = p**(K - level)
        inv = pow((A[r][r] // pl) % modl, -1, modl)
        rowr = A[r]
        for i2 in range(r + 1, n):
            x = A[i2][r]
            if x:
                f = ((x // pl) * inv) % modl
                rowi = A[i2]
                for j2 in range(r, m):
                    if rowr[j2]:
                        rowi[j2] = (rowi[j2] - f * rowr[j2]) % mod
        counts[level] = counts.get(level, 0) + 1
        r += 1
    return counts, r


def plane_vectors():
    planes = []
    for fam in "ABC":
        for which in (1, 2):
            for v in range(7):
                planes.append([1 if (L[0] == fam and L[which] == v) else 0 for L in LINES])
    return planes


def diag_vector(fam, sign, t):
    return [1 if (L[0] == fam and (L[1] + sign * L[2]) % 7 == t) else 0 for L in LINES]


def matvec(G, v):
    return [sum(g * x for g, x in zip(row, v) if x) for row in G]


def stage_p09_lattice():
    out = {}
    G = gram()
    G_rule = gram(rule=lambda a, b, c, d: (a + d - b - c) % 7 == 0)
    check(G == G_rule, "P09 incidence rules disagree with exact Z[zeta7] geometry")
    check(all(sum(1 for x in row if x == 1) == 26 for row in G), "each line meets 26 others")
    CACHE["G"] = G
    P = 2147483647
    r, S = rank_mod(G, P, track=True)
    check(r == 91, f"rank mod P = {r}")
    planes = plane_vectors()
    rowsum = matvec(G, planes[0])
    check(all(x == 1 for x in rowsum), "plane section has degree 1 on every line")
    cons = []
    for pl in planes[1:]:
        check(matvec(G, pl) == rowsum, "plane sections numerically equal")
        cons.append([x - y for x, y in zip(pl, planes[0])])
    aligned = {}
    for (f1, s1), (f2, s2) in ((("A", -1), ("B", -1)), (("A", 1), ("C", -1)), (("B", 1), ("C", 1))):
        ok = True
        for t in range(7):
            w = [x + y for x, y in zip(diag_vector(f1, s1, t), diag_vector(f2, s2, t))]
            if matvec(G, w) != [2 * x for x in rowsum]:
                ok = False
            cons.append([x - 2 * y for x, y in zip(w, planes[0])])
        aligned[f"{f1}{'+' if s1 > 0 else '-'}+{f2}{'+' if s2 > 0 else '-'}"] = ok
    check(all(aligned.values()), f"diagonal identities {aligned}")
    kr = rank_mod(cons, P)
    check(kr == 56, f"kernel certificate rank {kr}")
    for w in cons:
        check(not any(matvec(G, w)), "constraint not in kernel")
    out["rank_Q"] = 91
    out["kernel_certificate"] = "41 plane-difference + 21 diagonal relations, rank 56"
    GS = [[G[i][j] for j in S] for i in S]
    det = bareiss_det(GS)
    check(abs(det) == 7**48, f"det G_S = {det}")
    counts, rr = local_snf_counts(G, 7, 3)
    check(counts == {0: 48, 1: 38, 2: 5} and rr == 91, f"7-local SNF {counts}")
    out["SNF"] = "1^48 + 7^38 + 49^5 + 0^56"
    out["det_basis_minor"] = "7^48"
    # D^2 = (4d^2 - E + U/7)/7 as an exact identity of quadratic forms on Z^147
    n = len(LINES)
    nz = [[j for j in range(n) if G[i][j]] for i in range(n)]
    G2 = [[0] * n for _ in range(n)]
    for i in range(n):
        acc = G2[i]
        for k in nz[i]:
            gik = G[i][k]
            rowk = G[k]
            for j in nz[k]:
                acc[j] += gik * rowk[j]
    vs = []
    for fam, sg in (("A", -1), ("A", 1), ("B", 1)):
        for t in range(7):
            gv = matvec(G, diag_vector(fam, sg, t))
            vs.append([x - 1 for x in gv])
    for i in range(n):
        for j in range(n):
            W = sum(v[i] * v[j] for v in vs)
            check(49 * G[i][j] == 28 - 7 * G2[i][j] + W, "D^2 intersection-array identity")
    out["D2_identity"] = "49 G = 28 J - 7 G^2 + W"
    return out


def census_k4():
    G = CACHE.get("G") or gram()
    n = len(LINES)
    N = [sum(1 << j for j in range(n) if G[i][j] == 1) for i in range(n)]
    tri = {}
    for (f, a, b) in [L for L in LINES if L[0] == "A"]:
        for d in range(7):
            c = (a + d - b) % 7  # a + d = b + c
            fC = ((c + d - a - b) * 4) % 7  # 2f = c + d - a - b
            eC = (a + b + fC) % 7
            T = (IDX[("A", a, b)], IDX[("B", c, d)], IDX[("C", eC, fC)])
            check(all(G[x][y] == 1 for x, y in combinations(T, 2)), "triangle pairwise meeting")
            plane = [mono(0), mono(a), mono(c), mono(b + c)]  # (x0 + z^a x1) + z^c (x2 + z^b x3) contains A_ab, B_cd
            for L3 in (("B", c, d), ("C", eC, fC)):
                for P in line_points_cyc(L3):
                    acc = [0] * 7
                    for co, xi in zip(plane, P):
                        acc = [u + v for u, v in zip(acc, cyc_mul(co, xi))]
                    check(cyc_is_zero(acc), "triangle not coplanar")
            for x, y in combinations(T, 2):
                tri[(min(x, y), max(x, y))] = T
    check(len(set(tri.values())) == 343, "343 triangles")
    raw = post = 0
    by_e = {}
    L0 = 0
    for a_ in range(1, n):
        N0a = N[L0] & N[a_]
        for b_ in range(a_ + 1, n):
            N0b, Nab = N[L0] & N[b_], N[a_] & N[b_]
            X3 = N0a & N[b_]
            mask_ab = (1 << L0) | (1 << a_) | (1 << b_)
            for c_ in range(b_ + 1, n):
                Nc = N[c_]
                bad = (X3 | (N0a & Nc) | (N0b & Nc) | (Nab & Nc)) & ~(mask_ab | (1 << c_))
                if bad:
                    continue
                raw += 1
                R = (L0, a_, b_, c_)
                e = sum(1 for x, y in combinations(R, 2) if G[x][y] == 1)
                ok = True
                for x, y in combinations(R, 2):
                    T = tri.get((x, y))
                    if T is not None and G[x][y] == 1:
                        RT = sum(G[l][m] for l in R for m in T)
                        if 4 + RT < 0:
                            ok = False
                            break
                if ok:
                    post += 1
                    by_e[e] = by_e.get(e, 0) + 1
    tot = lambda v: n * v // 4
    check(all((n * v) % 4 == 0 for v in [raw, post] + list(by_e.values())), "orbit-weight divisibility")
    return {"raw": tot(raw), "post_quartic": tot(post), "by_e": {e: tot(v) for e, v in sorted(by_e.items())}}


def check_census_k4(res, claimed=(1347402, 371910, {0: 200802, 3: 123480, 4: 47628})):
    check(res["raw"] == claimed[0], f"raw {res['raw']}")
    check(res["post_quartic"] == claimed[1], f"post {res['post_quartic']}")
    check(res["by_e"] == claimed[2], f"by e {res['by_e']}")


def stage_p09_census4():
    res = census_k4()
    CACHE["census4"] = res
    check_census_k4(res)
    return {"d10_k4": res}


def cubic_types(d, pmax):
    out = {}
    for a in range(0, d + 1):
        for bs in product(range(a + 1), repeat=6):
            if list(bs) != sorted(bs, reverse=True) or a < bs[0] + bs[1] + bs[2]:
                continue
            if 3 * a - sum(bs) != d:
                continue
            twop = a * a - sum(b * b for b in bs) + 2 - d
            if twop % 2 == 0 and 0 <= twop // 2 <= pmax:
                out.setdefault(twop // 2, []).append((a,) + bs)
    return [len(out.get(p, [])) for p in range(pmax + 1)], out


def check_cubic_types(n9=(1, 1, 1, 2, 2, 1, 3, 1, 1, 1, 1), n10=(1, 0, 2, 2, 2, 1, 3, 2, 2, 1, 2, 1, 1)):
    c9, t9 = cubic_types(9, 10)
    c10, t10 = cubic_types(10, 12)
    check(tuple(c9) == tuple(n9) and tuple(c10) == tuple(n10), f"N9 {c9} N10 {c10}")
    for (d, p, typ) in ((9, 0, (4, 3, 0, 0, 0, 0, 0)), (9, 10, (9, 3, 3, 3, 3, 3, 3)),
                        (10, 0, (5, 4, 1, 0, 0, 0, 0)), (10, 12, (9, 3, 3, 3, 3, 3, 2))):
        check(typ in (t9 if d == 9 else t10)[p], f"example type {typ}")
    return c9, c10


def stage_p09_misc():
    out = {}
    for d, k, pmax, mod49, top, bottom in ((9, 5, 12, 28, 1988, 812), (10, 4, 16, 14, 2268, 700)):
        check((d - 2)**2 // 4 == pmax, "Castelnuovo")
        negx2 = lambda p: 7 * d * d - 49 * (2 * p - 2 - 3 * d)
        check(negx2(0) == top and negx2(pmax) == bottom and negx2(0) % 49 == mod49, "x^2 table")
        check(14 - k == d and 5 * (d - 7) == (10 if d == 9 else 15) and 6 * d - 63 == (-9 if d == 9 else -3),
              "liaison")
        check(35 - (4 * d + 1) == (-2 if d == 9 else -6) and 56 - (5 * d + 1) == (10 if d == 9 else 5), "h0 bounds")
        for e in range(0, 11):
            D2 = 28 - 9 * k + 2 * e
            check((D2 + 3 * d + 2) // 2 == (6 if d == 9 else 12) + e, "p = 36 - 6k + e")
    check(7 * (49 - 28 + 6) == 189 and 61 + 27 + 12 == 100 and 3 * (187 + 0 + 6) == 579, "log BMY example")
    c9, c10 = check_cubic_types()
    out["N9"], out["N10"] = c9, c10
    # quadric pencil through R = A00 + A01 + A10 + A11: rank 8 mod 29, explicit pencil in characteristic 0
    p, zeta = 29, 16
    check(pow(zeta, 7, p) == 1 and zeta != 1, "zeta7 in F_29")
    mons = [(i, j) for i in range(4) for j in range(i, 4)]

    def pts(L):
        P1, P2 = [0] * 4, [0] * 4
        (i, j), (k, l) = FAMS[L[0]]
        P1[j], P1[i] = 1, (-pow(zeta, L[1], p)) % p
        P2[l], P2[k] = 1, (-pow(zeta, L[2], p)) % p
        return P1, P2

    rows = []
    for L in [("A", 0, 0), ("A", 0, 1), ("A", 1, 0), ("A", 1, 1)]:
        P1, P2 = pts(L)
        for (wa, wb) in ((2, 0), (1, 1), (0, 2)):
            row = []
            for i, j in mons:
                # coefficient of lambda^wa mu^wb in (l P1 + m P2)_i (l P1 + m P2)_j
                cf = {(2, 0): P1[i] * P1[j], (0, 2): P2[i] * P2[j], (1, 1): P1[i] * P2[j] + P2[i] * P1[j]}[(wa, wb)]
                row.append(cf % p)
            rows.append(row)
    check(rank_mod(rows, p) == 8, "quadric constraint rank 8")
    out["pencil_rank"] = 8
    # canonical sextic (s = 7 at 29) against the 147 lines: intersection distribution
    s = 7
    dist = {}

    def bmul(f, g):
        return [x % p for x in polymul(f, g)]

    for L in LINES:
        P1, P2 = pts(L)
        x = [[P2[i] % p, P1[i] % p] for i in range(4)]  # coefficients in (mu-power) for lambda = t, mu = 1
        e1 = [sum(v[0] for v in x) % p, sum(v[1] for v in x) % p]
        e2 = [0, 0, 0]
        for i, j in combinations(range(4), 2):
            e2 = [(a + b) % p for a, b in zip(e2, bmul(x[i], x[j]))]
        e3 = [0, 0, 0, 0]
        for i, j, k in combinations(range(4), 3):
            e3 = [(a + b) % p for a, b in zip(e3, bmul(bmul(x[i], x[j]), x[k]))]
        qf = [(a - s * b) % p for a, b in zip(e2, bmul(e1, e1))]
        cf = [(a - (2 * s - 1) * b) % p for a, b in zip(e3, bmul(bmul(e1, e1), e1))]
        check(any(qf), "a Fermat line lies on the seed quadric")
        inf_q = 2 - max(i for i, v in enumerate(qf) if v)
        inf_c = 3 - (max(i for i, v in enumerate(cf) if v) if any(cf) else -1)
        g = poly_gcd_mod(trim(qf), trim(cf), p)
        dist_k = (len(g) - 1) + min(inf_q, inf_c)
        dist[dist_k] = dist.get(dist_k, 0) + 1
    check(dist == {0: 72, 1: 24, 2: 51}, f"sextic-line distribution {dist}")
    out["sextic_line_distribution"] = dist
    return out


def trim(f):
    f = list(f)
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def poly_gcd_mod(a, b, p):
    a, b = trim(a), trim(b)
    while any(b):
        inv = pow(b[-1], p - 2, p)
        r = a[:]
        while len(r) >= len(b) and any(r):
            if r[-1] == 0:
                r.pop()
                continue
            f = r[-1] * inv % p
            sh = len(r) - len(b)
            for i, bi in enumerate(b):
                r[sh + i] = (r[sh + i] - f * bi) % p
            r.pop()
        a, b = b, trim(r) if r else [0]
    return a


# ---------------------------------------------------------------- P12
def cyc_mul(x, y):
    out = [0] * 7
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                if b:
                    out[(i + j) % 7] += a * b
    return out


def cyc_is_zero(x):
    return len(set(x)) == 1


def cyc_pow(x, e):
    r = [1, 0, 0, 0, 0, 0, 0]
    for _ in range(e):
        r = cyc_mul(r, x)
    return r


def mono(e, sign=1):
    v = [0] * 7
    v[e % 7] = sign
    return v


def line_points_cyc(L):
    (i, j), (k, l) = FAMS[L[0]]
    P1 = [[0] * 7 for _ in range(4)]
    P2 = [[0] * 7 for _ in range(4)]
    P1[j], P1[i] = mono(0), mono(L[1], -1)
    P2[l], P2[k] = mono(0), mono(L[2], -1)
    return P1, P2


def check_node_table(table=None):
    import sympy as sp
    y = sp.symbols("y")
    a = sp.expand(y**7 + (1 - y)**7)
    check(sp.expand(sp.diff(a, y) - 7 * (2 * y - 1) * (y**2 - y + 1) * (3 * y**2 - 3 * y + 1)) == 0, "a'(y)")
    crit = [(2 * y - 1, sp.Rational(1, 64), 1), (y**2 - y + 1, sp.Integer(1), 2),
            (3 * y**2 - 3 * y + 1, sp.Rational(-1, 27), 2)]
    for f, val, mult in crit:
        check(sp.rem(a - val, f, y) == 0, "critical value")
        check(sp.resultant(sp.diff(a, y, 2), f, y) != 0, "ordinary node (a'' != 0)")
    nodes = {}
    for (_, v1, m1), (_, v2, m2) in product(crit, repeat=2):
        lam = -v1 / v2
        nodes[lam] = nodes.get(lam, 0) + m1 * m2
    want = {sp.Integer(-64): 2, sp.Integer(-1): 9, sp.Rational(-1, 64): 2, sp.Rational(1, 27): 4,
            sp.Rational(27, 64): 2, sp.Rational(64, 27): 2, sp.Integer(27): 4}
    if table is not None:
        want = table
    check(nodes == want, f"node table {nodes}")
    return {str(k): v for k, v in sorted(nodes.items(), key=lambda kv: float(kv[0]))}


def smooth_plane_curve(Fx, gens):
    import sympy as sp
    gb = sp.groebner([Fx] + [sp.diff(Fx, g) for g in gens], *gens, order="grevlex")
    lead = [sp.Poly(g, *gens).monoms(order="grevlex")[0] for g in gb.exprs]
    pure = {i for m in lead for i in range(len(gens)) if m[i] > 0 and sum(m) == m[i]}
    return pure == set(range(len(gens)))


def theorem_A(v, N, x_last=1):
    c = [1, 1, 1, -3 * v**N]
    x = [v, v, v, x_last]
    terms = [ci * xi**N for ci, xi in zip(c, x)]
    check(sum(terms) == 0, "four-term identity")
    check(all(terms[i] + terms[j] != 0 for i, j in combinations(range(4), 2)), "six noncancellations")
    from math import gcd as g_
    from functools import reduce
    check(reduce(g_, x) == 1 and max(map(abs, x)) == v, "h(x_v) = log v")
    inv = [3 * v**N] * 3 + [-1]
    check(reduce(g_, inv) == 1 and max(map(abs, inv)) == 3 * v**N, "h(c^-1) = log(3 v^N)")
    return 3 * v**N


def stage_p12():
    import sympy as sp
    out = {"nodes": check_node_table()}
    X, Z, U = sp.symbols("X Z U")
    A = lambda W: sp.expand(sp.cancel((W**7 + (U - W)**7) / U))
    check(sp.expand(A(X) - (U**6 - 7 * U**5 * X + 21 * U**4 * X**2 - 35 * U**3 * X**3 + 35 * U**2 * X**4
                            - 21 * U * X**5 + 7 * X**6)) == 0, "A(X,U)")
    Q4 = (U**4 - 2 * U**3 * (X + Z) + 3 * U**2 * (X**2 + Z**2) + U**2 * X * Z - 2 * U * (X**3 + Z**3)
          - U * (X**2 * Z + X * Z**2) + X**4 + X**2 * Z**2 + Z**4)
    check(sp.expand(A(X) - A(Z) + 7 * (X - Z) * (U - X - Z) * Q4) == 0, "lambda = -1 factorization")
    check(smooth_plane_curve(Q4, (X, Z, U)), "Q4 is smooth (singular ideal is irrelevant)")
    out["Q4_smooth"] = True
    # extra Fermat lines in the pencil x2 + x3 = t (x0 + x1) through L = A_00
    L = ("A", 0, 0)
    special = {}
    for M in LINES:
        if M == L or not meets_geometric(L, M):
            continue
        tvals = []
        for P in line_points_cyc(M):
            num = [a + b for a, b in zip(P[2], P[3])]
            den = [a + b for a, b in zip(P[0], P[1])]
            if cyc_is_zero(num) and cyc_is_zero(den):
                continue
            if cyc_is_zero(den):
                tvals.append("inf")
            elif cyc_is_zero(num):
                tvals.append("0")
            elif cyc_is_zero([a + b for a, b in zip(cyc_pow(num, 7), cyc_pow(den, 7))]):
                tvals.append("t^7=-1")
            else:
                tvals.append("other")
        check(tvals and len(set(tvals)) == 1, "inconsistent pencil parameter")
        special[tvals[0]] = special.get(tvals[0], 0) + 1
    check(set(special) <= {"0", "inf", "t^7=-1"}, f"extra line at a generic parameter {special}")
    out["pencil_extra_lines"] = special
    for v in range(1, 7):
        for N in (7, 9, 10, 14):
            theorem_A(v, N)
    starter = {N: theorem_A(3, N) for N in (7, 8, 9, 14)}
    check(starter == {7: 6561, 8: 19683, 9: 59049, 14: 14348907}, "starter heights")
    out["starter_Hcinv"] = starter
    table = {7 * m: 6 // m for m in range(1, 8)}
    check(table == {7: 6, 14: 3, 21: 2, 28: 1, 35: 1, 42: 1, 49: 0}, "exponent-transfer table")
    return out


# ---------------------------------------------------------------- P13
def rank_fraction(rows):
    A = [[Fraction(x) for x in r] for r in rows]
    n, m, r = len(A), len(A[0]) if A else 0, 0
    for c in range(m):
        pr = next((i for i in range(r, n) if A[i][c] != 0), None)
        if pr is None:
            continue
        A[r], A[pr] = A[pr], A[r]
        for i in range(r + 1, n):
            if A[i][c] != 0:
                f = A[i][c] / A[r][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        r += 1
    return r


def genus2_kernel():
    basis = [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1)]  # 1, x, x^2, x^3, y  (y^2 = x^5 - 1)

    def mulm(m1, m2):
        i, j = m1[0] + m2[0], m1[1] + m2[1]
        return {(i, 0): 1} if j == 0 else ({(i, 1): 1} if j == 1 else {(i + 5, 0): 1, (i, 0): -1})

    pairs = [(a, b) for a in range(5) for b in range(a, 5)]
    images = [mulm(basis[a], basis[b]) for a, b in pairs]
    keys = sorted({k for im in images for k in im})
    rows = [[im.get(k, 0) for k in keys] for im in images]
    rk = rank_fraction(rows)
    quads = {"q1": {(0, 2): 1, (1, 1): -1}, "q2": {(0, 3): 1, (1, 2): -1}, "q3": {(1, 3): 1, (2, 2): -1},
             "q4": {(4, 4): 1, (2, 3): -1, (0, 0): 1}}
    for qd in quads.values():
        tot = {}
        for (a, b), cf in qd.items():
            for k, v in mulm(basis[a], basis[b]).items():
                tot[k] = tot.get(k, 0) + cf * v
        check(not any(tot.values()), "displayed quadric not in the kernel")
    qrows = [[qd.get(pq, 0) for pq in pairs] for qd in quads.values()]
    return len(pairs), rk, len(pairs) - rk, rank_fraction(qrows)


def fermat_kernel():
    cub = [(a, b, 3 - a - b) for a in range(4) for b in range(4 - a)]
    pairs = [(i, j) for i in range(10) for j in range(i, 10)]

    def reduce_mono(m):
        out, stack = {}, [(m, 1)]
        while stack:
            (a, b, c), cf = stack.pop()
            if a >= 4:
                stack.append(((a - 4, b + 4, c), -cf))
                stack.append(((a - 4, b, c + 4), -cf))
            else:
                out[(a, b, c)] = out.get((a, b, c), 0) + cf
        return out

    imgs = [reduce_mono(tuple(x + y for x, y in zip(cub[i], cub[j]))) for i, j in pairs]
    keys = sorted({k for im in imgs for k in im})
    rk = rank_fraction([[im.get(k, 0) for k in keys] for im in imgs])
    return len(pairs), len(keys), rk, len(pairs) - rk


def stage_p13(claim=((15, 11, 4), (55, 22, 33))):
    n2, r2, k2, qr = genus2_kernel()
    check((n2, r2, k2) == claim[0] and qr == 4, f"genus-two kernel {(n2, r2, k2, qr)}")
    n4, space, r4, k4 = fermat_kernel()
    check((n4, r4, k4) == claim[1] and space == 22, f"Fermat quartic kernel {(n4, r4, k4)}")
    for g in range(2, 40):
        M = 5 * g - 6
        check(M + 1 == 5 * g - 5 and 3 * (2 * g - 2) >= 2 * g + 2 and 5 * g - 5 == 3 * (2 * g - 2) - g + 1, "R9 numerics")
    text = (ROOT / MODULES["M84"][0]).read_text()
    check("HasQuadraticOpenCover F C.hom (5 * C.genus - 6)" in text and "P.totalDegree ≤ 2" in text,
          "Module 84 interface")
    return {"genus2": [n2, r2, k2], "fermat_quartic": [n4, r4, k4]}


# ---------------------------------------------------------------- P14
def stage_p14(claim=(66, 47, 79)):
    decl = re.compile(r"^(?:(?:noncomputable|protected|private)\s+)*(def|abbrev|structure|class|theorem|lemma|instance)\b")
    counts, inductive = [], 0
    for name, (lines, _, digest) in ARCHIVE3.items():
        raw = (STATEMENTS / f"{name}.lean").read_bytes()
        src = raw.decode().splitlines()
        check(sha_bytes(raw) == digest and len(src) == lines, f"{name} custody")
        counts.append(sum(1 for l in src if decl.match(l)))
        inductive += sum(1 for l in src if l.startswith("inductive "))
        stmt = [i for i, l in enumerate(src, 1) if l.startswith("theorem statement : Statement := sorry")]
        check(stmt == [{"BombieriLangHeights": 426, "HeightConjecture": 310, "ZilberPinkHeights": 395}[name]],
              f"{name} admitted statement line {stmt}")
    check(tuple(counts) == tuple(claim) and inductive == 1, f"declaration counts {counts} + {inductive}")
    blh = (STATEMENTS / "BombieriLangHeights.lean").read_text().splitlines()
    check(blh[235].startswith("inductive Chain"), "inductive Chain at line 236")
    zph = (STATEMENTS / "ZilberPinkHeights.lean").read_text()
    check("def ackermannBound (s : ℕ) : ℕ := ack 20 (s + 9)" in zph and "ack 26 (s + 1)" in zph, "Ackermann budgets")
    check("def SizeAtMost {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R"
          in zph, "SizeAtMost is monotone in R")
    return {"decls": counts, "inductive": inductive, "heads": sum(counts) + inductive}


LEAN_PRELUDE = """import HeightConjecture
import ZilberPinkHeights
"""
LEAN_BODY = r"""
namespace OpusW14P14
open HeightConjecture.Arithmetic.AbelianHeights
open HeightConjecture.Arithmetic.AbelianHeights.Semiabelian
theorem stableHeight_isGLB_of_nonempty_bddBelow
    {k : Type} [Field k] [NumberField k]
    {A : AbelianVariety k}
    (m : TopFormModel k A.functionField A.dim)
    (hne : (bounds m).Nonempty) (hb : BddBelow (bounds m)) :
    IsGLB (bounds m) (stableHeight m) := by
  simpa [stableHeight] using (isGLB_csInf hne hb)
end OpusW14P14

namespace OpusW14P14b
open HeightConjecture.Arithmetic.AbelianHeights.Neron
theorem smoothMultipliers_smul
    {L K R : Type} [Field L] [Field K] [Algebra L K]
    [CommRing R] [Algebra R L] {g : ℕ}
    (a : L) (ω : ⋀[K]^g Ω[K⁄L]) :
    smoothMultipliers L R (algebraMap L K a • ω) =
      {c : L | c * a ∈ smoothMultipliers L R ω} := by
  ext c
  simp only [smoothMultipliers, Set.mem_setOf_eq]
  constructor
  · intro h O hO hR
    simpa [map_mul, mul_smul] using h O hO hR
  · intro h O hO hR
    simpa [map_mul, mul_smul] using h O hO hR
end OpusW14P14b

namespace OpusW14P14c
theorem finite_ncard_iff_encard_le {α : Type} {s : Set α} {k : ℕ} :
    (s.Finite ∧ s.ncard ≤ k) ↔ s.encard ≤ (k : ℕ∞) :=
  Set.encard_le_coe_iff_finite_ncard_le.symm
theorem ncard_bound_without_finite_counterexample :
    ∃ s : Set ℕ, s.ncard ≤ 0 ∧ ¬ s.Finite := by
  let s : Set ℕ := Set.univ
  have hs : s.Infinite := HS_PROOF
  refine ⟨s, ?_, hs⟩
  simpa [hs.ncard]
end OpusW14P14c

namespace OpusW14P14d
open ZilberPinkHeights ZilberPinkHeights.PureShimura ZilberPinkHeights.PureShimuraBounds
theorem projectiveModel_mono
    {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ}
    (θ : Fin r → FrameMatrix L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) {R R' : ℕ} {ζ : ℂ}
    (hR : R ≤ R') (hM : ProjectiveModel L J₀ θ Γ R ζ) :
    ProjectiveModel L J₀ θ Γ R' ζ := by
  obtain ⟨hcard, ⟨k, hk0, hkR, hform⟩, hne, hsep, ⟨P, hP0, hPs, hPz⟩, ⟨E, X, hEX, hcone⟩⟩ := hM
  have hsize : ∀ {κ : Type} {Q : MvPolynomial κ ℤ}, SizeAtMost R Q → SizeAtMost R' Q := by
    intro κ Q h
    exact ⟨h.1.trans hR, fun m => (h.2 m).trans (by exact_mod_cast hR)⟩
  exact ⟨hcard.trans hR, ⟨k, hk0, hkR.trans hR, hform⟩, hne, hsep, ⟨P, hP0, hsize hPs, hPz⟩,
    ⟨E, X, fun Q hQ => hsize (hEX Q hQ), hcone⟩⟩
theorem anyModel_model_component
    {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ}
    (θ : Fin r → FrameMatrix L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) {s : ℕ} {ζ : ℂ}
    (hM : ProjectiveModel L J₀ θ Γ s ζ) :
    ∃ ξ, ProjectiveModel L J₀ θ Γ (ackermannBound s) ξ :=
  ⟨ζ, projectiveModel_mono L J₀ θ Γ
    (by have := lt_ack_right 20 (s + 9); unfold ackermannBound; omega) hM⟩
end OpusW14P14d

#print axioms OpusW14P14.stableHeight_isGLB_of_nonempty_bddBelow
#print axioms OpusW14P14b.smoothMultipliers_smul
#print axioms OpusW14P14c.finite_ncard_iff_encard_le
#print axioms OpusW14P14c.ncard_bound_without_finite_counterexample
#print axioms OpusW14P14d.anyModel_model_component
"""


def _p14_compile(tag, proof):
    """Compile LEAN_PRELUDE + LEAN_BODY (HS_PROOF := proof) once; one file per stage keeps each
    compile inside the 15 s alarm once the olean cache is warm."""
    sys.path.insert(0, str(ROOT / "tools"))
    try:
        import lean_4341_toolkit as tk  # noqa: E402
    except Exception:  # pragma: no cover
        return {"status": "SKIPPED (toolkit unavailable)"}
    lean_bin = Path(os.environ.get("LEAN4341_BIN", str(tk.DEFAULT_LEAN_BIN)))
    work = Path(os.environ.get("LEAN4341_WORK_DIR", str(tk.DEFAULT_WORK_DIR)))
    if not lean_bin.exists() or not (work / "lib").exists():
        return {"status": "SKIPPED (no Lean 4.34.1 toolchain/cache)"}
    env = dict(os.environ, LEAN_PATH=tk.lean_env_path(work))
    text = LEAN_PRELUDE + LEAN_BODY.replace("HS_PROOF", proof)
    with tempfile.TemporaryDirectory() as td:
        src = Path(td) / f"P14_{tag}.lean"
        src.write_text(text)
        t0 = time.time()
        try:
            proc = subprocess.run([str(lean_bin), "-DmaxHeartbeats=400000", src.name], cwd=td, env=env,
                                  capture_output=True, text=True, timeout=ALARM - 1)
        except subprocess.TimeoutExpired:
            raise TimeoutStage(f"Lean compile of P14_{tag} exceeded {ALARM - 1}s (cold olean cache?); "
                               "rerun with --checkpoint FILE --resume")
        txt = proc.stdout + proc.stderr
    errors = sorted(set(re.findall(r"^P14_\w+\.lean:(\d+):\d+: error", txt, flags=re.M)))
    axioms = re.findall(r"'(OpusW14\w*\.\w+)' depends on axioms: \[([^\]]*)\]", txt, flags=re.S)
    return {"exit": proc.returncode, "seconds": round(time.time() - t0, 2), "error_lines": errors,
            "axioms": {n: " ".join(a.split()) for n, a in axioms}}


P14_HS_LINE = str(next(i for i, ln in enumerate((LEAN_PRELUDE + LEAN_BODY).splitlines(), 1) if "HS_PROOF" in ln))


def stage_p14_lean_verbatim():
    r = _p14_compile("verbatim", "by simp [s]")
    if "status" in r:
        return r
    check(r["exit"] != 0 and r["error_lines"] == [P14_HS_LINE],
          f"verbatim snippet 4 should fail exactly at line {P14_HS_LINE} (`by simp [s]`)")
    std = "propext, Classical.choice, Quot.sound"
    bad = "OpusW14P14c.ncard_bound_without_finite_counterexample"
    check(len(r["axioms"]) == 5 and "sorryAx" in r["axioms"][bad]
          and all(a == std for n, a in r["axioms"].items() if n != bad), "only snippet 4 is broken")
    return r


def stage_p14_lean_fixed():
    r = _p14_compile("fixed", "Set.infinite_univ")
    if "status" in r:
        return r
    std = "propext, Classical.choice, Quot.sound"
    check(r["exit"] == 0 and not r["error_lines"], "fixed file should compile")
    check(len(r["axioms"]) == 5 and all(a == std for a in r["axioms"].values()), "axioms")
    return r


# ---------------------------------------------------------------- P15
def pell_points(u, v, d, k):
    pts = [(1, 0)]
    for _ in range(k):
        x, y = pts[-1]
        pts.append((u * x + d * v * y, v * x + u * y))
    return pts


def check_pell(u=3, v=2, d=2, lin=None, K=25):
    lin = lin or (lambda X, Y: v * X - (u - 1) * Y)
    F = lambda X, Y: Fraction((X * X - d * Y * Y)**2) + Fraction(7, 3) * lin(X, Y) + Fraction(1, 5)
    pts = pell_points(u, v, d, K)
    for k in range(K):
        (x0, y0), (x1, y1) = pts[k], pts[k + 1]
        check(x1 * x1 - d * y1 * y1 == 1, "Pell norm")
        check(F(x1, y1) == F(x0, -y0) and (x1, y1) != (x0, -y0), "Pell collision")
        check(F(-x1, -y1) == F(-x0, y0), "negative Pell collision")
    return True


def stage_p15():
    import sympy as sp
    out = {}
    f = lambda X, Y: Fraction(X * (X - 1) * (Y * Y - 4), 2) + 3 * X + Y
    check(f(0, 8) == f(2, 2) == 8 and all(f(x, 2) == 3 * x + 2 for x in range(-9, 10)), "starter collision")
    rng = random.Random(15)
    for _ in range(200):  # constructive replay of the affine-line lemma
        D = rng.randint(1, 6)
        p0 = (rng.randint(-5, 5), rng.randint(-5, 5))
        v = rng.choice([(1, 0), (0, 1), (1, 1), (2, 1), (1, -3), (3, 2)])
        w = next(w for w in ((0, 1), (1, 0), (1, 1), (-1, 1), (1, 2), (-1, -1), (1, -1)) if v[0] * w[1] - v[1] * w[0] in (1, -1))
        A, B = rng.randint(-6, 6), rng.randint(-6, 6)
        cs = [rng.randint(-3, 3) for _ in range(4)]
        # F(X,Y) vanishes to first order off the line through p0 with direction v:  lam(X,Y) = v1 (X - p0x) - v0 (Y - p0y)
        lam = lambda X, Y: v[1] * (X - p0[0]) - v[0] * (Y - p0[1])
        # affine coordinate along the line: k(X,Y) = (w1 (X-p0x) - w0 (Y-p0y)) / det(w, v)
        detwv = w[0] * v[1] - w[1] * v[0]
        kk = lambda X, Y: (w[0] * (Y - p0[1]) - w[1] * (X - p0[0])) * detwv
        Fz = lambda X, Y: lam(X, Y) * (cs[0] + cs[1] * X + cs[2] * Y * Y + cs[3] * X * Y) + A * kk(X, Y) + B
        fz = lambda X, Y: Fraction(Fz(X, Y), D)
        for k in range(-3, 4):
            pt = (p0[0] + k * v[0], p0[1] + k * v[1])
            check(Fz(*pt) == A * k + B, "line restriction is affine")
        if A == 0:
            check(fz(*p0) == fz(p0[0] + v[0], p0[1] + v[1]), "constant restriction collision")
            continue
        q = (p0[0] + A * w[0], p0[1] + A * w[1])
        check((Fz(*q) - B) % A == 0, "congruence F(q) = B mod A")
        r = (Fz(*q) - B) // A
        pr = (p0[0] + r * v[0], p0[1] + r * v[1])
        check(pr != q and fz(*q) == fz(*pr), "affine-line collision")
    out["affine_line_replays"] = 200
    g = lambda x, y: (x * x - 2) * (y * y - 3) + x + y
    X, Y = sp.symbols("X Y")
    gp = sp.Poly(sp.expand((X**2 - 2) * (Y**2 - 3) + X + Y), X, Y)
    Sg = sum(abs(c) for m, c in zip(gp.monoms(), gp.coeffs()) if m != (2, 2))
    check(Sg == 13 and 2 + Sg == 15, "S_g = 13, R_g = 15")
    check(all(g(sx * x, sy * y) > 0 for x in range(16, 61) for y in range(16, 61) for sx in (1, -1) for sy in (1, -1)),
          "corner sign")
    for _ in range(100):  # random even-even corners: the explicit cutoff fixes the sign
        m, n = rng.choice([2, 4]), rng.choice([2, 4, 6])
        coeffs = {(i, j): Fraction(rng.randint(-9, 9), rng.randint(1, 4)) for i in range(m + 1) for j in range(n + 1)}
        coeffs[(m, n)] = Fraction(rng.choice([-3, -1, 1, 2]), rng.randint(1, 3))
        c = coeffs[(m, n)]
        Rf = 2 + sum(abs(v / c) for k, v in coeffs.items() if k != (m, n) and v)
        for _ in range(20):
            x = (int(Rf) + 1 + rng.randint(0, 50)) * rng.choice([1, -1])
            y = (int(Rf) + 1 + rng.randint(0, 50)) * rng.choice([1, -1])
            val = sum(v * x**i * y**j for (i, j), v in coeffs.items())
            check(val * c > 0, "corner cutoff")
    out["corner_random_tests"] = 100
    check(check_pell(), "Pell family")
    for (u, v, d) in ((2, 1, 3), (9, 4, 5), (5, 2, 6), (17, 12, 2)):
        check_pell(u, v, d)
    H = lambda x, y: (x * x - 2 * y * y)**2 + x - y
    pts = pell_points(3, 2, 2, 20)
    check(all(H(*pts[k + 1]) == H(pts[k][0], -pts[k][1]) for k in range(20)), "explicit quartic H")
    u_, v_, x_, y_ = sp.symbols("u v x y")
    dd = (u_**2 - 1) / v_**2
    Lf = lambda a, b: v_ * a - (u_ - 1) * b
    check(sp.simplify(Lf(u_ * x_ + dd * v_ * y_, v_ * x_ + u_ * y_) - Lf(x_, -y_)) == 0, "Pell linear identity")
    for a in range(-30, 31):
        for b in range(-30, 31):
            if (a, b) != (0, 0):
                check((a * a - 2 * b * b) != 0, "quartic degree 4 on every primitive line")
    check(Fraction(1, 2) + 0 != int(Fraction(1, 2)), "rational translation leaves Z")
    out["pell"] = "H(X,Y) = (X^2-2Y^2)^2 + X - Y collides along (3+2sqrt2)^k"
    text = (ROOT / MODULES["M86"][0]).read_text()
    check("theorem linear_row_collision (A B : Polynomial ℤ)" in text and "f.degreeOf 0 ≤ 1 ∨ f.degreeOf 1 ≤ 1" in text,
          "Module 86 collision scope (globally linear in one variable, or total degree <= 2)")
    return out


# ---------------------------------------------------------------- P16
def stage_p16(mutate_T=False, d2_shift=4):
    import sympy as sp
    out = {}
    src = (STATEMENTS / "SkolemProblem.lean").read_text()
    for frag in ("let P := ((2 * F) ^ (F + 1)).factorial",
                 "let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)",
                 "let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ AbcStatement.tower 4 (N + N + F + 440)) *",
                 "(1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1",
                 "(N + 1) * (P * (T + 1)) + N + P",
                 "def signsExplicit (k H : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)",
                 "def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial",
                 "def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)", "| h + 1, x => 2 ^ tower h x"):
        check(frag in src, f"archive fragment missing: {frag}")
    k, H, F, P, tau6 = sp.symbols("k H F P tau6", positive=True)
    R_lean = k**2 * (H + 1)**P * (2 * P)**k * (F * (k**k * (H + 1)**k)**k)
    T_lean = (k + 1) * ((F + 1) * tau6) * (1 + P * (H + 1) + k * R_lean + (k + 1) * ((F + 1) * (2 * F**3)) * (H + 2)) + R_lean + 1
    E_lean = (k + 1) * (P * (T_lean + 1)) + k + P
    R16 = k**2 * (H + 1)**P * (2 * P)**k * (F * (k**k * (H + 1)**k)**k)
    T16 = ((k + 1) * ((F if mutate_T else F + 1)) * tau6 * (1 + P * (H + 1) + k * R16 + (k + 1) * (F + 1) * (2 * F**3) * (H + 2))
           + R16 + 1)
    E16 = (k + 1) * P * (T16 + 1) + k + P
    check(sp.expand(E_lean - E16) == 0, "skolemExplicit transcription")
    tower = lambda h, x: x if h == 0 else 2**tower(h - 1, x)
    check(2**2**tower(4, 0) == tower(6, 0), "2^2^tower 4 = tower 6")
    check(((2 * factorial(2))**(factorial(2) + 1)) == 64, "P_2 = 64!")
    check(factorial(64) <= 2**384, "64! <= 2^384")
    for HH in range(3, 400):
        check(2 * HH**3 + 1 <= 2**(HH + d2_shift), "2H^3+1 <= 2^(H+4)")
    out["transcription"] = "E = (k+1)P_k(T+1)+k+P_k, S = tau_7(k!+H+490) literal"
    a_, b_, u0, u1 = sp.symbols("a b u0 u1")
    seq = [u0, u1]
    for n in range(2, 8):
        seq.append(sp.expand((a_ + b_) * seq[-1] - a_ * b_ * seq[-2]))
    A_, B_ = u1 - b_ * u0, a_ * u0 - u1
    check(all(sp.expand((a_ - b_) * seq[n] - A_ * a_**n - B_ * b_**n) == 0 for n in range(8)), "(a-b)u_n = A a^n + B b^n")
    for HH in range(3, 7):
        for a in range(2, HH):
            for b in range(1, a):
                if a + b > HH or a * b > HH:
                    continue
                for v0 in range(-HH, HH + 1):
                    for v1 in range(-HH, HH + 1):
                        A, B = v1 - b * v0, a * v0 - v1
                        check(abs(A) <= HH * HH and abs(B) <= HH * HH, "|A|,|B| <= H^2")
                        un = [(A * a**n + B * b**n) for n in range(HH**3 + 6)]
                        zeros = [n for n, x in enumerate(un) if x == 0]
                        if A or B:
                            check(all(n < HH**3 for n in zeros) and len(zeros) <= 1, "zero bound H^3")
                            if A:
                                check(all((x > 0) == (A > 0) and x != 0 for x in un[HH**3:]), "eventual sign")
    out["subclass_exhaustive_H<=6"] = True
    ex1 = [2**n - 2**12 for n in range(32)]
    check([n for n, x in enumerate(ex1) if x == 0] == [12], "2^n - 2^12")
    u0_, u1_ = 1 - 4096, 2 - 4096
    check(u1_ - 1 * u0_ == 1 and 2 * u0_ - u1_ == -4096, "A = 1, B = -4096")
    ex2 = [(-1)**n - 1 for n in range(25)]
    check([n for n, x in enumerate(ex2) if x == 0] == list(range(0, 25, 2)), "(-1)^n - 1")
    check([n for n in range(25) if n - 12 == 0] == [12] and factorial(64) % 2 == 0, "n - 12, 64! even")
    reps = [(16, 63), (25, 60), (33, 56)]
    check(all(a * a + b * b == 4225 for a, b in reps), "norms 65^2")
    gauss = [complex(a, s * b) for a, b in reps for s in (1, -1)]
    for z1, z2 in combinations(gauss, 2):
        r = z1 / z2
        check(all(abs(r**j - 1) > 1e-9 for j in range(1, 5)), "dominant ratio is a root of unity")
    heights = []
    t = sp.symbols("t")
    Xs = sp.symbols("X")
    for tt in (1, 2, 4, 8, 16):
        poly = sp.Poly(sp.expand(sp.prod([Xs**2 - 2 * a * tt * Xs + 4225 * tt**2 for a, _ in reps]) * (Xs - (65 * tt - 1))), Xs)
        heights.append(max(abs(c) for c in poly.coeffs()))
    slopes = [float(sp.log(heights[i + 1] / heights[i], 2)) for i in range(len(heights) - 1)]
    check(all(6.5 < sl < 7.5 for sl in slopes[1:]), f"H_t = Theta(t^7): slopes {slopes}")
    es = (STATEMENTS / "EffectiveSubspace.lean").read_text()
    check("(t + 1) ^ 6" in es and "singleBound r R (finrank ℚ K) n" in es, "singleBound >= 2^((n+1)^6)")
    out["section8"] = {"H_t_log2_slopes": [round(x, 3) for x in slopes]}
    m73 = (ROOT / MODULES["M73"][0]).read_text()
    for frag in ("theorem skolemPositivity_explicit_of_dominations", "theorem skolemProblem_statement_iff_three",
                 "theorem skolemPositivity_implies_skolemProblem_computable"):
        check(frag in m73, f"Module 73 lacks {frag}")
    return out


# ---------------------------------------------------------------- mutations
def stage_mutations():
    res = {}
    rows = p11_parse_table()
    mut = [list(r) for r in P11_GOOD]
    mut[10][4] = -4  # (29,t-25): aT -5 -> -4
    res["p11_table_aT"] = expect_failure(check_p11_row_claims, rows, [tuple(r) for r in mut])

    def split_row(aT):
        F = GF(29, [0, 1])
        check(trace_ET_sum(F, F.c(7)) == aT, "trace")
    res["p11_split_trace"] = expect_failure(split_row, -4)

    def inert_row(aA):
        F = GF(17, [7, -7, 0, 1])
        cA, _ = inert_traces(F, F.inv((0, 1, 0)), random.Random(5), rounds=2)
        check(aA in cA, "order test")
    res["p11_inert_order"] = expect_failure(inert_row, -92)
    res["p11_deg4_counts"] = expect_failure(stage_p11_deg4, (6, 210, 2383, 29514))
    res["p11_deg4_L"] = expect_failure(stage_p11_deg4, (6, 210, 2382, 29514),
                                       (1, -8, 52, -184, 758, -2392, 8788, -17576, 28560))

    def ea_cubic(c0):
        import sympy as sp
        s, u, z = sp.symbols("s u z")
        g = sp.expand(sp.discriminant(z**4 - z**3 + s * z**2 - (2 * s - 1) * z + u, z))
        check(sp.expand(g.subs({s: 0, u: 0}) - c0) == 0, "constant term")
    res["p11_EA_constant"] = expect_failure(ea_cubic, -22)
    res["p11_13_ET_split"] = expect_failure(bad_13, et_split_claim=True)
    res["p11_7_EA_nonsplit"] = expect_failure(bad_7, ea_split_claim=False)
    G = CACHE.get("G") or gram()
    res["p09_rule_AB"] = expect_failure(lambda: check(G == gram(rule=lambda a, b, c, d: (a + d - b + c) % 7 == 0),
                                                     "rule"))
    res["p09_N10"] = expect_failure(check_cubic_types, (1, 1, 1, 2, 2, 1, 3, 1, 1, 1, 1),
                                    (1, 1, 2, 2, 2, 1, 3, 2, 2, 1, 2, 1, 1))
    c4 = CACHE.get("census4") or census_k4()
    res["p09_census_raw"] = expect_failure(check_census_k4, c4, (1347403, 371910, {0: 200802, 3: 123480, 4: 47628}))
    res["p09_census5_split"] = expect_failure(
        check_census5, {"raw": 1640373, "post": 178164, "by_e": {"0": 91728, "4": 61741, "6": 24695}})
    import sympy as sp
    bad_nodes = {sp.Integer(-64): 2, sp.Integer(-1): 9, sp.Rational(-1, 64): 2, sp.Rational(1, 27): 4,
                 sp.Rational(27, 64): 2, sp.Rational(64, 27): 2, sp.Integer(27): 3}
    res["p12_node_table"] = expect_failure(check_node_table, bad_nodes)
    res["p12_theoremA"] = expect_failure(theorem_A, 3, 7, 2)
    Xs, Zs, Us = sp.symbols("X Z U")
    res["p12_singular_quartic"] = expect_failure(
        lambda: check(smooth_plane_curve(Xs**2 * Zs**2 + Zs**2 * Us**2 + Us**2 * Xs**2, (Xs, Zs, Us)), "smooth"))
    res["p13_kernel"] = expect_failure(stage_p13, ((15, 11, 5), (55, 22, 33)))
    res["p14_decls"] = expect_failure(stage_p14, (65, 47, 79))
    res["p15_pell_form"] = expect_failure(check_pell, 3, 2, 2, lambda X, Y: 2 * X - 3 * Y)
    res["p16_transcription"] = expect_failure(stage_p16, mutate_T=True)
    res["p16_d2"] = expect_failure(stage_p16, d2_shift=2)
    failed = [k for k, v in res.items() if not v]
    check(not failed, f"mutations not detected: {failed}")
    return res


# ---------------------------------------------------------------- optional: d = 9 census
CENSUS5_CLAIM = {"raw": 1640373, "post": 178164, "by_e": {"0": 91728, "4": 61740, "6": 24696}}  # P09 d = 9


def check_census5(tot, claim=CENSUS5_CLAIM):
    check(tot == claim, f"degree-nine census {tot} != claimed {claim}")
    return True


def stage_p09_census5_chunk(chunk, nchunks=36):
    """Good 5-subsets containing line 0 whose second-smallest element lies in this chunk."""
    G = CACHE.get("G") or gram()
    CACHE["G"] = G
    n = len(LINES)
    N = [sum(1 << j for j in range(n) if G[i][j] == 1) for i in range(n)]
    tri = {}
    for (f, a, b) in [L for L in LINES if L[0] == "A"]:
        for d in range(7):
            c = (a + d - b) % 7
            fC = ((c + d - a - b) * 4) % 7
            eC = (a + b + fC) % 7
            T = (IDX[("A", a, b)], IDX[("B", c, d)], IDX[("C", eC, fC)])
            for x, y in combinations(T, 2):
                tri[(min(x, y), max(x, y))] = T
    raw = post = 0
    by_e = {}
    for a_ in range(1 + chunk, n, nchunks):
        Na = N[a_]
        for b_ in range(a_ + 1, n):
            Nb = N[b_]
            p01 = N[0] & Na
            for c_ in range(b_ + 1, n):
                Nc = N[c_]
                pairs3 = p01 & Nb, p01 & Nc, N[0] & Nb & Nc, Na & Nb & Nc
                trip = pairs3[0] | pairs3[1] | pairs3[2] | pairs3[3]
                m4 = 1 | (1 << a_) | (1 << b_) | (1 << c_)
                R4 = p01 | (N[0] & Nb) | (N[0] & Nc) | (Na & Nb) | (Na & Nc) | (Nb & Nc)
                for d_ in range(c_ + 1, n):
                    Nd = N[d_]
                    if (trip | (R4 & Nd)) & ~(m4 | (1 << d_)):
                        continue
                    raw += 1
                    R = (0, a_, b_, c_, d_)
                    e = sum(1 for x, y in combinations(R, 2) if G[x][y] == 1)
                    ok = True
                    for x, y in combinations(R, 2):
                        T = tri.get((x, y))
                        if T is not None and G[x][y] == 1 and 3 + sum(G[l][m] for l in R for m in T) < 0:
                            ok = False
                            break
                    if ok:
                        post += 1
                        by_e[e] = by_e.get(e, 0) + 1
    return {"raw": raw, "post": post, "by_e": by_e}


# ---------------------------------------------------------------- selftest
def selftest():
    F = GF(13, [-2, 0, 1])
    a = (0, 1)
    check(F.mul(a, a) == F.c(2) and F.q == 169 and F.mul(a, F.inv(a)) == F.one, "GF(169)")
    check(irreducible_by_trial(13, [-2, 0, 1]) and not irreducible_by_trial(13, [-4, 0, 1]), "irreducibility")
    F27 = GF(3, [7, -7, 0, 1])
    rng = random.Random(1)
    E = EC(F27, F27.zero, F27.one, F27.one)
    brute = 1 + sum(1 + F27.chi(E.rhs(x)) for x in F27.elements())
    P = E.random_point(rng)
    check(E.mul(brute, P) is None, "group order kills a point")
    Fp = GF(29, [0, 1])
    check(count_cs(Fp, Fp.c(7)) == count_xy_loop(29, 7) == 54, "count methods agree at 29")
    for p in (13, 29):
        e1zero = 0
        for x in product(range(p), repeat=3):
            pt = list(x) + [(-sum(x)) % p]
            if not any(pt) or next(v for v in pt if v) != 1:
                continue
            e2 = sum(pt[i] * pt[j] for i, j in combinations(range(4), 2)) % p
            e3 = sum(pt[i] * pt[j] * pt[k] for i, j, k in combinations(range(4), 3)) % p
            e1zero += e2 == 0 and e3 == 0
        check(e1zero == 6, "six e1 = 0 points when -1 is a square")
    check(meets_geometric(("A", 0, 0), ("A", 0, 3)) and not meets_geometric(("A", 0, 0), ("A", 1, 1)), "cyclotomic det")
    M = [[49, 0, 0, 0], [0, 7, 0, 0], [0, 0, 1, 0], [0, 0, 0, 0]]
    check(local_snf_counts(M, 7, 3) == ({0: 1, 1: 1, 2: 1}, 3), "local SNF")
    Mr = [[rng.randint(-5, 5) for _ in range(5)] for _ in range(5)]
    import sympy as sp
    check(bareiss_det(Mr) == sp.Matrix(Mr).det(), "Bareiss")
    check(parse_factor("(1+T+97T^2)(1+97T^2)^3") == polymul([1, 1, 97], polymul([1, 0, 97], polymul([1, 0, 97], [1, 0, 97]))),
          "factor parser")
    check(expect_failure(check, False, "x") and not expect_failure(check, True, "x"), "mutation harness")
    return {"selftest": "pass"}


# ---------------------------------------------------------------- driver
STAGES = {
    "sha": stage_sha, "p11_sym": stage_p11_sym, "p11_split": stage_p11_split, "p11_inert": stage_p11_inert,
    "p11_deg4": stage_p11_deg4, "p11_bad": stage_p11_bad, "p09_lattice": stage_p09_lattice,
    "p09_census4": stage_p09_census4, "p09_misc": stage_p09_misc, "p12": stage_p12, "p13": stage_p13,
    "p14": stage_p14, "p15": stage_p15, "p16": stage_p16, "mutations": stage_mutations,
}
OPTIONAL = {"p14_lean_verbatim": stage_p14_lean_verbatim, "p14_lean_fixed": stage_p14_lean_fixed}
OPTIONAL["p14_lean"] = None  # expands to p14_lean_verbatim and p14_lean_fixed
for _c in range(36):
    OPTIONAL[f"p09_census5_{_c:02d}"] = (lambda c=_c: stage_p09_census5_chunk(c))
OPTIONAL["p09_census5"] = None  # expands to the 36 chunks plus the aggregate
DEFAULT = ["sha", "p11_sym", "p11_split", "p11_inert", "p11_deg4", "p11_bad", "p09_lattice", "p09_census4",
           "p09_census5", "p09_misc", "p12", "p13", "p14", "p15", "p16", "mutations"]


def fingerprint():
    h = hashlib.sha256(Path(__file__).read_bytes())
    for key in sorted(RESPONSES):
        h.update(RESPONSES[key][1].encode())
    return h.hexdigest()


def _alarm(signum, frame):
    raise TimeoutStage(f"stage exceeded {ALARM} s")


def run(names, ckpt_path, resume):
    state = {"fingerprint": fingerprint(), "stages": {}}
    if resume and ckpt_path and Path(ckpt_path).exists():
        old = json.loads(Path(ckpt_path).read_text())
        if old.get("fingerprint") == state["fingerprint"]:
            state = old
            print(f"resume: {sum(1 for v in state['stages'].values() if v['status'] == 'pass')} stage(s) reused")
        else:
            print("resume: checkpoint fingerprint differs (script or inputs changed); starting fresh")
    signal.signal(signal.SIGALRM, _alarm)
    ok = True
    t_all = time.time()
    for name in names:
        prev = state["stages"].get(name)
        if prev and prev["status"] == "pass":
            print(f"[SKIP] {name:14s} (checkpoint)")
            continue
        fn = STAGES.get(name) or OPTIONAL.get(name)
        t0 = time.time()
        signal.alarm(ALARM)
        try:
            summary = fn()
            status = "pass"
        except (AssertionError, TimeoutStage) as exc:
            summary, status, ok = {"error": str(exc)}, "fail", False
        finally:
            signal.alarm(0)
        dt = round(time.time() - t0, 2)
        state["stages"][name] = {"status": status, "seconds": dt, "summary": summary}
        print(f"[{status.upper()}] {name:14s} {dt:6.2f}s  {json.dumps(summary, default=str)[:160]}")
        if ckpt_path:
            tmp = Path(str(ckpt_path) + ".partial")
            tmp.write_text(json.dumps(state, indent=1, default=str))
            os.replace(tmp, ckpt_path)
    if any(n.startswith("p09_census5_") for n in names) and all(
            state["stages"].get(f"p09_census5_{c:02d}", {}).get("status") == "pass" for c in range(36)):
        agg = {"raw": 0, "post": 0, "by_e": {}}
        for c in range(36):
            sm = state["stages"][f"p09_census5_{c:02d}"]["summary"]
            agg["raw"] += sm["raw"]
            agg["post"] += sm["post"]
            for e, v in sm["by_e"].items():
                agg["by_e"][str(e)] = agg["by_e"].get(str(e), 0) + v
        n = len(LINES)
        tot = {"raw": n * agg["raw"] // 5, "post": n * agg["post"] // 5,
               "by_e": {e: n * v // 5 for e, v in sorted(agg["by_e"].items())}}
        try:
            good = check_census5(tot)
        except AssertionError:
            good = False
        ok = ok and good
        print(f"[{'PASS' if good else 'FAIL'}] p09_census5    aggregate {json.dumps(tot)}")
    print(f"total {time.time() - t_all:.2f}s  ->  {'ALL PASS' if ok else 'FAILURES'}")
    return ok


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--stage", action="append", help="stage name (repeatable); default: all default stages")
    ap.add_argument("--checkpoint", help="JSON checkpoint file (written after every stage)")
    ap.add_argument("--resume", action="store_true", help="skip stages already passed in --checkpoint")
    ap.add_argument("--selftest", action="store_true", help="run the internal self-test only")
    ap.add_argument("--list", action="store_true", help="list stages")
    args = ap.parse_args()
    if args.list:
        print("default:", " ".join(DEFAULT))
        print("optional:", " ".join(k for k in OPTIONAL if not k.startswith(("p09_census5", "p14_lean_"))))
        return 0
    if args.selftest:
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(ALARM)
        t0 = time.time()
        try:
            print(json.dumps(selftest()), f"{time.time() - t0:.2f}s")
        finally:
            signal.alarm(0)
        return 0
    names = args.stage or list(DEFAULT)
    expanded = []
    for n in names:
        if n == "p09_census5":
            expanded += [f"p09_census5_{c:02d}" for c in range(36)]
        elif n == "p14_lean":
            expanded += ["p14_lean_verbatim", "p14_lean_fixed"]
        elif n in STAGES or n in OPTIONAL:
            expanded.append(n)
        else:
            ap.error(f"unknown stage {n}")
    if args.resume and not args.checkpoint:
        ap.error("--resume needs --checkpoint")
    return 0 if run(expanded, args.checkpoint, args.resume) else 1


if __name__ == "__main__":
    sys.exit(main())
