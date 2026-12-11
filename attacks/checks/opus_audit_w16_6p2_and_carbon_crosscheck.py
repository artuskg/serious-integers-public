#!/usr/bin/env python3
"""Opus 5.5 triple-family cross-check: W16-6P2 (GPT-6 Pro) against Carbon Attack #1 (commit 6b532b5).

Every stage runs under its own 15 s SIGALRM. All group theory is recomputed independently of both
audited verifiers: subgroups come from closures of all 2-generator pairs (not iterative joins), character
arithmetic is exact in Q(sqrt5) and Q(zeta5), and integral elementary divisors are computed directly.

Stages
  custody           pinned sizes and SHA-256 of the W16-6P2 prompt and response, Carbon's report and checker,
                    the Wave 16 plan, the Atlas and its checker and four Lean anchors; response line anchors
  a5_lattice        59 subgroups, 9 classes, permutation characters, simultaneous-conjugacy orbits
                    (142 ordered, 81 unordered, 49 incomparable, 1,465 incomparable pairs), all 3,481 cokernel
                    vectors (28 distinct, m1 = 0, m3 = m3'), "m3 > 0 iff incomparable", the 4 pure dim-6 orbits
  integral_torsion  integral elementary divisors of Phi on all 49 incomparable unordered orbits: cokernel
                    torsion-free, rank = |G/H| + |G/H'| - |G/J|; negative controls with planted 2-torsion
  euler_factors     Frobenius classes, oriented signs and the (k/5) law for p <= 59; sharp-pair local factors
                    from coset cycle structure against D5, D3, D2; 11a1 by eta product and by point counts;
                    the node at 11; c4, c6, Delta; the exact value S_P = log(21115451/2585)
  meromorphy        exact residue algebra (sqrt5/5 irrational; c_sigma = (d+ - d-) sqrt5/2 forces balance);
                    oriented class census below 20,000 (with a 2-adic Frobenius lift at p = 2) against the
                    record; numerical first moments; the greedy scaling countermodel; diagonal thresholds
  habiro            cyclotomic resultants, (q)_{p-1}(zeta_p) = p, the constant-at-1 collapse and the jet law via
                    norm valuations, CRT 274 = -111 mod 385, colength C(N+1,2), the product-truncation artifact
                    behind "11a1 -> 0", and the residue-field Vandermonde decoder over Z[T]/(h)
  weil_bulk         Sturm count 5, Ind_{C5} xi_1 and xi_2, dim V3^H = dim V3'^H on all 59 subgroups,
                    ramification at 41959 (index 1, inertia type, equal conductor exponents and ramified
                    factors), the central operator Z with tr(Z rho6(g)) = 20 eps(g)
  monomial_cone     159 (H, xi) pairs and 17 monomial characters, psi4 = -chi3 + chi3' + chi4 passes all,
                    25/28 cokernel vectors with explicit integer decompositions and 3/28 with exact Farkas
                    certificates; the two C2,C2 relative positions split 5A from 5B
  carbon_side       ghost-Vandermonde numbers (6836, 25074, 31927 bits; trace > 0), J+- metric, labelled-jet
                    colength and the 12 x 12 Hermite determinant 2^16, the Bezout tensor obstruction
  atlas_screens     live tools/check_calibration_atlas.py --screen runs in tempfile.TemporaryDirectory()
  privacy           case-insensitive 0-hit scan of this verifier, the report and the wiki inbox entry

Usage
  uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w16_6p2_and_carbon_crosscheck.py
  ... [--stage NAME ...] [--checkpoint FILE.json] [--resume] [--selftest]
"""
import argparse
import cmath
import hashlib
import json
import math
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
import warnings
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import permutations
from math import comb, gcd, log
from pathlib import Path

import sympy as sp

REPO = Path(__file__).resolve().parents[2]
SELF = Path(__file__).resolve()
REPORT_REL = "attacks/wave-16/opus_audit_w16_6p2_and_carbon_crosscheck.md"
WIKI_GLOB = "*_opus-w16-6p2_cross-prime-triple-family-audit_*.md"
ATLAS_CMD = ["uv", "run", "--offline", "--with", "sympy", "python3", "-B", "tools/check_calibration_atlas.py", "--screen"]

PINS = {  # path: (bytes, sha256)
    "attacks/wave-16/web_ui_prompts/prompt_w16_6p2_6pro_cross_prime_coupling_5point_gate.md":
        (13410, "5be01e914c77b6bebf1cd18f23a89d567b3d7a7e64286f1091161a539999020c"),
    "attacks/wave-16/private-response-archive/prompt_w16_6p2_response.md":
        (22862, "ce04b4c2b5c7c3da27287863b2856ba5df6738488d9554140990f0f0d1e0f6f9"),
    "attacks/wave-16/carbon_w16_bulk_coupling_5point_gate.md":
        (40301, "a2628b7bb7ef1c25fffd537c452849155d3f79b77f400895f59f3b578f7b34e9"),
    "attacks/checks/carbon_w16_bulk_coupling_5point_gate_check.py":
        (55933, "993c9921543448630bacae388f3c07b2053bb0da798bb401722bd83230ff024c"),
    "attacks/wave-16/w16_foundational_attack_plan.md":
        (14137, "228715f2699d5fd98d63b0a1353fe04b53af70c3f86ed926fd97daf2820b3c63"),
    "calibration/ATLAS.md":
        (11814, "03b6856288444486fd55b4ab3cf9b0e7f9b2fb296db3544f4a5336fb3e64810d"),
    "tools/check_calibration_atlas.py":
        (51120, "069afefe69fb98f26032e35434b07ab61d90016700cc56a5144156e4566fd274"),
    "statements_only/statements_only/DedekindConjecture.lean":
        (848, "80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4"),
    "statements_only/statements_only/ArtinHolomorphy.lean":
        (2507, "0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84"),
    "statements_only/statements_only/ExtendedRiemannHypothesis.lean":
        (452, "babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f"),
    "statements_only/statements_only/SharpMordellConjecture.lean":
        (38340, "2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283"),
}
RESPONSE = "attacks/wave-16/private-response-archive/prompt_w16_6p2_response.md"
CARBON = "attacks/wave-16/carbon_w16_bulk_coupling_5point_gate.md"
# (line, literal) anchors that the report cites; a moved or edited line fails custody
RESPONSE_ANCHORS = [
    (10, "would require an irrational pole order"),
    (12, "formal Gate 5 impossibility branch holds"),
    (22, "21 intentional corruptions"),
    (79, "The integral cokernel is also torsion free"),
    (106, "| Unordered simultaneous-conjugacy pair orbits | 81 |"),
    (107, "| Ordered simultaneous-conjugacy pair orbits | 142 |"),
    (111, "| Actual incomparable unordered pairs | 1,465 |"),
    (132, "H,H'\\text{ are incomparable under inclusion}"),
    (168, "Exactly four unordered pair orbits have this pure six-dimensional cokernel"),
    (207, "classical Hecke–Tate theorem"),
    (219, "\\boxed{m_{\\chi_3}(W)=m_{\\chi_{3'}}(W).}"),
    (234, "\\boxed{\\operatorname{tr}(Z\\rho(g))=20\\varepsilon(g).}"),
    (252, "a theorem about all structured rational geometry would be false"),
    (319, "S_P(\\varepsilon)=\\log\\frac{21115451}{2585}"),
    (349, "This uses meromorphy, not conjectural Artin entireness"),
    (357, "=\\frac{\\sqrt5}{5}."),
    (374, "It is not a product of independent prime-local admissibility sets"),
    (376, "**OPEN — first analytic wall:**"),
    (382, "T_p=a_pI"),
    (400, "F(\\zeta_p)\\equiv F(1)\\pmod{1-\\zeta_p}."),
    (416, "\\operatorname{Res}(\\Phi_p,\\Phi_r)=1,"),
    (430, "\\mathrm{id}_{M\\otimes N}=0."),
    (441, "The report therefore leaves Gate 4 OPEN"),
    (458, "Every permitted primitive is unchanged under reversal"),
    (475, "because \\(B_X\\) is globally sign invariant"),
    (508, "B(X)\\sim\\frac{4}{25}\\frac{X^2}{(\\log X)^2}."),
    (517, "It is not asserted to be another number-field Frobenius sequence"),
    (557, "that holds for \\(\\delta<1/2\\)"),
]
CARBON_ANCHORS = [
    (15, "Res}(\\Phi_p, \\Phi_{p\\ell}) = \\ell^{p-1}"),
    (36, "`25/28` lie in $\\mathrm{Cone}_{\\mathbb{Z}_{\\ge 0}}(\\mathrm{Mon}(A_5))$"),
    (47, "**PASS** (`PROVED`: $\\Gamma_{\\mathbb{R}}(s)$ replaces compact geometric"),
    (61, "CRT forces $F(1) \\equiv 274 \\equiv -111 \\pmod{385}$"),
    (62, "maps identically to $0 \\in \\widehat{\\mathbb{Z}[q]}$"),
    (79, "W_\\infty(\\Phi; \\rho_3) - W_\\infty(\\Phi; \\rho_{3'}) \\equiv 0"),
    (96, "(0, 1, 1, 2, 1)\\; [(C_2, C_5),\\,\\dim 19]"),
    (127, "**Theorem 5.1 (`PROVED`):**"),
    (132, "**Axiom Z2 (Non-Abelian Spectral / Converse Transfer"),
]

STAGES = ["custody", "a5_lattice", "integral_torsion", "euler_factors", "meromorphy", "habiro", "weil_bulk",
          "monomial_cone", "carbon_side", "atlas_screens", "privacy"]
ALWAYS_RERUN = {"custody", "privacy"}

H_COEF = [3, 13, -15, -18, -1, 1]  # h(T) = T^5 - T^4 - 18T^3 - 15T^2 + 13T + 3, low -> high
DISC_ROOT = 41959


class CheckError(AssertionError):
    """A mathematical, custody or privacy invariant failed."""


def check(cond, msg):
    if not cond:
        raise CheckError(msg)


def _alarm(_signum, _frame):
    raise TimeoutError("stage exceeded its 15 s SIGALRM budget")


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------- exact Q(sqrt5)
class QS5:
    """a + b*sqrt(5) with rational a, b."""
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a, self.b = Fr(a), Fr(b)

    @staticmethod
    def lift(x):
        return x if isinstance(x, QS5) else QS5(x)

    def __add__(self, o):
        o = QS5.lift(o)
        return QS5(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __sub__(self, o):
        o = QS5.lift(o)
        return QS5(self.a - o.a, self.b - o.b)

    def __rsub__(self, o):
        return QS5.lift(o) - self

    def __mul__(self, o):
        o = QS5.lift(o)
        return QS5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __neg__(self):
        return QS5(-self.a, -self.b)

    def div(self, q):
        return QS5(self.a / q, self.b / q)

    def __eq__(self, o):
        o = QS5.lift(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def as_int(self):
        check(self.b == 0 and self.a.denominator == 1, f"{self} is not a rational integer")
        return int(self.a)

    def __float__(self):
        return float(self.a) + float(self.b) * math.sqrt(5)

    def __repr__(self):
        return f"({self.a}+{self.b}*sqrt5)"


PHI = QS5(Fr(1, 2), Fr(1, 2))    # (1 + sqrt5)/2
PHIB = QS5(Fr(1, 2), Fr(-1, 2))  # (1 - sqrt5)/2
CLASSES = ["1A", "2A", "3A", "5A", "5B"]
CLASS_SIZE = {"1A": 1, "2A": 15, "3A": 20, "5A": 12, "5B": 12}
IRR = {  # 5A is the class of i -> i+1; chi3 takes the value phi there (a labelling, not a convention on h)
    "1": {"1A": QS5(1), "2A": QS5(1), "3A": QS5(1), "5A": QS5(1), "5B": QS5(1)},
    "3": {"1A": QS5(3), "2A": QS5(-1), "3A": QS5(0), "5A": PHI, "5B": PHIB},
    "3p": {"1A": QS5(3), "2A": QS5(-1), "3A": QS5(0), "5A": PHIB, "5B": PHI},
    "4": {"1A": QS5(4), "2A": QS5(0), "3A": QS5(1), "5A": QS5(-1), "5B": QS5(-1)},
    "5": {"1A": QS5(5), "2A": QS5(1), "3A": QS5(-1), "5A": QS5(0), "5B": QS5(0)},
}
IRR_ORDER = ["1", "3", "3p", "4", "5"]
IRR_DIM = (1, 3, 3, 4, 5)


def inner(f, g):
    """<f, g> over A5 for real-valued class functions given on CLASSES."""
    tot = QS5(0)
    for c in CLASSES:
        tot = tot + CLASS_SIZE[c] * f[c] * g[c]
    return tot.div(60)


# ---------------------------------------------------------------- the group A5
def _parity(p):
    return sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]) % 2


def _cycle_type(p):
    seen, out = set(), []
    for i in range(len(p)):
        if i not in seen:
            n, j = 0, i
            while j not in seen:
                seen.add(j)
                j = p[j]
                n += 1
            out.append(n)
    return tuple(sorted(out, reverse=True))


def build_a5():
    perms = sorted(p for p in permutations(range(5)) if _parity(p) == 0)
    idx = {p: i for i, p in enumerate(perms)}
    mul = [[idx[tuple(a[b[k]] for k in range(5))] for b in perms] for a in perms]  # (a*b)(k) = a(b(k))
    inv = []
    for a in perms:
        out = [0] * 5
        for k in range(5):
            out[a[k]] = k
        inv.append(idx[tuple(out)])
    e = idx[(0, 1, 2, 3, 4)]
    g0 = idx[(1, 2, 3, 4, 0)]
    cls5a = {mul[mul[x][g0]][inv[x]] for x in range(60)}
    cls = []
    for i, p in enumerate(perms):
        ct = _cycle_type(p)
        cls.append({(1, 1, 1, 1, 1): "1A", (2, 2, 1): "2A", (3, 1, 1): "3A"}.get(ct) or ("5A" if i in cls5a else "5B"))
    check(Counter(cls) == Counter({"1A": 1, "2A": 15, "3A": 20, "5A": 12, "5B": 12}), "A5 class sizes")

    def closure(gens):
        elems, frontier = {e}, [e]
        while frontier:
            nxt = []
            for x in frontier:
                for g in gens:
                    y = mul[x][g]
                    if y not in elems:
                        elems.add(y)
                        nxt.append(y)
            frontier = nxt
        return frozenset(elems)

    found = {frozenset([e]): ()}
    for g in range(60):
        for h in range(g, 60):
            s = closure((g, h))
            found.setdefault(s, (g, h))
    subs = sorted(found, key=lambda s: (len(s), sorted(s)))
    gens = [found[s] for s in subs]
    masks = [sum(1 << i for i in s) for s in subs]
    mask_idx = {m: k for k, m in enumerate(masks)}
    order_name = {1: "1", 2: "C2", 3: "C3", 4: "V4", 5: "C5", 6: "S3", 10: "D10", 12: "A4", 60: "A5"}
    names = [order_name[len(s)] for s in subs]
    by_order = sorted(range(len(subs)), key=lambda k: len(subs[k]))
    conj_sub = []
    for x in range(60):
        row = []
        for s in subs:
            row.append(mask_idx[sum(1 << mul[mul[x][h]][inv[x]] for h in s)])
        conj_sub.append(row)
    reps = {c: next(i for i in range(60) if cls[i] == c) for c in CLASSES}
    perm_char = []
    for k, s in enumerate(subs):
        ch = {}
        for c, g in reps.items():
            cnt = sum(1 for x in range(60) if (masks[k] >> mul[mul[inv[x]][g]][x]) & 1)
            check(cnt % len(s) == 0, "fixed-coset count")
            ch[c] = QS5(cnt // len(s))
        perm_char.append(ch)
    mult = [tuple(inner(ch, IRR[r]).as_int() for r in IRR_ORDER) for ch in perm_char]
    return {
        "perms": perms, "idx": idx, "mul": mul, "inv": inv, "e": e, "cls": cls, "closure": closure, "subs": subs,
        "gens": gens, "masks": masks, "mask_idx": mask_idx, "names": names, "by_order": by_order,
        "conj_sub": conj_sub, "perm_char": perm_char, "mult": mult,
    }


_A5 = None


def get_a5():
    global _A5
    if _A5 is None:
        _A5 = build_a5()
    return _A5


def join_meet(G, i, j):
    m = G["masks"]
    meet = G["mask_idx"][m[i] & m[j]]
    u = m[i] | m[j]
    cands = [k for k in G["by_order"] if (m[k] & u) == u]
    join = cands[0]
    check(all((m[k] & m[join]) == m[join] for k in cands), "join is not the least containing subgroup")
    return meet, join


def coker_vec(G, i, j):
    meet, join = join_meet(G, i, j)
    mu = G["mult"]
    return tuple(mu[meet][r] + mu[join][r] - mu[i][r] - mu[j][r] for r in range(5)), meet, join


# ---------------------------------------------------------------- stage: custody
def stage_custody(pins=None):
    pins = PINS if pins is None else pins
    out = {}
    for rel, (size, digest) in sorted(pins.items()):
        raw = (REPO / rel).read_bytes()
        check(len(raw) == size, f"{rel}: {len(raw)} bytes, pinned {size}")
        check(sha_bytes(raw) == digest, f"{rel}: SHA-256 differs from the pin")
        out[rel] = digest[:16]
    for rel, anchors in ((RESPONSE, RESPONSE_ANCHORS), (CARBON, CARBON_ANCHORS)):
        lines = (REPO / rel).read_text(encoding="utf-8").splitlines()
        for ln, lit in anchors:
            check(lit in lines[ln - 1], f"{rel}:{ln} lacks {lit!r}")
    return {"pinned": out, "response_anchors": len(RESPONSE_ANCHORS), "carbon_anchors": len(CARBON_ANCHORS)}


# ---------------------------------------------------------------- stage: a5_lattice
def stage_a5_lattice(expect=(59, 142, 81, 49, 1465, 28)):
    G = get_a5()
    subs, names, mu = G["subs"], G["names"], G["mult"]
    n = len(subs)
    hist = Counter(names)
    check(hist == Counter({"1": 1, "C2": 15, "C3": 10, "V4": 5, "C5": 6, "S3": 10, "D10": 6, "A4": 5, "A5": 1}),
          f"subgroup histogram {hist}")
    table = {}
    for k in range(n):
        table.setdefault(names[k], mu[k])
        check(mu[k] == table[names[k]], "permutation character depends on the conjugate")
        check(sum(a * d for a, d in zip(mu[k], IRR_DIM)) == 60 // len(subs[k]), "permutation degree")
    w16_table = {"1": (1, 3, 3, 4, 5), "C2": (1, 1, 1, 2, 3), "C3": (1, 1, 1, 2, 1), "V4": (1, 0, 0, 1, 2),
                 "C5": (1, 1, 1, 0, 1), "S3": (1, 0, 0, 1, 1), "D10": (1, 0, 0, 0, 1), "A4": (1, 0, 0, 1, 0),
                 "A5": (1, 0, 0, 0, 0)}
    check(table == w16_table, "W16-6P2 permutation-character table (response L88-L98)")
    a_val = {k: v[1] for k, v in table.items()}
    check(a_val == {"1": 3, "C2": 1, "C3": 1, "C5": 1, "V4": 0, "S3": 0, "D10": 0, "A4": 0, "A5": 0}, "a-function")
    cs = G["conj_sub"]
    ordered_canon, unordered_canon = {}, {}
    vecs, comparable_ct, incomparable_pairs = {}, 0, 0
    for i in range(n):
        for j in range(n):
            v, meet, join = coker_vec(G, i, j)
            vecs[(i, j)] = (v, meet, join)
            comp = meet in (i, j)
            check(v[0] == 0 and v[1] == v[2] and min(v) >= 0, f"cokernel vector {v}")
            check((v[1] > 0) == (not comp), f"incomparability criterion fails at {names[i]},{names[j]}")
            check(v[1] == a_val[names[meet]] + a_val[names[join]] - a_val[names[i]] - a_val[names[j]], "a-formula")
            dim = sum(a * d for a, d in zip(v, IRR_DIM))
            check(dim == 60 // len(subs[meet]) + 60 // len(subs[join]) - 60 // len(subs[i]) - 60 // len(subs[j]),
                  "cokernel dimension from exactness")
            if i < j and not comp:
                incomparable_pairs += 1
            ordered_canon[(i, j)] = min((cs[x][i], cs[x][j]) for x in range(60))
            unordered_canon[(i, j)] = min(tuple(sorted((cs[x][i], cs[x][j]))) for x in range(60))
    distinct = sorted({v for v, _, _ in vecs.values()})
    n_ord, n_unord = len(set(ordered_canon.values())), len(set(unordered_canon.values()))
    unord_orbits = defaultdict(list)
    for (i, j), c in unordered_canon.items():
        if i <= j:
            unord_orbits[c].append((i, j))
    incomp_orbits = [c for c in unord_orbits if vecs[c][1] not in c]
    swap_fixed = sum(1 for c in set(ordered_canon.values()) if ordered_canon[(c[1], c[0])] == c)
    got = (n, n_ord, n_unord, len(incomp_orbits), incomparable_pairs, len(distinct))
    check(got == tuple(expect), f"lattice counts {got} != {tuple(expect)}")
    check(n * (n + 1) // 2 == 1770 and n * n == 3481, "1,770 unordered (with equal) and 3,481 ordered pairs")
    check(2 * n_unord - n_ord == swap_fixed, "orbit bookkeeping: unordered = (ordered + swap-fixed)/2")
    pure = []
    for c, members in sorted(unord_orbits.items()):
        if vecs[c][0] == (0, 1, 1, 0, 0):
            i, j = c
            meet, join = vecs[c][1], vecs[c][2]
            pairs = sum(1 for (a, b) in members if a != b)
            pure.append((names[i], names[j], names[meet], names[join], pairs))
    pure.sort()
    check(pure == [("C2", "C2", "1", "D10", 30), ("C2", "C2", "1", "D10", 30), ("S3", "A4", "C3", "A5", 20),
                   ("V4", "S3", "C2", "A5", 30)], f"pure dim-6 orbits {pure}")
    # the explicit sharp pair of W16-6P2 (response L144-L148), 0-based points
    idx, closure = G["idx"], G["closure"]

    def P(cycles):
        p = list(range(5))
        for cyc in cycles:
            for a, b in zip(cyc, cyc[1:] + cyc[:1]):
                p[a] = b
        return idx[tuple(p)]
    H = closure((P([(2, 3, 4)]), P([(0, 1), (3, 4)])))
    K = closure((P([(2, 3, 4)]), P([(1, 2), (3, 4)])))
    hi, ki = G["mask_idx"][sum(1 << x for x in H)], G["mask_idx"][sum(1 << x for x in K)]
    v, meet, join = vecs[(hi, ki)]
    check((names[hi], names[ki], names[meet], names[join], v) == ("S3", "A4", "C3", "A5", (0, 1, 1, 0, 0)),
          "sharp pair S3, A4")
    image = tuple(mu[hi][r] + mu[ki][r] - mu[join][r] for r in range(5))
    check(image == (1, 0, 0, 2, 1) and mu[join] == (1, 0, 0, 0, 0), "kernel 1, image 1 + 2chi4 + chi5")
    _LATTICE.update({"vecs": vecs, "distinct": distinct, "unord_orbits": unord_orbits, "incomp": incomp_orbits,
                     "sharp": (hi, ki)})
    nonzero = [d for d in distinct if any(d)]
    return {"counts_59_142_81_49_1465_28": list(got), "swap_fixed_ordered_orbits": swap_fixed,
            "distinct_nonzero_vectors": len(nonzero), "pure_dim6_orbits": [list(p) for p in pure],
            "sharp_pair_dims_ker_im_coker": [1, 14, 6], "m3_eq_m3p_all_3481": True}


_LATTICE = {}


def lattice():
    if not _LATTICE:
        stage_a5_lattice()
    return _LATTICE


# ---------------------------------------------------------------- stage: integral_torsion
def elementary_divisor_check(rows):
    """Unimodular elimination on a sparse integer matrix (list of {col: val}).
    Returns (rank, leftover) where leftover is the list of nonzero rows that admit no unit pivot."""
    rows = [dict(r) for r in rows if r]
    col_rows = defaultdict(set)
    for ri, r in enumerate(rows):
        for c in r:
            col_rows[c].add(ri)
    alive = set(range(len(rows)))
    rank = 0
    while True:
        piv = None
        for ri in alive:
            for c, v in rows[ri].items():
                if v in (1, -1):
                    piv = (ri, c, v)
                    break
            if piv:
                break
        if piv is None:
            break
        ri, c, v = piv
        prow = rows[ri]
        alive.discard(ri)
        for c2 in prow:
            col_rows[c2].discard(ri)
        for rk in list(col_rows[c]):
            t = rows[rk][c] * v
            for c2, val in prow.items():
                nv = rows[rk].get(c2, 0) - t * val
                if nv:
                    rows[rk][c2] = nv
                    col_rows[c2].add(rk)
                else:
                    rows[rk].pop(c2, None)
                    col_rows[c2].discard(rk)
            if not rows[rk]:
                alive.discard(rk)
        rank += 1
    leftover = [rows[ri] for ri in alive if rows[ri]]
    return rank, leftover


def incidence_rows(G, i, j):
    """Rows of Phi(u, v) = pi_H^* u - pi_H'^* v in the coset bases: one row per coset xI."""
    mul, subs = G["mul"], G["subs"]
    meet, _ = join_meet(G, i, j)

    def coset_ids(k):
        ids, cur = {}, 0
        for x in range(60):
            if x not in ids:
                for h in subs[k]:
                    ids[mul[x][h]] = cur
                cur += 1
        return ids, cur
    ch, nh = coset_ids(i)
    ck, nk = coset_ids(j)
    cm, nm = coset_ids(meet)
    rep = {}
    for x in range(60):
        rep.setdefault(cm[x], x)
    rows = []
    edges = set()
    for e_id in range(nm):
        x = rep[e_id]
        a, b = ch[x], ck[x]
        check((a, b) not in edges, "multiple edge: the incidence graph is not simple")
        edges.add((a, b))
        rows.append({("H", a): 1, ("K", b): -1})
    return rows, nh, nk, nm


def stage_integral_torsion(plant_negative=True):
    G = get_a5()
    L = lattice()
    names = G["names"]
    done = []
    for c in sorted(L["incomp"]):
        i, j = c
        v, meet, join = L["vecs"][c]
        rows, nh, nk, nm = incidence_rows(G, i, j)
        rank, leftover = elementary_divisor_check(rows)
        nj = 60 // len(G["subs"][join])
        check(not leftover, f"non-unit elementary divisor on {names[i]},{names[j]}")
        check(rank == nh + nk - nj, f"rank {rank} != |G/H|+|G/H'|-|G/J| on {names[i]},{names[j]}")
        dim = sum(a * d for a, d in zip(v, IRR_DIM))
        check(nm - rank == dim, "free cokernel rank equals the character dimension")
        done.append((names[i], names[j], nm, nh + nk, rank, nm - rank))
    check(len(done) == 49, f"{len(done)} incomparable orbits")
    negatives = {}
    if plant_negative:
        # (a) a 2x2 matrix with determinant -2: one elementary divisor 2
        rank, left = elementary_divisor_check([{0: 1, 1: 1}, {0: 1, 1: -1}])
        negatives["det_minus_2"] = bool(left)
        check(left, "planted Z/2 not detected (2x2)")
        # (b) the sharp pair's incidence matrix with one edge sign flipped (an unbalanced signed cycle)
        i, j = L["sharp"]
        rows, nh, nk, nm = incidence_rows(G, i, j)
        rows[0] = {k: 1 for k in rows[0]}
        rank, left = elementary_divisor_check(rows)
        negatives["flipped_edge_sign"] = bool(left)
        check(left, "planted signed-cycle torsion not detected")
        g = 0
        for r in left:
            for val in r.values():
                g = gcd(g, abs(val))
        check(g == 2, f"planted torsion has gcd {g}, expected 2")
    biggest = max(done, key=lambda t: t[2] + t[3])
    return {"incomparable_orbits_checked": len(done), "all_torsion_free": True,
            "largest_matrix_rows_cols": [biggest[2], biggest[3]], "negative_controls_detected": negatives}


# ---------------------------------------------------------------- polynomial arithmetic in Z[T]/(h)
def pmul(a, b, mod=None):
    res = [0] * 9
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] += x * y
    for k in range(8, 4, -1):
        c = res[k]
        if c:
            for t in range(6):
                res[k - 5 + t] -= c * H_COEF[t]
    out = res[:5]
    return [x % mod for x in out] if mod else out


def ppow(a, e, mod=None):
    out, cur = [1, 0, 0, 0, 0], list(a)
    while e:
        if e & 1:
            out = pmul(out, cur, mod)
        e >>= 1
        if e:
            cur = pmul(cur, cur, mod)
    return out


def pcompose(f, g, mod=None):
    """f(g) in Z[T]/(h): f, g as residues."""
    out = [0] * 5
    for c in reversed(f):
        out = pmul(out, g, mod)
        out[0] += c
        if mod:
            out[0] %= mod
    return out


def vandermonde(orbit, mod=None):
    v = [1, 0, 0, 0, 0]
    for i in range(5):
        for j in range(i + 1, 5):
            d = [x - y for x, y in zip(orbit[j], orbit[i])]
            v = pmul(v, [x % mod for x in d] if mod else d, mod)
    return v


def poly_gcd_deg_mod(a, b, p):
    """degree of gcd of two polynomials over F_p (coefficient lists low -> high)."""
    def trim(x):
        x = [c % p for c in x]
        while x and x[-1] == 0:
            x.pop()
        return x
    a, b = trim(a), trim(b)
    while b:
        inv = pow(b[-1], p - 2, p)
        while len(a) >= len(b):
            if not a:
                break
            f = a[-1] * inv % p
            sh = len(a) - len(b)
            for k in range(len(b)):
                a[sh + k] = (a[sh + k] - f * b[k]) % p
            a = trim(a)
        a, b = b, a
    return len(a) - 1


def frob_class(p):
    """Cycle type of Frobenius at an odd (or 2) unramified prime p, and the oriented sign for odd 5-cycles."""
    x = [0, 1, 0, 0, 0]
    xp = ppow(x, p, p)
    hp = [c % p for c in H_COEF]
    r = []
    cur = xp
    for k in range(1, 4):
        g = [(c - (1 if t == 1 else 0)) % p for t, c in enumerate(cur)]
        r.append(poly_gcd_deg_mod(hp, g, p) if any(g) else 5)
        cur = pcompose(cur, xp, p)
    r1, r2, r3 = r
    if r1 == 5:
        return "1A", 0
    if (r1, r2) == (1, 5):
        return "2A", 0
    if (r1, r2, r3) == (2, 2, 5):
        return "3A", 0
    check((r1, r2, r3) == (0, 0, 0), f"cycle type at p={p} is not in A5: {(r1, r2, r3)}")
    if p == 2:
        return "5", eps_two_adic()
    orb, cur = [x], x
    for _ in range(4):
        cur = pcompose(cur, xp, p)
        orb.append(cur)
    check(pcompose(cur, xp, p) == x, f"Frobenius order 5 at {p}")
    v = vandermonde(orb, p)
    check(v[1:] == [0, 0, 0, 0], f"Vandermonde not scalar mod {p}")
    if v[0] == DISC_ROOT % p:
        return "5", 1
    check(v[0] == (-DISC_ROOT) % p, f"Vandermonde {v[0]} is not +-41959 mod {p}")
    return "5", -1


def eps_two_adic():
    """Oriented sign at p = 2 from the Frobenius lift on (Z/4)[T]/(h) (reduction mod 2 cannot see the sign)."""
    m = 4
    x = [0, 1, 0, 0, 0]
    r0 = pmul(x, x, m)
    hr0 = [0] * 5
    for c in reversed(H_COEF):
        hr0 = pmul(hr0, r0, m)
        hr0[0] = (hr0[0] + c) % m
    check(all(c % 2 == 0 for c in hr0), "T^2 is a root mod 2")
    dh = [13, -30, -54, -4, 5]
    d0 = [0] * 5
    for c in reversed(dh):
        d0 = pmul(d0, r0, 2)
        d0[0] = (d0[0] + c) % 2
    inv = ppow(d0, 30, 2)
    check(pmul(inv, d0, 2) == [1, 0, 0, 0, 0], "h'(T^2) inverse in F_32")
    r1 = [(a - b) % m for a, b in zip(r0, pmul(hr0, inv, m))]
    hr1 = [0] * 5
    for c in reversed(H_COEF):
        hr1 = pmul(hr1, r1, m)
        hr1[0] = (hr1[0] + c) % m
    check(hr1 == [0] * 5, "Hensel lift of Frobenius mod 4")
    orb, cur = [x], x
    for _ in range(4):
        cur = pcompose(cur, r1, m)
        orb.append(cur)
    check(pcompose(cur, r1, m) == x, "Frobenius lift has order 5 mod 4")
    v = vandermonde(orb, m)
    check(v[1:] == [0, 0, 0, 0] and v[0] in (1, 3), f"2-adic Vandermonde {v}")
    return 1 if v[0] == DISC_ROOT % 4 else -1


# ---------------------------------------------------------------- stage: euler_factors
def eta_11a1(limit):
    coef = [0] * (limit + 1)
    coef[1] = 1  # q * prod (1-q^n)^2 (1-q^{11n})^2
    for n in range(1, limit + 1):
        for step, power in ((n, 2), (11 * n, 2)):
            if step > limit:
                continue
            for _ in range(power):
                for k in range(limit, step - 1, -1):
                    coef[k] -= coef[k - step]
    return coef


def count_11a1(p):
    """projective points of y^2 + y = x^3 - x^2 - 10x - 20 over F_p."""
    sq = Counter((y * y + y) % p for y in range(p))
    return 1 + sum(sq[(x ** 3 - x ** 2 - 10 * x - 20) % p] for x in range(p))


def stage_euler_factors(disc_root=DISC_ROOT):
    T = sp.Symbol("T")
    h = sum(c * T ** k for k, c in enumerate(H_COEF))
    check(sp.discriminant(h, T) == disc_root ** 2 and sp.isprime(disc_root), "disc(h) = 41959^2, 41959 prime")
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]
    w16 = {5: ("5B", -1, 1, 5), 7: ("5A", 1, -2, 10), 11: ("5B", -1, 1, 11), 13: ("3A", 0, 4, 10),
           17: ("2A", 0, -2, 20), 19: ("3A", 0, 0, 20), 23: ("2A", 0, -1, 25), 29: ("5A", 1, 0, 30),
           31: ("3A", 0, 7, 25), 37: ("3A", 0, 3, 35), 41: ("5A", 1, -8, 50), 43: ("5A", 1, -6, 50),
           47: ("5B", -1, 8, 40), 53: ("3A", 0, -6, 60), 59: ("5A", 1, 5, 55)}
    a = eta_11a1(130)
    G = get_a5()
    L = lattice()
    hi, ki = L["sharp"]
    _, meet, join = L["vecs"][(hi, ki)]
    mul, subs = G["mul"], G["subs"]
    rep = {c: next(i for i in range(60) if G["cls"][i] == c) for c in CLASSES}

    def cycle_poly(g, k):
        cos, seen, polys = {}, set(), []
        cur = 0
        for x in range(60):
            if x not in cos:
                for hh in subs[k]:
                    cos[mul[x][hh]] = cur
                cur += 1
        reps = {}
        for x in range(60):
            reps.setdefault(cos[x], x)
        for c0 in range(cur):
            if c0 in seen:
                continue
            n, c1 = 0, c0
            while c1 not in seen:
                seen.add(c1)
                c1 = cos[mul[g][reps[c1]]]
                n += 1
            polys.append(n)
        z = sp.Symbol("z")
        return sp.expand(sp.prod([1 - z ** n for n in polys]))
    z = sp.Symbol("z")
    D = {"5": sp.expand((1 - z) * (1 - z ** 5)), "3A": sp.expand((1 - z ** 3) ** 2),
         "2A": sp.expand((1 - z) ** 2 * (1 + z) ** 4), "1A": sp.expand((1 - z) ** 6)}
    table = {}
    for p in primes:
        ctype, eps = frob_class(p)
        lab = ctype if ctype != "5" else ("5A" if eps == 1 else "5B")
        if ctype == "5":
            for k in (2, 3, 4):  # (k/5) law: reading the orbit with step k multiplies the Vandermonde by (k/5)
                xp = ppow([0, 1, 0, 0, 0], p, p)
                step = [0, 1, 0, 0, 0]
                for _ in range(k):
                    step = pcompose(step, xp, p)
                orb, cur = [[0, 1, 0, 0, 0]], [0, 1, 0, 0, 0]
                for _ in range(4):
                    cur = pcompose(cur, step, p)
                    orb.append(cur)
                vk = vandermonde(orb, p)[0]
                check(vk == (int(sp.jacobi_symbol(k, 5)) * eps * disc_root) % p, f"(k/5) law at p={p}, k={k}")
        g = rep[lab]
        num = sp.expand(cycle_poly(g, meet) * cycle_poly(g, join))
        den = sp.expand(cycle_poly(g, hi) * cycle_poly(g, ki))
        key = "5" if ctype == "5" else ctype
        check(sp.expand(num - D[key] * den) == 0, f"sharp-quotient local factor at p={p}")
        if lab in ("5A", "5B"):
            other = rep["5B" if lab == "5A" else "5A"]
            check(sp.expand(cycle_poly(other, meet) * cycle_poly(other, join) - num) == 0, "5A/5B factors equal")
        ap = a[p] if p != 11 else 1
        cnt = count_11a1(p)
        if p != 11:
            check(cnt == p + 1 - a[p], f"11a1 point count at {p}")
        table[p] = (lab, eps, ap, cnt)
    check(table == w16, f"prime table differs from W16-6P2 L288-L302: {table}")
    # the node at 11 and its split tangent cone
    sing = [(x, y) for x in range(11) for y in range(11)
            if (y * y + y - (x ** 3 - x ** 2 - 10 * x - 20)) % 11 == 0 and (-3 * x * x + 2 * x + 10) % 11 == 0
            and (2 * y + 1) % 11 == 0]
    check(sing == [(5, 5)], f"singular points mod 11: {sing}")
    check(((-3 * 5 + 1) - (-3)) % 11 == 0 and pow(3, 5, 11) == 1, "tangent cone v^2 - 3u^2, 3 a square mod 11")
    check(a[11] == 1 and a[121] == 1, "split multiplicative: a_11 = a_121 = 1")
    a1, a2, a3, a4, a6 = 0, -1, 1, -10, -20
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4, c6 = b2 * b2 - 24 * b4, -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    check((c4, c6, disc) == (496, 20008, -11 ** 5), "11a1 invariants")
    plus = [p for p in primes if table[p][1] == 1]
    minus = [p for p in primes if table[p][1] == -1]
    check(math.prod(plus) == 21115451 and math.prod(minus) == 2585, "S_P = log(21115451/2585)")
    check(sorted(plus + minus) == [5, 7, 11, 29, 41, 43, 47, 59], "five-cycle primes of P")
    check([p for p in primes if table[p][2] == 0] == [19, 29] and table[19][1] == 0 and table[29][1] == 1,
          "a_p = 0 at 19 and 29 with orientations 0 and +1")
    return {"table_matches_w16_6p2": True, "S_P_num_den": [21115451, 2585], "node_11": [5, 5],
            "c4_c6_disc": [c4, c6, disc], "k5_law_checked_primes": len(plus + minus)}


# ---------------------------------------------------------------- stage: meromorphy
_CENSUS = {}


def census(limit=20000):
    if _CENSUS.get("limit") == limit:
        return _CENSUS["rows"]
    rows = []
    for p in sp.primerange(2, limit):
        p = int(p)
        ctype, eps = frob_class(p)
        rows.append((p, ctype if ctype != "5" else ("5A" if eps == 1 else "5B"), eps))
    _CENSUS.update({"limit": limit, "rows": rows})
    return rows


def stage_meromorphy(expected_c=QS5(0, Fr(1, 5)), census_limit=20000):
    # exact residue algebra on the unlabelled class densities 1/60, 15/60, 20/60, 24/60
    dens = {"1A": Fr(1, 60), "2A": Fr(15, 60), "3A": Fr(20, 60), "5": Fr(24, 60)}
    tr_plus = {"1A": QS5(3), "2A": QS5(-1), "3A": QS5(0), "5": PHI}
    c = QS5(0)
    for k in dens:
        c = c + dens[k] * tr_plus[k]
    check(c == expected_c, f"all-positive residue {c} != {expected_c}")
    c2 = c * c
    check(c2.b == 0 and c2.a == Fr(1, 5), "c^2 = 1/5")
    check(not (sp.sqrt(sp.Rational(1, 5)).is_rational), "sqrt(1/5) irrational: the residue is not an integer")
    actual = QS5(Fr(3, 60) - Fr(15, 60)) + Fr(12, 60) * PHI + Fr(12, 60) * PHIB
    check(actual == QS5(0) and inner(IRR["3"], IRR["1"]) == QS5(0), "actual labelled residue 0 = <chi3, 1>")
    dp, dm = sp.symbols("dp dm", nonnegative=True)
    c_sig = sp.Rational(3, 60) - sp.Rational(15, 60) + dp * (1 + sp.sqrt(5)) / 2 + dm * (1 - sp.sqrt(5)) / 2
    c_sig = sp.expand(c_sig.subs(dm, sp.Rational(2, 5) - dp))
    check(sp.simplify(c_sig - (2 * dp - sp.Rational(2, 5)) * sp.sqrt(5) / 2) == 0, "c_sigma = (d+ - d-) sqrt5/2")
    check(sp.sqrt(5) / 5 < 1, "|c_sigma| <= sqrt5/5 < 1 forces c_sigma = 0, i.e. d+ = d-")
    # census below the limit, against the record (wiki page 07, W10-06 lineage)
    rows = census(census_limit)
    cnt = Counter(lab for _, lab, _ in rows)
    lp = {p: log(p) for p, _, _ in rows}
    oriented = sum(e * lp[p] for p, _, e in rows if e)
    oriented_odd = sum(e * lp[p] for p, _, e in rows if e and p > 2)
    eps2 = next(e for p, _, e in rows if p == 2)
    phi_f, phib_f = float(PHI), float(PHIB)
    trace_plus = {"1A": 3.0, "2A": -1.0, "3A": 0.0, "5A": phi_f, "5B": phi_f}
    trace_true = {"1A": 3.0, "2A": -1.0, "3A": 0.0, "5A": phi_f, "5B": phib_f}
    X = float(census_limit)
    m_plus = sum(trace_plus[lab] * lp[p] for p, lab, _ in rows) / X
    m_true = sum(trace_true[lab] * lp[p] for p, lab, _ in rows) / X
    # greedy scaling countermodel on the actual five-cycle support (prefix kept)
    support = [(p, e) for p, lab, e in rows if lab in ("5A", "5B")]
    prefix = 4
    S = sum(e * lp[p] for p, e in support[:prefix])
    W = sum(lp[p] for p, _ in support[:prefix])
    F = lambda w: w / log(math.e + w)  # noqa: E731
    C = S - F(W)
    worst, wmax, nplus, nminus = 0.0, 0.0, 0, 0
    for p, _ in support[prefix:]:
        w = lp[p]
        W += w
        wmax = max(wmax, w)
        target = F(W) + C
        s = 1 if S < target else -1
        S += s * w
        nplus += s == 1
        nminus += s == -1
        err = abs(S - target)
        worst = max(worst, err / wmax)
        check(err <= wmax + 1e-9, f"greedy bound |S_n - T_n| <= max w_k fails at p={p}")
    # every chosen trace splits as (chi3 + chi3')/2 + sigma sqrt5/2 on five-cycles: the A_mer criterion
    for c in CLASSES:
        for sig in (1, -1):
            chosen = IRR["3"][c] if (c != "5B" and sig == 1) or (c == "5B" and sig == -1) else IRR["3p"][c]
            if c in ("5A", "5B"):
                chosen = PHI if sig == 1 else PHIB
            five = c in ("5A", "5B")
            check(chosen == (IRR["3"][c] + IRR["3p"][c]).div(2) + (QS5(0, Fr(sig, 2)) if five else QS5(0)),
                  "trace = (chi3 + chi3')/2 + sigma sqrt5/2")
    # oscillating target kappa W^beta cos(gamma log W): |F'| <= 1, Mellin poles only at beta +- i gamma
    beta, gamma = 0.9, 3.0
    kappa = 1.0 / math.hypot(beta, gamma)
    G = lambda w: kappa * w ** beta * math.cos(gamma * log(w))  # noqa: E731
    S2 = sum(e * lp[p] for p, e in support[:prefix])
    W2 = sum(lp[p] for p, _ in support[:prefix])
    C2 = S2 - G(W2)
    wmax2, peak, swaps, last = 0.0, 0.0, 0, 0
    for p, _ in support[prefix:]:
        w = lp[p]
        W2 += w
        wmax2 = max(wmax2, w)
        tgt = G(W2) + C2
        S2 += w if S2 < tgt else -w
        check(abs(S2 - tgt) <= wmax2 + 1e-9, "oscillating greedy bound")
        peak = max(peak, abs(S2) / W2 ** beta)
        sgn = (S2 > 0) - (S2 < 0)
        if sgn and sgn != last:
            swaps += 1
            last = sgn
    for w in [1.0, 2.0, 10.0, 1e3, 1e6, 1e12]:
        dG = kappa * w ** (beta - 1) * (beta * math.cos(gamma * log(w)) - gamma * math.sin(gamma * log(w)))
        check(abs(dG) <= 1.0, "|F'| <= 1 for the oscillating target")
    Dg = sum(lp[p] ** 2 for p, _ in support)
    B = S * S - Dg
    ratio = B / (X * X / log(X) ** 2)
    for w in [0.0, 0.5, 1.0, 10.0, 1e3, 1e6, 1e12]:
        Lw = log(math.e + w)
        dF = (Lw - w / (math.e + w)) / Lw ** 2
        check(0.0 <= dF <= 1.0, "0 <= F' <= 1")
    # diagonal domination: X log X = O(X^(2-2delta) (log X)^(2A)) iff delta < 1/2 or (delta = 1/2 and A >= 1/2)
    def dominated(delta, A):
        e_x, e_l = 1 - (2 - 2 * delta), 1 - 2 * A
        return e_x < 0 or (e_x == 0 and e_l <= 0)
    grid = {(Fr(1, 4), Fr(0)): True, (Fr(1, 2), Fr(1, 2)): True, (Fr(1, 2), Fr(1, 4)): False,
            (Fr(1, 2), Fr(1)): True, (Fr(3, 4), Fr(1)): False, (Fr(3, 4), Fr(5)): False}
    for (dl, A), want in grid.items():
        check(dominated(dl, A) == want, f"domination at delta={dl}, A={A}")
        val = lambda xs: log(xs) + log(log(xs)) - ((2 - 2 * float(dl)) * log(xs) + 2 * float(A) * log(log(xs)))  # noqa
        check((val(1e100) - val(1e50) <= 1e-9) == want, "log-ratio D/B is non-increasing between 1e50 and 1e100")
    return {"residue_all_positive": "sqrt5/5", "residue_actual": 0, "census_limit": census_limit,
            "census_1A_2A_3A_5A_5B": [cnt["1A"], cnt["2A"], cnt["3A"], cnt["5A"], cnt["5B"]],
            "eps_2": eps2, "oriented_sum": round(oriented, 4), "oriented_sum_odd": round(oriented_odd, 4),
            "first_moment_all_positive": round(m_plus, 4), "first_moment_true": round(m_true, 4),
            "greedy": {"n": len(support), "plus": nplus, "minus": nminus, "S": round(S, 2), "W": round(W, 2),
                       "D": round(Dg, 1), "B_over_X2_log2": round(ratio, 4), "max_err_over_wmax": round(worst, 4)},
            "oscillating": {"beta": beta, "gamma": gamma, "peak_abs_S_over_W_beta": round(peak, 4),
                            "sign_changes": swaps, "S_end": round(S2, 2)}}


# ---------------------------------------------------------------- stage: habiro
def stage_habiro(expected_crt=111):
    q = sp.Symbol("q")
    cyc = lambda n: sp.Poly(sp.cyclotomic_poly(n, q), q)  # noqa: E731

    def res(a, b):
        return int(sp.resultant(a.as_expr(), b.as_expr(), q))
    for p, r in ((2, 3), (3, 5), (5, 7), (5, 11), (7, 11), (2, 13)):
        check(abs(res(cyc(p), cyc(r))) == 1, f"Res(Phi_{p}, Phi_{r}) = +-1")
    bridges = {}
    for p, l in ((2, 3), (3, 5), (5, 7), (5, 11), (7, 11)):
        r1 = abs(res(cyc(p), cyc(p * l)))
        r2 = abs(res(cyc(l), cyc(p * l)))
        check(r1 == l ** (p - 1) and r2 == p ** (l - 1), f"bridge resultants at ({p},{l})")
        bridges[f"{p}x{l}"] = [r1, r2]
    for p in (3, 5, 7, 11, 13):
        prod = sp.Integer(1)
        for k in range(1, p):
            prod = sp.rem(sp.expand(prod * (1 - q ** k)), sp.cyclotomic_poly(p, q), q)
        check(prod == p, f"(q)_{p - 1}(zeta_{p}) = {p}")
    # constant-at-1 collapse and the jet law, via v_p(Norm) = v_(1-zeta_p)
    import random
    rng = random.Random(20261211)
    poch = [sp.Integer(1)]
    for k in range(1, 8):
        poch.append(sp.expand(poch[-1] * (1 - q ** k)))
    jet_rows = []
    for trial in range(3):
        Fq = sum(sp.expand(sum(rng.randint(-9, 9) * q ** d for d in range(3)) * poch[n]) for n in range(7))
        Fp = sp.Poly(Fq, q)
        coeffs = Fp.all_coeffs()[::-1]
        taylor = [sum(cf * comb(i, k) for i, cf in enumerate(coeffs)) for k in range(6)]
        check(taylor[0] == Fq.subs(q, 1), "c_0 = F(1)")
        for p in (7, 11, 13):
            for m in range(0, 4):
                Tm = sum(taylor[k] * (q - 1) ** k for k in range(m + 1))
                G = sp.rem(sp.expand(Fq - Tm), sp.cyclotomic_poly(p, q), q)
                N = int(sp.resultant(sp.cyclotomic_poly(p, q), G, q)) if G != 0 else 0
                vp = math.inf if N == 0 else sp.multiplicity(p, N)
                check(vp >= m + 1, f"jet law: v(F - T_m) >= m+1 at p={p}, m={m}")
                if m >= 1 and taylor[m] % p:
                    Tm1 = sum(taylor[k] * (q - 1) ** k for k in range(m))
                    G1 = sp.rem(sp.expand(Fq - Tm1), sp.cyclotomic_poly(p, q), q)
                    N1 = int(sp.resultant(sp.cyclotomic_poly(p, q), G1, q))
                    check(sp.multiplicity(p, N1) == m, "m coefficients fix only the residue mod (1-zeta)^m")
                    jet_rows.append((trial, p, m))
    # CRT on {5, 7, 11} with signs (-, +, -) and the eventual-constancy lemma
    sols = [x for x in range(385) if x % 5 == 4 and x % 7 == 1 and x % 11 == 10]
    check(sols == [274] and min(abs(274 - 385 * k) for k in range(-2, 3)) == expected_crt, "CRT 274 = -111 mod 385")
    for c0 in range(-40, 41):
        for p in sp.primerange(2 * abs(c0) + 3, 200):
            hits = [s for s in (-1, 1) if (s - c0) % p == 0]
            check(hits == ([c0] if c0 in (-1, 1) else []), "finite-valued evaluations are eventually F(1)")
    # colength: Z[q]/((q)_N) is free of rank C(N+1, 2)
    for N in range(1, 61):
        check(sum(int(sp.totient(d)) * (N // d) for d in range(1, N + 1)) == comb(N + 1, 2), "sum phi(d)[N/d]")
    for N in range(1, 8):
        P = sp.Poly(poch[N], q)
        check(P.degree() == comb(N + 1, 2) and abs(P.LC()) == 1, "(q)_N monic up to sign of degree C(N+1,2)")
    # the "11a1 -> 0" statement is a truncation artifact, not a ring map
    pent = sp.Poly(sp.expand(sp.prod([1 - q ** k for k in range(1, 30)])), q).all_coeffs()[::-1]
    check(pent[0] == 1, "(q;q)_inf has constant term 1: a unit of Z[[q]]")
    for M in (1, 2, 3, 4):
        for N in (M, M + 2):
            eta_trunc = sp.expand(q * poch[N] ** 2 * sp.prod([1 - q ** (11 * k) for k in range(1, N + 1)]) ** 2)
            check(sp.rem(eta_trunc, poch[M], q) == 0 and sp.rem(poch[N], poch[M], q) == 0,
                  "product truncations lie in ((q)_M) for N >= M")
    a = eta_11a1(1331)
    check(a[11] == 1 and a[121] == 1 and a[1331] == 1, "a_{11^k} = 1")
    partial = [sum(a[1:n + 1]) for n in (10, 11, 120, 121, 1330, 1331)]
    check(partial[1] - partial[0] == 1 and partial[3] - partial[2] == 1 and partial[5] - partial[4] == 1,
          "the q = 1 image of the q-adic partial sums moves at every 11^k: no Habiro limit")
    pent_partial = [sum(pent[:n + 1]) for n in range(0, 26)]
    check(len(set(pent_partial[10:])) > 1, "partial sums of the unit (q;q)_inf do not settle at q = 1")
    # residue-field decoder over R = Z[T]/(h): the q = 1 value T reduces to alpha in F_{p^5}
    decoded = 0
    for p in sp.primerange(3, 200):
        p = int(p)
        ctype, eps = frob_class(p)
        if ctype != "5":
            continue
        xp = ppow([0, 1, 0, 0, 0], p, p)
        orb, cur = [[0, 1, 0, 0, 0]], [0, 1, 0, 0, 0]
        for _ in range(4):
            cur = pcompose(cur, xp, p)
            orb.append(cur)
        base = vandermonde(orb, p)
        for k in range(1, 5):
            rot = orb[k:] + orb[:k]
            check(vandermonde(rot, p) == base, "the decoder does not depend on the chosen root")
        check(base[0] == (eps * DISC_ROOT) % p, "decoder reads eps_p * 41959")
        decoded += 1
    return {"bridge_resultants": bridges, "jet_law_offbyone_witnesses": len(jet_rows), "crt": [274, -expected_crt],
            "colength_checked_to": 60, "truncation_artifact": True, "decoded_five_cycle_primes_lt_200": decoded}


# ---------------------------------------------------------------- stage: weil_bulk
def zeta5_vec(exps):
    """sum of zeta5^e over a list of exponents, normalised so the zeta^4 coefficient is 0."""
    v = [0] * 5
    for e, c in exps:
        v[e % 5] += c
    return tuple(x - v[4] for x in v[:4])


def stage_weil_bulk(expected_ind=((0, 1, 0, 1, 1), (0, 0, 1, 1, 1))):
    T = sp.Symbol("T")
    h = sum(c * T ** k for k, c in enumerate(H_COEF))
    check(sp.Poly(h, T).count_roots() == 5, "Sturm: five real roots, L_h totally real")
    roots = sorted(float(r) for r in sp.Poly(h, T).nroots())
    check([round(r, 4) for r in roots] == [-2.923, -1.5824, -0.1966, 0.6536, 5.0484], f"roots {roots}")
    check(all(abs(abs(r) - 1) > 0.1 and abs(r) > 0.1 for r in roots), "no root at 0 or +-1")
    # Frobenius reciprocity on C5 = <g>, g in 5A: chi3(g^k) = 1 + z^k + z^-k, chi3'(g^k) = 1 + z^2k + z^-2k
    chars = {
        "1": lambda k: [(0, 1)],
        "3": lambda k: [(0, 1), (k, 1), (-k, 1)],
        "3p": lambda k: [(0, 1), (2 * k, 1), (-2 * k, 1)],
        "4": lambda k: [(0, 4)] if k % 5 == 0 else [(0, -1)],
        "5": lambda k: [(0, 5)] if k % 5 == 0 else [],
    }
    ind = []
    for j in (1, 2):
        row = []
        for r in IRR_ORDER:
            tot = []
            for k in range(5):
                tot += [(e - j * k, c) for e, c in chars[r](k)]
            v = zeta5_vec(tot)
            check(v[1:] == (0, 0, 0) and v[0] % 5 == 0, "integral Frobenius reciprocity")
            row.append(v[0] // 5)
        ind.append(tuple(row))
    check(tuple(ind) == tuple(expected_ind), f"Ind_C5 xi_1, xi_2 = {ind}")
    check(tuple(a - b for a, b in zip(*ind)) == (0, 1, -1, 0, 0), "Ind(xi_1 - xi_2) = chi3 - chi3'")
    check(IRR["3"]["5A"] - IRR["3p"]["5A"] == QS5(0, 1) and IRR["3"]["5B"] - IRR["3p"]["5B"] == QS5(0, -1)
          and all(IRR["3"][c] == IRR["3p"][c] for c in ("1A", "2A", "3A")), "chi3 - chi3' = sqrt5 eps")
    G = get_a5()
    for s in G["subs"]:
        d3 = sum((IRR["3"][G["cls"][x]] for x in s), QS5(0)).div(len(s)).as_int()
        d3p = sum((IRR["3p"][G["cls"][x]] for x in s), QS5(0)).div(len(s)).as_int()
        check(d3 == d3p, "dim V3^H = dim V3'^H")
    # ramification at 41959: the index of Z[alpha] is 1 (Minkowski), so the factorisation of h mod 41959 is exact
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        fl = sp.factor_list(h, T, modulus=DISC_ROOT)[1]
    pattern = sorted((int(sp.degree(f, T)), int(e)) for f, e in fl)
    if pattern == [(1, 1), (1, 2), (1, 2)]:
        inertia = "C2"
    elif pattern == [(1, 1), (1, 1), (1, 3)]:
        inertia = "C3"
    elif pattern == [(1, 1), (2, 2)]:
        inertia = "C2"
    else:
        raise CheckError(f"unexpected factorisation mod 41959: {pattern}")
    Isub = next(k for k, s in enumerate(G["subs"]) if G["names"][k] == inertia)
    norm = [x for x in range(60) if G["conj_sub"][x][Isub] == Isub]
    N_order = len(norm)
    codim = {r: 3 - sum((IRR[r][G["cls"][x]] for x in G["subs"][Isub]), QS5(0)).div(len(G["subs"][Isub])).as_int()
             for r in ("3", "3p")}
    check(codim["3"] == codim["3p"] == 2, "tame conductor exponent 2 for both")
    check(all(G["cls"][x] not in ("5A", "5B") for x in norm), "decomposition group has no 5-cycle")
    # the central operator Z = sum(5A) - sum(5B)
    scal = {r: (12 * IRR[r]["5A"] - 12 * IRR[r]["5B"]).div(IRR_DIM[IRR_ORDER.index(r)]) for r in IRR_ORDER}
    check(scal["3"] == QS5(0, 4) and scal["3p"] == QS5(0, -4) and all(scal[r] == QS5(0) for r in ("1", "4", "5")),
          "Z acts by +-4 sqrt5 on chi3, chi3' and by 0 elsewhere")
    eps = {"1A": 0, "2A": 0, "3A": 0, "5A": 1, "5B": -1}
    for c in CLASSES:
        check(scal["3"] * IRR["3"][c] + scal["3p"] * IRR["3p"][c] == QS5(20 * eps[c]), "tr(Z rho6(g)) = 20 eps(g)")
    return {"real_roots": [round(r, 4) for r in roots], "ind_xi1": list(ind[0]), "ind_xi2": list(ind[1]),
            "dimV3H_eq_dimV3pH_59": True, "factorisation_41959": pattern, "inertia": inertia,
            "normaliser_order": N_order, "conductor_exponent": 2, "Z_scalars": "+-4sqrt5"}


# ---------------------------------------------------------------- stage: monomial_cone
def linear_characters(G, k):
    s, gens, mul = G["subs"][k], G["gens"][k], G["mul"]
    e = G["e"]
    if not gens:
        return [{e: 0}]
    orders = []
    for g in gens:
        n, x = 1, g
        while x != e:
            x = mul[x][g]
            n += 1
        orders.append(n)
    chars = set()
    for t0 in range(0, 60, 60 // orders[0]):
        for t1 in range(0, 60, 60 // orders[1]):
            val, frontier, ok = {e: 0}, [e], True
            while frontier and ok:
                nxt = []
                for x in frontier:
                    for g, t in zip(gens, (t0, t1)):
                        y, vy = mul[x][g], (val[x] + t) % 60
                        if y in val:
                            if val[y] != vy:
                                ok = False
                                break
                        else:
                            val[y] = vy
                            nxt.append(y)
                    if not ok:
                        break
                frontier = nxt
            if ok:
                check(set(val) == set(s), "character defined on all of H")
                chars.add(tuple(sorted(val.items())))
    return [dict(c) for c in chars]


def cone_decomposition(target, gens):
    """a nonnegative integer combination of gens equal to target, or None."""
    gens = [g for g in gens if all(gi <= ti for gi, ti in zip(g, target)) and any(g)]

    def rec(t, start):
        if not any(t):
            return []
        for k in range(start, len(gens)):
            g = gens[k]
            if all(gi <= ti for gi, ti in zip(g, t)):
                sub = rec(tuple(ti - gi for ti, gi in zip(t, g)), k)
                if sub is not None:
                    return [g] + sub
        return None
    return rec(tuple(target), 0)


def stage_monomial_cone(expected_split=(25, 3)):
    G = get_a5()
    L = lattice()
    fval = {r: {c: float(IRR[r][c]) for c in CLASSES} for r in IRR_ORDER}
    pairs, monos = 0, set()
    for k, s in enumerate(G["subs"]):
        lin = linear_characters(G, k)
        check(len(lin) == {1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 2, 10: 2, 12: 3, 60: 1}[len(s)], "number of linear chars")
        for xi in lin:
            vec = []
            for r in IRR_ORDER:
                z = sum(cmath.exp(2j * math.pi * xi[x] / 60) * fval[r][G["cls"][x]] for x in s) / len(s)
                check(abs(z.imag) < 1e-9 and abs(z.real - round(z.real)) < 1e-9, "Frobenius reciprocity is integral")
                vec.append(int(round(z.real)))
            monos.add(tuple(vec))
            pairs += 1
    monos = sorted(monos)
    check(pairs == 159 and len(monos) == 17, f"(H, xi) pairs {pairs}, distinct {len(monos)}")
    check((0, 1, 1, 0, 0) in monos and (0, 0, 0, 0, 1) in monos and (0, 0, 0, 1, 0) not in monos,
          "Ind_D10(theta) = chi3 + chi3' and chi5 are monomial; chi4 is not")
    for m in monos:
        check(-m[1] + m[2] + m[3] >= 0 and m[1] - m[2] + m[3] >= 0, "psi4 and its mirror pass every monomial test")
    y1, y2 = (1, 1, 1, -1, 0), (2, 1, 1, -2, 1)
    for y in (y1, y2):
        check(all(sum(a * b for a, b in zip(y, m)) >= 0 for m in monos), "Farkas functional nonnegative on Mon(A5)")
    inside, outside = [], []
    for v in L["distinct"]:
        dec = cone_decomposition(v, monos)
        if dec is not None:
            check(tuple(map(sum, zip(*dec))) == v if dec else not any(v), "decomposition sums to the vector")
            inside.append((v, len(dec)))
        else:
            cert = [y for y in (y1, y2) if sum(a * b for a, b in zip(y, v)) < 0]
            check(cert, f"{v}: neither a decomposition nor a Farkas certificate")
            outside.append((v, cert[0]))
    check((len(inside), len(outside)) == tuple(expected_split), f"cone split {len(inside)}/{len(outside)}")
    out_vecs = sorted(v for v, _ in outside)
    check(out_vecs == [(0, 1, 1, 2, 1), (0, 1, 1, 4, 3), (0, 2, 2, 4, 3)], f"outside vectors {out_vecs}")
    names = G["names"]
    out_types = {}
    for (i, j), (v, meet, join) in L["vecs"].items():
        if v in out_vecs:
            out_types.setdefault(v, set()).add((tuple(sorted((names[i], names[j]))), names[meet], names[join]))
    # Carbon L96 names one witness per vector; the dim-19 vector has a second one, two D10 meeting in a C2
    check(out_types == {(0, 1, 1, 2, 1): {(("C2", "C5"), "1", "A5"), (("D10", "D10"), "C2", "A5")},
                        (0, 1, 1, 4, 3): {(("C5", "C5"), "1", "A5")},
                        (0, 2, 2, 4, 3): {(("C5", "D10"), "1", "A5")}}, f"outside pair types {out_types}")
    # each outside vector is a monomial character plus k chi4, chi4 = pi_A4 - 1 = the quintic Dedekind quotient;
    # k_min is certified by an exact Farkas functional for k_min - 1
    chi4 = (0, 0, 0, 1, 0)
    box = [y for y in __import__("itertools").product(range(-3, 4), repeat=5)
           if all(sum(a * b for a, b in zip(y, m)) >= 0 for m in monos)]
    kmin = {}
    for v in out_vecs:
        k = 0
        while cone_decomposition(tuple(a - k * b for a, b in zip(v, chi4)), monos) is None:
            k += 1
            check(k <= v[3], "no monomial + k chi4 decomposition")
        if k:
            below = tuple(a - (k - 1) * b for a, b in zip(v, chi4))
            check(any(sum(a * b for a, b in zip(y, below)) < 0 for y in box), f"no Farkas witness for {below}")
        kmin[v] = k
    out_pairs = Counter(L["vecs"][(i, j)][0] for i in range(len(names)) for j in range(len(names))
                        if L["vecs"][(i, j)][0] in out_vecs)
    out_orbits = Counter(L["vecs"][c][0] for c in L["unord_orbits"] if L["vecs"][c][0] in out_vecs)
    # relative positions: two C2,C2 orbits with identical cokernels, products in different A5 classes
    idx, mul, cls = G["idx"], G["mul"], G["cls"]

    def P(cycles):
        p = list(range(5))
        for cyc in cycles:
            for a_, b_ in zip(cyc, cyc[1:] + cyc[:1]):
                p[a_] = b_
        return idx[tuple(p)]
    a = P([(1, 2), (3, 4)])
    b = P([(0, 1), (2, 3)])
    b2 = P([(0, 1), (2, 4)])
    ab, ab2 = mul[a][b], mul[a][b2]
    check(G["perms"][ab] == (2, 0, 4, 1, 3) and G["perms"][ab2] == (2, 0, 3, 4, 1), "ab = (13542), ab' = (13452)")
    check({cls[ab], cls[ab2]} == {"5A", "5B"}, "the two products lie in different A5 classes")
    mi = G["mask_idx"]
    A, B, B2 = (mi[(1 << G["e"]) | (1 << x)] for x in (a, b, b2))
    v1, m1, j1 = coker_vec(G, A, B)
    v2, m2, j2 = coker_vec(G, A, B2)
    check(v1 == v2 == (0, 1, 1, 0, 0) and names[j1] == names[j2] == "D10", "identical pure cokernels")
    can = lambda i, j: min(tuple(sorted((G["conj_sub"][x][i], G["conj_sub"][x][j]))) for x in range(60))  # noqa
    check(can(A, B) != can(A, B2), "the two pairs lie in different simultaneous-conjugacy orbits")
    return {"monomial_pairs": pairs, "monomial_distinct": len(monos), "split_in_out": [len(inside), len(outside)],
            "outside": [list(v) for v in out_vecs], "farkas": [list(y1), list(y2)],
            "outside_ordered_pairs": [out_pairs[v] for v in out_vecs],
            "outside_kmin_chi4": [kmin[v] for v in out_vecs], "farkas_box_size": len(box),
            "outside_unordered_orbits": [out_orbits[v] for v in out_vecs],
            "outside_witnesses": {str(list(v)): sorted("%s,%s meet %s join %s" % (a[0], a[1], b, c)
                                                       for (a, b, c) in out_types[v]) for v in out_vecs},
            "max_generators_used": max(n for _, n in inside), "relative_position_split": True}


# ---------------------------------------------------------------- stage: carbon_side
def ext_gcd(a, b):
    """(g, u, v) with u*a + v*b = g = gcd(a, b)."""
    r0, r1, u0, u1, v0, v1 = a, b, 1, 0, 0, 1
    while r1:
        qq = r0 // r1
        r0, r1, u0, u1, v0, v1 = r1, r0 - qq * r1, u1, u0 - qq * u1, v1, v0 - qq * v1
    return r0, u0, v0


def stage_carbon_side(expected_bits=(6836, 25074, 31927)):
    V = {}
    for p in (5, 7):
        orb, cur = [], [0, 1, 0, 0, 0]
        for j in range(5):
            orb.append(cur)
            if j < 4:
                cur = ppow(cur, p)
        V[p] = vandermonde(orb)
    check([c % 5 for c in V[5]] == [(-DISC_ROOT) % 5, 0, 0, 0, 0], "V5 = -41959 mod 5")
    check([c % 7 for c in V[7]] == [DISC_ROOT % 7, 0, 0, 0, 0], "V7 = +41959 mod 7")
    check([c % 7 for c in V[5]] == [2, 6, 5, 5, 0] and [c % 5 for c in V[7]] == [0, 3, 1, 1, 0], "cross residues")
    s = [5, 1]
    c4, c3, c2, c1 = -1, -18, -15, 13
    s.append(-c4 * s[1] - 2 * c3)
    s.append(-c4 * s[2] - c3 * s[1] - 3 * c2)
    s.append(-c4 * s[3] - c3 * s[2] - c2 * s[1] - 4 * c1)
    check(s == [5, 1, 37, 100, 729], "Newton traces")
    tr = lambda v: sum(a * b for a, b in zip(v, s))  # noqa: E731
    t57 = tr(pmul(V[5], V[7]))
    bits = (max(abs(c).bit_length() for c in V[5]), max(abs(c).bit_length() for c in V[7]), t57.bit_length())
    check(bits == tuple(expected_bits) and tr(V[5]) > 0 and tr(V[7]) > 0 and t57 > 0, f"ghost bits {bits}")
    jp = sp.Matrix([[2, 1], [1, 0]])
    check(jp.T * jp == (-jp).T * (-jp) == sp.Matrix([[5, 2], [2, 1]]) and jp.det() == (-jp).det() == -1, "J+-")
    check(jp.trace() == 2 and (-jp).trace() == -2, "tr(J+- I) = +-2")
    for m in range(1, 9):
        check(sum(1 for i in range(m) for j in range(m) if i + j < m) == comb(m + 1, 2), "jet colength")
    check(3 * comb(5, 2) == 30, "d C(m+1,2) = 30 at d = 3, m = 4")
    rows = []
    for b in (-1, 0, 1):
        for k in range(4):
            rows.append([sp.binomial(j, k) * sp.Integer(b) ** (j - k) if j >= k else 0 for j in range(12)])
    check(sp.Matrix(rows).det() == 2 ** 16, "12 x 12 divided-derivative Hermite determinant 2^16")
    for p, r in ((2, 3), (5, 7), (5, 11), (7, 11)):
        g, u, v = ext_gcd(p, r)
        check(g == 1 and u * p + v * r == 1, "Bezout: p and r annihilate M (x) N, hence id = 0")
    s5 = s5_monomials()
    return {"ghost_bits": list(bits), "trace_v5v7_positive": True, "J_metric": [[5, 2], [2, 1]],
            "hermite_det": 2 ** 16, "s5": s5}


S5_CLASSES = [(1, 1, 1, 1, 1), (2, 1, 1, 1), (2, 2, 1), (3, 1, 1), (3, 2), (4, 1), (5,)]
S5_IRR = {  # columns in S5_CLASSES order
    "1": (1, 1, 1, 1, 1, 1, 1), "sgn": (1, -1, 1, 1, -1, -1, 1), "4": (4, 2, 0, 1, -1, 0, -1),
    "4p": (4, -2, 0, 1, 1, 0, -1), "5": (5, 1, 1, -1, 1, -1, 0), "5p": (5, -1, 1, -1, -1, 1, 0),
    "6": (6, 0, -2, 0, 0, 0, 1),
}
S5_ORDER = ["1", "sgn", "4", "4p", "5", "5p", "6"]


def s5_monomials():
    perms = list(permutations(range(5)))
    idx = {p: i for i, p in enumerate(perms)}
    mul = [[idx[tuple(a[b[k]] for k in range(5))] for b in perms] for a in perms]
    e = idx[(0, 1, 2, 3, 4)]
    cls = [S5_CLASSES.index(_cycle_type(p)) for p in perms]
    sizes = Counter(cls)
    check([sizes[k] for k in range(7)] == [1, 10, 15, 20, 20, 30, 24], "S5 class sizes")
    for a in S5_ORDER:
        for b in S5_ORDER:
            ip = sum(sizes[k] * S5_IRR[a][k] * S5_IRR[b][k] for k in range(7))
            check(ip == (120 if a == b else 0), "S5 character table orthogonality")
    order = []
    for g in range(120):
        n, x = 1, g
        while x != e:
            x = mul[x][g]
            n += 1
        order.append(n)
    subs = {}
    for g in range(120):
        for h in range(g, 120):
            elems, frontier = {e}, [e]
            while frontier:
                nxt = []
                for x in frontier:
                    for y in (mul[x][g], mul[x][h]):
                        if y not in elems:
                            elems.add(y)
                            nxt.append(y)
                frontier = nxt
            subs.setdefault(frozenset(elems), (g, h))
    check(len(subs) == 156, f"S5 has {len(subs)} subgroups")
    monos, pairs = set(), 0
    for sub, (g, h) in subs.items():
        seen_chars = set()
        for t0 in range(0, 60, 60 // order[g]):
            for t1 in range(0, 60, 60 // order[h]):
                val, frontier, ok = {e: 0}, [e], True
                while frontier and ok:
                    nxt = []
                    for x in frontier:
                        for gen, t in ((g, t0), (h, t1)):
                            y, vy = mul[x][gen], (val[x] + t) % 60
                            if y in val:
                                ok = ok and val[y] == vy
                            else:
                                val[y] = vy
                                nxt.append(y)
                    frontier = nxt
                if not ok:
                    continue
                key = tuple(sorted(val.items()))
                if key in seen_chars:
                    continue
                seen_chars.add(key)
                vec = []
                for r in S5_ORDER:
                    z = sum(cmath.exp(2j * math.pi * val[x] / 60) * S5_IRR[r][cls[x]] for x in sub) / len(sub)
                    check(abs(z.imag) < 1e-9 and abs(z.real - round(z.real)) < 1e-9, "S5 reciprocity integral")
                    vec.append(int(round(z.real)))
                monos.add(tuple(vec))
                pairs += 1
    survivors = {"1 - chi4 + chi6": (1, 0, -1, 0, 0, 0, 1), "sgn - chi4' + chi6": (0, 1, 0, -1, 0, 0, 1)}
    passes = {k: all(sum(a * b for a, b in zip(v, m)) >= 0 for m in monos) for k, v in survivors.items()}
    return {"subgroups": len(subs), "pairs": pairs, "distinct_monomial": len(monos), "survivors_pass": passes}


# ---------------------------------------------------------------- stage: atlas_screens
def make_spec(cid, claim_type="positivity", scope="unconditional", prime_additive="none", gain=None, cost=None,
              wild=None, traps=None, invariants=None, offset=None, assumed=None, extra=None):
    spec = {
        "id": cid, "claim_type": claim_type, "scope": scope, "prime_additive": prime_additive, "jet_symbol": "m",
        "gain_expr": gain, "cost_expr": cost, "certified_symbols": {"d": "residue_count_d"},
        "invariants": invariants or {"gl2z": "Abs(a*d-b*c)", "weierstrass": "mu^4*c4"},
        "wild_slopes": wild or {"x3-x_p2": "7/8", "x3-2x_p2": "5/4", "x3+1_p3": "1/4"},
        "trap_gains": traps or {"ZX2": "0", "shear_quartic": "0", "8w4_Q": "0", "U2U-3U": "0", "cm_E0xE0": "0"},
        "offset_11a1_X1583": offset, "assumed_lower_bounds": assumed or [],
    }
    if extra:
        spec.update(extra)
    return spec


JET = "d*m*(m+1)/2"
SPECS = [
    (make_spec("opus-w16p2-g1-meromorphic-divisor-tail", claim_type="exploration"), "NOT_YET_REFUTED", 0, []),
    (make_spec("opus-w16p2-g3-pole-free-strip-unconditional", gain="m^2*hstrip", cost=JET),
     "CONDITIONAL_ON_LOWER_BOUND", 0, ["UNPROVED_LOWER_BOUND_SMUGGLED"]),
    (make_spec("opus-w16p2-g3-pole-free-strip-declared", scope="conditional", gain="m^2*hstrip", cost=JET,
               assumed=["hstrip > d/2"]), "NOT_YET_REFUTED", 0, []),
    (make_spec("opus-w16p2-g5-class-c-valuation-linear", prime_additive="valuation_linear", gain="m^2", cost=JET),
     "KILLED", 1, ["CONSERVATION_COLLAPSE"]),
    (make_spec("opus-w16p2-g5-class-c-nonlinear-repack", prime_additive="nonlinear", gain="m^2", cost=JET),
     "NOT_YET_REFUTED", 0, []),
    (make_spec("opus-w16p2-habiro-finite-crt-gain", gain="m", cost=JET), "KILLED", 1, ["CONSERVATION_COLLAPSE"]),
    (make_spec("opus-w16p2-abstract-hecke-commutation", gain="m^2*hecke", cost=JET),
     "CONDITIONAL_ON_LOWER_BOUND", 0, ["UNPROVED_LOWER_BOUND_SMUGGLED"]),
    (make_spec("opus-w16p2-mutant-kodaira-slope", claim_type="exploration",
               wild={"x3-x_p2": "3/4", "x3-2x_p2": "5/4", "x3+1_p3": "1/4"}), "KILLED", 1, ["WILD_SLOPE_MISMATCH"]),
    (make_spec("opus-w16p2-mutant-cm-trap-gain", claim_type="exploration",
               traps={"ZX2": "0", "shear_quartic": "0", "8w4_Q": "0", "U2U-3U": "0", "cm_E0xE0": "log(2)"}),
     "KILLED", 1, ["FALSE_POSITIVE_ON_TRAP"]),
    (make_spec("opus-w16p2-mutant-entry-sum", claim_type="invariant",
               invariants={"gl2z": "a+b+c+d", "weierstrass": "mu^4*c4"}), "KILLED", 1, ["BASIS_DEPENDENT"]),
    (make_spec("opus-w16p2-mutant-f3-offset", claim_type="exploration", offset=["-0.96", "-0.90"]),
     "KILLED", 1, ["FALSE_POSITIVE_ON_TRAP"]),
    (make_spec("opus-w16p2-mutant-extra-key", claim_type="exploration", extra={"orientation": "+"}), "INVALID", 2, None),
]


def spec_text(spec):
    items = list(spec.items())
    lines = ["{"] + [f"  {json.dumps(k)}: {json.dumps(v)}{',' if n + 1 < len(items) else ''}"
                     for n, (k, v) in enumerate(items)] + ["}"]
    return "\n".join(lines) + "\n"


def stage_atlas_screens(rows=None):
    rows = SPECS if rows is None else rows
    results = []
    with tempfile.TemporaryDirectory() as tmp:
        procs = []
        for n, (spec, verdict, rc, codes) in enumerate(rows):
            text = spec_text(spec)
            if verdict != "INVALID":
                check(len(text.splitlines()) == 15 and len(spec) == 13, f"{spec['id']}: not the 15-line 13-key schema")
            path = Path(tmp) / f"spec_{n:02d}.json"
            path.write_text(text, encoding="utf-8")
            procs.append((spec, verdict, rc, codes, subprocess.Popen(
                [*ATLAS_CMD, str(path)], cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)))
        for spec, verdict, rc, codes, proc in procs:
            out, err = proc.communicate(timeout=14)
            check(proc.returncode == rc, f"{spec['id']}: exit {proc.returncode} != {rc} ({(err or out)[-200:]})")
            if verdict == "INVALID":
                check(out.strip().startswith("[INVALID]"), f"{spec['id']}: expected [INVALID]")
                results.append({"id": spec["id"], "verdict": "INVALID", "exit": rc, "codes": []})
                continue
            payload = json.loads(out.strip().splitlines()[-1])
            check(payload["verdict"] == verdict and payload["codes"] == codes,
                  f"{spec['id']}: {payload['verdict']} {payload['codes']} != {verdict} {codes}")
            results.append({"id": spec["id"], "verdict": verdict, "exit": rc, "codes": codes})
    return {"screened": len(results), "rows": results}


# ---------------------------------------------------------------- stage: privacy
def _privacy_regex():
    toks = ["/" + "Us" + "ers/", "/" + "Vo" + "lumes/", "/" + "tm" + "p/", r"/\." + "vo" + "l/", "sand" + "box:",
            "ar" + "tus@", "ly" + "tiq", "per" + "civio", "oper" + "ator@"]
    return re.compile("|".join(toks), re.IGNORECASE)


def stage_privacy(paths=None, require_all=True):
    rx = _privacy_regex()
    if paths is None:
        targets = [SELF]
        rep = REPO / REPORT_REL
        wiki = sorted((REPO / "wiki" / "inbox").glob(WIKI_GLOB)) + sorted((REPO / "wiki" / "archive_inbox").glob(WIKI_GLOB))
        if require_all:
            check(rep.is_file(), f"missing report {REPORT_REL}")
            check(bool(wiki), f"missing wiki inbox entry {WIKI_GLOB}")
        targets += ([rep] if rep.is_file() else []) + wiki
    else:
        targets = [Path(p) for p in paths]
    hits = []
    for p in targets:
        for n, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            m = rx.search(line)
            if m:
                hits.append(f"{p.name}:{n}:{m.group(0)}")
    check(not hits, f"privacy hits: {hits[:5]}")
    return {"scanned": [p.name for p in targets], "hits": 0}


STAGE_FNS = {
    "custody": stage_custody, "a5_lattice": stage_a5_lattice, "integral_torsion": stage_integral_torsion,
    "euler_factors": stage_euler_factors, "meromorphy": stage_meromorphy, "habiro": stage_habiro,
    "weil_bulk": stage_weil_bulk, "monomial_cone": stage_monomial_cone, "carbon_side": stage_carbon_side,
    "atlas_screens": stage_atlas_screens, "privacy": stage_privacy,
}


# ---------------------------------------------------------------- checkpoint & runner
def input_digests():
    d = {"self": sha_bytes(SELF.read_bytes())}
    for rel in sorted(PINS):
        d[rel] = sha_bytes((REPO / rel).read_bytes())
    return d


def write_checkpoint(path, state):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".ckpt.", suffix=".json", delete=False) as tf:
        tf.write((json.dumps(state, indent=2, sort_keys=True) + "\n").encode())
        tf.flush()
        os.fsync(tf.fileno())
        tmp = Path(tf.name)
    os.replace(tmp, path)


def run_stages(selected, checkpoint=None, resume=False, quiet=False, digests=None):
    pins = input_digests() if digests is None else digests
    state = {"version": 1, "inputs": pins, "stages": {}}
    ck = Path(checkpoint) if checkpoint else None
    if resume and ck and ck.is_file():
        try:
            old = json.loads(ck.read_text(encoding="utf-8"))
            if isinstance(old, dict) and old.get("version") == 1 and old.get("inputs") == pins:
                state["stages"] = old.get("stages", {})
        except (OSError, ValueError, TypeError):
            state["stages"] = {}
    signal.signal(signal.SIGALRM, _alarm)
    total, ok = 0.0, True
    for st in selected:
        prev = state["stages"].get(st)
        if resume and st not in ALWAYS_RERUN and isinstance(prev, dict) and prev.get("status") == "PASS":
            if not quiet:
                print(f"[RESUME] {st:17s} PASS (cached {prev['ms']:8.1f} ms, sha={prev['facts_sha256'][:12]})")
            continue
        t0 = time.perf_counter()
        signal.alarm(15)
        try:
            facts = STAGE_FNS[st]()
            dt = time.perf_counter() - t0
            fsha = sha_bytes(json.dumps(facts, sort_keys=True, separators=(",", ":")).encode())
            state["stages"][st] = {"status": "PASS", "ms": round(dt * 1000, 1), "facts_sha256": fsha, "facts": facts}
            if not quiet:
                print(f"[STAGE ] {st:17s} PASS ({dt * 1000:8.1f} ms, sha={fsha[:12]})")
        except Exception as exc:  # noqa: BLE001
            dt = time.perf_counter() - t0
            ok = False
            state["stages"][st] = {"status": "FAIL", "ms": round(dt * 1000, 1), "error": f"{type(exc).__name__}: {exc}"}
            if not quiet:
                print(f"[STAGE ] {st:17s} FAIL ({dt * 1000:8.1f} ms): {type(exc).__name__}: {exc}")
        finally:
            signal.alarm(0)
        total += dt
        if ck:
            write_checkpoint(ck, state)
        if not ok:
            break
    return ok, total, state


def selftest():
    controls = []

    def expect_fail(label, fn, reason):
        """the mutant must fail, and fail at the invariant it targets (reason is a substring of the message)."""
        signal.alarm(15)
        try:
            fn()
            controls.append((label, False))
        except (CheckError, AssertionError) as exc:
            controls.append((label, reason in str(exc)))
            if reason not in str(exc):
                print(f"    {label}: failed for another reason: {exc}")
        finally:
            signal.alarm(0)

    def expect_pass(label, fn):
        signal.alarm(15)
        try:
            fn()
            controls.append((label, True))
        except Exception:  # noqa: BLE001
            controls.append((label, False))
        finally:
            signal.alarm(0)
    signal.signal(signal.SIGALRM, _alarm)
    bad_pins = dict(PINS)
    rel = RESPONSE
    bad_pins[rel] = (PINS[rel][0], "0" * 64)
    expect_fail("custody rejects a corrupted response digest", lambda: stage_custody(bad_pins), "differs from the pin")
    expect_fail("lattice rejects 143 ordered orbits", lambda: stage_a5_lattice((59, 143, 81, 49, 1465, 28)),
                "lattice counts")
    expect_fail("lattice rejects 27 distinct cokernels", lambda: stage_a5_lattice((59, 142, 81, 49, 1465, 27)),
                "lattice counts")
    expect_pass("torsion stage with planted negatives", lambda: stage_integral_torsion(True))
    expect_fail("Euler factors reject disc root 41961", lambda: stage_euler_factors(41961), "disc(h)")
    expect_fail("meromorphy rejects residue (1+sqrt5)/5", lambda: stage_meromorphy(QS5(Fr(1, 5), Fr(1, 5)), 2000),
                "all-positive residue")
    expect_fail("Habiro rejects CRT bound 109", lambda: stage_habiro(109), "CRT 274")
    expect_fail("Weil rejects swapped Ind xi", lambda: stage_weil_bulk(((0, 0, 1, 1, 1), (0, 1, 0, 1, 1))), "Ind_C5")
    expect_fail("cone rejects a 26/2 split", lambda: stage_monomial_cone((26, 2)), "cone split")
    expect_fail("ghost Vandermonde rejects 31928 bits", lambda: stage_carbon_side((6836, 25074, 31928)), "ghost bits")
    expect_fail("atlas rejects a flipped expectation",
                lambda: stage_atlas_screens([(SPECS[3][0], "NOT_YET_REFUTED", 0, [])]), "exit 1 != 0")
    with tempfile.TemporaryDirectory() as tmp:
        clean, dirty = Path(tmp) / "clean.md", Path(tmp) / "dirty.md"
        clean.write_text("exact arithmetic only\n", encoding="utf-8")
        dirty.write_text("path " + "/" + "Us" + "ers/x/y\n", encoding="utf-8")
        expect_pass("privacy passes a clean file", lambda: stage_privacy([clean], False))
        expect_fail("privacy catches a planted home path", lambda: stage_privacy([dirty], False), "privacy hits")
        ck = Path(tmp) / "ckpt.json"
        dg = input_digests()
        ok1, _, s1 = run_stages(["a5_lattice", "weil_bulk"], ck, False, True, dg)
        t0 = time.perf_counter()
        ok2, _, s2 = run_stages(["a5_lattice", "weil_bulk"], ck, True, True, dg)
        dt = time.perf_counter() - t0
        same = s1["stages"]["weil_bulk"]["facts_sha256"] == s2["stages"]["weil_bulk"]["facts_sha256"]
        controls.append(("checkpoint write + resume round trip", ok1 and ok2 and same and dt < 0.05))
        dg2 = dict(dg, self="0" * 64)
        ok3, _, s3 = run_stages(["a5_lattice"], ck, True, True, dg2)
        controls.append(("changed input digest forces a rerun", ok3 and s3["stages"]["a5_lattice"]["ms"] > 0.5))
        ck.write_text("{corrupt", encoding="utf-8")
        ok4, _, s4 = run_stages(["weil_bulk"], ck, True, True, dg)
        controls.append(("corrupt checkpoint falls back cleanly", ok4 and s4["stages"]["weil_bulk"]["status"] == "PASS"))
    for label, good in controls:
        print(f"{'ok ' if good else 'BAD'} {label}")
    passed = all(g for _, g in controls)
    print(f"{'PASS' if passed else 'FAIL'}: {sum(g for _, g in controls)}/{len(controls)} selftest controls")
    return passed


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--stage", action="append", choices=STAGES, help="run selected stage(s); repeatable")
    ap.add_argument("--checkpoint", help="atomic JSON checkpoint path")
    ap.add_argument("--resume", action="store_true", help="reuse PASS stages from --checkpoint when inputs match")
    ap.add_argument("--selftest", action="store_true", help="mutation, custody, privacy and resume controls")
    args = ap.parse_args(argv)
    if args.resume and not args.checkpoint:
        ap.error("--resume requires --checkpoint")
    t0 = time.perf_counter()
    if args.selftest:
        ok = selftest()
        print(f"selftest wall time: {time.perf_counter() - t0:.2f} s")
        return 0 if ok else 1
    selected = args.stage or STAGES
    ok, stage_s, state = run_stages(selected, args.checkpoint, args.resume)
    summary = {k: v.get("facts_sha256", "FAIL") for k, v in sorted(state["stages"].items())}
    print(f"overall facts digest: {sha_bytes(json.dumps(summary, sort_keys=True).encode())[:16]}")
    passed = sum(1 for k in selected if state["stages"].get(k, {}).get("status") == "PASS")
    print(f"{'PASS' if ok else 'FAIL'}: {passed}/{len(selected)} stages in {stage_s:.2f} s "
          f"(wall {time.perf_counter() - t0:.2f} s)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
