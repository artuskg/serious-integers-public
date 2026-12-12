#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Independent verifier for the cross-family audit of commit 284fe84.

Audited report (pinned): attacks/wave-20/astra63_w20_radical_census_rf_and_e12_langsilverman.md
Audit report:            attacks/wave-20/fable52_bedrock_audit_284fe84_bmy_all_eps_abc_and_census.md

This file shares no code with the author's checker.  It recomputes, by different
methods, the finite and algebraic content that the audit relies on, and it runs
negative controls for the failure modes the audit was asked to try.

  custody     digests of the audited files, archive members and the quoted lines
  charges     archive rho/tau bill: W(k), S(k), envelopes, monotonicity, controls
  frames      stable determinant frames of y^2=(x^3-1)(x^3-s^6), node matching
  collar      numerical archimedean masses (AGM reduction): collar laws at 0 and 1
  recurrence  the state recursion (T), invariant, closed forms, extremal covers
  local       number-field test of the quadratic lift (needs PARI/GP `gp`)
  packet      Section 2.3 identities, degree-36 map, coefficients
  szpiro      Section 2.5 local inequality over all tame Kodaira data
  cyclic      Section 1.2 finite lemmas (roots of unity, separation, budgets)
  density     Section 1.4 constant (4): Euler product and exact class counts
  interp      Section 1.3 strip injectivity ranks and the Q-adic minor test
  elliptic    Section 3 constants, the family E_n, Bernoulli kernel, 12F margin
  census      all-height census by own p-adic kernel-lattice certificates
  below       exhaustive search from below (two smallest radicals), to 10^D
  hygiene     privacy scan of this file and of the audit deliverables

Usage (repository root, or any directory with --root):
  python3 -B attacks/checks/fable52_bedrock_audit_284fe84_check.py --selftest
  ... --stage census --stage below --below-digits 40 --procs 6 --json out.json

Exit status 0 means every executed stage passed.  The checks are finite
computations and exact identities; they do not prove the asymptotic theorems,
the cited papers or the archive hypotheses.
"""

import argparse
import hashlib
import json
import math
import random
import re
import shutil
import subprocess
import sys
import tarfile
import time
from fractions import Fraction as F
from itertools import product
from math import comb, gcd
from pathlib import Path

HERE = Path(__file__).resolve()
DEFAULT_ROOT = HERE.parents[2]

PIN = '284fe84e93f010645090a647f187692e353620fc'
FILES = {
    'report': ('attacks/wave-20/astra63_w20_radical_census_rf_and_e12_langsilverman.md',
               '1f6b94cfe093a82fd82d5f797649fd9cbf0f3bf4febf5eb6b7ffbfed32f45d75'),
    'checker': ('attacks/wave-20/astra63_w20_radical_census_rf_and_e12_langsilverman_check.py',
                '54bb1ff91c53f9045a1c44edd7d3b632325bfd329badfc7322577e0581afc3f3'),
    'archive': ('attacks/wave-15r/statements_only.tar',
                'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'),
}
ENTRY_NAME = '20261212-124644_astra63-w20-lane2_radical-census-rf-e12_98a4.md'
ENTRY_SHA = '1996d31afae125c7c23287a42c1dbc7be94bb31dcecd9aac8fbb5a98ce6cd15a'
MIRRORS = ['BogomolovMiyaokaYau.lean', 'AbcInequalityFields.lean', 'AbcInequalityRationals.lean',
           'LangSilvermanConjecture.lean', 'SzpiroConjectureSharp.lean', 'SzpiroConjecture.lean',
           'AbcInequalityRelative.lean']
ARCHIVE_LINES = {
    'BogomolovMiyaokaYau.lean': [
        (167, '⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, integral C a σ m s t (γ k) ^ (m / 2 : ℝ)'),
        (187, 'Real.log (wedgeIndex (𝓞 E) ξ) - ∑ σ : E →+* ℂ, Real.log (wedgeNorm C a σ m s t).toReal'),
        (209, 'detDegree C 1 ξ\' s\' t\' = detDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)'),
        (245, 'def rho (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)'),
        (247, 'def tau : ℝ := sInf (insert (2 * C.genus - 2 : ℝ)'),
        (248, '(1 / q.1.2 : ℝ)'),
        (283, 'κ = detDegree C\' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C\' 2 ξ₁ s₁ t₁ / finrank F E'),
        (284, 'Δ = Real.log |(discr F : ℝ)|'),
        (287, 'κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + A ∧'),
        (313, 'def ComputableBounds : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧'),
    ],
    'AbcInequalityFields.lean': [
        (20, 'v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1'),
        (45, 'def SharpInequalityAt (d : ℕ) (ε C : ℝ) : Prop :='),
        (47, 'absoluteLogHeight x ≤ (1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C'),
        (58, 'SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ 2 ^'),
    ],
    'AbcInequalityRationals.lean': [
        (40, 'NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)'),
    ],
}
REPORT_LINES = [
    (5, '2,699 ordered triples, including 74 in that tail'),
    (193, '| 5000 | 2699 | 2563 | 296 | 74 |'),
    (195, '1a4802bec1668ddd61a83f9ddb8f835d4a28b8ada90cd14a057406e27c59da14'),
    (195, '121+255879=256000'),
    (311, r'h(z)\le (1+\eta)\big(\operatorname{logRad}_K(z)+D_K\big)+C(d,\eta).'),
    (329, '(C_0;u_0,v_0,w_0)=(5/3;1/18,2/9,1/18).'),
    (361, r'(C;u,v,w)\longmapsto (2C-2+2v+2w;\ u/2,u/2,u)'),
    (367, r'C_n=2-2/q,\qquad (u_n,v_n,w_n)=\frac1{2q}(1,1,2).'),
    (412, r'\max\{1,S_E,F_{12}/(12d)\}\le B_1\,c.\mathrm{canon}(P)'),
    (438, r'\widehat h(P)\ge W_0/(2^{94}R_0^5)'),
]
CENSUS_SHA = '1a4802bec1668ddd61a83f9ddb8f835d4a28b8ada90cd14a057406e27c59da14'
XLIST = [2, 10, 30, 50, 100, 250, 500, 1000, 2000, 3000, 4000, 5000]


class Tally:
    def __init__(self):
        self.n = 0
        self.mut = 0


TALLY = Tally()


def ok(cond, msg='check failed'):
    if not cond:
        raise AssertionError(msg)
    TALLY.n += 1


def rejected(cond, msg='negative control was not rejected'):
    """A negative control: `cond` must be True, meaning the mutation was detected."""
    if not cond:
        raise AssertionError(msg)
    TALLY.n += 1
    TALLY.mut += 1


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def load_report(ctx):
    if 'report_lines' not in ctx:
        text = (ctx['root'] / FILES['report'][0]).read_text(encoding='utf-8')
        ctx['report_lines'] = text.split('\n')
    return ctx['report_lines']


# --------------------------------------------------------------------------
# custody
# --------------------------------------------------------------------------

def stage_custody(ctx):
    root = ctx['root']
    facts = {}
    for key, (rel, want) in FILES.items():
        path = root / rel
        ok(path.is_file(), f'missing {rel}')
        got = sha256_file(path)
        ok(got == want, f'digest mismatch for {rel}: {got}')
        facts[key] = got
    where = []
    for d in ('wiki/inbox', 'wiki/archive_inbox'):
        path = root / d / ENTRY_NAME
        if path.is_file():
            ok(sha256_file(path) == ENTRY_SHA, 'audited inbox entry digest mismatch')
            where.append(d)
    facts['audited_entry'] = where or ['absent in this tree']
    tarp = root / FILES['archive'][0]
    ok(tarp.stat().st_size == 346624, 'archive size')
    with tarfile.open(tarp) as tf:
        members = [m for m in tf.getmembers() if m.isreg()]
        ok(len(members) == 41, f'archive has {len(members)} regular files')
        blobs = {m.name: tf.extractfile(m).read() for m in members}
    for name in MIRRORS:
        inner = 'statements_only/' + name
        ok(inner in blobs, f'archive member missing: {name}')
        mirror = root / 'statements_only' / 'statements_only' / name
        ok(mirror.is_file() and mirror.read_bytes() == blobs[inner], f'mirror differs from archive: {name}')
    for name, pins in ARCHIVE_LINES.items():
        lines = blobs['statements_only/' + name].decode('utf-8').split('\n')
        for ln, sub in pins:
            ok(sub in lines[ln - 1], f'{name}:{ln} lacks the quoted text')
    rep = load_report(ctx)
    ok(len(rep) in (499, 500) and rep[498].startswith('**Computed coverage.**'), 'audited report line count')
    for ln, sub in REPORT_LINES:
        ok(sub in rep[ln - 1], f'audited report line {ln} lacks the quoted text')
    facts['archive_members'] = len(members)
    return facts


# --------------------------------------------------------------------------
# charges: the archive bill of the third BMY bound for the genus-two carrier
# --------------------------------------------------------------------------

def rho(g, s):
    """BogomolovMiyaokaYau.lean line 245."""
    return 3 * s if 3 * s <= g - 1 else 2 * g - 2 - F((g - 1) ** 2) / (3 * s)


def S_cost(k):
    """lambda = 1 to order k: three geometric nodes of thickness 2k, no ramification."""
    return rho(2, F(3, 2 * k))


def W_cost(k):
    """lambda = 0 or infinity to order k: Kummer index e, one node of thickness j."""
    e = 6 // gcd(6, k)
    j = k // gcd(6, k)
    return 2 * (1 - F(1, e)) + rho(2, F(1, j)) / e


def g4(k):
    return gcd(k, 4)


EDGE = [1, 2, 3, 4, 5, 6, 8, 9, 12, 18, 24, 36]
W_EXPECT = dict(zip(EDGE, [F(35, 18), F(17, 9), F(11, 6), F(16, 9), F(53, 30), F(5, 3), F(19, 12),
                           F(3, 2), F(4, 3), F(1), F(3, 4), F(1, 2)]))
S_EXPECT = dict(zip(EDGE, [F(16, 9), F(14, 9), F(4, 3), F(10, 9), F(9, 10), F(3, 4), F(9, 16),
                           F(1, 2), F(3, 8), F(1, 4), F(3, 16), F(1, 8)]))


def stage_charges(ctx):
    for k in EDGE:
        ok(W_cost(k) == W_EXPECT[k], f'W({k})')
        ok(S_cost(k) == S_EXPECT[k], f'S({k})')
    ok((W_cost(4), S_cost(4)) == (F(16, 9), F(10, 9)), 'the two prices at k=4')
    kmax = 20000
    wv = {k: W_cost(k) for k in range(1, kmax + 1)}
    sv = {k: S_cost(k) for k in range(1, kmax + 1)}
    for k in range(1, kmax + 1):
        ok(0 < wv[k] <= 2 - F(g4(k), 18), f'W envelope at {k}')
        ok(0 < sv[k] <= 2 - F(2 * g4(k), 9), f'S envelope at {k}')
    ok(min((2 - wv[k]) / g4(k) for k in wv) == F(1, 18), 'best u')
    ok(min((2 - sv[k]) / g4(k) for k in sv) == F(2, 9), 'best v')
    ok([k for k in wv if wv[k] == 2 - F(g4(k), 18)] == [1, 2, 4], 'equality set for W')
    ok([k for k in sv if sv[k] == 2 - F(2 * g4(k), 9)] == [1, 2, 4], 'equality set for S')
    for k in range(1, 301):
        for c in range(2, 61):
            ok(wv[c * k] <= wv[k] and sv[c * k] <= sv[k], f'monotone on multiples {k},{c}')
    for m in range(1, 5001):
        e = 6 // gcd(6, m)
        j = m // gcd(6, m)
        ok(sv[m] - (2 - F(2 * m, 9)) == (0 if 2 * m <= 9 else F((2 * m - 9) ** 2, 18 * m)), 'S remainder')
        ok(wv[m] - (2 - F(m, 18)) == (0 if j <= 3 else F((j - 3) ** 2, 3 * j * e)), 'W remainder')
        ok(max(sv[m], wv[m]) <= F(35, 18), 'common ceiling')
    # function-field equalities: refined Miyaoka is sharp on this family
    ok(-4 + 6 * rho(2, F(3, 2)) + 2 * rho(2, F(1)) == 10, 's-line equality')
    ok(-4 + S_cost(1) + 2 * W_cost(1) == F(5, 3), 'lambda-line equality')
    tight = []
    for d in range(1, 61):
        # lambda = z^d and lambda = 1 - z^d: the bill must dominate (5/3) d on the base line
        r0 = -4 + 2 * wv[d] + d * sv[1]
        r1 = -4 + sv[d] + wv[d] + d * wv[1]
        ok(r0 >= F(5 * d, 3) and r1 >= F(5 * d, 3), f'power base change {d}')
        if r0 == F(5 * d, 3):
            tight.append(d)
    ok(tight == [d for d in range(1, 61) if d // gcd(6, d) <= 3], 'tight base changes')

    def w_no_share(k):  # omit 1/e on the node term
        return 2 * (1 - F(1, 6 // gcd(6, k))) + rho(2, F(1, k // gcd(6, k)))

    def w_no_diff(k):  # charge the base discriminant only
        return rho(2, F(1, k // gcd(6, k))) / (6 // gcd(6, k))

    def s_count(k):  # number of nodes instead of the sum of reciprocal thicknesses
        return rho(2, F(3))

    rejected(-4 + S_cost(1) + 2 * w_no_share(1) != F(5, 3), 'omitting 1/e')
    rejected(-4 + S_cost(1) + 2 * w_no_diff(1) != F(5, 3), 'wrong discriminant')
    rejected(-4 + s_count(1) + 2 * W_cost(1) != F(5, 3), 'node count for reciprocals')
    rejected((w_no_share(4), s_count(4)) != (F(16, 9), F(10, 9)), 'k=4 prices under mutation')
    rejected(not W_cost(1) <= 2 - F(4, 18), 'constant fourth-order credit at the base')
    return {'kmax': kmax, 'W': {k: str(W_cost(k)) for k in EDGE}, 'S': {k: str(S_cost(k)) for k in EDGE},
            'tight_power_base_changes': tight}


# --------------------------------------------------------------------------
# frames: stable determinant lattices of the carrier on the s-line
# --------------------------------------------------------------------------

def stage_frames(ctx):
    import sympy as sp
    x, X, s, r, eps, Xc = sp.symbols('x X s r eps Xc')
    f = (x ** 3 - 1) * (x ** 3 - s ** 6)
    inner = sp.cancel(f.subs(x, s ** 2 * X) / s ** 6)
    ok(sp.expand(inner - (s ** 6 * X ** 3 - 1) * (X ** 3 - 1)) == 0, 'inner chart')
    ok(sp.expand(inner.subs(s, 0) - (1 - X ** 3)) == 0, 'inner component')
    ok(sp.cancel(f.subs(s, 0) / x ** 2 - x * (x ** 3 - 1)) == 0, 'outer component')
    finf = (x ** 3 - 1) * (x ** 3 - r ** -6)
    ok(sp.expand(sp.cancel(finf.subs(x, X / r ** 2) * r ** 12) - (X ** 3 - 1) * (X ** 3 - r ** 6)) == 0,
       'chart at infinity')

    # x^j dx^m / y^m in a chart x = t^a X, y = t^b Y picks up t^(a j + a m - b m)
    def order(a, b, j, m):
        return a * j + a * m - b * m

    def zero_exp(m):
        return [max(0, -order(2, 3, j, m)) for j in range(m + 1)]

    def inf_exp(m):
        return [zero_exp(m)[j] - order(-2, -6, j, m) for j in range(m + 1)]

    ok(zero_exp(1) == [1, 0] and zero_exp(2) == [2, 0, 0], 'exponents at zero')
    ok(inf_exp(1) == [-3, -2] and inf_exp(2) == [-6, -6, -4], 'exponents at infinity')
    div1 = (-sum(zero_exp(1)), -sum(inf_exp(1)))
    div2 = (-sum(zero_exp(2)), -sum(inf_exp(2)))
    ok(div1 == (-1, 5) and div2 == (-2, 16), 'divisors of the two rational determinant frames')
    ok((div2[0] - div1[0], div2[1] - div1[1]) == (-1, 11), 'divisor of the quotient frame')
    lam1, lam2 = sum(div1), sum(div2)
    kappa = lam2 - lam1
    ok((lam1, lam2, kappa) == (4, 14, 10), 'degrees on the s-line')
    # node data: six fibres with three nodes of thickness two, two fibres with one node of thickness one
    ok(sp.gcd(sp.Poly(s ** 6 - 1, s), sp.Poly(6 * s ** 5, s)).degree() == 0, 'simple zeros of s^6-1')
    ok(sp.expand((x ** 3 - 1) * (x ** 3 - (1 + eps)) - (x ** 3 - 1) * ((x ** 3 - 1) - eps)) == 0, 'local form at one')
    ok(sp.expand(Xc * (Xc - eps) - ((Xc - eps / 2) ** 2 - eps ** 2 / 4)) == 0, 'thickness two at one')
    d0, d1 = 6 * 3 * 2, 2
    ok(F(d0 + 2 * d1, 10) == lam1, 'Mumford 10 lambda = delta0 + 2 delta1')
    ok(13 * lam1 - d0 - d1 == lam2, 'Mumford lambda2 = 13 lambda - delta')
    ok(12 * lam1 - d0 - d1 == kappa and F(d0 + 7 * d1, 5) == kappa, 'kappa = 12 lambda - delta')
    ok(F(kappa, 6) == F(5, 3), 'five thirds per degree on the lambda-line')

    # restrictions of the degree-two stable frame (s^2 w0^2, w0 w1, w1^2) to the two components at s = 0,
    # as coefficients of dx^2 (outer, Z^2 = x(x^3-1)) and of dX^2 (inner, Y^2 = 1 - X^3)
    c1, c2, c3 = sp.symbols('c1 c2 c3')
    outer = [sp.Integer(0), 1 / (x ** 2 * (x ** 3 - 1)), 1 / (x * (x ** 3 - 1))]
    innr = [1 / (1 - X ** 3), X / (1 - X ** 3), sp.Integer(0)]

    def relations(ro, ri):
        eo = sp.together(sum(c * q for c, q in zip((c1, c2, c3), ro)))
        ei = sp.together(sum(c * q for c, q in zip((c1, c2, c3), ri)))
        eqs = sp.Poly(sp.numer(eo), x).all_coeffs() + sp.Poly(sp.numer(ei), X).all_coeffs()
        return sp.linsolve(eqs, [c1, c2, c3])

    ok(relations(outer, innr) == sp.FiniteSet((0, 0, 0)), 'independence on the stable fibre')
    lost = relations([outer[0], sp.Integer(0), outer[2]], [innr[0], sp.Integer(0), innr[2]])
    rejected(lost != sp.FiniteSet((0, 0, 0)), 'product of the two integral first forms keeps rank three')
    # matching double-pole coefficients of the middle quadratic, in dx/x = dX/X on the collar x = s^2 X
    gout = 1 / (x ** 3 - 1)
    gin = X ** 3 / (1 - X ** 3)
    ok(sp.limit(gout, x, 0) == -1 and sp.limit(gin, X, sp.oo) == -1, 'collar coefficient -1 on both sides')
    ok(4 * sp.limit(gout, x, 0) == 4 * sp.limit(gin, X, sp.oo) == -4, 'biresidue -4 in node coordinates')
    ok(sp.limit(x / (x ** 3 - 1), x, 0) == 0 and sp.limit(X ** 2 / (1 - X ** 3), X, sp.oo) == 0,
       'pure squares vanish at the node')
    # the erroneous lattice: middle row multiplied by the node parameter at both separating cusps
    bad2 = (-(sum(zero_exp(2)) + 1), -(sum(inf_exp(2)) + 1))
    rejected(sum(bad2) == 3 * lam1 and sum(bad2) != 13 * lam1 - d0 - d1, 'extra node factor contradicts Mumford')
    rejected(F(sum(bad2) - lam1, 6) == F(4, 3), 'extra node factor would give 4/3 instead of 5/3')
    return {'divisor_det_omega': list(div1), 'divisor_det_2omega': list(div2), 'kappa_degree': kappa,
            'delta0': d0, 'delta1': d1}


# --------------------------------------------------------------------------
# collar: archimedean masses by an exact angular reduction to the AGM
# --------------------------------------------------------------------------

def stage_collar(ctx):
    import mpmath as mp
    mp.mp.dps = 25
    pi = mp.pi

    def ang(rr, c):
        """int_0^{2 pi} d phi / (|rr e^{i phi} - 1| |rr e^{i phi} - c|), 0 < c, rr."""
        a = abs(1 - rr) / (1 + rr)
        b = abs(rr - c) / (rr + c)
        if a == 0 or b == 0:
            return mp.mpf(0)
        return 2 * pi / ((1 + rr) * (rr + c) * mp.agm(a, b))

    for r0, c0 in ((mp.mpf('0.3'), mp.mpf('0.01')), (mp.mpf('2.5'), mp.mpf('0.2')), (mp.mpf('0.05'), mp.mpf('0.7'))):
        direct = mp.quad(lambda ph: 1 / mp.sqrt((1 + r0 ** 2 - 2 * r0 * mp.cos(ph))
                                                * (c0 ** 2 + r0 ** 2 - 2 * r0 * c0 * mp.cos(ph))), [0, pi, 2 * pi])
        ok(abs(direct - ang(r0, c0)) < mp.mpf(10) ** -15, 'AGM form of the angular integral')

    def mass(j, c):
        """2 * int_C |x|^j / |(x^3-1)(x^3-c)| dA(x): the 2/m-mass of x^j dx^m/y^m products (two sheets)."""
        fn = lambda t: mp.exp(t * mp.mpf(j + 2) / 3) * ang(mp.exp(t), c)
        return mp.mpf(2) / 3 * mp.quad(fn, [-mp.inf, mp.log(c), 0, mp.inf])

    def ang1(rr):
        a = abs(1 - rr) / (1 + rr)
        if a == 0:
            return mp.mpf(0)
        return 2 * pi / ((1 + rr) * mp.agm(a, 1))

    c_in = mp.mpf(2) / 3 * mp.quad(lambda t: mp.exp(2 * t / 3) * ang1(mp.exp(t)), [-mp.inf, 0, mp.inf])
    omega = mp.mpf(2) / 3 * (mp.beta(mp.mpf(1) / 3, mp.mpf(1) / 2) + mp.beta(mp.mpf(1) / 3, mp.mpf(1) / 6))
    ok(abs(c_in - omega ** 2 / (2 * mp.sqrt(3))) < mp.mpf(10) ** -12, 'elliptic limit mass has its closed form')
    rows = []
    for kk in (1, 2, 3, 4):
        sv = mp.mpf(10) ** -kk
        i0, i1, i2 = (mass(j, sv ** 6) for j in (0, 1, 2))
        rows.append((sv, sv ** 2 * i0, i1, i2))
    # pure squares in the stable frame converge to the elliptic limit; the Gram determinant stays positive
    for sv, t0, i1, t2 in rows[2:]:
        ok(abs(t0 - c_in) < mp.mpf(10) ** -4 and abs(t2 - c_in) < mp.mpf(10) ** -4, 'pure squares converge')
        ok(t0 * t2 > mp.mpf('0.99') * c_in ** 2, 'degree-one Gram determinant bounded below')
    # the middle quadratic has mass 8 pi log(1/s) + O(1): node parameter s, biresidue of modulus 4
    lim = [i1 - 8 * pi * mp.log(1 / sv) for sv, t0, i1, t2 in rows]
    ok(abs(lim[3] - lim[2]) < mp.mpf(10) ** -4 and abs(lim[2] - lim[1]) < mp.mpf(10) ** -2, 'collar law at zero')
    slope0 = (rows[3][2] - rows[2][2]) / mp.log(10)
    ok(abs(slope0 - 8 * pi) < mp.mpf(10) ** -4, 'collar slope 8 pi')
    # negative control: with the extra node factor the middle mass tends to zero and the frame degenerates
    bad = [sv * i1 for sv, t0, i1, t2 in rows]
    rejected(all(bad[i + 1] < bad[i] / 5 for i in range(3)) and bad[3] < mp.mpf('0.05')
             and bad[3] * rows[3][1] * rows[3][3] < mp.mpf('0.05') * c_in ** 2,
             'extra node factor keeps a bounded-below norm')
    # near lambda = 1: every stable-frame mass grows like (4 pi / 3) log(1/|lambda-1|)
    es = [mp.mpf(10) ** -kk for kk in (3, 5, 7)]
    slopes = []
    for j in (0, 1, 2):
        vals = [mass(j, 1 - e) for e in es]
        sl = (vals[2] - vals[1]) / mp.log(es[1] / es[2])
        slopes.append(sl)
        ok(abs(sl - 4 * pi / 3) < mp.mpf(10) ** -3, 'collar law at one')
    return {'elliptic_limit_mass': mp.nstr(c_in, 15), 'middle_mass_minus_8pi_log': [mp.nstr(v, 12) for v in lim],
            'scaled_pure_squares': [[mp.nstr(t0, 10), mp.nstr(t2, 10)] for sv, t0, i1, t2 in rows],
            'middle_mass_times_node_parameter': [mp.nstr(v, 8) for v in bad],
            'slope_at_zero': mp.nstr(slope0, 12), 'eight_pi': mp.nstr(8 * pi, 12),
            'slopes_at_one': [mp.nstr(v, 10) for v in slopes], 'four_pi_over_three': mp.nstr(4 * pi / 3, 10)}


# --------------------------------------------------------------------------
# recurrence
# --------------------------------------------------------------------------

def step(st):
    C, u, v, w = st
    return (2 * C - 2 + 2 * v + 2 * w, u / 2, u / 2, u)


def stage_recurrence(ctx):
    st = (F(5, 3), F(1, 18), F(2, 9), F(1, 18))
    ok(sum(st) == 2 and 2 - 4 * st[2] > 0 and 2 - 4 * st[3] > 0, 'initial state')
    states = [st]
    for n in range(1, 61):
        st = step(st)
        states.append(st)
        q = 9 * 2 ** n
        C, u, v, w = st
        ok(C + u + v + w == 2, 'invariant')
        ok(C == 2 - F(2, q) and (u, v, w) == (F(1, 2 * q), F(1, 2 * q), F(1, q)), 'closed form')
        ok(2 - 4 * v > 0 and 2 - 4 * w > 0, 'third-row coefficients stay positive')
        ok((2 - min(u, v, w)) / C == F(4 * q - 1, 4 * q - 4), 'worst radical slope')
        ok((2 - (u + v + w) / 3) / C == F(3 * q - 1, 3 * q - 3), 'averaged radical slope')
        ok(2 / C == F(q, q - 1), 'different slope')
    C1 = states[1][0]
    ok(C1 == F(17, 9) and 6 * C1 == F(34, 3) and states[2][0] == F(35, 18), 'first two steps')
    ok((2 - states[1][1]) / C1 == F(71, 68) and (2 - F(2, 18) / 3) / C1 == F(53, 51), 'slopes at n=1')
    ok(F(53, 51) < F(71, 68) < F(35, 33) and F(18, 17) < F(12, 11), 'comparison with the old floor')
    ok(6 * F(71, 68) < F(71, 11) and 53 * 33 == 1749 and 35 * 51 == 1785, 'both slopes beat 35/33 and 71/11')
    for C, u, v, w in states[:13]:
        for k in range(1, 2001):
            e = 2 if k % 2 else 1
            cost = 2 * (1 - F(1, e)) + (2 - u * g4(e * k // 2)) / e
            bound = 2 - u / 2 * g4(k)
            ok(cost <= bound and (k % 2 == 0 or cost == bound), 'first row')
            ok(2 - u * g4(k) <= 2 - u, 'second row')
        ok(2 * C - ((2 - 4 * v) + (2 - 4 * w)) / 2 == 2 * C - 2 + 2 * v + 2 * w, 'third row')
        # Riemann-Hurwitz forms: the identity cover, B (degree 4), A (degree 2) and power maps
        ok(C == -4 + (2 - u) + (2 - v) + (2 - w), 'sharp on the identity')
        ok(4 * C == -4 + 4 * (2 - u) + (2 - 4 * v) + (2 - 4 * w), 'sharp on B')
        Cn, un, vn, wn = step((C, u, v, w))
        ok(2 * Cn == -4 + (2 - 2 * un) + (2 - 2 * vn) + 2 * (2 - wn), 'new state sharp on A')
        for k in range(1, 61):
            ok(C * k <= -4 + (2 - u * g4(k)) + (2 - w * g4(k)) + k * (2 - v), 'power map')
        # mutations
        rejected(not 2 * Cn <= -4 + (2 - 2 * u) + (2 - 2 * u) + 2 * (2 - u), 'no halving of the ramified credit')
        rejected(2 * C - 1 + v + w + 2 * u > 2, 'half share on the two extra points')
    depth = {}
    for den in (10, 100, 1000, 10 ** 6):
        n = 1
        while not F(1, 9 * 2 ** n - 1) < F(1, den):
            n += 1
        depth[den] = (n, 24 * 2 ** n)
    ok(depth[10] == (1, 48) and depth[100] == (4, 384) and depth[1000] == (7, 3072), 'depth table')
    return {'C1': str(C1), 'C2': str(states[2][0]), 'depth_for_eta': {f'1/{k}': v for k, v in depth.items()}}


# --------------------------------------------------------------------------
# local: the quadratic lift over number fields (PARI/GP)
# --------------------------------------------------------------------------

GP_HEAD = r'''
default(parisizemax, 3000000000);
K = nfinit(t^2+1);
PL = [5, 7, 11, 13, 17, 19, 23, 29];
im = Mod(t, t^2+1);
dorow(id, n, m) =
{
  my(z, Prel, rts, r, y, eq, Pabs, a, kk, L, mL, nL, rL, yL, decK, decL, PK, PP, vz, v1, vh, gen, genL, ab);
  z = Mod(n, t^2+1)/Mod(m, t^2+1);
  Prel = x^2 + (4*n-2*m)*x + m^2;
  rts = nfroots(K, Prel);
  if(#rts > 0,
    r = rts[1]/Mod(m, t^2+1);
    if(-(r-1)^2/(4*r) != z, print("ERR ", id); return(0));
    y = 8*im*r*(r^2-1)/(r+im)^4;
    for(ip = 1, #PL,
      decK = idealprimedec(K, PL[ip]);
      for(a1 = 1, #decK,
        PK = decK[a1];
        print("R ", id, " ", PL[ip], " ", a1, " ", PK.f, " ", nfeltval(K, z, PK), " ", nfeltval(K, 1-z, PK), " ", nfeltval(K, 2*z-1, PK), " 1 1 1 0 ", nfeltval(K, y, PK), " ", nfeltval(K, y-1, PK))));
    return(1));
  eq = rnfequation(K, Prel, 1);
  Pabs = eq[1]; a = eq[2]; kk = eq[3];
  L = nfinit([Pabs, 60]);
  mL = subst(m, t, a); nL = subst(n, t, a);
  rL = (Mod(x, Pabs) - kk*a)/mL;
  if(-(rL-1)^2/(4*rL) != nL/mL, print("ERR ", id); return(0));
  yL = 8*a*rL*(rL^2-1)/(rL+a)^4;
  for(ip = 1, #PL,
    decK = idealprimedec(K, PL[ip]);
    decL = idealprimedec(L, PL[ip]);
    for(a1 = 1, #decK,
      PK = decK[a1];
      vz = nfeltval(K, z, PK); v1 = nfeltval(K, 1-z, PK); vh = nfeltval(K, 2*z-1, PK);
      gen = lift(nfbasistoalg(K, PK.gen[2]));
      genL = subst(gen, t, a);
      for(a2 = 1, #decL,
        PP = decL[a2];
        ab = (#decK == 1) || (nfeltval(L, genL, PP) > 0);
        if(ab,
          print("R ", id, " ", PL[ip], " ", a1, " ", PK.f, " ", vz, " ", v1, " ", vh, " 2 ", PP.e/PK.e, " ", PP.f/PK.f, " ", idealval(L, L.diff, PP), " ", nfeltval(L, yL, PP), " ", nfeltval(L, yL-1, PP))))));
  return(1);
}
kum(p, k) =
{
  my(Fk, dec);
  Fk = nfinit(x^6 - 2*p^k);
  dec = idealprimedec(Fk, p);
  for(i = 1, #dec, print("K ", p, " ", k, " ", dec[i].e, " ", dec[i].f, " ", nfeltval(Fk, Mod(x, Fk.pol), dec[i]), " ", idealval(Fk, Fk.diff, dec[i])));
}
'''


def _gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _gpow(a, k):
    out = (1, 0)
    for _ in range(k):
        out = _gmul(out, a)
    return out


def _gstr(a):
    return f'({a[0]}+({a[1]})*t)'


def stage_local(ctx):
    gp = shutil.which('gp')
    if gp is None:
        if ctx['allow_skip_gp']:
            return {'skipped': 'PARI/GP not found'}
        raise AssertionError('PARI/GP (gp) not found; pass --allow-skip-gp to skip this stage')
    rng = random.Random(20261212)
    primes = {5: (2, 1), 13: (3, 2), 17: (4, 1), 29: (5, 2), 7: (7, 0), 11: (11, 0), 19: (19, 0), 23: (23, 0)}

    def unit(p):
        while True:
            a = (rng.randint(-4, 4), rng.randint(-4, 4))
            if a != (0, 0) and (a[0] ** 2 + a[1] ** 2) % p:
                return a

    cases = []
    for p, pi_ in primes.items():
        for kind in ('zero', 'one', 'inf', 'half'):
            for k in (1, 2, 3, 4, 5, 6):
                for _ in range(2):
                    pk = _gpow(pi_, k)
                    u1, u2 = unit(p), unit(p)
                    if kind == 'zero':
                        n, m = _gmul(pk, u1), u2
                    elif kind == 'one':
                        t1 = _gmul(pk, u1)
                        n, m = (u2[0] - t1[0], u2[1] - t1[1]), u2
                    elif kind == 'inf':
                        n, m = u2, _gmul(pk, u1)
                    else:
                        t1 = _gmul(pk, u1)
                        n, m = (u2[0] + 2 * t1[0], u2[1] + 2 * t1[1]), (2 * u2[0], 2 * u2[1])
                    cases.append((kind, p, k, n, m))
        # trivial quadratic: r in K, z = A(r)
        for kind in ('rzero', 'rpole', 'rhalf'):
            for k in (1, 2, 3):
                pk = _gpow(pi_, k)
                u1, u2 = unit(p), unit(p)
                t1 = _gmul(pk, u1)
                if kind == 'rzero':
                    rn, rd = (u2[0] + t1[0], u2[1] + t1[1]), u2          # r = 1 + pi^k u
                elif kind == 'rpole':
                    rn, rd = t1, u2                                       # r = pi^k u
                else:
                    iu = _gmul((0, 1), u2)
                    rn, rd = (iu[0] + t1[0], iu[1] + t1[1]), u2          # r = i + pi^k u
                dn = (rn[0] - rd[0], rn[1] - rd[1])
                sq = _gmul(dn, dn)
                n, m = (-sq[0], -sq[1]), _gmul((4, 0), _gmul(rn, rd))
                cases.append((kind, p, k, n, m))
    good = []
    for case in cases:
        kind, p, k, n, m = case
        if n == (0, 0) or m == (0, 0) or n == m or (2 * n[0], 2 * n[1]) == m:
            continue
        good.append(case)
    lines = [GP_HEAD]
    for idx, (kind, p, k, n, m) in enumerate(good):
        lines.append(f'dorow({idx}, {_gstr(n)}, {_gstr(m)});')
    for p in (5, 7, 11):
        for k in range(1, 13):
            lines.append(f'kum({p}, {k});')
    lines.append('print("DONE");')
    run = subprocess.run([gp, '-q', '-f'], input='\n'.join(lines) + '\n', text=True, capture_output=True, timeout=1800)
    out = run.stdout.split('\n')
    ok(run.returncode == 0 and 'DONE' in out, 'gp run failed: ' + run.stderr[-400:])
    ok(not any(ln.startswith('ERR') for ln in out), 'gp reported an inconsistent root')
    groups = {}
    kummer = []
    for ln in out:
        tok = ln.split()
        if not tok:
            continue
        if tok[0] == 'R':
            ok(len(tok) == 14, 'malformed gp record')
            cid, p, a1, fk, vz, v1, vh, nl, e, f, d, vy, vy1 = (int(t) for t in tok[1:])
            groups.setdefault((cid, p, a1), []).append((fk, vz, v1, vh, nl, e, f, d, vy, vy1))
        elif tok[0] == 'K':
            kummer.append(tuple(int(t) for t in tok[1:]))
    ok(len({key[0] for key in groups}) == len(good), 'every case reported')
    states = [(F(5, 3), F(1, 18), F(2, 9), F(1, 18)), (F(17, 9), F(1, 36), F(1, 36), F(1, 18))]
    cover = {}
    planted_seen = set()
    seen = {'ramified': 0, 'even_unramified_half_order': 0, 'odd_pole_unramified': 0, 'half_two_targets': 0,
            'half_order_4k': 0}
    for (cid, p, a1), recs in groups.items():
        fk, vz, v1, vh, nl = recs[0][:5]
        ok(all(rec[:5] == recs[0][:5] for rec in recs), 'consistent downstairs data')
        ok(sum(rec[5] * rec[6] for rec in recs) == nl, 'sum of e f equals the relative degree')
        ok(sum(1 for val in (vz > 0, v1 > 0, vz < 0, vh > 0) if val) <= 1, 'at most one hit type')
        if vz > 0 or v1 > 0:
            k = vz if vz > 0 else v1
            kind = 'zero' if vz > 0 else 'one'
            if nl == 1:
                ok(k % 2 == 0, 'rational root forces even order')
            for fk_, vz_, v1_, vh_, nl_, e, f, d, vy, vy1 in recs:
                ok(e == (2 // gcd(2, k) if nl == 2 else 1), 'relative ramification index')
                ok(d == e - 1, 'tame different exponent')
                ok(vy == e * k // 2 and vy1 == 0, 'order of the hit of y at zero')
            e = recs[0][5]
            shape = 'ramified' if e == 2 else ('trivial' if nl == 1 else ('split' if len(recs) == 2 else 'inert'))
            seen['ramified'] += e == 2
            seen['even_unramified_half_order'] += (e == 1 and k % 2 == 0 and recs[0][8] == k // 2 != k)
            for C, u, v, w in states:
                actual = sum(F(rec[6], nl) * (2 * rec[7] + (2 - u * g4(rec[8]))) for rec in recs)
                ok(actual == 2 * (1 - F(1, e)) + (2 - u * g4(e * k // 2)) / e, 'first-row cost formula')
                ok(actual <= 2 - u / 2 * g4(k), 'first-row bound')
        elif vz < 0:
            k, kind = -vz, 'inf'
            ok(len(recs) == nl, 'poles of z split')
            seen['odd_pole_unramified'] += (k % 2 == 1 and nl == 2)
            for rec in recs:
                ok(rec[5:] == (1, 1, 0, k, 0), 'pole row')
            shape = 'split' if nl == 2 else 'trivial'
            for C, u, v, w in states:
                ok(sum(F(rec[6], nl) * (2 - u * g4(rec[8])) for rec in recs) == 2 - u * g4(k), 'second-row cost')
        elif vh > 0:
            k, kind = vh, 'half'
            ok(len(recs) == nl, 'the fibre over 1/2 splits')
            pats = sorted((rec[8], rec[9]) for rec in recs)
            for rec in recs:
                ok(rec[5:8] == (1, 1, 0), 'unramified over 1/2')
            if nl == 2:
                ok(pats == [(-4 * k, -4 * k), (0, 4 * k)], 'one branch to 1 and one to infinity, order 4k')
                seen['half_two_targets'] += 1
                seen['half_order_4k'] += 1
            else:
                ok(pats in ([(-4 * k, -4 * k)], [(0, 4 * k)]), 'single branch over 1/2')
            shape = 'split' if nl == 2 else 'trivial'
            for C, u, v, w in states:
                actual = sum(F(rec[6], nl) * ((2 - 4 * v) if rec[9] > 0 else (2 - 4 * w)) for rec in recs)
                ok(actual <= max(2 - 4 * v, 2 - 4 * w) and (nl == 1 or actual == ((2 - 4 * v) + (2 - 4 * w)) / 2),
                   'third-row cost')
        else:
            k, kind = 0, 'none'
            for rec in recs:
                ok(rec[5] == 1 and rec[7] == 0 and rec[8] == 0 and rec[9] == 0, 'no hit, no ramification')
            shape = 'trivial' if nl == 1 else ('split' if len(recs) == 2 else 'inert')
        cover[(kind, shape, fk)] = cover.get((kind, shape, fk), 0) + 1
        pk, pp, pkk = good[cid][0], good[cid][1], good[cid][2]
        if pp == p and kind != 'none':
            planted_seen.add((pk, p, pkk, kind, k))
    need = [('zero', 'ramified'), ('zero', 'split'), ('zero', 'inert'), ('zero', 'trivial'),
            ('one', 'ramified'), ('one', 'split'), ('one', 'inert'),
            ('inf', 'split'), ('inf', 'trivial'), ('half', 'split'), ('half', 'trivial'),
            ('none', 'split'), ('none', 'inert'), ('none', 'trivial')]
    for kind, shape in need:
        for fk in (1, 2):
            ok(cover.get((kind, shape, fk), 0) > 0, f'coverage of {kind}/{shape}/residue degree {fk}')
    # the data refute four tempting simplifications of the local table
    rejected(seen['ramified'] > 0, 'the quadratic lift never ramifies')
    rejected(seen['even_unramified_half_order'] > 0, 'an even-order hit keeps its full order upstairs')
    rejected(seen['odd_pole_unramified'] > 0, 'odd-order poles ramify like odd-order zeros')
    rejected(seen['half_two_targets'] > 0 and seen['half_order_4k'] > 0,
             'both branches over 1/2 go to the same mark, or with order k instead of 4k')
    # Kummer side of the bill: e = 6/gcd(6,k), node thickness k/gcd(6,k), tame different e-1
    ok(len({(p, k) for p, k, *_ in kummer}) == 36, 'all Kummer cases reported')
    for p, k, e, f, vs, d in kummer:
        ok(e == 6 // gcd(6, k) and vs == k // gcd(6, k) and d == e - 1, 'Kummer index, thickness and different')
    return {'cases': len(good), 'prime_records': len(groups), 'kummer_records': len(kummer),
            'coverage': {f'{a}/{b}/f{c}': n for (a, b, c), n in sorted(cover.items())}}


# --------------------------------------------------------------------------
# packet: Section 2.3
# --------------------------------------------------------------------------

def _pgcd_deg(a, b, p):
    """degree of gcd of two integer coefficient lists (high to low) modulo p."""
    def trim(c):
        c = [v % p for v in c]
        while c and c[0] == 0:
            c.pop(0)
        return c
    a, b = trim(a), trim(b)
    while b:
        inv = pow(b[0], -1, p)
        while len(a) >= len(b) and a:
            fct = a[0] * inv % p
            for i in range(len(b)):
                a[i] = (a[i] - fct * b[i]) % p
            a = trim(a)
        a, b = b, a
    return len(a) - 1


def stage_packet(ctx):
    import sympy as sp
    u, v, Z, xx, a, d = sp.symbols('u v Z xx a d')
    beta = sp.sqrt(-3)
    b = v * (u - v) * (u - 2 * v)
    c0 = u * (u - 3 * v) * (2 * u - 3 * v)
    Q = u ** 2 - 3 * u * v + 3 * v ** 2
    U, V, W = 27 * b ** 2, c0 ** 2, 4 * Q ** 3
    ok(sp.expand(U + V - W) == 0, 'U + V = W')
    nn, dd = 2 * u - 3 * v + beta * v, 2 * u - 3 * v - beta * v
    ok(sp.expand(nn * dd - 4 * Q) == 0, 'product 4Q')
    ok(sp.expand(nn ** 6 - dd ** 6 - 192 * beta * b * c0) == 0, 'difference of sixth powers')
    ok(sp.expand((nn / 2) ** 3 - (c0 + 3 * beta * b) / 2) == 0, 'cube identity')
    ok(sp.expand((Z ** 3 + sp.I) ** 4 - (Z ** 3 - sp.I) ** 4 - 8 * sp.I * Z ** 3 * (Z ** 6 - 1)) == 0, 'lambda of Z')
    # ramification of lambda(Z): indices over 0, 1, infinity and Riemann-Hurwitz
    over0, over1, overinf = [3, 3] + [1] * 6, [4, 4, 4], [4, 4, 4]
    ok(sum(over0) == sum(over1) == sum(overinf) == 12, 'degree twelve')
    ok(sum(e - 1 for e in over0 + over1 + overinf) == 2 * 12 - 2, 'no ramification elsewhere')
    ok(sp.gcd(sp.Poly(Z ** 6 - 1, Z), sp.Poly(6 * Z ** 5, Z)).degree() == 0, 'six simple rays')
    # 2-isogeny invariants
    A, B, w = d - a, -a * d, a + d
    ok(sp.expand(A ** 2 - 4 * B - w ** 2) == 0, 'isogenous quadratic')
    ok(sp.expand(16 * B ** 2 * (A ** 2 - 4 * B) - 16 * a ** 2 * d ** 2 * w ** 2) == 0, 'source discriminant')
    ok(sp.expand(16 * (w ** 2) ** 2 * ((2 * A) ** 2 - 4 * w ** 2) + 256 * a * d * w ** 4) == 0, 'target discriminant')
    ok(sp.expand(16 * ((2 * A) ** 2 - 3 * w ** 2) - 16 * (a ** 2 - 14 * a * d + d ** 2)) == 0, 'target c4')
    # the j-map x -> j* has degree 36 with coprime coordinates away from 6
    Ux = 27 * (xx - 1) ** 2 * (xx - 2) ** 2
    Vx = xx ** 2 * (xx - 3) ** 2 * (2 * xx - 3) ** 2
    Wx = 4 * (xx ** 2 - 3 * xx + 3) ** 3
    P1 = sp.Poly(sp.expand(Ux ** 2 - 14 * Ux * Vx + Vx ** 2), xx)
    P2 = sp.Poly(sp.expand(Ux * Vx * Wx ** 4), xx)
    ok((P1.degree(), P2.degree()) == (12, 34), 'affine degrees')
    res = sp.resultant(P1, P2)
    ok(abs(res) == 2 ** 232 * 3 ** 216, 'affine resultant')
    ok(sp.expand(U.subs({u: 1, v: 0})) == 0 and sp.expand((U ** 2 - 14 * U * V + V ** 2).subs({u: 1, v: 0})) == 16,
       'no common zero at infinity')
    c1 = [int(c) for c in P1.all_coeffs()]
    c2 = [int(c) for c in P2.all_coeffs()]
    for p in [q for q in range(5, 400) if all(q % t for t in range(2, int(q ** 0.5) + 1))]:
        ok(_pgcd_deg(c1[:], c2[:], p) == 0, f'coprime modulo {p}')
    # modulo 3 the pair has the common factor V^2; modulo 2 both coordinates vanish identically (degree -1)
    rejected(_pgcd_deg(c1[:], c2[:], 3) == 12 and _pgcd_deg(c1[:], c2[:], 2) == -1,
             'coprimality would also hold at 2, 3')
    # coefficients
    extra = 3 * (S_cost(4) + W_cost(4))
    ok(extra == F(26, 3) and F(5, 3) * 12 - extra == F(34, 3), 'remaining coefficient 34/3')
    lead = F(34, 3)
    ok(36 * W_cost(1) / lead == F(105, 17) and 36 * 2 / lead == F(108, 17), 'packet coefficients')
    ok(F(105, 17) < F(13, 2) and F(108, 17) < F(13, 2), 'below 13/2')
    ok(F(105, 17) / 6 == F(35, 34) and F(108, 17) / 6 == F(18, 17), 'restricted abc pair')
    for k in range(1, 4001):
        ok(W_cost(k) <= F(17, 18) * k + (k % 2), 'parity receiver charge')
    ok(5 * F(17, 18) + W_cost(1) + 2 * W_cost(3) == F(31, 3) and lead - F(31, 3) == 1, 'parity margin one')
    rest = lead - 3 * W_cost(1) - 2 * W_cost(3)
    ok(rest == F(11, 6) and W_cost(1) / rest == F(35, 33), 'three protected rays give 35/33')
    ok(F(13, 2) - F(71, 11) == F(1, 22) and F(13, 2) - F(70, 11) == F(3, 22) and F(13, 12) - F(35, 33) == F(1, 44),
       'Section 2.2 gaps')
    ok(6 - F(13, 12) * F(11, 2) == F(1, 24) and F(36, 1) - F(11, 2) * F(13, 2) == F(1, 4), 'Section 2.2 margins')
    return {'resultant': '2^232 * 3^216', 'packet': ['105/17', '108/17'], 'parity_margin': 1}


# --------------------------------------------------------------------------
# szpiro: Section 2.5
# --------------------------------------------------------------------------

def stage_szpiro(ctx):
    tight = []
    count = 0
    big = 60
    for v4 in range(0, 14):
        for v6 in range(0, 14):
            if v4 >= 4 and v6 >= 6:
                continue  # not minimal at residue characteristic >= 5
            if 3 * v4 != 2 * v6:
                deltas = [min(3 * v4, 2 * v6)]
            else:
                deltas = list(range(3 * v4, 3 * v4 + big))
            for vd in deltas:
                k0 = max(0, 3 * v4 - vd)       # order of the zero of z = j/1728
                k1 = max(0, 2 * v6 - vd)       # order of the zero of 1 - z
                pole = max(0, vd - 3 * v4)
                ok(pole == max(0, vd - 2 * v6), 'pole order seen from both invariants')
                cond = 0 if vd == 0 else (1 if v4 == 0 else 2)
                bp = vd - pole
                hit = 1 if (k0 or k1 or pole) else 0
                lhs, rhs = 6 * hit + bp, 2 * k0 + 3 * k1 + 6 * cond
                ok(lhs <= rhs, f'local Szpiro inequality at {(v4, v6, vd)}')
                if cond == 0 and k0:
                    ok(k0 % 3 == 0, 'good zero of z has order divisible by 3')
                if cond == 0 and k1:
                    ok(k1 % 2 == 0, 'good zero of 1-z has order divisible by 2')
                if cond == 2:
                    ok(bp <= 10 and (pole == 0 or bp == 6), 'additive budget')
                    if k0:
                        ok((bp + k0) % 3 == 0, 'additive zero of z')
                    if k1:
                        ok((bp + k1) % 2 == 0, 'additive zero of 1-z')
                if lhs == rhs and cond == 2:
                    tight.append((v4, v6, vd))
                count += 1
    ok((3, 4, 8) in tight and (4, 5, 10) in tight, 'the two sharp additive cases')
    # residue characteristic 2 or 3, ramification index e: b <= 36 e for every non-scalable short model
    worst = 0
    for p, a48, a864, a1728 in ((2, 4, 5, 6), (3, 1, 3, 3)):
        for e in range(1, 7):
            lim4, lim6 = 4 + a48 * e, 6 + a864 * e
            for v4 in range(0, lim4 + 12):
                for v6 in range(0, lim6 + 12):
                    if v4 >= lim4 and v6 >= lim6:
                        continue
                    if 3 * v4 != 2 * v6:
                        cands = [min(3 * v4, 2 * v6) - a1728 * e]
                    else:
                        cands = list(range(3 * v4 - a1728 * e, 3 * v4 + 40))
                    for vd in cands:
                        if vd < 0:
                            continue
                        bp = min(vd, 3 * v4)
                        ok(bp <= 36 * e, 'small-prime bound')
                        worst = max(worst, F(bp, e))
    rng = random.Random(5)
    for _ in range(2000):
        dl = F(rng.randint(1, 99), 1000)
        hj, n, bb, dk = (F(rng.randint(0, 10 ** 6), 7) for _ in range(4))
        cc = F(rng.randint(0, 1000))
        rad = (5 * hj + 6 * n - bb) / 6
        if hj <= (1 + dl) * (rad + dk) + cc:
            ok((1 - 5 * dl) * (hj + bb) <= 6 * (1 + dl) * (n + dk) + 6 * cc, 'final linear step')
    return {'tame_patterns': count, 'tight_additive': tight[:6], 'max_b_over_e_at_2_3': str(worst)}


# --------------------------------------------------------------------------
# cyclic: finite lemmas of Section 1.2
# --------------------------------------------------------------------------

def stage_cyclic(ctx):
    spf = sieve_spf(4100)
    worst2 = 0
    for q in range(3, 4100):
        n = q
        p = spf[n]
        while n % p == 0:
            n //= p
        if n != 1:
            continue  # prime powers only
        phi = q - q // p
        units = [x for x in range(1, q) if x % p]
        for e in range(1, 41):
            cnt = sum(1 for x in units if pow(x, e, q) == 1)
            if p > 2:
                ok(cnt == gcd(e, phi) <= e, 'odd prime power root count')
            else:
                ok(cnt <= 2 * e, 'two-power root count')
                if e > 0 and cnt > e:
                    worst2 = max(worst2, F(cnt, e))
    ok(worst2 == 2, 'the factor two is attained at powers of two')
    rejected(sum(1 for x in (1, 3, 5, 7) if pow(x, 2, 8) == 1) == 4 > 2, 'bound e at a power of two')
    for M in range(2, 601):
        om = len(set(prime_factors(M, spf)))
        units = [x for x in range(1, M) if gcd(x, M) == 1]
        for e in range(1, 9):
            ok(sum(1 for x in units if pow(x, e, M) == 1) <= (2 * e) ** om, 'composite root count')
    rng = random.Random(11)
    for _ in range(5000):
        r = [F(rng.randint(0, 50), 150) for _ in range(3)]
        dsg = [F(rng.randint(0, 50), 150) for _ in range(3)]
        dlt = F(rng.randint(1, 99), 1000)
        tot = sum(r)
        costs = [tot - r[i] + dsg[i] - dsg[(i + 1) % 3] for i in range(3)]
        ok(sum(costs) == 2 * tot and min(costs) + 2 * dlt <= F(2, 3) * tot + 2 * dlt, 'cyclic budget')
        sig = dlt / 100
        Uq, Lq = F(rng.randint(10 ** 6, 10 ** 9)), F(rng.randint(10, 1000))
        e = sig * Uq / Lq
        n = sig ** 2 * Uq / (100 * Lq)
        ok(4 * n * Uq / e == sig * Uq / 25, 'height of the root quotient')
        ok(F(49, 100) * dlt / (1 + dlt) >= 2 * sig or dlt >= F(1, 10), 'one block carries mass 2 sigma U')
    for M in range(2, 80):
        best = min(max(A, B) for A in range(1, 4 * M) for B in range(1, 4 * M)
                   if A != B and gcd(A, B) == 1 and gcd(A * B, M) == 1 and (A - B) % M == 0)
        ok(best >= M + 1, 'a nontrivial quotient congruent to 1 has height above M')
    for A in range(1, 300):
        for B in range(1, 300):
            if A != B:
                ok(abs(math.log(A / B)) * max(A, B) >= 1 - 1e-12, 'real separation')
    for Bn in range(1, 60):
        for n in range(1, Bn + 1):
            ok(F(Bn, n) ** n <= comb(Bn, n), 'subset count')
    return {'two_power_ratio': str(worst2)}


# --------------------------------------------------------------------------
# density: the leading constant (4) of Section 1.4 against exact counts
# --------------------------------------------------------------------------

def stage_density(ctx):
    import numpy as np

    def primes_upto(n):
        sv = np.ones(n + 1, dtype=bool)
        sv[:2] = False
        for i in range(2, int(n ** 0.5) + 1):
            if sv[i]:
                sv[i * i::i] = False
        return np.nonzero(sv)[0]

    P = primes_upto(10 ** 6).astype(np.float64)
    euler = float(np.exp(np.sum(np.log((1 - 1 / P) * (1 - 2 / P)
                                       + 3 * (1 - 1 / P) ** 2 / (P * (1 - P ** (-1.0 / 3)))))))
    half_beta = math.gamma(1 / 3) ** 2 / math.gamma(2 / 3) / 2
    tail = 9 * 1e6 ** (-1 / 3) / math.log(1e6)          # sum over p > 10^6 of 3 p^(-4/3), to first order
    c_star = half_beta * euler
    ok(abs(half_beta - 2.6499581254) < 1e-9, 'half of B(1/3,1/3)')
    ok(42.0 < c_star < c_star * math.exp(2 * tail) < 43.0, 'numerical value of the constant (4)')
    ok(c_star > 3 * 2 ** (-1 / 3) * 6 / math.pi ** 2 > 1.44, 'the elementary lower bound for (4)')
    p0 = float(np.exp(np.sum(np.log(1 - 4 / P ** 2 + 3 / P ** 3))))
    ok(abs(float(np.exp(np.sum(np.log(1 - 1 / P ** 2)))) - 6 / math.pi ** 2) < 1e-6, 'primitive density')

    def weight(Fx, exact=True):
        """density of primitive pairs with abc / rad(abc) = Fx"""
        w, n, q = p0, Fx, 2
        while n > 1:
            if n % q == 0:
                j = 0
                while n % q == 0:
                    n //= q
                    j += 1
                w *= 3 * (1 - 1 / q) ** (2 if exact else 1) * q ** (-(j + 1)) / (1 - 4 / q ** 2 + 3 / q ** 3)
            q += 1
        return w

    def area(m, n=400001):
        """area of {x, y > 0, x + y <= 1, x y (x + y) <= m}"""
        if m >= 0.25:
            return 0.5
        t = (np.arange(n) + 0.5) / n
        u0 = (1 - math.sqrt(1 - 4 * m)) / 2
        u = u0 + (0.5 - u0) * t ** 3
        val = (m / (u * (1 - u))) ** (2 / 3) * 3 * t ** 2
        return 0.5 * (2 * u0 + 2 * (0.5 - u0) * float(val.mean()))

    ok(abs(area(1e-9) / 1e-6 - half_beta) < 0.01, 'small-parameter area law')
    rows = {}
    for X in (10 ** 7, 10 ** 8):
        C = int(math.isqrt(X))
        rad = np.ones(C + 1, dtype=np.int64)
        for q in primes_upto(C):
            rad[q::q] *= q
        exc = np.arange(C + 1, dtype=np.int64)
        exc[0] = 1
        exc //= rad
        cnt = np.zeros(5, dtype=np.int64)
        total = 0
        for c in range(2, C + 1):
            a = np.arange(1, c, dtype=np.int64)
            ra = rad[1:c]
            good = (ra * ra[::-1] <= X // int(rad[c])) & (np.gcd(a, c) == 1)
            total += int(good.sum())
            fv = exc[1:c] * exc[1:c][::-1] * int(exc[c])
            sel = good & (fv <= 4)
            cnt += np.bincount(fv[sel], minlength=5)[:5]
        scaled = []
        for Fx in (1, 2, 3, 4):
            model = weight(Fx) * C * C * area(X * Fx / C ** 3)
            sc = (int(cnt[Fx]) / model - 1) * (X * Fx) ** (1 / 6)
            ok(0.45 < sc < 0.95, f'class {Fx} at X={X}: density times area, up to the X^(-1/6) cusp term')
            scaled.append(round(sc, 3))
        wrong = weight(2, exact=False) * C * C * area(X * 2 / C ** 3)
        rejected(not 0.45 < (int(cnt[2]) / wrong - 1) * (2 * X) ** (1 / 6) < 0.95, 'exact order replaced by at least')
        rejected(not 0.45 < (int(cnt[1]) / (2 * weight(1) * C * C * area(X / C ** 3)) - 1) * X ** (1 / 6) < 0.95,
                 'beta integral without its factor one half')
        rows[str(X)] = {'ordered_triples_c_le_sqrtX': total, 'ratio_to_X^(2/3)': round(total / X ** (2 / 3), 4),
                        'scaled_class_excess_F1..4': scaled}
    ok(rows['100000000']['ordered_triples_c_le_sqrtX'] == 2114179, 'exact truncated count at 10^8')
    return {'C_star_primes_to_1e6': round(c_star, 4), 'tail_factor_bound': round(math.exp(2 * tail), 5),
            'half_beta': round(half_beta, 10), 'P_squarefree_class': round(p0, 8), 'counts': rows}


def sieve_spf(n):
    spf = list(range(n + 1))
    i = 2
    while i * i <= n:
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    return spf


def prime_factors(n, spf):
    out = []
    while n > 1:
        p = spf[n]
        out.append(p)
        n //= p
    return out


# --------------------------------------------------------------------------
# interp: Section 1.3
# --------------------------------------------------------------------------

def _comps(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in _comps(total - first, parts - 1):
            yield (first,) + rest


def strip_points(m, q, v, K):
    pts = []
    for tot in range(K + 1):
        for y in _comps(tot, m):
            vy = sum(a * b for a, b in zip(v, y))
            lo = -(vy // (m * q))
            hi = (K - 1 - vy) // (m * q)
            for xv in range(lo, hi + 1):
                pts.append((xv, y))
    return pts


def strip_rank(m, q, v, K=None, prime=2147483629):
    import numpy as np
    D = (m + 1) * q
    if K is None:
        K = D + q
    mons = [(a, beta) for a in range((D - 1) // q + 1) for tot in range(D - q * a) for beta in _comps(tot, m)]
    pts = strip_points(m, q, v, K)
    mat = np.zeros((len(pts), len(mons)), dtype=np.int64)
    for i, (xv, y) in enumerate(pts):
        xp = [pow(xv, a, prime) for a in range((D - 1) // q + 1)]
        yp = [[pow(yi, b, prime) for b in range(D)] for yi in y]
        for jx, (a, beta) in enumerate(mons):
            val = xp[a]
            for yi, bi in zip(yp, beta):
                val = val * yi[bi] % prime
            mat[i, jx] = val
    rows, cols = mat.shape
    rk = 0
    for c in range(cols):
        nz = np.nonzero(mat[rk:, c])[0]
        if nz.size == 0:
            continue
        piv = rk + int(nz[0])
        if piv != rk:
            mat[[rk, piv]] = mat[[piv, rk]]
        mat[rk] = (mat[rk] * pow(int(mat[rk, c]), -1, prime)) % prime
        low = np.nonzero(mat[rk + 1:, c])[0] + rk + 1
        if low.size:
            mat[low] = (mat[low] - np.outer(mat[low, c], mat[rk])) % prime
        rk += 1
        if rk == rows:
            break
    return rk, len(mons), len(pts)


def bareiss_det(M):
    n = len(M)
    A = [row[:] for row in M]
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        akk = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            row_i, row_k = A[i], A[k]
            for j in range(k + 1, n):
                row_i[j] = (row_i[j] * akk - aik * row_k[j]) // prev
        prev = akk
    return sign * A[n - 1][n - 1]


def vp(n, p):
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def toy_minors(m, q, p, v, rng, trials, first_order=False):
    D = (m + 1) * q
    K = D + q
    half = (K + 1) // 2
    V = strip_points(m, q, v, K)
    Sp = sorted(set(V) | {(xv + 1, y) for xv, y in V})
    ok(all(xv + half >= 0 for xv, y in Sp), 'shifted exponents are nonnegative')
    units = [t for t in range(2, 40) if t % p]
    z = 1 + (p if first_order else p ** q) * rng.choice([t for t in range(1, 40) if t % p])
    ws = [1] + [rng.choice(units) for _ in range(m - 1)]
    ustar = rng.choice(units)
    us = [ustar] + [(ustar * pow(wi, -1, p)) % p + p * rng.randrange(0, 4) for wi in ws[1:]]
    ok(all((ui * wi - ustar) % p == 0 for ui, wi in zip(us, ws)), 'toy congruences')
    first = [(r, nu) for r in range((D - 1) // q + 1) for tot in range(D - q * r) for nu in _comps(tot, m)]
    second = [beta for tot in range((D + 1) // 2) for beta in _comps(tot, m)]
    bound = sum(D - sum(beta) for beta in second)

    def column(xv, y):
        n = xv + half
        col = [comb(n, r) * math.prod(comb(yi, ni) for yi, ni in zip(y, nu)) for r, nu in first]
        bxy = z ** n * math.prod(wi ** yi for wi, yi in zip(ws, y))
        for beta in second:
            if all(yi >= bi for yi, bi in zip(y, beta)):
                col.append(bxy * math.prod(comb(yi, bi) for yi, bi in zip(y, beta)) * ustar ** (K - sum(y))
                           * math.prod(ui ** (yi - bi) for ui, yi, bi in zip(us, y, beta)))
            else:
                col.append(0)
        return col

    size = len(first) + len(second)
    ok(len(Sp) >= size, 'enough columns')
    vals = []
    for _ in range(trials):
        cols = rng.sample(Sp, size)
        mat = [list(row) for row in zip(*[column(xv, y) for xv, y in cols])]
        det = bareiss_det(mat)
        if det:
            vals.append(vp(det, p))
    return vals, bound, size, len(first), len(second)


def stage_interp(ctx):
    facts = {'ranks': []}
    full = [(1, 2, (0,)), (1, 5, (0,)), (2, 2, (0, 1)), (2, 2, (0, -1)), (2, 3, (0, 1)), (2, 3, (0, -1)),
            (2, 3, (0, 3)), (2, 3, (0, -3)), (2, 5, (0, 1)), (2, 5, (0, -3)), (2, 5, (0, 5)), (2, 7, (0, -7)),
            (2, 7, (0, 3)), (3, 2, (0, 1, 2)), (3, 2, (0, -2, -1)), (3, 2, (0, 1, -1)), (3, 3, (0, 1, 2)),
            (3, 3, (0, -2, -4)), (3, 3, (0, 4, -1))]
    for m, q, v in full:
        ok(all((vi - i) % m == 0 and 2 * abs(vi) <= m * q for i, vi in enumerate(v)), 'admissible shifts')
        rk, nm, npts = strip_rank(m, q, v)
        ok(rk == nm, f'strip injectivity fails for {(m, q, v)}')
        facts['ranks'].append([m, q, list(v), nm, npts])
    for m, q, v in ((2, 3, (0, 0)), (2, 5, (0, 0)), (3, 2, (0, 0, 0))):
        rk, nm, npts = strip_rank(m, q, v)
        rejected(rk < nm, 'shifts violating v_i = i mod m keep injectivity')
    facts['composite_q'] = []
    for m, q, v in ((2, 4, (0, 1)), (2, 6, (0, 1)), (2, 9, (0, 1))):
        rk, nm, npts = strip_rank(m, q, v)
        facts['composite_q'].append([m, q, list(v), rk, nm])
    rng = random.Random(77)
    toy = []
    for m, q, p, v, trials in ((2, 2, 7, (0, 1), 6), (2, 2, 5, (0, -1), 6), (2, 3, 5, (0, 1), 2)):
        vals, bound, size, n0, n1 = toy_minors(m, q, p, v, rng, trials)
        ok(vals and min(vals) >= bound, f'minor divisibility fails for {(m, q, p)}: {vals} < {bound}')
        toy.append([m, q, p, n0, n1, bound, min(vals), len(vals)])
    ok(toy[0][3:6] == [34, 6, 28], 'toy dimensions at m=2, q=2')
    vals, bound, size, n0, n1 = toy_minors(2, 2, 7, (0, 1), rng, 6, first_order=True)
    rejected(vals and min(vals) < bound, 'first-order congruence for z gives the same divisibility')
    facts['toy_minors'] = toy
    # bookkeeping of the contradiction: (gamma/8) L against 204 L / m for m > 10^4 / gamma
    for den in (2, 10, 1000):
        gam = F(1, den)
        m = 10 ** 4 * den + 1
        ok(F(m + 2, m) <= 3 and 8 * F(8, m + 1) * 2 + 2 * F(m + 2, m * (m + 1)) <= F(200, m), 'height of the strip')
        ok(F(204, m) < gam / 8, 'contradiction margin')
    return facts


# --------------------------------------------------------------------------
# elliptic: Section 3
# --------------------------------------------------------------------------

def stage_elliptic(ctx):
    import sympy as sp
    import mpmath as mp
    ok(2304 * 6912 ** 2 * 2 ** 56 == 2 ** 80 * 3 ** 8 < 2 ** 93, 'height constant')
    ok(6912 == 24 ** 2 * 12 and 2304 == 2 * 1152 and 1152 == 4 * 288, 'cell counts')
    ok(2 ** 95 * (32) ** 5 == 2 ** 120, 'printed budget exponent')

    def B2(t):
        t = t - math.floor(t)
        return t * t - t + F(1, 6)

    ok(B2(F(1, 12)) == F(13, 144) and B2(F(1, 2)) == F(-1, 12) and B2(F(0)) == F(1, 6), 'Bernoulli values')
    for k in range(0, 13):
        ok(B2(F(k, 144)) >= F(13, 144), 'kernel on the twelfth of the circle')
    rejected(B2(F(1, 2)) < 0, 'pointwise positivity of the split kernel')
    rng = random.Random(3)
    for m in range(1, 25):
        ok(sum(B2(F(a, m)) for a in range(m)) == F(1, 6 * m), 'multiplication formula')
        for _ in range(40):
            n = rng.randint(1, 30)
            pts = [rng.randrange(m) for _ in range(n)]
            tot = sum(B2(F(a - b, m)) for a in pts for b in pts)
            ok(tot >= F(n * n, 6 * m * m), 'frequencies divisible by m carry full mass')
            ok(tot - n * F(1, 6) >= n * n * (F(1, 6 * m * m) - F(1, 6 * n)), 'after removing the diagonal')
    for r0 in (1, 2, 8, 100, 10 ** 6):
        n = 2 ** 28 * r0 ** 2
        ok(math.log(n) + 4 <= math.sqrt(n), 'log n + 4 <= sqrt n')
        ok(F(r0) / (2 ** 14 * r0) <= F(1, 2304), 'loss term absorbed')
    # the family E_n : Y^2 = X (X - 4)(X - a), a = 4 n^2 + 2, P_n = (2, 4 n)
    t = sp.symbols('t')
    Pj = sp.Poly(256 * (t ** 2 - t + 1) ** 3 - 128 * t ** 4 * (t - 1) ** 2, t)
    ok(Pj.count_roots(2, sp.oo) == 0 and Pj.eval(2) > 0, 'j >= 128 t^2 for t >= 2')
    for n in range(5, 505, 5):
        a = 4 * n * n + 2
        A2, A4 = -(a + 4), 4 * a
        xP, yP = F(2), F(4 * n)
        ok(yP ** 2 == xP * (xP - 4) * (xP - a), 'the marked point lies on the curve')
        slope = (3 * xP ** 2 + 2 * A2 * xP + A4) / (2 * yP)
        x2 = slope ** 2 - A2 - 2 * xP
        ok(x2 == a + F(1, 4 * n * n), 'abscissa of the double')
        ok(vp(x2.denominator, 5) == 2 * vp(n, 5) > 0 and (a * (a - 4)) % 5 != 0, 'good reduction at 5, formal kernel')
        b2, b4, b8 = 4 * A2, 2 * A4, -A4 * A4
        c4 = b2 * b2 - 24 * b4
        disc = -b2 * b2 * b8 - 8 * b4 ** 3
        ok(disc == 256 * a * a * (a - 4) ** 2, 'discriminant')
        tt = F(a, 4)
        jj = F(c4 ** 3, disc)
        ok(jj == 256 * (tt * tt - tt + 1) ** 3 / (tt * tt * (tt - 1) ** 2) and jj >= 128 * tt * tt, 'j-invariant')
        lj, ld = math.log(jj), math.log(disc)
        ok(ld <= 16 * math.log(2) + 4 * math.log(tt) + 1e-9 <= 2 * lj + 6 * math.log(2) + 2e-9, 'discriminant budget')
        ok((1 + lj + ld) / (1 + lj) <= 4, 'R_0 = 8 suffices, with room')
        for pr in sp.primefactors(2 * n * n - 1):
            if pr > 5:
                ok((a - 4) % pr == 0 and (4 * (4 - 0)) % pr != 0, 'node at X = 4 with slopes +-2')
    # archimedean part of 12 F against log^+ |j| on the standard fundamental domain
    mp.mp.dps = 20
    worst = -mp.inf
    for ix in range(-10, 11):
        xr = mp.mpf(ix) / 20
        y0 = mp.sqrt(1 - xr * xr)
        for iy in range(0, 60):
            yv = y0 + mp.mpf(iy) / 8
            qq = mp.exp(2j * mp.pi * (xr + 1j * yv))
            prod = mp.mpf(1)
            e4 = mp.mpc(1)
            for nn in range(1, 60):
                qn = qq ** nn
                prod *= (1 - qn) ** 24
                e4 += 240 * sum(dv ** 3 for dv in range(1, nn + 1) if nn % dv == 0) * qn
            phi = -mp.log((2 * mp.pi) ** 12 * yv ** 6 * abs(qq * prod))
            jv = e4 ** 3 / (qq * prod)
            worst = max(worst, phi - max(mp.mpf(0), mp.log(abs(jv))))
    ok(worst <= 20, '12 F <= h(j) + 20 at each archimedean place')
    return {'archimedean_margin_max': mp.nstr(worst, 8), 'family_samples': 100}


# --------------------------------------------------------------------------
# census: own kernel-lattice certificates
# --------------------------------------------------------------------------

def dlog_odd(q, p, m):
    """ell in [0, p^m) with q^(p-1) = (1+p)^ell modulo p^(m+1); self-certifying."""
    mod = p ** (m + 1)
    target = pow(q, p - 1, mod)
    rem, gen, ell, pp = target, (1 + p) % mod, 0, 1      # gen = (1+p)^(p^i), pp = p^i
    for i in range(m):
        quo, left = divmod(rem - 1, pp * p)
        if left:
            raise AssertionError('discrete logarithm lift lost its congruence')
        c = quo % p
        if c:
            ell += c * pp
            rem = rem * pow(gen, -c, mod) % mod
        gen = pow(gen, p, mod)
        pp *= p
    if pow(1 + p, ell, mod) != target:
        raise AssertionError('discrete logarithm failed its certificate')
    return ell


def dlog_two(q, m):
    """ell in [0, 2^(m-1)) with q = +-5^ell modulo 2^(m+1), m >= 2; self-certifying."""
    mod = 1 << (m + 1)
    target = q % mod if q % 4 == 1 else (-q) % mod
    rem, gen, ell = target, 5 % mod, 0                    # gen = 5^(2^i)
    for i in range(m - 1):
        if (rem - 1) % (1 << (i + 2)):
            raise AssertionError('2-adic discrete logarithm lift lost its congruence')
        if ((rem - 1) >> (i + 2)) & 1:
            ell += 1 << i
            rem = rem * pow(gen, -1, mod) % mod
        gen = gen * gen % mod
    if pow(5, ell, mod) != target:
        raise AssertionError('2-adic discrete logarithm failed its certificate')
    return ell


class Dlogs:
    def __init__(self):
        self.store = {}

    def get(self, p, q, m):
        top, val = self.store.get((p, q), (0, 0))
        if top < m:
            top = m + max(32, m // 2)
            val = dlog_two(q, top) if p == 2 else dlog_odd(q, p, top)
            self.store[(p, q)] = (top, val)
        return val % ((1 << (m - 1)) if p == 2 else p ** m)


def kernel_basis(ells, N):
    """Rows spanning {e : sum e_i ells_i = 0 mod N} (N a prime power) and its index in Z^k."""
    g = N
    for l in ells:
        g = gcd(g, l % N)
    idx = N // g
    if idx == 1:
        return None, 1
    red = [((l % N) // g) % idx for l in ells]
    i0 = next(i for i, l in enumerate(red) if gcd(l, idx) == 1)
    inv = pow(red[i0], -1, idx)
    rows = []
    for i in range(len(ells)):
        row = [0] * len(ells)
        if i == i0:
            row[i0] = idx
        else:
            row[i] = 1
            row[i0] = (-red[i] * inv) % idx
        rows.append(row)
    return rows, idx


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def pair_reduce(B):
    B = [list(r) for r in B]
    k = len(B)
    for _ in range(100000):
        B.sort(key=lambda r: _dot(r, r))
        changed = False
        for i in range(k):
            ni = _dot(B[i], B[i])
            for j in range(k):
                if i == j:
                    continue
                mu = (2 * _dot(B[j], B[i]) + ni) // (2 * ni)
                if mu:
                    new = [x - mu * y for x, y in zip(B[j], B[i])]
                    if _dot(new, new) < _dot(B[j], B[j]):
                        B[j] = new
                        changed = True
        if not changed:
            break
    return B


def lll_reduce(B, delta=F(99, 100)):
    B = [list(r) for r in B]
    k = len(B)

    def gso():
        bs, mu = [], [[F(0)] * k for _ in range(k)]
        for i in range(k):
            vec = [F(x) for x in B[i]]
            for j in range(i):
                mu[i][j] = _dot(B[i], bs[j]) / _dot(bs[j], bs[j])
                vec = [a - mu[i][j] * b for a, b in zip(vec, bs[j])]
            bs.append(vec)
        return bs, mu

    bs, mu = gso()
    i = 1
    guard = 0
    while i < k:
        guard += 1
        if guard > 20000:
            break
        for j in range(i - 1, -1, -1):
            qv = round(mu[i][j])
            if qv:
                B[i] = [a - qv * b for a, b in zip(B[i], B[j])]
                bs, mu = gso()
        if _dot(bs[i], bs[i]) >= (delta - mu[i][i - 1] ** 2) * _dot(bs[i - 1], bs[i - 1]):
            i += 1
        else:
            B[i], B[i - 1] = B[i - 1], B[i]
            bs, mu = gso()
            i = max(i - 1, 1)
    return B


def _det(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    return sum((-1) ** j * M[0][j] * _det([row[:j] + row[j + 1:] for row in M[1:]]) for j in range(n) if M[0][j])


def basis_valid(B, ells, N, idx):
    """Postconditions: integer rows in the kernel and |det| equal to the index (so the rows span the kernel)."""
    return (all(isinstance(x, int) for r in B for x in r)
            and all(_dot(r, ells) % N == 0 for r in B) and abs(_det(B)) == idx)


def box_empty(B, caps, strict=True):
    """True if no nonzero integer combination of the rows lies in the box |e_q| <= caps[q].

    If e = c B then c_j = sum_q e_q (B^-1)[q][j] = sum_q e_q cof[j][q] / det, so
    sum_q caps[q] |cof[j][q]| < |det| for every j forces c = 0.
    """
    k = len(B)
    dt = abs(_det(B))
    for j in range(k):
        tot = 0
        for q in range(k):
            minor = [row[:q] + row[q + 1:] for i, row in enumerate(B) if i != j]
            cof = _det(minor) if k > 1 else 1
            tot += caps[q] * abs(cof)
        if (tot >= dt) if strict else (tot > dt):
            return False
    return True


def certify(ells, N, caps, stats=None):
    rows, idx = kernel_basis(ells, N)
    if rows is None:
        return False
    B = pair_reduce(rows) if len(rows) > 1 else rows
    for attempt in (0, 1):
        if not basis_valid(B, ells, N, idx):
            raise AssertionError('reduced basis failed its postconditions')
        if box_empty(B, caps):
            return True
        if attempt == 0 and len(rows) >= 3:
            if stats is not None:
                stats['lll'] += 1
            B = lll_reduce(B)
        else:
            break
    return False


def cert_m(S, p, caps, m, dl, stats):
    others = [q for q in S if q != p]
    N = (1 << (m - 1)) if p == 2 else p ** m
    stats['certs'] += 1
    return certify([dl.get(p, q, m) for q in others], N, [caps[q] for q in others], stats)


def best_cap(S, p, caps, dl, stats):
    cur = caps[p]
    mmin = 2 if p == 2 else 1
    if cur <= mmin:
        return cur
    need = sum(math.log(2 * caps[q] + 1) for q in S if q != p)
    m = max(mmin, int(need / math.log(p)))
    lo, hi, stp = mmin - 1, None, 1
    while m < cur:
        if cert_m(S, p, caps, m, dl, stats):
            hi = m
            break
        lo = m
        m += stp
        stp = min(2 * stp, 64)
    if hi is None:
        return cur
    if cur <= 100000:
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if cert_m(S, p, caps, mid, dl, stats):
                hi = mid
            else:
                lo = mid
    stats['passed'] += 1
    return hi


def powers_within(P, caps, bound):
    vals = [1]
    for q in P:
        new = []
        for val in vals:
            xv = val
            for _ in range(caps[q]):
                xv *= q
                if xv > bound:
                    break
                new.append(xv)
        vals = new
    return vals


def enumerate_support(R, S, caps, stats):
    out = set()
    k = len(S)
    for colors in product(range(3), repeat=k):
        A = tuple(S[i] for i in range(k) if colors[i] == 0)
        Bp = tuple(S[i] for i in range(k) if colors[i] == 1)
        Cp = tuple(S[i] for i in range(k) if colors[i] == 2)
        if not Cp or A > Bp:
            continue
        cmax = math.prod(q ** caps[q] for q in Cp)
        la, lb = powers_within(A, caps, cmax), powers_within(Bp, caps, cmax)
        for a in la:
            for b in lb:
                c = a + b
                if c > cmax:
                    continue
                stats['pairs'] += 1
                xv, good = c, True
                for q in Cp:
                    if xv % q:
                        good = False
                        break
                    e = 0
                    while xv % q == 0:
                        xv //= q
                        e += 1
                    if e > caps[q]:
                        raise AssertionError('a solution exceeds a certified exponent cap')
                if good and xv == 1:
                    out.add((R, min(a, b), max(a, b), c))
    return out


def solve_support(args):
    R, S, mode = args
    stats = {'certs': 0, 'passed': 0, 'lll': 0, 'pairs': 0, 'rounds': 0}
    if len(S) == 1:
        return R, S, {S[0]: 1}, [(2, 1, 1, 2)], stats
    b0 = 64 * R if mode == 'vkm' else 1 << 200
    caps = {p: b0 for p in S}
    dl = Dlogs()
    while True:
        changed = False
        stats['rounds'] += 1
        for p in S:
            new = best_cap(S, p, caps, dl, stats)
            if new < caps[p]:
                caps[p] = new
                changed = True
        if not changed:
            break
    return R, S, caps, sorted(enumerate_support(R, S, caps, stats)), stats


def supports_upto(X):
    spf = sieve_spf(X)
    out = []
    for R in range(2, X + 1, 2):
        ps = prime_factors(R, spf)
        if len(set(ps)) == len(ps):
            out.append((R, tuple(ps)))
    return out


def fingerprint(triples):
    return hashlib.sha256(''.join(f'{r},{a},{b},{c}\n' for r, a, b, c in sorted(triples)).encode('ascii')).hexdigest()


def table_row(triples, X):
    sel = [(r, a, b, c) for r, a, b, c in triples if r <= X]
    wt = lambda rows: sum(1 + (a != b) for r, a, b, c in rows)
    return (wt(sel), wt([t for t in sel if t[3] <= X]), wt([t for t in sel if t[3] > t[0]]),
            wt([t for t in sel if t[3] ** 10 >= X ** 11]))


def run_census(mode, procs):
    import multiprocessing as mpc
    tasks = [(R, S, mode) for R, S in supports_upto(5000)]
    tasks.sort(key=lambda t: -len(t[1]))
    with mpc.Pool(procs) as pool:
        res = list(pool.imap_unordered(solve_support, tasks, chunksize=4))
    return res


def stage_census(ctx):
    rep = load_report(ctx)
    sup = supports_upto(5000)
    card = [sum(1 for R, S in sup if len(S) == k) for k in range(1, 6)]
    ok(len(sup) == 1015 and card == [1, 366, 491, 151, 6], 'support census')
    # the cited starting bound log c <= R((5/2) log R + 9) gives exponents <= 64 R; 2^200 dominates it
    for R in (6, 30, 4290, 5000):
        vkm = R * (2.5 * math.log(R) + 9) / math.log(2)
        ok(vkm <= 64 * R < 2 ** 200, 'starting caps dominate the cited bound')
    runs = {}
    for mode in ('vkm', 'huge'):
        t0 = time.time()
        res = run_census(mode, ctx['procs'])
        trip = set()
        for R, S, caps, found, stats in res:
            trip.update(found)
        runs[mode] = (res, trip, time.time() - t0)
    res, trip, _ = runs['vkm']
    ok(runs['huge'][1] == trip, 'the census does not depend on the starting cap')
    ok(len(trip) == 1350 and fingerprint(trip) == CENSUS_SHA, 'triple list and its digest')
    ok(sum(1 + (a != b) for r, a, b, c in trip) == 2699, 'ordered count')
    ok(max(trip, key=lambda t: t[3]) == (4290, 121, 255879, 256000), 'largest c')
    ok(121 == 11 ** 2 and 255879 == 3 ** 9 * 13 and 256000 == 2 ** 11 * 5 ** 3 and 4290 == 2 * 3 * 5 * 11 * 13,
       'factorisation of the record')
    spf = sieve_spf(5000)
    for r, a, b, c in trip:
        ok(a + b == c and gcd(a, b) == 1 and a <= b, 'primitive triple')
        rad = 1
        for leg in (a, b, c):
            for q in prime_factors(r, spf):
                if leg % q == 0:
                    rad *= q
                    while leg % q == 0:
                        leg //= q
            ok(leg == 1, 'legs are supported on the radical')
        ok(rad == r, 'exact radical')
    rows = {}
    for ln in rep[181:193]:
        cells = [int(cell) for cell in ln.strip().strip('|').split('|')]
        rows[cells[0]] = tuple(cells[1:])
    ok(sorted(rows) == XLIST, 'the report table has the twelve cutoffs')
    mine = {X: table_row(trip, X) for X in XLIST}
    ok(mine == rows, f'table mismatch: {mine}')
    ok(mine[5000] == (2699, 2563, 296, 74), 'headline row')
    # soundness on real data: a certificate must fail one step below every exponent that occurs
    capmap = {R: (S, caps) for R, S, caps, found, stats in res}
    dl = Dlogs()
    stats = {'certs': 0, 'passed': 0, 'lll': 0, 'pairs': 0, 'rounds': 0}
    tested = 0
    for r, a, b, c in sorted(trip):
        S, caps = capmap[r]
        if len(S) == 1:
            continue
        for p in S:
            e = max(vp(leg, p) for leg in (a, b, c))
            ok(1 <= e <= caps[p], 'exponent within its certified cap')
            if e - 1 >= (2 if p == 2 else 1):
                rejected(not cert_m(S, p, caps, e - 1, dl, stats), 'certificate excludes an exponent that occurs')
                tested += 1
    # boundary equality: 1 + 8 = 9, modulus 3, cap 3 on the exponent of 2
    ell = dlog_odd(2, 3, 1)
    rows_, idx = kernel_basis([ell], 3)
    ok(idx == 3 and not box_empty(rows_, [3]) and not certify([ell], 3, [3]), 'strict criterion at the boundary')
    rejected(box_empty(rows_, [3], strict=False), 'non-strict criterion')
    rejected(not basis_valid([[2 * x for x in row] for row in rows_], [ell], 3, idx), 'proper sublattice')
    rejected(pow(4, ell + 1, 9) != pow(2, 2, 9), 'shifted discrete logarithm')
    caps_by_card = {k: max(max(caps.values()) for R, S, caps, f, s in res if len(S) == k) for k in range(1, 6)}
    caps_huge = {k: max(max(caps.values()) for R, S, caps, f, s in runs['huge'][0] if len(S) == k) for k in range(1, 6)}
    tot = {key: sum(s[key] for R, S, caps, f, s in res) for key in ('certs', 'passed', 'lll', 'pairs', 'rounds')}
    toth = {key: sum(s[key] for R, S, caps, f, s in runs['huge'][0]) for key in ('certs', 'passed', 'lll', 'pairs')}
    ctx['census'] = trip
    return {'supports': len(sup), 'by_cardinality': card, 'unordered': len(trip), 'ordered': 2699,
            'sha256': fingerprint(trip), 'table': {str(X): list(mine[X]) for X in XLIST},
            'max_caps_by_cardinality_vkm': caps_by_card, 'max_caps_by_cardinality_2^200': caps_huge,
            'totals_vkm': tot, 'totals_2^200': toth, 'failing_certificates_tested': tested,
            'seconds_vkm': round(runs['vkm'][2], 1), 'seconds_2^200': round(runs['huge'][2], 1)}


# --------------------------------------------------------------------------
# below: exhaustive search by the two smallest radicals
# --------------------------------------------------------------------------

def exact_radical_numbers(primes, H):
    vals = [1]
    for q in primes:
        new = []
        for val in vals:
            xv = val * q
            while xv <= H:
                new.append(xv)
                xv *= q
        vals = new
    return vals


def below_task(args):
    r1, p1, r2, p2, H, X, prim = args
    U = exact_radical_numbers(p1, H)
    V = exact_radical_numbers(p2, H)
    lim = X // (r1 * r2)
    found = set()
    tests = 0
    for u in U:
        for vv in V:
            for wv in (u + vv, abs(u - vv)):
                if wv == 0 or wv > H:
                    continue
                tests += 1
                g = gcd(wv, prim)
                if g > lim:
                    continue
                rad, xv = g, wv
                while g > 1:
                    xv //= g
                    g = gcd(xv, g)
                if xv != 1:
                    continue
                legs = sorted((u, vv, wv))
                found.add((rad * r1 * r2, legs[0], legs[1], legs[2]))
    return found, tests


def stage_below(ctx):
    import multiprocessing as mpc
    X = 5000
    H = 10 ** ctx['below_digits']
    cube = 1
    while (cube + 1) ** 3 <= X * X:
        cube += 1
    ok(cube == 292, 'two smallest radicals have product at most 292')
    spf = sieve_spf(X)
    sqf = [(n, tuple(prime_factors(n, spf))) for n in range(1, cube + 1)
           if len(set(prime_factors(n, spf))) == len(prime_factors(n, spf))]
    prim = math.prod(p for p in range(2, X // 1 + 1) if spf[p] == p and p <= X // 2)
    tasks = []
    for r1, p1 in sqf:
        for r2, p2 in sqf:
            if r1 <= r2 and r1 * r2 <= cube and gcd(r1, r2) == 1:
                tasks.append((r1, p1, r2, p2, H, X, prim))
    size = lambda t: math.prod(math.log(H) / math.log(p) for p in t[1] + t[3])
    tasks.sort(key=size, reverse=True)
    t0 = time.time()
    found, tests = set(), 0
    with mpc.Pool(ctx['procs']) as pool:
        for part, cnt in pool.imap_unordered(below_task, tasks, chunksize=1):
            found |= part
            tests += cnt
    for r, a, b, c in found:
        ok(a + b == c and gcd(a, b) == 1 and r <= X, 'triple found from below')
    ok(fingerprint(found) == CENSUS_SHA and len(found) == 1350, 'from-below list equals the certified census')
    if 'census' in ctx:
        ok(found == ctx['census'], 'identical sets')
    ok(max(c for r, a, b, c in found) == 256000, 'no triple between 256000 and the search height')
    return {'height': f'10^{ctx["below_digits"]}', 'radical_pairs': len(tasks), 'candidates_tested': tests,
            'found': len(found), 'seconds': round(time.time() - t0, 1)}


# --------------------------------------------------------------------------
# hygiene
# --------------------------------------------------------------------------

def stage_hygiene(ctx):
    sl = '/'
    banned = [sl + 'Users' + sl, sl + 'Volumes' + sl, sl + 'tmp' + sl, sl + 'home' + sl, 'id_' + 'ed25519',
              'ssh' + ' -i', 'ubuntu' + '@']
    quad = re.compile(r'(?<![\d.])(?:\d{1,3}\.){3}\d{1,3}(?![\d.])')
    paths = [HERE]
    base = ctx['deliv']
    rep = base / 'attacks' / 'wave-20' / 'fable52_bedrock_audit_284fe84_bmy_all_eps_abc_and_census.md'
    if rep.is_file():
        paths.append(rep)
    for d in ('wiki/inbox', 'wiki/archive_inbox'):
        if (base / d).is_dir():
            paths.extend(sorted((base / d).glob('*_fable52-audit_w20-284fe84-bmy-abc-census_*.md')))
    seen = {}
    for path in paths:
        text = path.read_text(encoding='utf-8')
        hits = sum(text.count(tok) for tok in banned) + len(quad.findall(text))
        ok(hits == 0, f'privacy token in {path.name}')
        seen[path.name] = hashlib.sha256(text.encode('utf-8')).hexdigest()
    return {'scanned': seen}


STAGES = [('custody', stage_custody), ('charges', stage_charges), ('frames', stage_frames),
          ('collar', stage_collar), ('recurrence', stage_recurrence), ('local', stage_local),
          ('packet', stage_packet), ('szpiro', stage_szpiro), ('cyclic', stage_cyclic),
          ('density', stage_density), ('interp', stage_interp), ('elliptic', stage_elliptic),
          ('census', stage_census),
          ('below', stage_below), ('hygiene', stage_hygiene)]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--selftest', action='store_true', help='run every stage')
    ap.add_argument('--stage', action='append', choices=[name for name, _ in STAGES], help='run selected stages')
    ap.add_argument('--root', type=Path, default=DEFAULT_ROOT, help='repository root holding the audited files')
    ap.add_argument('--deliv', type=Path, default=None, help='tree holding the audit deliverables (default: root)')
    ap.add_argument('--procs', type=int, default=6)
    ap.add_argument('--below-digits', type=int, default=30)
    ap.add_argument('--allow-skip-gp', action='store_true')
    ap.add_argument('--json', type=Path, default=None)
    args = ap.parse_args()
    if not args.selftest and not args.stage:
        ap.error('pass --selftest or --stage NAME')
    wanted = [name for name, _ in STAGES] if args.selftest else args.stage
    ctx = {'root': args.root.resolve(), 'deliv': (args.deliv or args.root).resolve(), 'procs': max(1, args.procs),
           'below_digits': args.below_digits, 'allow_skip_gp': args.allow_skip_gp}
    summary = {'pin': PIN, 'python': sys.version.split()[0], 'stages': {}}
    start = time.time()
    for name, fn in STAGES:
        if name not in wanted:
            continue
        n0, m0, t0 = TALLY.n, TALLY.mut, time.time()
        facts = fn(ctx)
        dt = time.time() - t0
        summary['stages'][name] = {'checks': TALLY.n - n0, 'controls_rejected': TALLY.mut - m0,
                                   'seconds': round(dt, 2), 'facts': facts}
        tag = 'SKIPPED' if isinstance(facts, dict) and 'skipped' in facts else 'ok'
        print(f'[{name}] {tag}: {TALLY.n - n0} checks, {TALLY.mut - m0} controls rejected, {dt:.1f} s', flush=True)
        for key, val in (facts or {}).items():
            text = json.dumps(val, default=str)
            print(f'    {key}: {text if len(text) <= 300 else text[:297] + "..."}', flush=True)
    summary['total_checks'] = TALLY.n
    summary['controls_rejected'] = TALLY.mut
    summary['seconds'] = round(time.time() - start, 1)
    skipped = [n for n, s in summary['stages'].items() if isinstance(s['facts'], dict) and 'skipped' in s['facts']]
    if args.json:
        args.json.write_text(json.dumps(summary, indent=1, default=str) + '\n', encoding='utf-8')
    label = 'SELFTEST PASS' if args.selftest else 'STAGES PASS'
    print(f'{label}: {TALLY.n} checks, {TALLY.mut} negative controls rejected, {len(summary["stages"])} stages'
          f'{", skipped: " + ",".join(skipped) if skipped else ""}, {summary["seconds"]} s')
    return 0


if __name__ == '__main__':
    sys.exit(main())
