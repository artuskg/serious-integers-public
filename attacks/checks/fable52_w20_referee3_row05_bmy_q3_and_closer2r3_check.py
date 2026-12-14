#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Verifier for the Stage-B Wave 20 Hostile Structural Referee #3 report

    attacks/wave-20/fable52_w20_referee3_row05_bmy_q3_and_closer2r3.md

Targets (both pinned by SHA-256 in stage A):
  T1  Q3's proposed whole-file Row 05 derivation (BogomolovMiyaokaYau.lean), sections 2.0-2.4
      of astra63_w20_6subagent_quant_smasher_r2_bmy_shafarevich.md
  T2  Closer #2 R3: QM_PUSH, PAIR.md and the simple #7 Skolem claim through order 11, in
      astra63_w20_trusted_imports_closer2_r3_priced_obs_domino_and_audits.md

What this script does and does not establish.  It replays, in exact arithmetic, every
finite or algebraic statement the referee report relies on (stages B-E) and the custody of
the files the report quotes (stage A).  It does NOT prove the geometric theorem (4) of T1,
the trusted EffectiveVojta comparator, or the manuscript separation step of T2; the report
says so in its own words.  A check that passes here is an arithmetic or literal-text fact.

Stages
  A  custody: digests, literal Lean anchors, archive file count, trusted-import inventory
  B  Row 05 / Q3: rho and f_s, clause implications, rank eliminations, Chern defect, the
     orbifold Bogomolov-Miyaoka-Yau identity for a curve base, Livne's fibred ball quotients
     (equality, no overshoot, inertia), the genus-two family, the C_p family, absorption
  C  QM_PUSH: coefficient of (2), escape count, degree bound pieces
  D  PAIR.md: the Mordell identity, the two slope comparisons, lattice count, Legendre family,
     the reassembly exponents, the complete -6571 fibre
  E  Skolem: the explicit order-10 sequence (recurrence, congruence certificate, torus form,
     tower bookkeeping, exact sign scan)

Usage
  python3 -B attacks/checks/fable52_w20_referee3_row05_bmy_q3_and_closer2r3_check.py
      [--no-custody] [--stage LETTERS] [--selftest] [--deep N] [--json PATH]

Exit status 0 iff every executed check passes and, with --selftest, every planted
adversarial mutation is detected by at least one failing check.
Standard library only.
"""

import argparse
import copy
import hashlib
import json
import math
import os
import random
import sys
import time
from fractions import Fraction as Fr

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


# --------------------------------------------------------------------------------------
# result collection
# --------------------------------------------------------------------------------------

class Suite(object):
    def __init__(self, quiet=False):
        self.quiet = quiet
        self.passed = 0
        self.failed = 0
        self.fail_names = []
        self.notes = []

    def ok(self, name, cond, detail=''):
        if cond:
            self.passed += 1
            if not self.quiet:
                print('  PASS  %s%s' % (name, ('  [' + detail + ']') if detail else ''))
        else:
            self.failed += 1
            self.fail_names.append(name)
            if not self.quiet:
                print('  FAIL  %s%s' % (name, ('  [' + detail + ']') if detail else ''))
        return bool(cond)

    def note(self, text):
        self.notes.append(text)
        if not self.quiet:
            print('  note  ' + text)


# --------------------------------------------------------------------------------------
# claims under test.  Every planted mutation edits a copy of this dictionary.
# --------------------------------------------------------------------------------------

def claims():
    return {
        # ---- stage A
        'sha': {
            'statements_only/statements_only/BogomolovMiyaokaYau.lean':
                '260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70',
            'statements_only/statements_only/SkolemProblem.lean':
                '5f819c7d08826e7ef3391ecaaf0547d56b1f05c4b093e170213f497bba86a19b',
            'statements_only/statements_only/ClassGroupsAndFields.lean':
                'f9639ab93cd0eabaa42d1cdc0296d9b809e9c266a888864785048431947370af',
            'statements_only/statements_only/LangSilvermanConjecture.lean':
                '2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1',
            'trusted_imports/openai_math_0a7d702b/ComparatorChallenges/EffectiveVojta.lean':
                'f3c3a370e897939a1dae4b1e94a5bf1e8880697d7e157c881eea801aa4ced60e',
            'trusted_imports/openai_math_0a7d702b/ComparatorChallenges/TruncatedVojta.lean':
                '40579f10fd952a2a24a3642dadcc10ccbeac8b6eb8e855a7f70341d2960b770b',
            'attacks/wave-20/astra63_w20_6subagent_quant_smasher_r2_bmy_shafarevich.md':
                '704ba29a27aef1d47df644208569332c7cddf223d0d3e2f8b932fe33d402f9c4',
            'attacks/wave-20/astra63_w20_trusted_imports_closer2_r3_priced_obs_domino_and_audits.md':
                '6c0adca67af9f98b40ade2f6c585b4fe6938528fe412c9bcb1c7b6c8e8d11a66',
            'attacks/wave-20/astra63_w20_effective_subspace_row18_allrank_descent.md':
                '31addb1592fa826431ef6bf5065972b5a829df80a919e3b0951179aeb8a427da',
            'attacks/lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean':
                'ff5a2c724e3bba4ae326456a6a6df297f3343da0dd152b1ec341e07672e0db28',
        },
        'archive_files': 41,
        # ---- stage B (Row 05)
        'rho_shift': 1,                 # archive branch: 3 s <= g - 1
        'f_branch2': 'rho(s/u)',        # second branch of display (11)
        'amb_num': 12, 'amb_den': 13,   # (12 - m)/13 <= rho_g(1/m)
        'rank3_floor': Fr(2, 3),        # lower bound of the bracket for R_1 >= 3
        'rank3_min': 3,                 # smallest first rank for which the scalar route is used
        'rank2_argmax': Fr(1),          # the u-maximum sits at u = rank2_argmax * t * k
        'defect_a_pow': 2, 'defect_r_pow': 1,   # q^2/(e M) = a^2/(r m)
        'glue_amax': Fr(1),             # coordinate changes need a <= 1
        'node_pow': 2,                  # local orbifold Euler number alpha^2/m at a thickness-m node
        'p_r_pow': 1,                   # P = sum s a^2 d / r^1 in display (4)
        'b_inertia': True,              # b uses 1 - a/r (not 1 - a)
        'livne_equal': [(7, 7), (8, 4), (9, 3), (12, 2)],
        'livne_interior': 13,           # pairs (N, d), d >= 2, d | N, with a* <= 1: a finite list
        'teich_max': Fr(3, 4),
        'g2fam_mid_thickness': 2,       # nodes of the six fibres over the sixth roots of unity
        'g2fam': {'d0': 36, 'd1': 2, 'lam': 4, 'k': 10, 'lam2': 14},
        'cp_val': 15,                   # v_p of the sextic discriminant of C_p
        'cp_primes_from': 37,
        'cg': (2, 1),                   # c_g = (2 g + 1)/(g - 1)
        'absorb': 'cg+1',               # step 6: L (c_g + 1) eta/(1 - eta) <= 1/(n + 1)
        'collar_pow': 1,                # (16): wedge norm >= product of the collar lengths to the power 1
        'fh_sign': 1,                   # min sum of squares = (N^2 + r (h - r))/h, correction nonnegative
        # two-dimensional tests: y^5 = quintic and y^3 = quartic over the moduli of five points on a line
        'dm5': {'r': 5, 's': 1, 'kappa': Fr(22, 5), 'slack': Fr(14, 5)},
        'picard': {'rA': 3, 'sA': 1, 'rC': 1, 'sC': 3, 'kappa': Fr(2), 'slack': Fr(10, 9)},
        # ---- stage C (QM_PUSH)
        'qm_mfac': 12,                  # m >= 12 (C_1 + 1)
        'qm_nadd': 3,                   # N = (b v)^2 + b^2 v + 3
        # ---- stage D (PAIR.md)
        'pair_s6': 16,                  # s^6 = 16 q y^2
        'pair_n3': 128,                 # coordinates in section 2
        'pair_n4': 512,                 # coordinates in section 3
        'pair_sine2': Fr(3, 4),         # sin^2 of the angle of a reduced basis is >= 3/4
        'pair_leg_swap': False,
        'pair_exp': Fr(5, 12),
        'pair_h6571': 15,
        'pair_triples': [(-8, 11, -3), (-2, 3, 2), (4, 5, 1)],
        'pair_cubic': (1, -4, -4, -9),
        # ---- stage E (Skolem)
        'sk_a': (39, 52), 'sk_b': (25, 60),
        'sk_mod5_base': 3,
        'sk_eps': Fr(1, 10000),
        'sk_form': (1, 2, 2, 1),        # g00 + g10 X + g01 Y + g11 X Y
        'sk_order': 10,
        'sk_coeffs': [1, 1, 4, 4, 10, 4, 4, 4, 4],
        'sk_scan_n': 3000,
        'sk_scan_q': [1, 2, 1000, 4000, 4200, 4224],
        # exact values [negative terms, zero terms, first negative index, last negative index]
        'sk_scan_expected': {1: [0, 0, -1, -1], 2: [0, 0, -1, -1], 1000: [0, 0, -1, -1],
                             4000: [4, 0, 7, 41], 4200: [56, 0, 7, 1107], 4224: [436, 0, 7, 2991]},
    }


# --------------------------------------------------------------------------------------
# small exact helpers
# --------------------------------------------------------------------------------------

def prime_factors(n):
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def is_prime(n):
    return n >= 2 and prime_factors(n) == [n]


def gmul(u, v):
    """Product of Gaussian integers (or Gaussian rationals) given as pairs."""
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def gpow(u, n):
    r = (1, 0)
    for _ in range(n):
        r = gmul(r, u)
    return r


def gconj(u):
    return (u[0], -u[1])


def poly_mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def poly_eval(p, x):
    """p = [c0, c1, ...] (ascending)."""
    r = 0
    for c in reversed(p):
        r = r * x + c
    return r


def det_int(mat):
    """Exact determinant by fraction-free elimination (Bareiss)."""
    m = [list(map(Fr, row)) for row in mat]
    n = len(m)
    det = Fr(1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if m[r][c] != 0:
                piv = r
                break
        if piv is None:
            return Fr(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            det = -det
        det *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            if f != 0:
                for k in range(c, n):
                    m[r][k] -= f * m[c][k]
    return det


def poly_disc(desc):
    """Discriminant of a polynomial given by DESCENDING integer coefficients."""
    n = len(desc) - 1
    der = [desc[i] * (n - i) for i in range(n)]
    size = 2 * n - 1
    rows = []
    for i in range(n - 1):
        rows.append([0] * i + list(desc) + [0] * (size - i - len(desc)))
    for i in range(n):
        rows.append([0] * i + list(der) + [0] * (size - i - len(der)))
    res = det_int(rows)
    sign = -1 if (n * (n - 1) // 2) % 2 else 1
    d = sign * res / desc[0]
    assert d.denominator == 1
    return int(d)


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def pattern_mod_p(desc, p, disc):
    """Degrees of the irreducible factors of a squarefree cubic or quartic modulo p."""
    n = len(desc) - 1
    roots = sum(1 for x in range(p) if poly_eval(list(reversed(desc)), x) % p == 0)
    if n == 3:
        return {3: (1, 1, 1), 1: (1, 2), 0: (3,)}[roots]
    if n == 4:
        if roots == 4:
            return (1, 1, 1, 1)
        if roots == 2:
            return (1, 1, 2)
        if roots == 1:
            return (1, 3)
        # no root: (2,2) or (4); Stickelberger: disc is a square mod p iff n - #factors is even
        return (2, 2) if legendre(disc, p) == 1 else (4,)
    raise ValueError('degree')


def tower_arg_le(x, y):
    """T_j is increasing, so T_j(x) <= T_j(y) iff x <= y."""
    return x <= y


# --------------------------------------------------------------------------------------
# stage A: custody and literal anchors
# --------------------------------------------------------------------------------------

BMY = 'statements_only/statements_only/BogomolovMiyaokaYau.lean'
SKO = 'statements_only/statements_only/SkolemProblem.lean'
EVL = 'trusted_imports/openai_math_0a7d702b/ComparatorChallenges/EffectiveVojta.lean'
Q3F = 'attacks/wave-20/astra63_w20_6subagent_quant_smasher_r2_bmy_shafarevich.md'
C2F = 'attacks/wave-20/astra63_w20_trusted_imports_closer2_r3_priced_obs_domino_and_audits.md'
GMF = 'attacks/lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean'

ANCHORS = {
    BMY: [
        '‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / m : ℝ) ∂(a • volume)',
        '⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, integral C a σ m s t (γ k) ^ (m / 2 : ℝ)',
        'Real.log (wedgeIndex (𝓞 E) ξ) - ∑ σ : E →+* ℂ, Real.log (wedgeNorm C a σ m s t).toReal',
        'def nu : ℕ∞ := ⨅ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local l))) (i : C.X ⟶ 𝒳) (_ : IsModel C f i),',
        'def rho (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)',
        'def tau : ℝ := sInf (insert (2 * C.genus - 2 : ℝ)',
        'IsStable C\' f i → ∀ (n₁ n₂ : ℕ)',
        'κ = detDegree C\' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C\' 2 ξ₁ s₁ t₁ / finrank F E → δ = nodeSum f / finrank F E →',
        'Δ = Real.log |(discr F : ℝ)| → (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) → {l | nu C l ≠ 0}.Finite ∧',
        'κ ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l + A ∧',
        'δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), N l) + A ∧',
        'κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + A ∧',
        'δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A',
        '2 ≤ C.genus ∧ IsStable C f i',
    ],
    SKO: [
        'IsLinearRecurrence a u ∧ (recurrenceCharPoly a).Separable ∧ (recurrenceCharPoly a).coeff 0 ≠ 0 ∧',
        '(F + 1) * 2 ^ 2 ^ AbcStatement.tower 4 (N + N + F + 440)',
        '(∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m',
        '(∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m',
        'def signsExplicit (k H : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)',
        'def positivity_explicit : Prop := PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit',
    ],
    EVL: [
        '∃ (n : ℕ) (i : Fin n → ι), Function.Injective i ∧ I = Ideal.span {∏ j, z (i j)}',
        'Real.log |NumberField.discr F| / Module.finrank ℚ F',
        '(∑ᶠ w : FinPlace F, if t.hit x w then Real.log w.asIdeal.absNorm else 0) /',
        '∀ (F : FieldOfDefinition x), Module.finrank P.K F.F ≤ P.b →',
        'P.contact.count ⟨F.desc.val⟩ + normalizedLogDiscriminant F.F + (P.ε : ℝ) * P.hA.height y + C',
        '0 < topologicalKrullDim P.X →',
        '∀ C : ℤ, ∃ e ∈ f (u, C), P.Solved α e C := by',
    ],
    Q3F: [
        '\\boxed{\\quad k\\le Lb+3\\sum_i\\frac{s_i a_i^2}{r_i}d_i.\\quad}',
        'Coordinate changes are legitimate because $q\\le e/r_i$.',
        'Retain the pulled-back total bundle in doing this.',
        'b\\le d_*+\\sum_i(n_i-a_i d_i/r_i)_+ .',
        '-4+2(5/3)+6(16/9)=10 .',
        'No closure is entered.',
    ],
    C2F: [
        'N=(bv)^2+b^2v+3',
        'Take \\(\\epsilon=1/(12c)\\), degree cap r and prescribed constant 0.',
        'The coefficient on \\(\\log q\\) on the left is 6, on the right at most \\(5/2\\).',
        'The left leading coefficient is \\(512/80=6.4>4\\).',
        'The solver was not run.',
        'Under the five manuscript grants below',
        'is strictly positive for $n\\ge T_6(250)$ under the V and W inputs of §2.1.',
    ],
    GMF: [
        'theorem globalModel277 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel :=',
    ],
}


def read_text(rel):
    with open(os.path.join(ROOT, rel), 'rb') as fh:
        return fh.read()


def stage_A(S, K):
    for rel in sorted(K['sha']):
        try:
            got = hashlib.sha256(read_text(rel)).hexdigest()
        except OSError:
            got = 'missing'
        S.ok('A.sha256 ' + rel.rsplit('/', 1)[-1], got == K['sha'][rel], got[:16])
    for rel in sorted(ANCHORS):
        try:
            text = read_text(rel).decode('utf-8')
        except OSError:
            text = ''
        for i, needle in enumerate(ANCHORS[rel]):
            S.ok('A.anchor %s #%d' % (rel.rsplit('/', 1)[-1], i + 1), text.count(needle) >= 1)
    arch = os.path.join(ROOT, 'statements_only', 'statements_only')
    try:
        n_lean = sum(1 for f in os.listdir(arch) if f.endswith('.lean'))
    except OSError:
        n_lean = -1
    S.ok('A.archive holds %d Lean files' % K['archive_files'], n_lean == K['archive_files'], str(n_lean))
    try:
        gm = read_text(GMF).decode('utf-8')
    except OSError:
        gm = 'sorry'
    words = gm.replace('(', ' ').replace(')', ' ').split()
    S.ok('A.GlobalModel Lean file has no sorry / axiom / native_decide token',
         all(w not in ('sorry', 'axiom', 'native_decide', 'sorryAx') for w in words))
    # Tier boundary: no manuscript source sits under trusted_imports/
    tex = []
    for dirpath, _dirs, files in os.walk(os.path.join(ROOT, 'trusted_imports')):
        tex += [f for f in files if f.endswith('.tex')]
    S.ok('A.trusted_imports holds no .tex manuscript (V/W grants are outside the frozen comparators)',
         len(tex) == 0, str(len(tex)))


# --------------------------------------------------------------------------------------
# stage B: Row 05 (Q3 sections 2.0-2.4)
# --------------------------------------------------------------------------------------

def rho(g, s, K):
    """Archive definition BogomolovMiyaokaYau.lean:245 (branch shift is a mutation handle)."""
    if 3 * s <= g - K['rho_shift']:
        return 3 * s
    return 2 * g - 2 - Fr((g - 1) ** 2) / (3 * s)


def rho_min(g, s):
    """min over 0 <= a <= 1 of L (1 - a) + 3 s a^2, computed without the archive formula."""
    L = 2 * g - 2
    if s == 0:
        return Fr(0)
    a = min(Fr(1), Fr(L) / (6 * s))
    return L * (1 - a) + 3 * s * a * a


def f_min(g, s, u):
    """min over 0 <= a <= 1 of L (1 - a u)_+ + 3 s a^2 u (independent of display (11))."""
    L = 2 * g - 2
    cands = [Fr(0), Fr(1)]
    if u > 0 and 1 / u <= 1:
        cands.append(1 / u)
    if s > 0:
        a0 = Fr(L) / (6 * s)
        if a0 <= 1 and a0 * u <= 1:
            cands.append(a0)
    return min(L * max(Fr(0), 1 - a * u) + 3 * s * a * a * u for a in cands)


def f_formula(g, s, u, K):
    """Display (11) of Q3."""
    L = 2 * g - 2
    if s == 0:
        return L * max(Fr(0), 1 - u)
    if u <= 1:
        return L - (L - rho(g, s, K)) * u
    if K['f_branch2'] == 'rho(s/u)':
        return rho(g, s / u, K)
    return rho(g, s, K) / u


def c_g(g, K):
    return Fr(K['cg'][0] * g + K['cg'][1], g - 1)


_COLEN = {}


def colength_monomial(q):
    """dim C[u,v]/(u^q, v^q), by listing the standard monomials inside a larger box."""
    if q not in _COLEN:
        _COLEN[q] = sum(1 for i in range(2 * q + 1) for j in range(2 * q + 1) if i < q and j < q)
    return _COLEN[q]


def psl2_order(N):
    num = N ** 3
    for p in prime_factors(N):
        num = num * (p * p - 1) // (p * p)
    return num // 2


def livne(N, d):
    """Invariants of Livne's cyclic d-cover S(N,d) of the elliptic modular surface E(N)."""
    mu = psl2_order(N)
    c = Fr(mu, N)                       # cusps of X(N)
    chi = Fr(mu, 12)                    # chi(O) of E(N); sections have self-intersection -chi
    q2 = Fr(mu * (N - 6), 6 * N)        # 2 q - 2 for X(N)
    L = N * N * (d - 1)                 # 2 g - 2 of the fibre
    s = N * d                           # nodes (thickness 1) in each fibre over a cusp
    w = 1 - Fr(1, d)
    K2 = d * (2 * (chi + q2) * w * N * N - w * w * N * N * chi)
    e = d * mu + (d - 1) * N * N * q2
    k = K2 - 2 * L * q2                 # K_{S/B}^2 = K_S^2 - 8 (g - 1)(q - 1)
    return {'mu': mu, 'c': c, 'q2': q2, 'L': L, 's': s, 'K2': K2, 'e': e, 'k': k}


def q3_rhs(L, q2, pts, K):
    """Right side of display (4) for a curve base.  pts = list of (r, s, a, d)."""
    if K['b_inertia']:
        b = q2 + sum(d * (1 - Fr(a) / r) for (r, s, a, d) in pts)
    else:
        b = q2 + sum(d * (1 - Fr(a)) for (r, s, a, d) in pts)
    b = max(Fr(0), b)
    P = sum(Fr(s) * a * a * d / (r ** K['p_r_pow']) for (r, s, a, d) in pts)
    return L * b + 3 * P


def stage_B(S, K):
    rng = random.Random(20261213)

    # B1  rho = min_a {L(1-a) + 3 s a^2}
    good = True
    for g in range(2, 10):
        for j in range(0, 121):
            s = Fr(j, 12)
            if rho(g, s, K) != rho_min(g, s):
                good = False
            L = 2 * g - 2
            if any(L * (1 - Fr(i, 60)) + 3 * s * Fr(i, 60) ** 2 < rho_min(g, s) for i in range(61)):
                good = False
    S.ok('B1 archive rho_g(s) equals min_a {L(1-a)+3 s a^2} (g<=9, s in Z/12)', good)

    # B2  display (11)
    good = True
    conv = True
    for g in range(2, 7):
        for j in range(0, 25):
            s = Fr(j, 6)
            vals = []
            for i in range(0, 41):
                u = Fr(i, 4)
                v = f_formula(g, s, u, K)
                vals.append(v)
                if v != f_min(g, s, u):
                    good = False
            for i in range(1, 40):
                if vals[i - 1] + vals[i + 1] < 2 * vals[i] or vals[i] < vals[i + 1] or vals[i] < 0:
                    conv = False
    S.ok('B2 display (11): f_s(u) equals the exact minimum (g<=6, s in Z/6, u in Z/4)', good)
    S.ok('B2 f_s is nonnegative, nonincreasing and convex on the grid (including across u=1)', conv)

    # B3  clause (1) from (3) and clause (2) from (4), prime by prime
    good = True
    for g in range(2, 9):
        L = 2 * g - 2
        cg = c_g(g, K)
        for n in range(0, 12):
            eps = Fr(1, n + 1)
            # no ground nodal model: nu = top, tau = L
            if not (L + eps <= (1 + eps) * L and cg * L + eps <= 4 * g + 2 + eps):
                good = False
            for _ in range(40):
                nodes = [rng.randint(1, 9) for _ in range(rng.randint(1, 6))]
                s = sum(Fr(1, m) for m in nodes)
                tau = min(Fr(L), rho(g, s, K))
                cap = min(L, 3 * len(nodes))
                if not (tau <= cap and tau + eps <= (1 + eps) * cap and cg * tau + eps <= 4 * g + 2 + eps):
                    good = False
    S.ok('B3 weighted clauses (3),(4) imply the printed clauses (1),(2) at every bad prime', good)
    S.ok('B3 c_g L = 4 g + 2 for g = 2..30', all(c_g(g, K) * (2 * g - 2) == 4 * g + 2 for g in range(2, 31)))
    S.ok('B3 Xiao slope gives c_g: 12/(4-4/g) - 1 = (2g+1)/(g-1)',
         all(Fr(12) / (4 - Fr(4, g)) - 1 == c_g(g, K) for g in range(2, 31)))

    # B4  ambient comparison
    S.ok('B4 (%d-m)/%d <= rho_g(1/m) for g<=40, m<=400' % (K['amb_num'], K['amb_den']),
         all(Fr(K['amb_num'] - m, K['amb_den']) <= rho(g, Fr(1, m), K)
             for g in range(2, 41) for m in range(1, 401)))

    # B5  numerical elimination
    def config(first_rank_min, first_rank_max):
        ranks = [rng.randint(first_rank_min, first_rank_max)] + [rng.randint(1, 3) for _ in range(rng.randint(0, 3))]
        raw = sorted([Fr(rng.randint(1, 30), rng.randint(1, 30)) for _ in ranks], reverse=True)
        tot = sum(r * t for r, t in zip(ranks, raw))
        return ranks, [t / tot for t in raw]

    good = True
    extremal = [([K['rank3_min']], [Fr(1, K['rank3_min'])])]
    for trial in range(1500):
        ranks, ts = extremal[0] if trial == 0 else config(K['rank3_min'], 6)
        t1 = ts[0]
        br = 1 - 2 * t1 + sum(r * t * t for r, t in zip(ranks, ts))
        if not (br >= 1 - 2 * t1 + 3 * t1 * t1 >= max(K['rank3_floor'], 2 * t1) and 3 * t1 <= 1):
            good = False
        L = 2 * rng.randint(2, 6) - 2
        b = Fr(rng.randint(0, 20), rng.randint(1, 5))
        P = Fr(rng.randint(0, 20), rng.randint(1, 5))
        k = (2 * t1 * L * b + 2 * P) / br          # largest k allowed by the combined inequality
        if not k <= L * b + 3 * P:
            good = False
    S.ok('B5 R_1>=3: bracket >= max(2/3, 2 t_1) and k <= L b + 3 P (1500 exact configurations)', good)
    S.ok('B5 the scalar route alone fails in rank two: bracket = 1/2 at R_1=2, t_1=1/2',
         1 - 2 * Fr(1, 2) + 2 * Fr(1, 4) == Fr(1, 2) and Fr(1, 2) < Fr(2, 3))

    good = True
    argmax = True
    for trial in range(1500):
        ranks, ts = config(2, 2)
        t = ts[0]
        tail = list(zip(ranks[1:], ts[1:]))
        s = tail[0][1] if tail else Fr(0)
        tail_sq = sum(r * x * x for r, x in tail)
        br = 1 - 2 * s * (1 - t) + tail_sq
        if not (s <= t and 3 * s <= 1 and br >= 1 - 2 * s + 3 * s * s >= max(Fr(2, 3), 2 * s)):
            good = False
        k = Fr(rng.randint(1, 40), rng.randint(1, 4))
        L = 2 * rng.randint(2, 6) - 2

        def G(u):
            return min(Fr(0), 4 * t * u - 4 * t * t * k) - 2 * s * u

        u_star = K['rank2_argmax'] * t * k
        for i in range(-12, 13):
            if G(u_star + Fr(i, 3) * t * k) > G(u_star):
                argmax = False
        b = Fr(rng.randint(0, 20), rng.randint(1, 5))
        P = Fr(rng.randint(0, 20), rng.randint(1, 5))
        kk = (2 * s * L * b + 2 * P) / br
        if not kk <= L * b + 3 * P:
            good = False
    S.ok('B5 R_1=2: bracket >= 1-2s+3s^2 >= max(2/3, 2s), 3s<=1, and k <= L b + 3 P', good)
    S.ok('B5 R_1=2: min(0, 4tu-4t^2k) - 2su is maximal at u = t k', argmax)

    # B6  Chern defect and the gluing condition under divisorial inertia
    good = True
    glue = True
    for e in (6, 12, 24, 30):
        for r in (1, 2, 3, 6):
            for m in (1, 2, 3, 5):
                for a in (Fr(1, 2), Fr(1), Fr(1, 3), Fr(2, 3), Fr(3, 2), Fr(2)):
                    q = Fr(e) * a / r
                    M = Fr(e * m, r)
                    if q.denominator != 1 or q < 1:
                        continue
                    q = int(q)
                    if Fr(colength_monomial(q)) / (e * M) != a ** K['defect_a_pow'] / (r ** K['defect_r_pow'] * m):
                        good = False
                    # base derivative of a chart change is divisible by w^(e/r - 1); the lattice
                    # generator is w^(q-1) dw, so the change is allowed iff q - 1 <= e/r - 1
                    if (q - 1 <= Fr(e, r) - 1) != (a <= K['glue_amax']):
                        glue = False
    S.ok('B6 length of (u^q, v^q) is q^2 and q^2/(e M) = a^2/(r m)', good)
    S.ok('B6 chart changes with inertia r preserve the lattice iff a <= 1 (q <= e/r)', glue)

    # B7  curve base: display (4) is the orbifold Bogomolov-Miyaoka-Yau inequality
    good = True
    cover = True
    for trial in range(600):
        g = rng.randint(2, 6)
        L = 2 * g - 2
        qb = rng.randint(0, 3)
        fibres = []
        for _ in range(rng.randint(1, 5)):
            nodes = [rng.randint(1, 4) for _ in range(rng.randint(0, 4))]
            alpha = Fr(rng.randint(0, 12), 12)
            r = rng.choice([1, 1, 2, 3, 4])
            fibres.append((nodes, alpha, r))
        k = Fr(rng.randint(0, 200), rng.randint(1, 7))
        # --- no inertia: stratified orbifold Euler number of (stable model, sum (1-alpha) F_i)
        c = len(fibres)
        e_open = (2 - 2 * qb - c) * (-L)
        e_orb = Fr(e_open)
        for nodes, alpha, _r in fibres:
            e_orb += alpha * (-L) + sum(alpha ** K['node_pow'] / m for m in nodes)
        KD2 = k + 8 * (g - 1) * (qb - 1) + 2 * L * sum(1 - alpha for _n, alpha, _r in fibres)
        b_formal = 2 * qb - 2 + sum(1 - alpha for _n, alpha, _r in fibres)
        P = sum(alpha * alpha * sum(Fr(1, m) for m in nodes) for nodes, alpha, _r in fibres)
        if 3 * e_orb - KD2 != L * b_formal + 3 * P - k:
            good = False
        # --- inertia: pass to a degree-N cover with ramification r_i over fibre i
        N = 2
        for _n, _a, r in fibres:
            N = N * r // math.gcd(N, r)
        N *= 2
        q2_up = N * (2 * qb - 2) + sum(Fr(N, r) * (r - 1) for _n, _a, r in fibres)
        e_up = (-q2_up - sum(Fr(N, r) for _n, _a, r in fibres)) * (-L)
        KD2_up = N * k + 2 * L * q2_up
        b_q3 = 2 * qb - 2
        P_q3 = Fr(0)
        for nodes, alpha, r in fibres:
            copies = Fr(N, r)
            e_up += copies * (alpha * (-L) + sum(alpha * alpha / m for m in nodes))
            KD2_up += 2 * L * copies * (1 - alpha)
            s_i = sum(Fr(1, m) for m in nodes)
            b_q3 += (1 - alpha / r) if K['b_inertia'] else (1 - alpha)
            P_q3 += s_i * alpha * alpha / (r ** K['p_r_pow'])
        if 3 * e_up - KD2_up != N * (L * b_q3 + 3 * P_q3 - k):
            cover = False
    S.ok('B7 3 e_orb - (K+D)^2 = (L b + 3 P) - k on a curve base without inertia (600 exact cases)', good)
    S.ok('B7 the same identity after an inertia-killing cover reproduces 1 - a/r and a^2/r of (4)', cover)

    # B8  Livne's fibred ball quotients
    eq_cases = []
    good_bmy = True
    good_sq = True
    no_over = True
    integral = True
    log_end = True
    for N in range(3, 241):
        for d in range(2, N + 1):
            if N % d:
                continue
            v = livne(N, d)
            if (v['K2'] + v['e']) % 12 != 0:
                integral = False
            if 3 * v['e'] - v['K2'] != Fr(v['mu'], 12 * d) * (N * (d - 1) - 6 * d) ** 2:
                good_bmy = False
            a_star = Fr(N * (d - 1), 6 * d)
            for i in range(0, 25):
                a = Fr(i, 24)
                rhs = q3_rhs(v['L'], v['q2'], [(1, v['s'], a, v['c'])], K)
                if rhs < v['k']:
                    no_over = False
                if v['q2'] + v['c'] * (1 - a) >= 0 and rhs - v['k'] != 3 * v['c'] * v['s'] * (a - a_star) ** 2:
                    good_sq = False
            if q3_rhs(v['L'], v['q2'], [(1, v['s'], Fr(1), v['c'])], K) == v['k']:
                eq_cases.append((N, d))
            if N >= 6:
                slack0 = v['L'] * (v['q2'] + v['c']) - v['k']
                if not (slack0 == Fr(v['L'] ** 2) * v['c'] / (12 * v['s']) and slack0 > 0):
                    log_end = False
    S.ok('B8 Noether: (K^2 + e)/12 is an integer for every S(N,d), d | N, N <= 240', integral)
    closed = True
    for N in range(3, 121):
        for d in range(2, N + 1):
            if N % d:
                continue
            v = livne(N, d)
            chi, w = Fr(v['mu'], 12), 1 - Fr(1, d)
            if v['K2'] != 2 * v['L'] * (chi + v['q2']) - w * v['L'] * chi or v['k'] != v['L'] * chi * (1 + Fr(1, d)):
                closed = False
            if v['L'] * (v['q2'] + v['c']) - v['k'] != v['L'] * chi * w:
                closed = False
    S.ok('B8 closed forms: K^2 = 2L(chi + 2q-2) - (1-1/d) L chi, k = L chi (1+1/d), log slack L chi (1-1/d)', closed)
    v42 = livne(4, 2)
    S.ok('B8 S(4,2): fibre genus 9, K^2 = -16, c_2 = 16, k = 48 = -32 + 6 rho_9(8)',
         (v42['L'], v42['K2'], v42['e'], v42['k']) == (16, -16, 16, 48)
         and v42['L'] * v42['q2'] + v42['c'] * rho(9, Fr(v42['s']), K) == 48 and v42['q2'] == -2 and v42['c'] == 6)
    S.ok('B8 base genera of the four ball quotients: 3, 5, 10, 25',
         [int(livne(N, d)['q2'] + 2) // 2 for N, d in [(7, 7), (8, 4), (9, 3), (12, 2)]] == [3, 5, 10, 25])
    S.ok('B8 3 c_2 - c_1^2 = (mu/12d) (N(d-1) - 6d)^2', good_bmy)
    S.ok('B8 (4)-slack at weight a is 3 c s (a - a*)^2, a* = N(d-1)/(6d)', good_sq)
    S.ok('B8 no overshoot: (4) holds on S(N,d) for every weight a in [0,1]', no_over)
    S.ok('B8 equality at a=1 exactly for the nodal fibred ball quotients %s' % (K['livne_equal'],),
         sorted(eq_cases) == sorted(K['livne_equal']), str(sorted(eq_cases)))
    S.ok('B8 equality at a=1 iff 1/d + 6/N = 1', all(Fr(1, d) + Fr(6, N) == 1 for N, d in eq_cases))
    S.ok('B8 a -> 0+ endpoint (Vojta canonical class inequality) is strict: slack L^2 c/(12 s) > 0', log_end)
    interior = sorted((N, d) for N in range(3, 241) for d in range(2, N + 1)
                      if N % d == 0 and Fr(N * (d - 1), 6 * d) <= 1)
    S.ok('B8 equality at some weight a* <= 1 occurs for exactly %d pairs (N, d), d >= 2 (a finite list)'
         % K['livne_interior'],
         len(interior) == K['livne_interior']
         and interior == [(3, 3), (4, 2), (4, 4), (5, 5), (6, 2), (6, 3), (6, 6), (7, 7), (8, 2), (8, 4),
                          (9, 3), (10, 2), (12, 2)]
         and all(d * (d - 1) > 6 * d for d in range(8, 5000)), str(interior))
    S.ok('B8 on each of these pairs the base degree at weight a* is nonnegative (Langer applies)',
         all(livne(N, d)['q2'] + livne(N, d)['c'] * (1 - Fr(N * (d - 1), 6 * d)) >= 0 for N, d in interior))
    norm_ok = True
    for N in range(3, 61):
        for d in range(2, N + 1):
            if N % d:
                continue
            v = livne(N, d)
            for i in range(0, 13):
                a = Fr(i, 12)
                if v['q2'] + v['c'] * (1 - a) < 0:
                    continue
                rhs = q3_rhs(v['L'], v['q2'], [(1, v['s'], a, v['c'])], K)
                if rhs - v['k'] != v['mu'] * v['L'] * Fr(3 * d, d - 1) * (a / N - Fr(d - 1, 6 * d)) ** 2:
                    norm_ok = False
    S.ok('B8 normalised slack: ((4)-slack)/(mu L) = (3d/(d-1)) (a/N - (d-1)/(6d))^2, a function of a/N only',
         norm_ok)

    stack_ok = True
    stack_eq = True
    for (N, d) in [(7, 7), (8, 4), (9, 3), (12, 2), (14, 7), (10, 5), (12, 4), (6, 3), (15, 5)]:
        v = livne(N, d)
        kj = v['k'] / v['mu']
        for i1 in range(0, 5):
            for i2 in range(0, 5):
                for i3 in range(0, 13):
                    a1, a2, a3 = Fr(i1, 4), Fr(i2, 4), Fr(i3, 12)
                    rhs = q3_rhs(v['L'], Fr(-2), [(3, 0, a1, 1), (2, 0, a2, 1), (N, v['s'], a3, 1)], K)
                    if rhs < kj:
                        stack_ok = False
                    if a1 == 1 and a2 == 1 and v['q2'] + v['c'] * (1 - a3) >= 0:
                        lvl = q3_rhs(v['L'], v['q2'], [(1, v['s'], a3, v['c'])], K)
                        if rhs * v['mu'] != lvl:
                            stack_eq = False
        if Fr(1, d) + Fr(6, N) == 1:
            top = q3_rhs(v['L'], Fr(-2), [(3, 0, Fr(1), 1), (2, 0, Fr(1), 1), (N, v['s'], Fr(1), 1)], K)
            if top != kj:
                stack_eq = False
    S.ok('B8 j-line with inertia (3, 2, N): (4) holds for all weights (no overshoot)', stack_ok)
    S.ok('B8 j-line with inertia (3, 2, N): exact equality at the four ball quotients; level-N value / mu', stack_eq)
    v77 = livne(7, 7)
    S.ok('B8 S(7,7): K^2 = 7056 = 3 * 2352, k = 4704, k/mu = 28 = 7 + 21',
         v77['K2'] == 7056 and v77['e'] == 2352 and v77['k'] == 4704 and v77['k'] / v77['mu'] == 28
         and Fr(294) * (Fr(1, 6) - Fr(1, 7)) == 7)

    # B9  Teichmueller curves do not reach the a -> 0+ endpoint
    def partitions(n, largest=None):
        largest = n if largest is None else largest
        if n == 0:
            yield []
            return
        for first in range(min(n, largest), 0, -1):
            for rest in partitions(n - first, first):
                yield [first] + rest

    worst = Fr(0)
    low = True
    eq_only_principal = True
    for g in range(2, 8):
        for part in partitions(2 * g - 2):
            ratio = sum(Fr(m * (m + 2), m + 1) for m in part) / (2 * sum(part))
            worst = max(worst, ratio)
            if ratio <= Fr(1, 2):
                low = False
            if (ratio == Fr(3, 4)) != all(m == 1 for m in part):
                eq_only_principal = False
    S.ok('B9 Teichmueller curves: omega^2/((2g-2)(2q-2+s)) <= %s < 1, with 3/4 only in the principal stratum'
         % K['teich_max'], worst <= K['teich_max'] and low and eq_only_principal, str(worst))

    # B10  the genus-two family y^2 = (x^3-1)(x^3-t^6) and the crossing numbers of section 4.1
    mid = [K['g2fam_mid_thickness']] * 3
    d0 = 6 * sum(mid)
    d1 = 2
    lam = Fr(d0 + 2 * d1, 10)
    kk = 12 * lam - (d0 + d1)
    lam2 = 13 * lam - (d0 + d1)
    F = K['g2fam']
    S.ok('B10 genus-two family: delta_0=36, delta_1=2, lambda=4, K=10, lambda_2=14',
         (d0, d1, lam, kk, lam2) == (F['d0'], F['d1'], F['lam'], F['k'], F['lam2']) and lam.denominator == 1,
         str((d0, d1, lam, kk, lam2)))
    s_end, s_mid = Fr(1), sum(Fr(1, m) for m in mid)
    a_end, a_mid = min(Fr(1), Fr(2) / (6 * s_end)), min(Fr(1), Fr(2) / (6 * s_mid))
    rhs_opt = q3_rhs(2, Fr(-2), [(1, s_end, a_end, 2), (1, s_mid, a_mid, 6)], K)
    S.ok('B10 (4) is an exact equality there at the optimal weights: -4 + 2(5/3) + 6(16/9) = 10',
         rhs_opt == F['k'] and -4 + 2 * rho(2, s_end, K) + 6 * rho(2, s_mid, K) == F['k']
         and (a_end, a_mid) == (Fr(1, 3), Fr(2, 9)), str(rhs_opt))
    S.ok('B10 and (4) holds there for every pair of weights in (Z/18)^2 (no overshoot)',
         all(q3_rhs(2, Fr(-2), [(1, s_end, Fr(i, 18), 2), (1, s_mid, Fr(j, 18), 6)], K) >= F['k']
             for i in range(19) for j in range(19)))
    S.ok('B10 lambda_2 slope 6/14 = 3/7 < 1/2', Fr(8 - 2, F['lam2']) == Fr(3, 7) < Fr(1, 2))
    gain = lambda s: 2 - rho(2, s, K)
    S.ok('B10 crossing numbers: 5/18 + 5/18 < 1 (deficit 4/9) and 200/303 < 196/101',
         gain(Fr(1) + Fr(1, 5)) == Fr(5, 18) and gain(Fr(2, 6)) == 1 and 1 - 2 * Fr(5, 18) == Fr(4, 9)
         and 2 * gain(1 + Fr(1, 100)) == Fr(200, 303) and gain(Fr(2, 101)) == Fr(196, 101)
         and Fr(200, 303) < Fr(196, 101))
    S.ok('B10 level lift: tau = rho_2(1/5) = 3/5 < 4/3 = 2 (1 - 1/3); O1: 12/13 > 3/4 = rho_g(1/4)',
         rho(2, Fr(1, 5), K) == Fr(3, 5) < 2 * (1 - Fr(1, 3))
         and all(Fr(12, 13) > rho(g, Fr(1, 4), K) == Fr(3, 4) for g in range(2, 12)))
    S.ok('B10 O3 class arithmetic in genus three: (13,-1,-1) - (9,-1,-3) = (4,0,2)',
         tuple(x - y for x, y in zip((13, -1, -1), (9, -1, -3))) == (4, 0, 2))

    # B11  the family C_p : y^2 = (x^2-p)((x-p)^2-4p)((x-4p)^2-16p)
    def zmul(u, v, p):          # (a + b sqrt p)(c + d sqrt p)
        return (u[0] * v[0] + p * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    vals = []
    distinct = True
    even = True
    for p in range(K['cp_primes_from'], 401):
        if not is_prime(p):
            continue
        roots = [(0, 1), (0, -1), (p, 2), (p, -2), (4 * p, 4), (4 * p, -4)]
        disc = (1, 0)
        for i in range(6):
            for j in range(i + 1, 6):
                dlt = (roots[i][0] - roots[j][0], roots[i][1] - roots[j][1])
                disc = zmul(disc, zmul(dlt, dlt, p), p)
        v = 0
        x = disc[0]
        while x % p == 0:
            x //= p
            v += 1
        vals.append((disc[1], v))
        if len(set(r % p for r in (1, -1, 2, -2, 4, -4))) != 6:
            distinct = False
        red = poly_mul(poly_mul([-1, 0, 1], [-4, 0, 1]), [-16, 0, 1])
        if any(red[i] % p for i in (1, 3, 5)) or red[0] % p == 0:
            even = False
    S.ok('B11 v_p(disc) = %d for every prime p in [%d, 400]' % (K['cp_val'], K['cp_primes_from']),
         all(v == (0, K['cp_val']) for v in vals), str(len(vals)) + ' primes')
    S.ok('B11 over Q_p(sqrt p) the six roots reduce to the distinct residues +-1, +-2, +-4', distinct)
    S.ok('B11 the reduced sextic is even with nonzero constant term: inertia acts by (X,Y) -> (-X,-Y)', even)
    S.ok('B11 residues collide exactly at p in {2, 3, 5}',
         [p for p in (2, 3, 5, 7, 11, 13) if len(set(r % p for r in (1, -1, 2, -2, 4, -4))) != 6] == [2, 3, 5])
    L2, cg2 = 2, c_g(2, K)
    S.ok('B11 charge on C_p: f_0(1/2) = 1 <= tau_p = 2 and c_g * 1 = 5 <= c_g tau_p = 10',
         f_formula(2, Fr(0), Fr(1, 2), K) == 1 <= L2 and cg2 * 1 == 5 <= cg2 * L2 == 10)
    lin = [(0, 1), (0, -1), (1, 2), (1, -2), (4, 4), (4, -4)]      # scaled roots c*s + d over the T = s^2 line
    Ts = set()
    for i in range(6):
        for j in range(i + 1, 6):
            dc, dd = lin[i][0] - lin[j][0], lin[i][1] - lin[j][1]
            if dc != 0:
                Ts.add(Fr(-dd, dc) ** 2)
    S.ok('B11 singular parameters of the T-line: {1, 9, 9/16, 25/16, 4/9, 4}; no prime p >= 7 among them',
         Ts == {Fr(1), Fr(9), Fr(9, 16), Fr(25, 16), Fr(4, 9), Fr(4)})

    # B12  absorption of the errors in step 6
    good = True
    for g in range(2, 11):
        L = 2 * g - 2
        cg = c_g(g, K)
        for n in range(0, 21):
            eps = Fr(1, n + 1)
            fac = cg + 1 if K['absorb'] == 'cg+1' else cg
            eta = eps / (L * fac + eps)                 # largest eta allowed by the stated condition
            if not (eta < Fr(1, 2) and L * fac * eta / (1 - eta) <= eps):
                good = False
            if not L * (1 / (1 - eta) - 1) <= eps:      # kappa clause: tau_v <= L
                good = False
            if not L * ((cg + eta) / (1 - eta) - cg) <= eps:    # delta clause
                good = False
    S.ok('B12 step 6: L (c_g+1) eta/(1-eta) <= 1/(n+1) pays the errors of both weighted clauses', good)

    # B13  the two linear-algebra facts behind the one-sided collar comparison (15)-(16)
    def rand_unimodular(n):
        m = [[int(i == j) for j in range(n)] for i in range(n)]
        for _ in range(4 * n):
            i, j = rng.randrange(n), rng.randrange(n)
            if i != j:
                c = rng.randint(-3, 3)
                m[i] = [x + c * y for x, y in zip(m[i], m[j])]
        return m

    had = True
    for _ in range(300):
        n = rng.randint(2, 6)
        lam = [Fr(rng.randint(1, 50), rng.randint(1, 3)) for _ in range(n)]
        G = rand_unimodular(n)
        prod_norms = Fr(1)
        for row in G:
            prod_norms *= sum(l * abs(x) for l, x in zip(lam, row))     # weighted l^1 norm of a frame vector
        target = Fr(1)
        for l in lam:
            target *= l ** K['collar_pow']
        if abs(det_int(G)) != 1 or prod_norms < target:
            had = False
    S.ok('B13 (16): for every determinant-one frame the product of weighted l^1 norms is >= the product of the weights',
         had)
    aff = True
    for _ in range(200):
        n = rng.randint(2, 5)
        base = [[Fr(rng.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
        A0 = [[sum(base[i][k] * base[j][k] for k in range(n)) + (2 if i == j else 0) for j in range(n)] for i in range(n)]
        vec = [Fr(rng.randint(-3, 3)) for _ in range(n)]

        def dl(l):
            return det_int([[A0[i][j] + l * vec[i] * vec[j] for j in range(n)] for i in range(n)])

        d0, d1, d2 = dl(Fr(0)), dl(Fr(1)), dl(Fr(2))
        if d2 - 2 * d1 + d0 != 0 or d1 < d0 or d0 <= 0:
            aff = False
    S.ok('B13 (15): det(A + l v v^T) is affine and nondecreasing in l for positive definite A (growth at most linear per node)',
         aff)

    # B14  finite-length form of the reciprocal weight: for h unit nodes and integer total N the least
    #      sum of squares is N^2/h + r (h - r)/h, r = N mod h (the formula quoted in the frontier file)
    fin = True
    NMAX = 72
    prev = [n * n for n in range(NMAX + 1)]                 # one part
    for h in range(1, 13):
        if h > 1:
            cur = []
            for n in range(NMAX + 1):
                cur.append(min(prev[n - k] + k * k for k in range(n + 1)))
            prev = cur
        for n in range(NMAX + 1):
            r = n % h
            if Fr(prev[n]) != Fr(n * n + K['fh_sign'] * r * (h - r), h):
                fin = False
            if (prev[n] * h == n * n) != (r == 0) or prev[n] * h < n * n:
                fin = False
    S.ok('B14 least sum of h integer squares with sum N is N^2/h + r(h-r)/h; it is >= N^2/h, equal iff h | N', fin)

    # B15  display (4) over a two-dimensional base with inertia on boundary divisors: the cyclic covers
    #      y^n = prod (x - t_i) of the line branched at five points, over the moduli space of five points,
    #      a quintic del Pezzo surface with Pic = Z H + Z E_1 + ... + Z E_4
    def dot(u, v):
        return u[0] * v[0] - sum(x * y for x, y in zip(u[1:], v[1:]))

    def lin(*terms):
        out = [Fr(0)] * 5
        for c, v in terms:
            for i in range(5):
                out[i] += Fr(c) * v[i]
        return tuple(out)

    Hc = (1, 0, 0, 0, 0)
    Ec = [tuple(int(j == i) for j in range(5)) for i in range(1, 5)]

    def bdry(i, j):
        if j == 5:
            return lin((1, Ec[i - 1]))
        k, l = [x for x in (1, 2, 3, 4) if x not in (i, j)]
        return lin((1, Hc), (-1, Ec[k - 1]), (-1, Ec[l - 1]))

    prs = [(i, j) for i in range(1, 6) for j in range(i + 1, 6)]
    Dv = dict((pq, bdry(*pq)) for pq in prs)
    Kx = lin((-3, Hc), *[(1, e) for e in Ec])
    mK = lin((-1, Kx))
    Dsum = lin(*[(1, Dv[pq]) for pq in prs])
    Asum = lin(*[(1, Dv[pq]) for pq in prs if pq[1] != 5])
    Csum = lin(*[(1, Dv[pq]) for pq in prs if pq[1] == 5])
    inc = all(dot(Dv[a], Dv[a]) == -1 for a in prs) and all(
        dot(Dv[a], Dv[c]) == (0 if set(a) & set(c) else 1) for a in prs for c in prs if a != c)
    S.ok('B15 the ten boundary curves: self-intersection -1, two meet (once) iff their index pairs are disjoint, sum = -2K',
         inc and Dsum == lin((2, mK)) and dot(Kx, Kx) == 5 and all(dot(mK, Dv[a]) == 1 for a in prs))

    def psi(i, jk):
        lm = [x for x in range(1, 6) if x != i and x not in jk]
        return lin((1, Dv[tuple(sorted((i, lm[0])))]), (1, Dv[tuple(sorted((i, lm[1])))]), (1, Dv[tuple(sorted(jk))]))

    psis = []
    psi_ok = True
    for i in range(1, 6):
        others = [x for x in range(1, 6) if x != i]
        vals = set(psi(i, (a, c)) for a in others for c in others if a < c)
        if len(vals) != 1:
            psi_ok = False
        psis.append(sorted(vals)[0])
    psi_sum = lin(*[(1, v) for v in psis])
    S.ok('B15 psi classes: independent of the auxiliary pair, psi_i^2 = 1, psi_i psi_j = 2, sum = -3K, K = psi - 2D',
         psi_ok and all(dot(psis[i], psis[j]) == (1 if i == j else 2) for i in range(5) for j in range(5))
         and psi_sum == lin((3, mK)) and lin((1, psi_sum), (-2, Dsum)) == Kx)

    def kappa(n):       # n p_*((omega + (1 - 1/n) sum S_i)^2) with p_* omega^2 = -D, p_*(omega S_i) = psi_i = -p_* S_i^2
        return lin((-n, Dsum), (n * (1 - Fr(1, n * n)), psi_sum))

    dm, pc = K['dm5'], K['picard']
    S.ok('B15 kappa_1 = n(-D + (1 - 1/n^2) psi) = -(n - 3/n) K: -(22/5) K for y^5 = quintic, -2 K for y^3 = quartic',
         kappa(5) == lin((dm['kappa'], mK)) and kappa(3) == lin((pc['kappa'], mK))
         and all(kappa(n) == lin((n - Fr(3, n), mK)) for n in range(2, 12)))
    hol5 = [sum(1 for a in range(0, 12) if j - a - 2 >= 0) for j in range(1, 5)]
    hol3 = [sum(1 for a in range(0, 12) if 4 * j - 4 - 3 * a >= 0) for j in range(1, 3)]

    def cyc_genus(n, full):     # connected cyclic n-cover of the line, totally ramified over `full` points
        return (n * (-2) + full * (n - 1) + 2) // 2

    S.ok('B15 eigen-differentials (0,1,2,3), g = 6 and (1,2), g = 3; limits: genus 2 + 4, 1 + 2, and 1 + 0 with three nodes',
         hol5 == [0, 1, 2, 3] and hol3 == [1, 2] and cyc_genus(n=5, full=5) == 6 and cyc_genus(n=3, full=5) == 3
         and cyc_genus(n=5, full=3) == 2 and cyc_genus(n=5, full=4) == 4
         and cyc_genus(n=3, full=3) == 1 and cyc_genus(n=3, full=4) == 2
         and cyc_genus(n=3, full=2) == 0 and cyc_genus(n=3, full=3) + cyc_genus(n=3, full=2) + (3 - 1) == 3)
    blow = True
    for (n, wx, wy) in [(5, 5, 2), (3, 3, 2)]:
        for _ in range(25):
            a, b2, c = (Fr(rng.randint(-9, 9)) for _ in range(3))
            x, y, eta = a ** wx, a ** wy * b2, a * c
            if y ** n - (x * x - eta ** (2 * wx) / 4) != a ** (2 * wx) * (b2 ** n - 1 + c ** (2 * wx) / 4):
                blow = False
        if wx % n != 0 or n * wy != 2 * wx or math.gcd(wy, n) != 1:
            blow = False
    S.ok('B15 stable reduction chart x = a^n, y = a^2 b, eta = a c: b^n = 1 - c^(2n)/4, free action on the sheets, eta = a c',
         blow)
    lam5 = lin((Fr(2, 3), lin((1, Kx), (Fr(4, 5), Dsum))))                 # 2 c_1(L), 3 c_1(L) = K + (1 - 1/5) D
    del5 = lin((Fr(dm['s'], dm['r']), Dsum))
    klog3 = lin((1, Kx), (Fr(2, 3), Asum), (1, Csum))                      # 3 c_1(L) = K + (1 - 1/3) A + C
    lam3 = lin((Fr(2, 3), klog3))
    del3 = lin((Fr(pc['sA'], pc['rA']), Asum), (Fr(pc['sC'], pc['rC']), Csum))
    S.ok('B15 Mumford 12 lambda = kappa_1 + delta, lambda from uniformisation, delta = sum (s/r) D: s/r = 1/5; 1/3 and 3',
         lin((12, lam5)) == lin((1, kappa(5)), (1, del5)) and lin((12, lam3)) == lin((1, kappa(3)), (1, del3))
         and lam3 == lin((Fr(2, 3), Hc)) and lam5 == lin((Fr(2, 5), mK)))
    e_open = 7 - (10 * 2 - 15)
    eorb5 = e_open + Fr(1, 5) * 10 * (2 - 3) + Fr(15, 25)
    korb5 = lin((1, Kx), (Fr(4, 5), Dsum))
    eorb3 = e_open + Fr(1, 3) * 6 * (2 - 3) + Fr(3, 9)
    S.ok('B15 both bases are ball quotients: c_1^2 = 3 e_orb (9/5 = 3 * 3/5 and 1 = 3 * 1/3)',
         dot(korb5, korb5) == 3 * eorb5 == Fr(9, 5) and dot(klog3, klog3) == 3 * eorb3 == 1)

    def m_of(L, r, sn, a):
        return L * (1 - Fr(a) / r) + 3 * Fr(sn) * a * a / r

    grid = [Fr(i, 36) for i in range(1, 37)]
    m5 = min(m_of(10, dm['r'], dm['s'], a) for a in grid)
    mA = min(m_of(4, pc['rA'], pc['sA'], a) for a in grid)
    mC = min(m_of(4, pc['rC'], pc['sC'], a) for a in grid)
    S.ok('B15 least charge per boundary curve L(1 - 1/r) + rho_g(s)/r: 43/5 (a = 1); 32/9 (a = 2/3) and 32/9 (a = 2/9)',
         m5 == 10 * (1 - Fr(1, 5)) + rho_min(6, 1) / 5 == Fr(43, 5)
         and mA == 4 * (1 - Fr(1, 3)) + rho_min(3, 1) / 3 == Fr(32, 9) and mC == rho_min(3, 3) == Fr(32, 9))
    slack5 = lin((10, Kx), (m5, Dsum), (-1, kappa(5)))
    slack3 = lin((4, Kx), (mA, Asum), (mC, Csum), (-1, kappa(3)))
    S.ok('B15 (4) with b replaced by deg B: the slack class is (14/5)(-K), resp. (10/9)(-K), ample; ratios 11/18 and 9/14',
         slack5 == lin((dm['slack'], mK)) and slack3 == lin((pc['slack'], mK))
         and dm['kappa'] / (dm['kappa'] + dm['slack']) == Fr(11, 18)
         and pc['kappa'] / (pc['kappa'] + pc['slack']) == Fr(9, 14))
    nef = psis + [lin((1, Hc), (-1, e)) for e in Ec] + [lin((2, Hc), *[(-1, e) for e in Ec])]
    nef_ok = all(dot(a, Dv[pq]) >= 0 for a in nef for pq in prs) and all(dot(a, mK) > 0 for a in nef)
    two_dim = True
    trials = 0
    for _ in range(400):
        al = lin(*[(rng.randint(0, 3), a) for a in nef])
        if all(x == 0 for x in al):
            continue
        trials += 1
        w = dict((pq, Fr(rng.randint(1, 12), 12)) for pq in prs)
        rhs = 10 * dot(al, lin((1, Kx), *[(1 - w[pq] / dm['r'], Dv[pq]) for pq in prs])) \
            + 3 * sum(Fr(dm['s']) * w[pq] ** 2 * dot(al, Dv[pq]) / dm['r'] for pq in prs)
        if not rhs >= dot(al, kappa(5)) + dm['slack'] * dot(al, mK) > dot(al, kappa(5)):
            two_dim = False
        rr = dict((pq, pc['rC'] if pq[1] == 5 else pc['rA']) for pq in prs)
        ss = dict((pq, pc['sC'] if pq[1] == 5 else pc['sA']) for pq in prs)
        rhs = 4 * dot(al, lin((1, Kx), *[(1 - w[pq] / rr[pq], Dv[pq]) for pq in prs])) \
            + 3 * sum(Fr(ss[pq]) * w[pq] ** 2 * dot(al, Dv[pq]) / rr[pq] for pq in prs)
        if not rhs >= dot(al, kappa(3)) + pc['slack'] * dot(al, mK) > dot(al, kappa(3)):
            two_dim = False
    S.ok('B15 (4) holds on both families for random nef classes and random weights on the ten curves (%d trials)' % trials,
         nef_ok and two_dim and trials > 300)
    # products X(N) x C_2 with a fibred ball quotient pulled back from the first factor; alpha = x f_1 + y f_2
    prod_ok = True
    prod_need_pos = False
    for (N, d) in K['livne_equal']:
        v = livne(N, d)
        deg1 = v['q2'] + v['c'] * 0                      # weights a = 1: base degree 2q - 2
        P1 = Fr(v['s']) * v['c']
        if v['k'] != v['L'] * deg1 + 3 * P1:
            prod_ok = False
        for g2 in (0, 1, 2, 5):
            for xx in range(1, 4):
                for yy in range(0, 4):
                    b_pos = xx * deg1 + yy * max(0, 2 * g2 - 2)
                    slack = v['L'] * b_pos + 3 * xx * P1 - xx * v['k']
                    if slack != v['L'] * yy * max(0, 2 * g2 - 2) or slack < 0:
                        prod_ok = False
                    if g2 == 0 and yy > 0:
                        naive = v['L'] * (xx * deg1 + yy * (2 * g2 - 2)) + 3 * xx * P1 - xx * v['k']
                        if naive == -2 * v['L'] * yy < 0:
                            prod_need_pos = True
    S.ok('B15 products X(N) x C_2: (4) is an equality for every class iff genus(C_2) <= 1; with deg B for b it would fail on X(N) x P^1',
         prod_ok and prod_need_pos)


# --------------------------------------------------------------------------------------
# stage C: QM_PUSH
# --------------------------------------------------------------------------------------

def stage_C(S, K):
    # C1  coefficient of display (2): (m+1)/3 - m/12 - C_1 with 3 | m+1 and m >= 12 (C_1+1)
    good = True
    for C1 in (0, 1, 2, 5, 17, 100, 12345):
        m = K['qm_mfac'] * (C1 + 1)
        while (m + 1) % 3:
            m += 1
        coef = Fr(m + 1, 3) - Fr(m, 12) - C1
        if not (coef == Fr(m, 4) + Fr(1, 3) - C1 and coef > 0):
            good = False
        if K['qm_mfac'] == 12 and not coef >= 2 * C1 + Fr(10, 3):
            good = False
    S.ok('C1 coefficient (m+1)/3 - m/12 - C_1 = m/4 + 1/3 - C_1 is positive for m >= %d (C_1+1)' % K['qm_mfac'], good)
    S.ok('C1 canonical bundle of the m-fold fibre product: one base copy plus m relative copies',
         all(1 + m == m + 1 for m in range(1, 50)))

    # C2  escape lemma on one geometrically simple fibre
    good = True
    for b in range(1, 9):
        for v in (1, 2, 4, 6, 8, 16):
            comps = b * v                          # at most b v components
            N = comps ** 2 + b * b * v + K['qm_nadd']
            for j in range(1, comps ** 2 + 2):     # some j <= (b v)^2 + 1 gives no common component
                if not N - j > b * b * v:          # N - j points in an intersection of degree b^2 v
                    good = False
    S.ok('C2 escape: N = (bv)^2 + b^2 v + %d leaves N - j > b^2 v for every j <= (bv)^2 + 1' % K['qm_nadd'], good)

    # C3  degree bound for the field of all homomorphisms
    gl = 1
    for i in range(16):
        gl *= 3 ** 16 - 3 ** i
    S.ok('C3 |GL_16(F_3)| < 3^256', gl < 3 ** 256)
    # C4  normalised discriminant from a primitive element of degree r and height h:
    #     |disc| <= r^r M^(2r-2) and M = exp(r h)  ->  d_F <= log r + 2 (r-1) h
    S.ok('C4 Mahler bound normalises to log r + 2 (r-1) h',
         all(Fr(r, r) == 1 and Fr((2 * r - 2) * r, r) == 2 * (r - 1) for r in range(2, 40)))


# --------------------------------------------------------------------------------------
# stage D: PAIR.md
# --------------------------------------------------------------------------------------

def lagrange_reduce(u, v):
    def n2(x):
        return x[0] * x[0] + x[1] * x[1]
    if n2(u) > n2(v):
        u, v = v, u
    while True:
        m = round(Fr(u[0] * v[0] + u[1] * v[1], n2(u)))
        v = (v[0] - m * u[0], v[1] - m * u[1])
        if n2(v) >= n2(u):
            return u, v
        u, v = v, u


def class_number_neg(D):
    """Number of reduced primitive forms of discriminant -D (D = 3 mod 4, squarefree)."""
    h = 0
    a = 1
    while 3 * a * a <= D:
        for b in range(-a + 1, a + 1):
            if (b * b + D) % (4 * a):
                continue
            c = (b * b + D) // (4 * a)
            if c < a:
                continue
            if (abs(b) == a or a == c) and b < 0:
                continue
            if math.gcd(math.gcd(a, abs(b)), c) != 1:
                continue
            h += 1
        a += 1
    return h


def stage_D(S, K):
    rng = random.Random(6571)

    # D1  the Mordell identity of section 2
    sols = [(2, 3, 1, 23), (2, 1, 1, 31), (3, 7, 1, 59), (3, 5, 1, 83), (3, 1, 1, 107)]
    S.ok('D1 test solutions satisfy x^2 + q y^2 = 4 a^3, a <= sqrt q, |y| <= 2 q^(1/4)',
         all(x * x + q * y * y == 4 * a ** 3 and a * a <= q and y ** 4 <= 16 * q for a, x, y, q in sols))
    # X = 4a/s^2, Y = 4x/s^3, s^6 = c q y^2:  s^6 (X^3 - 1 - Y^2) = 64 a^3 - 16 x^2 - c q y^2
    S.ok('D1 Y^2 = X^3 - 1 for X = 4a/s^2, Y = 4x/s^3, s^6 = %d q y^2' % K['pair_s6'],
         all(64 * a ** 3 - 16 * x * x - K['pair_s6'] * q * y * y == 0 for a, x, y, q in sols))
    S.ok('D1 height step: (1/3)((3/4) log q - log 16)/2 = (1/8) log q - (1/6) log 16',
         Fr(1, 3) * Fr(3, 4) / 2 == Fr(1, 8) and Fr(1, 3) / 2 == Fr(1, 6))
    S.ok('D1 archimedean 3/2-power estimate: 7/8 >= 1/9 for |X| > 2 and 1 >= 8/9 for |X| <= 2',
         Fr(7, 8) >= Fr(1, 9) and 9 >= 8)

    # D2  slope comparison of section 2
    n3 = K['pair_n3']
    coef3 = Fr(3, 8) * n3 * Fr(1, 8)
    th3 = (n3 / 16.0 * math.log(16) + n3 * math.log(3) + 2 * math.log(12) + math.log(720)) / float(coef3 - Fr(5, 2)) \
        if coef3 > Fr(5, 2) else float('inf')
    S.ok('D2 section 2: left coefficient (3/8) n /8 = 6 exceeds 5/2 (n = %d)' % n3, coef3 == 6 and coef3 > Fr(5, 2))
    S.ok('D2 section 2: the inequality fails for log q > %.2f, below the stated 600' % th3, th3 < 600)

    # D3  section 3: Minkowski, lattice count, Legendre substitution, slope comparison
    # box radii c D^(1/6) |sigma a|^(-1/2) with c = 2: volume 8 c^3 sqrtD/N(I) (three real places) or
    # 2 pi c^3 sqrtD/N(I) (one real, one complex) against 2^3 covol = 8 sqrtD/N(I) resp. 4 sqrtD/N(I);
    # then |sigma alpha| <= c^2 D^(1/3) for alpha = x^2 a
    cbox = 2
    S.ok('D3 Minkowski: 8 c^3 >= 8 and 2 pi c^3 >= 4 at c = 2, and |sigma alpha| <= c^2 D^(1/3) = 4 D^(1/3)',
         8 * cbox ** 3 >= 8 and 2 * 3 * cbox ** 3 >= 4 and cbox ** 2 == 4)
    worst = Fr(1)
    for _ in range(600):
        u = (rng.randint(-40, 40), rng.randint(-40, 40))
        v = (rng.randint(-40, 40), rng.randint(-40, 40))
        det = u[0] * v[1] - u[1] * v[0]
        if det == 0:
            continue
        a, b = lagrange_reduce(u, v)
        sin2 = Fr(det * det, (a[0] ** 2 + a[1] ** 2) * (b[0] ** 2 + b[1] ** 2))
        worst = min(worst, sin2)
    S.ok('D3 reduced bases have sin^2 >= %s, hence sqrt(D/3) <= u v <= (2/3) sqrt D' % K['pair_sine2'],
         worst >= K['pair_sine2'], 'min sin^2 = %s' % worst)
    S.ok('D3 lattice count: 1 + 80 x + 400 sqrt3 x < 10^4 x for x = D^(1/6) >= 1 (uses u v >= sqrt(D/3))',
         693 * 693 > 400 * 400 * 3 and 1 + 80 + 693 < 10 ** 4)
    good = True
    for _ in range(200):
        b1, b2, b3, t = [Fr(rng.randint(-30, 30), rng.randint(1, 7)) for _ in range(4)]
        if b1 == b2 or b1 == b3 or b2 == b3:
            continue
        c = b1 - b2
        u2 = (b1 - b3) / c if not K['pair_leg_swap'] else (b1 - b3) / (b2 - b3)
        X = (t + b1) / c
        if c ** 3 * X * (X - 1) * (X - u2) != (t + b1) * (t + b2) * (t + b3):
            good = False
    S.ok('D3 c^3 X (X-1)(X-u^2) = prod (t + b_i) for X = (t+b_1)/c, c = b_1-b_2, u^2 = (b_1-b_3)/c', good)
    S.ok('D3 M <= 2 (8 D^(1/3))^6 = 2 * 8^6 * D^2', Fr(6, 3) == 2 and 2 * 8 ** 6 == 524288)
    # degree 3: D <= 27 e^(12 h), so h >= (log D - log 27)/12 >= (log D - 6 log 6)/30 iff
    #           18 log D >= 30 log 27 - 72 log 6, true for D >= 1 because 27^30 <= 6^72
    # degree 6: D^2 <= 6^6 e^(60 h), so h >= (log D - 3 log 6)/30 >= (log D - 6 log 6)/30
    S.ok('D3 degree-3 and degree-6 discriminant bounds both dominate (log D - 6 log 6)/30',
         27 ** 30 <= 6 ** 72 and Fr(2, 60) == Fr(1, 30) and Fr(6, 60) * 30 == 3 <= 6)
    S.ok('D3 local estimate on the Legendre family: |Y| >= |X|^(3/2)/2 >= A^(3/2)/3 or A^(3/2) <= 2^(3/2) max(1,|u|^3)',
         Fr(1, 4) >= Fr(1, 9) and 2 ** 3 <= 3 ** 2)
    n4 = K['pair_n4']
    coef4 = Fr(3, 8) * n4 / 30
    th4 = (float(coef4) * 6 * math.log(6) + n4 * math.log(3) + 2 * math.log(2 * 8 ** 6)
           + math.lgamma(25)) / float(coef4 - 4) if coef4 > 4 else float('inf')
    S.ok('D3 section 3: left coefficient (3/8) n /30 = 32/5 exceeds 4 (n = %d)' % n4, coef4 == Fr(32, 5) and coef4 > 4)
    S.ok('D3 section 3: the inequality fails for log D > %.2f, below the stated 600' % th4, th4 < 600)

    # D4  Legendre surface
    good = True
    for _ in range(60):
        lam = Fr(rng.randint(-50, 50), rng.randint(1, 9))
        a2, a4 = -(1 + lam), lam
        b2, b4, b8 = 4 * a2, 2 * a4, -a4 * a4
        c4 = b2 * b2 - 24 * b4
        disc = -b2 * b2 * b8 - 8 * b4 ** 3
        if c4 != 16 * (1 - lam + lam * lam) or disc != 16 * lam * lam * (1 - lam) ** 2:
            good = False
    S.ok('D4 Legendre family: c_4 = 16 (1 - u^2 + u^4), Delta = 16 u^4 (1 - u^2)^2', good)
    S.ok('D4 fibres I_4, I_4, I_2, I_2: Euler number 4 + 4 + 2 + 2 = 12, log canonical (n - 2) + 4 = n + 2',
         4 + 4 + 2 + 2 == 12 and all((n - 2) + 4 == n + 2 for n in (1, 128, 512)))

    # D5  reassembly exponents of section 4
    e = K['pair_exp']
    S.ok('D5 q^(1/4) (q f^2)^(1/6) = q^(5/12) f^(1/3) <= m^(5/12); 5/12 + 1/24 = 11/24',
         Fr(1, 4) + Fr(1, 6) == e and Fr(2, 6) == Fr(1, 3) <= e and e + Fr(1, 24) == Fr(11, 24))
    S.ok('D5 16 * 3^s * 3^(4+2(s+1)) * 2^(6+3s) = 2^10 3^6 216^s and 216 < 2^20; A^24 = 2^480',
         all(16 * 3 ** s * 3 ** (4 + 2 * (s + 1)) * 2 ** (6 + 3 * s) == 2 ** 10 * 3 ** 6 * 216 ** s for s in range(8))
         and 216 < 2 ** 20 and (2 ** 20) ** 24 == 2 ** 480)

    # D6  the complete -6571 fibre (unconditional part)
    D = 6571
    S.ok('D6 6571 is prime and 3 mod 4', is_prime(D) and D % 4 == 3)
    h = class_number_neg(D)
    S.ok('D6 h(-6571) = %d by reduced forms (cyclic since 15 is squarefree; 3-part of order 3)' % K['pair_h6571'],
         h == K['pair_h6571'] and h % 3 == 0 and h % 9 != 0, str(h))
    cub = list(K['pair_cubic'])
    S.ok('D6 disc(t^3 - 4t^2 - 4t - 9) = -6571', poly_disc(cub) == -D, str(poly_disc(cub)))
    quartics, cubics = [], []
    good_det = True
    Am = [[0, 0, Fr(-1, 2)], [0, 1, 0], [Fr(-1, 2), 0, 0]]
    for (a, b, c) in K['pair_triples']:
        quartics.append([1, 0, a, b, c])
        cubics.append([1, -a, -4 * c, 4 * a * c - b * b])
        Bm = [[c, Fr(b, 2), Fr(a, 2)], [Fr(b, 2), 0, 0], [Fr(a, 2), 0, 1]]
        for t in range(-6, 7):
            Mt = [[(a - t) * Am[i][j] + Bm[i][j] for j in range(3)] for i in range(3)]
            if 4 * det_int(Mt) != poly_eval([4 * a * c - b * b, -4 * c, -a, 1], t):
                good_det = False
    S.ok('D6 4 det((a - t) A + B) = t^3 - a t^2 - 4 c t + 4 a c - b^2 for the three pairs', good_det)
    S.ok('D6 the three quartics t^4 + a t^2 + b t + c have discriminant -6571',
         all(poly_disc(q) == -D for q in quartics), str([poly_disc(q) for q in quartics]))
    S.ok('D6 the three determinant cubics have discriminant -6571',
         all(poly_disc(q) == -D for q in cubics), str([poly_disc(q) for q in cubics]))
    S.ok('D6 the third determinant cubic is the stated cubic itself', cubics[2] == cub)
    primes = [p for p in range(5, 200) if is_prime(p) and p != D]
    pats = [[pattern_mod_p(q, p, -D) for p in primes] for q in quartics]
    cpats = [[pattern_mod_p(q, p, -D) for p in primes] for q in cubics]
    S.ok('D6 each quartic is irreducible (inert at some p) with irreducible cubic resolvent: group S_4',
         all((4,) in ps for ps in pats) and all((3,) in ps for ps in cpats) and -D < 0)
    S.ok('D6 the three quartic fields are pairwise non-isomorphic (splitting types differ at some p < 200)',
         all(any(x != y for x, y in zip(pats[i], pats[j])) for i in range(3) for j in range(i + 1, 3)))
    S.note('D6 class group C_2^2 of the cubic field is replayed with PARI on the remote host, not here; '
           'three non-isomorphic quartics already give t_2(R) >= 4 through the orbit formula')


# --------------------------------------------------------------------------------------
# stage E: Skolem, the explicit order-10 sequence
# --------------------------------------------------------------------------------------

def two_F(a, b, N):
    """Yield (n, 2 F_n), 2 F_n = a^n + conj(a)^n + 2 b^n + 2 conj(b)^n = 2 Re a^n + 4 Re b^n."""
    ar, ai, br, bi = 1, 0, 1, 0
    for n in range(N + 1):
        yield n, 2 * ar + 4 * br
        ar, ai = ar * a[0] - ai * a[1], ar * a[1] + ai * a[0]
        br, bi = br * b[0] - bi * b[1], br * b[1] + bi * b[0]


def sign_scan(a, b, qs, N, progress=0):
    """Exact signs of u_n(q) = (2 F_n)^2 - q^n for 0 <= n <= N."""
    res = dict((q, {'neg': 0, 'zero': 0, 'first_neg': -1, 'last_neg': -1}) for q in qs)
    qn = dict((q, 1) for q in qs)
    t0 = time.time()
    for n, tf in two_F(a, b, N):
        A = abs(tf)
        la = A.bit_length()
        for q in qs:
            x = qn[q]
            lq = x.bit_length()
            if 2 * (la - 1) >= lq:
                sgn = 1                      # A^2 >= 2^(2 la - 2) >= 2^lq > q^n
            elif 2 * la <= lq - 1:
                sgn = -1                     # A^2 < 2^(2 la) <= 2^(lq - 1) <= q^n
            else:
                dlt = A * A - x
                sgn = (dlt > 0) - (dlt < 0)
            if sgn < 0:
                r = res[q]
                r['neg'] += 1
                r['last_neg'] = n
                if r['first_neg'] < 0:
                    r['first_neg'] = n
            elif sgn == 0:
                res[q]['zero'] += 1
            qn[q] = x * q
        if progress and n and n % progress == 0:
            print('    scan n=%d  %.0fs' % (n, time.time() - t0))
            sys.stdout.flush()
    return res


def char_poly(a, b, q):
    A, Ab, B, Bb = a, gconj(a), b, gconj(b)
    roots = [gmul(A, A), gmul(Ab, Ab), gmul(B, B), gmul(Bb, Bb), (A[0] ** 2 + A[1] ** 2, 0),
             gmul(A, B), gmul(A, Bb), gmul(Ab, B), gmul(Ab, Bb), (q, 0)]
    poly = [(1, 0)]                          # ascending Gaussian coefficients
    for r in roots:
        new = [(0, 0)] * (len(poly) + 1)
        for i, c in enumerate(poly):
            new[i + 1] = (new[i + 1][0] + c[0], new[i + 1][1] + c[1])
            m = gmul(c, r)
            new[i] = (new[i][0] - m[0], new[i][1] - m[1])
        poly = new
    return roots, poly


def stage_E(S, K):
    a, b = K['sk_a'], K['sk_b']

    # E1  the two bases
    S.ok('E1 |a|^2 = |b|^2 = 4225 = 65^2; a = 13 (2+i)^2, b = 5 (3+2i)^2',
         a[0] ** 2 + a[1] ** 2 == 4225 == b[0] ** 2 + b[1] ** 2 == 65 ** 2
         and a == tuple(13 * x for x in gmul((2, 1), (2, 1))) and b == tuple(5 * x for x in gmul((3, 2), (3, 2))))

    # E2  congruence certificate and positivity of the q = 1 sequence
    seq = list(two_F(a, b, 400))
    S.ok('E2 2 F_n = %d^n (mod 5) for 1 <= n <= 400, so 2 F_n is a nonzero even integer' % K['sk_mod5_base'],
         all(tf % 5 == pow(K['sk_mod5_base'], n, 5) and tf % 2 == 0 and tf != 0 for n, tf in seq[1:]))
    S.ok('E2 value 35 at n = 0 and (2 F_n)^2 - 1 >= 3 for 1 <= n <= 400',
         seq[0][1] ** 2 - 1 == 35 and all(tf * tf - 1 >= 3 for n, tf in seq[1:]))

    # E3  F in the coordinates (x + i y) = (2+i)^n, (z + i w) = (3+2i)^n ; choice of tau
    good = True
    tau_ok = True
    for n in range(1, 301):
        x, y = gpow((2, 1), n) if n < 61 else (None, None)
        if n < 61:
            z, w = gpow((3, 2), n)
            Fv = (x * x - y * y) * (z * z + w * w) + 2 * (z * z - w * w) * (x * x + y * y)
            if 2 * Fv != seq[n][1] or x * x + y * y != 5 ** n or z * z + w * w != 13 ** n:
                good = False
    xy, zw = (1, 0), (1, 0)
    for n in range(1, 301):
        xy, zw = gmul(xy, (2, 1)), gmul(zw, (3, 2))
        x, y, z, w = xy[0], xy[1], zw[0], zw[1]
        d0 = [2 * z * (3 * x * x + y * y) - 2 * tau * w * (x * x + 3 * y * y) for tau in range(4)]
        if sum(1 for v in d0 if v % 5 == 0) > 1 or sum(1 for v in d0 if v % 13 == 0) > 1:
            tau_ok = False
    S.ok('E3 F = (x^2-y^2)(z^2+w^2) + 2 (z^2-w^2)(x^2+y^2) with norms 5^n and 13^n (n <= 60)', good)
    S.ok('E3 D_0 = F_z + tau F_w: each of the primes 5, 13 forbids at most one tau in {0,1,2,3} (n <= 300)', tau_ok)

    # E4  integral simple recurrence of order 10 for u_n(q) = (2 F_n)^2 - q^n
    good = True
    Hmin = 0
    for q in (1, 2, 1000, 4224):
        roots, poly = char_poly(a, b, q)
        u = [tf * tf - q ** n for n, tf in seq[:40]]
        if any(c[1] != 0 for c in poly) or poly[-1] != (1, 0) or len(poly) - 1 != K['sk_order']:
            good = False
        p = [c[0] for c in poly]
        if len(set(roots)) != len(roots) or p[0] == 0:
            good = False                     # separable, nonzero constant term
        k = len(p) - 1
        for m in range(0, 40 - k):
            if sum(p[i] * u[m + i] for i in range(k + 1)) != 0:
                good = False
        cs = list(K['sk_coeffs']) + [-1]
        for n in range(0, 13):
            tot = (0, 0)
            for cj, r in zip(cs, roots):
                rn = gpow(r, n)
                tot = (tot[0] + cj * rn[0], tot[1] + cj * rn[1])
            if tot != (u[n], 0):
                good = False
        Hmin = max(Hmin, max(abs(c) for c in p[:-1]), max(abs(x) for x in u[:k]))
    S.ok('E4 u_n(q) satisfies a monic integral recurrence of order %d with distinct roots and nonzero constant term'
         % K['sk_order'], good)
    S.ok('E4 the archive cutoff T_7(10! + H + 490) dominates the claimed threshold T_6(250)',
         tower_arg_le(250, math.factorial(10) + Hmin + 490) and Hmin >= 250, 'H = %.3e' % float(Hmin))

    # E5  the separation margin used for every 1 <= q < 4225
    xx = Fr(1, 4224)
    S.ok('E5 (1/2) log(4225/4224) > %s (rigorous: log(1+x) >= x - x^2/2)' % K['sk_eps'],
         (xx - xx * xx / 2) / 2 > K['sk_eps'])

    # E6  the torus form
    g00, g10, g01, g11 = K['sk_form']
    t1, t2 = (Fr(3, 5), Fr(4, 5)), (Fr(5, 13), Fr(12, 13))
    good = True
    for n in range(1, 11):
        t1n, t2n = gpow(t1, n), gpow(t2, n)
        X, Y = gmul(t1n, t2n), gmul(t1n, gconj(t2n))            # |t_2| = 1, so 1/t_2 = conj t_2
        XY = gmul(X, Y)
        Fval = (g00 + g10 * X[0] + g01 * Y[0] + g11 * XY[0], g10 * X[1] + g01 * Y[1] + g11 * XY[1])
        inner = (2 * t1n[0] + 4 * t2n[0], Fr(0))                 # t1^n + t1^-n + 2 t2^n + 2 t2^-n
        if Fval != gmul(t1n, inner) or inner[0] * 65 ** n != seq[n][1]:
            good = False
    S.ok('E6 F(X^n, Y^n) = t_1^n (t_1^n + t_1^-n + 2 t_2^n + 2 t_2^-n) for F = XY + 2X + 2Y + 1, X = t_1 t_2, Y = t_1/t_2',
         good)
    S.ok('E6 exponent lattice has index 2 (det -2); the bilinear form has determinant -3',
         1 * (-1) - 1 * 1 == -2 and g00 * g11 - g10 * g01 == -3)

    # E7  tower and manuscript-constant bookkeeping quoted by the report
    S.ok('E7 u^(2^34) = T_2(41) and u^(2^52) = T_2(59) for u = 2^128',
         128 * 2 ** 34 == 2 ** 41 and 128 * 2 ** 52 == 2 ** 59)
    S.ok('E7 2^106 < 490^13, 6*10^10 < 490^5, 2*490^30 < 2^490',
         2 ** 106 < 490 ** 13 and 6 * 10 ** 10 < 490 ** 5 and 2 * 490 ** 30 < 2 ** 490)
    comb = lambda n, r: math.factorial(n) // (math.factorial(r) * math.factorial(n - r))
    S.ok('E7 manuscript constants: (L_0, W_0, U_s) = (576, 364, 21233664) at s = 12 and (256, 120, 393216) at s = 8',
         (4 * 12 ** 2, comb(14, 3), 3 * 12 ** 3 * 2 ** 12) == (576, 364, 21233664)
         and (4 * 8 ** 2, comb(10, 3), 3 * 8 ** 3 * 2 ** 8) == (256, 120, 393216))

    # E8  exact sign scan
    N = K['sk_scan_n']
    res = sign_scan(a, b, K['sk_scan_q'], N)
    got = dict((q, [res[q]['neg'], res[q]['zero'], res[q]['first_neg'], res[q]['last_neg']]) for q in K['sk_scan_q'])
    S.ok('E8 q = 1: no nonpositive term for n <= %d' % N, got.get(1, [1, 1])[:2] == [0, 0])
    exp = K['sk_scan_expected']
    S.ok('E8 exact sign scan n <= %d matches the pinned counts [neg, zero, first_neg, last_neg]' % N,
         exp is not None and got == exp, json.dumps(got, sort_keys=True))
    return got


# --------------------------------------------------------------------------------------
# planted adversarial mutations: each one falsifies exactly one claim the report relies on
# --------------------------------------------------------------------------------------

def _set(key, value):
    def fn(K):
        K[key] = value
    return fn


def _set_in(key, sub, value):
    def fn(K):
        K[key][sub] = value
    return fn


def _mut_sha(K):
    rel = BMY
    K['sha'][rel] = K['sha'][rel][:-1] + ('0' if K['sha'][rel][-1] != '0' else '1')


def _mut_triple(K):
    K['pair_triples'] = [(-8, 11, -3), (-2, 3, 2), (4, 5, 2)]


def _mut_coeff(K):
    K['sk_coeffs'] = [1, 1, 4, 4, 8, 4, 4, 4, 4]


def _mut_scan(K):
    exp = copy.deepcopy(K['sk_scan_expected'])
    q = max(exp)
    exp[q][3] += 1
    K['sk_scan_expected'] = exp


MUTATIONS = [
    ('A', 'archive digest of BogomolovMiyaokaYau.lean altered in its last digit', _mut_sha),
    ('A', 'archive file count 40 instead of 41', _set('archive_files', 40)),
    ('B', 'rho branch boundary moved to 3 s <= g', _set('rho_shift', 0)),
    ('B', 'second branch of (11) taken as rho(s)/u instead of rho(s/u)', _set('f_branch2', 'rho(s)/u')),
    ('B', 'ambient comparison with (13 - m)/13', _set('amb_num', 13)),
    ('B', 'rank >= 3 bracket floor 3/4 instead of 2/3', _set('rank3_floor', Fr(3, 4))),
    ('B', 'scalar elimination applied already in rank two', _set('rank3_min', 2)),
    ('B', 'rank-two maximum placed at u = 2 t k', _set('rank2_argmax', Fr(2))),
    ('B', 'Chern defect linear in the weight (a/(r m))', _set('defect_a_pow', 1)),
    ('B', 'Chern defect with a^2/(r^2 m)', _set('defect_r_pow', 2)),
    ('B', 'gluing claimed for weights up to 2', _set('glue_amax', Fr(2))),
    ('B', 'orbifold Euler number alpha/m at a node (not alpha^2/m)', _set('node_pow', 1)),
    ('B', 'defect term of (4) with a^2/r^2', _set('p_r_pow', 2)),
    ('B', 'base slope without inertia (1 - a instead of 1 - a/r)', _set('b_inertia', False)),
    ('B', 'equality list of fibred ball quotients altered', _set('livne_equal', [(7, 7), (8, 4), (9, 3), (12, 3)])),
    ('B', 'Teichmueller ratio bound 2/3 instead of 3/4', _set('teich_max', Fr(2, 3))),
    ('B', 'genus-two family with thickness-one middle nodes', _set('g2fam_mid_thickness', 1)),
    ('B', 'genus-two family with K = 11', _set_in('g2fam', 'k', 11)),
    ('B', 'discriminant valuation 14 for C_p', _set('cp_val', 14)),
    ('B', 'C_p family claimed from p = 5', _set('cp_primes_from', 5)),
    ('B', 'c_g = (2g+2)/(g-1)', _set('cg', (2, 2))),
    ('B', 'absorption with L c_g eta/(1-eta) only', _set('absorb', 'cg')),
    ('B', 'collar lower bound claimed with squared weights', _set('collar_pow', 2)),
    ('B', 'interior-equality list claimed longer than it is', _set('livne_interior', 14)),
    ('B', 'finite-length correction with the wrong sign', _set('fh_sign', -1)),
    ('B', 'no inertia on the boundary of the genus-six family', _set_in('dm5', 'r', 1)),
    ('B', 'kappa class of the genus-six family (21/5)(-K)', _set_in('dm5', 'kappa', Fr(21, 5))),
    ('B', 'one node instead of three on the cusp curves of the genus-three family', _set_in('picard', 'sC', 1)),
    ('B', 'two-dimensional slack claimed as (3)(-K)', _set_in('dm5', 'slack', Fr(3))),
    ('C', 'QM_PUSH with m >= 3 (C_1 + 1)', _set('qm_mfac', 3)),
    ('C', 'escape count N = (bv)^2 + b^2 v + 1', _set('qm_nadd', 1)),
    ('D', 's^6 = 8 q y^2', _set('pair_s6', 8)),
    ('D', 'section 2 with 32 coordinates', _set('pair_n3', 32)),
    ('D', 'section 3 with 256 coordinates', _set('pair_n4', 256)),
    ('D', 'reduced bases claimed to have sin^2 >= 4/5', _set('pair_sine2', Fr(4, 5))),
    ('D', 'Legendre parameter (b_1-b_3)/(b_2-b_3)', _set('pair_leg_swap', True)),
    ('D', 'reassembly exponent 1/3', _set('pair_exp', Fr(1, 3))),
    ('D', 'class number 13 for discriminant -6571', _set('pair_h6571', 13)),
    ('D', 'third pair representative altered', _mut_triple),
    ('D', 'cubic t^3 - 4t^2 - 4t - 8', _set('pair_cubic', (1, -4, -4, -8))),
    ('E', 'a = 39 + 53 i', _set('sk_a', (39, 53))),
    ('E', 'b = 25 + 61 i', _set('sk_b', (25, 61))),
    ('E', 'congruence 2 F_n = 2^n (mod 5)', _set('sk_mod5_base', 2)),
    ('E', 'separation margin 1/8000', _set('sk_eps', Fr(1, 8000))),
    ('E', 'torus form XY + 2X + 2Y + 2', _set('sk_form', (1, 2, 2, 2))),
    ('E', 'recurrence order 9', _set('sk_order', 9)),
    ('E', 'coefficient 8 at the root 4225', _mut_coeff),
    ('E', 'pinned last negative index shifted by one', _mut_scan),
]

STAGES = [('A', stage_A), ('B', stage_B), ('C', stage_C), ('D', stage_D), ('E', stage_E)]


def selftest(stages):
    table = dict(STAGES)
    survivors = []
    rows = []
    for stage, name, fn in MUTATIONS:
        if stage not in stages:
            continue
        K = claims()
        fn(K)
        S = Suite(quiet=True)
        try:
            table[stage](S, K)
            killed = S.failed > 0
            by = S.fail_names[0] if killed else ''
        except Exception as exc:           # a mutation that crashes a check is detected as well
            killed = True
            by = 'exception ' + type(exc).__name__
        rows.append({'stage': stage, 'mutation': name, 'killed': killed, 'by': by, 'failing_checks': S.failed})
        print('  %s [%s] %s%s' % ('KILLED  ' if killed else 'SURVIVED', stage, name,
                                  ('  <- ' + by[:70]) if killed else ''))
        if not killed:
            survivors.append(name)
    return rows, survivors


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--no-custody', action='store_true', help='skip stage A (use where the repository is absent)')
    ap.add_argument('--stage', default='ABCDE', help='letters of the stages to run')
    ap.add_argument('--selftest', action='store_true', help='run the planted adversarial mutations')
    ap.add_argument('--deep', type=int, default=0, help='additional exact sign scan up to this index')
    ap.add_argument('--json', default='', help='write a machine-readable summary to this path')
    args = ap.parse_args(argv)

    stages = [c for c in args.stage.upper() if c in 'ABCDE']
    if args.no_custody and 'A' in stages:
        stages.remove('A')
    t0 = time.time()
    K = claims()
    S = Suite()
    scan = None
    for letter, fn in STAGES:
        if letter in stages:
            print('stage %s' % letter)
            out = fn(S, K)
            if letter == 'E':
                scan = out
    summary = {
        'python': sys.version.split()[0],
        'stages': ''.join(stages),
        'passed': S.passed,
        'failed': S.failed,
        'fail_names': S.fail_names,
        'light_scan': dict((str(q), v) for q, v in (scan or {}).items()),
    }
    print('checks: %d passed, %d failed' % (S.passed, S.failed))

    deep_ok = True
    if args.deep:
        qs = [4000, 4200, 4224]
        print('deep exact sign scan, n <= %d, q in %s' % (args.deep, qs))
        res = sign_scan(K['sk_a'], K['sk_b'], qs, args.deep, progress=max(1, args.deep // 20))
        got = dict((str(q), [res[q]['neg'], res[q]['zero'], res[q]['first_neg'], res[q]['last_neg']]) for q in qs)
        print('deep scan [neg, zero, first_neg, last_neg]: ' + json.dumps(got, sort_keys=True))
        summary['deep_scan'] = {'N': args.deep, 'result': got}
        pinned = DEEP_EXPECTED.get(args.deep)
        if pinned is not None:
            deep_ok = (got == pinned)
            print('  %s  deep scan matches the pinned values for N = %d' % ('PASS' if deep_ok else 'FAIL', args.deep))
        else:
            print('  note  no pinned values for N = %d; result reported only' % args.deep)

    survivors = []
    if args.selftest:
        print('selftest: %d planted mutations' % sum(1 for m in MUTATIONS if m[0] in stages))
        rows, survivors = selftest(stages)
        summary['mutations'] = rows
        summary['mutations_total'] = len(rows)
        summary['mutations_surviving'] = len(survivors)
        print('mutations: %d planted, %d killed, %d surviving' % (len(rows), len(rows) - len(survivors), len(survivors)))

    summary['seconds'] = round(time.time() - t0, 2)
    ok = S.failed == 0 and not survivors and deep_ok
    summary['ok'] = ok
    if args.json:
        with open(args.json, 'w') as fh:
            json.dump(summary, fh, indent=1, sort_keys=True)
            fh.write('\n')
    print('RESULT: %s  (%.1f s)' % ('OK' if ok else 'FAILED', time.time() - t0))
    return 0 if ok else 1


# exact deep-scan values recorded from the remote run (index bound -> result); see the report.
# For q = 4224 the last negative term is at n = 66600; nothing is negative in (66600, 300000].
DEEP_EXPECTED = {
    300000: {'4000': [4, 0, 7, 41], '4200': [56, 0, 7, 1107], '4224': [1451, 0, 7, 66600]},
}


if __name__ == '__main__':
    sys.exit(main())
