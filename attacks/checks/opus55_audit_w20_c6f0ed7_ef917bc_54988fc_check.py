#!/usr/bin/env python3
"""Opus 5.5 Wave 20 cross-family audit: independent checks for c6f0ed7 (with 37eb105),
ef917bc and 54988fc.

Scope.  Exact finite checks and certified numerics bearing on the audited claims.  This
script imports nothing from any audited checker and executes none of them.  The only data it
takes from audited checkers are (i) the four frozen Horn rule strings of the 37eb105 checker
and (ii) the two round-3 weight-16 lift vectors u, w printed in the ef917bc checker; both are
read as literal data with ast from digest-pinned files.  Everything else is recomputed here.

Stages (each prints its own receipts):
  custody    pinned digests, archive inventory, literal statement tokens
  horn       independent Horn closure and exact minimum generating sets (five scenarios)
  isolation  B4.1 linear isolation lemma (7) on random rational arrangements with exact
             metric certificates; budget inequality (8) through rank 80
  bmy        price ledger (2)-(4) by brute force, slopes, passports, the 23/24 example
  fixed      D8/F4 identities, involutions, point counts, finite congruence groups, Prym counts
  lang       degree-16 Lang-Silverman packets p=3,5 (proven primes) and 7 (BPSW), Bernoulli signs
  sflemma    LP-vertex lemma (15): constructive exact check on random LPs and on weight-two
             newforms at N=67 and N=210 (exact restricted LP on the support found)
  sfmass     15 Frey rows: 45 all-cusp jumps, ID-21 predecessors/labels/1/3 and W1 masses,
             the N=53130 record shell (PARI ellan, independent curve construction, naive a_p)
  w16        weight-16 level-6: target eigenform and r_M, exact real LP value h, the report's
             19 coordinate phases, and an independent pool of short dual vectors
  oldrank    full-rank formula, genus and label counts at the eight oldform levels
  laguerre   saddle asymptotics (S), exponents of B3, net/ball arithmetic
  ideal      B5 w-identities, counterfamily minima, six coarse-failure rows with certified
             factorizations, (U), B7 inequalities

Run on the authorized compute host only, from the repository root:
  python3 -B attacks/checks/opus55_audit_w20_c6f0ed7_ef917bc_54988fc_check.py \
      --repo . --work EMPTY_DIR --jobs 6 --selftest
"""
import argparse
import ast
import hashlib
import io
import itertools
import json
import math
import os
import random
import subprocess
import sys
import tarfile
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Fr
from math import comb, gcd
from pathlib import Path

T0 = time.time()


def log(*a):
    print(f'{time.time() - T0:9.2f}', *a, flush=True)


class Fail(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise Fail(msg)


MUTATIONS = []


def rejects(label, fn, *a, **k):
    try:
        fn(*a, **k)
    except Fail:
        MUTATIONS.append(label)
        return True
    raise Fail('mutation accepted: ' + label)


# ----------------------------------------------------------------------------------------
# PARI/GP runner (trusted library; outputs are parsed from tagged lines only)
# ----------------------------------------------------------------------------------------

def gp(code, timeout=7200, stack='6000000000'):
    p = subprocess.run(['gp', '-q', '-f', '-D', 'parisizemax=' + stack, '-D', 'colors=no'],
                       input=code + '\n', capture_output=True, text=True, timeout=timeout)
    need(p.returncode == 0, 'gp exit %d: %s' % (p.returncode, p.stderr[-400:]))
    errs = [ln for ln in (p.stdout + '\n' + p.stderr).splitlines() if '***' in ln and 'Warning' not in ln]
    need(not errs, 'gp error: ' + ' | '.join(errs)[-600:])
    out = [ln[4:] for ln in p.stdout.splitlines() if ln.startswith('OUT ')]
    return [ast.literal_eval(x) for x in out]


# ----------------------------------------------------------------------------------------
# Custody
# ----------------------------------------------------------------------------------------

TAR = 'attacks/wave-15r/statements_only.tar'
R37 = 'attacks/checks/astra63_w20_spar2_bmy_cluster1_collapse_check.py'
CHK_EF = 'attacks/checks/astra63_w20_spar5_polar_duality_allcusps_check.py'
DIGESTS = {
    TAR: 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8',
    'statements_only/statements_only/EffectiveSubspace.lean': '6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7',
    'statements_only/statements_only/VojtaConjecture.lean': '85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd',
    'attacks/wave-20/astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md': 'b404b5f8b481b3003d4448e7961b26ec13b8a72dfb4437d95b5faf764e6a877f',
    'attacks/wave-20/astra63_w20_spar2_bmy_cluster1_collapse_vojta_iter_and_tail.md': 'ba9d30f88939623fc3ba4842812ebd96eb9dba59887b478e2ca21c9935c694fa',
    'attacks/wave-20/astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md': '46386bd16f24a8448e4cb25f53d19cba2261927100d85985f38ea5b9f72058dc',
    'attacks/wave-20/astra63_w20_laguerre_booker_excess_and_ideal_class.md': '46adc62936c5daf92f5a9fe6dc4a413e316a4b184927b133117bdc27f9586a97',
    'attacks/checks/astra63_w20_spar4_prym_genus3_higherg_bmy_check.py': '3ebd44343013a3246f3f633778fdb9149a26a3181b427f27447501d7290a46b7',
    R37: 'cc4389d85cd9aa6b42d681cecf164f3361c30a4087ac2936c48b7dd62c89735e',
    CHK_EF: '572890183d2ee9a4b6d7434b517475f27086a7f3c7321aaf4b0842e65fd86724',
    'attacks/checks/astra63_w20_laguerre_booker_excess_and_ideal_class_check.py': '5fa81478ba5037221f7f23ad8a37362584a352bdc4be66c674142849bfed94d3',
}
# (file, line, exact substring) -- literal archive bindings used in the audit
TOKENS = [
    ('EffectiveSubspace', 27, 'def affineHeight (x : Fin n → K) : ℝ := Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)'),
    ('EffectiveSubspace', 29, 'affineHeight (Fin.cons 1 l : Fin (n + 1) → K)'),
    ('EffectiveSubspace', 31, '⨆ r : Fin R, formHeight (L r)'),
    ('EffectiveSubspace', 35, '/ infiniteNorm w x'),
    ('EffectiveSubspace', 36, '/ finiteNorm v x'),
    ('EffectiveSubspace', 51, '2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))'),
    ('EffectiveSubspace', 61, 'def exists_hyperplane_of_singleBound : Prop := ∀ (r R n : ℕ)'),
    ('EffectiveSubspace', 63, '(hr : 2 ≤ r)'),
    ('EffectiveSubspace', 65, 'leftHandSide L T fI fF x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x)'),
    ('EffectiveSubspace', 66, 'singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +'),
    ('EffectiveSubspace', 67, '∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x)'),
    ('EffectiveSubspace', 68, '∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)'),
    ('EffectiveSubspace', 72, 'def Statement : Prop :='),
    ('EffectiveSubspace', 73, 'ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound'),
    ('VojtaConjecture', 22, 'def Bounded (g : ℕ)'),
    ('VojtaConjecture', 23, 'P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g'),
    ('VojtaConjecture', 182, 'def height : ℝ := (∑ᶠ w, l F P w) / finrank k F'),
    ('VojtaConjecture', 186, 'min (l F P w) w.logNorm) / finrank k F'),
    ('VojtaConjecture', 312, 'def Data.exceptional'),
    ('VojtaConjecture', 313, 'K.support ∪ D.support ∪ A.support'),
    ('VojtaConjecture', 314, 'H ≠ 0 ∧ Bounded e H'),
    ('VojtaConjecture', 324, 'lK.height P / finrank ℚ k + lD.height P / finrank ℚ k ≤'),
    ('VojtaConjecture', 325, 'lD.truncatedCount P S / finrank ℚ k + ε * (lA.height P / finrank ℚ k) + err'),
    ('VojtaConjecture', 332, 'def logRoot (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F'),
    ('VojtaConjecture', 334, 'def VojtaExplicitWith (G : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : Prop :='),
    ('VojtaConjecture', 336, '(∃ g, Nonempty (Data K D A g))'),
    ('VojtaConjecture', 337, 'IsClosed (Δ.exceptional e) ∧ Δ.exceptional e ≠ Set.univ'),
    ('VojtaConjecture', 341, 'P.pt ∉ Δ.exceptional (max (G g) B)'),
    ('VojtaConjecture', 342, 'finrank k F ≤ r → B = T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊'),
    ('VojtaConjecture', 343, 'Inequality lK lD lA S ε P (logRoot F + (B + weilTerm S ε N))'),
    ('VojtaConjecture', 376, 'def vojtaExplicit : Prop := VojtaExplicitWith fiveExponentials threeFold'),
    ('VojtaConjecture', 384, 'def Statement : Prop :='),
    ('VojtaConjecture', 385, 'Arithmetic.TowerBounds.vojtaExplicit ∧'),
    ('VojtaConjecture', 386, 'Arithmetic.TowerBounds.vojtaBothDegrees'),
]


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def check_tokens(texts, tokens):
    for name, line, tok in tokens:
        need(tok in texts[name][line - 1], f'token {name}:{line}')


def stage_custody(repo, test):
    for rel, h in DIGESTS.items():
        need(sha256(repo / rel) == h, 'digest ' + rel)
    raw = (repo / TAR).read_bytes()
    texts = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode='r:') as tf:
        regular = [m for m in tf if m.isfile()]
        need(len(raw) == 346624 and len(regular) == 41 and sum(m.size for m in regular) == 314896, 'tar inventory')
        for name in ('EffectiveSubspace', 'VojtaConjecture'):
            blob = tf.extractfile('statements_only/' + name + '.lean').read()
            need(blob == (repo / 'statements_only/statements_only' / (name + '.lean')).read_bytes(), 'tar member equals checkout copy ' + name)
            texts[name] = blob.decode().splitlines()
        names = sorted(Path(m.name).stem for m in regular)
    check_tokens(texts, TOKENS)
    if test:
        bad = [(n, l, t.replace('4 ^ r', '4 ^ (r + 1)')) if l == 68 else (n, l, t) for n, l, t in TOKENS]
        rejects('custody: altered printed normal height', check_tokens, texts, bad)
        bad = [(n, l + 1, t) if (n, l) == ('VojtaConjecture', 341) else (n, l, t) for n, l, t in TOKENS]
        rejects('custody: shifted Vojta exceptional-set line', check_tokens, texts, bad)
    log('custody: %d digests, tar 41 members / 314896 bytes, %d literal tokens' % (len(DIGESTS), len(TOKENS)))
    return names


# ----------------------------------------------------------------------------------------
# Horn register
# ----------------------------------------------------------------------------------------

BMY = 'BogomolovMiyaokaYau'
SUB = 'EffectiveSubspace'
VOJ = 'VojtaConjecture'
HASHES = {
    'free': ('c00987fac5cfc7fc0154fe5b8d0c4bd341eec90ca1c0624fcae9a607d4f0369a', 48, 21),
    'free+bmy': ('1b5ecf2100d5a27236648bf3a2eea4d71b80c70c28edf66d1849ee3a451decd4', 51, 21),
    'free+sub': ('9850649e96cd6e2f0292a5a5aeb6a090fafc074c5eedaf900ab9e9d1f0149e45', 49, 20),
    'free+bmy+sub': ('f3f19fbc0377d8543be69fa2567aa4a7cf951f60cbee7accc2fe8265603d0fca', 52, 20),
    'printed': ('09ef11b98b78fa5db327fb3d62a9d683a33385fc5baa41160a36551301747d46', 17, 28),
}


def frozen_rules(repo):
    src = (repo / R37).read_bytes()
    need(hashlib.sha256(src).hexdigest() == DIGESTS[R37], 'rule source digest')
    text = {}
    for node in ast.parse(src).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            if node.targets[0].id in ('ROWS', 'COMMON', 'FREE', 'PRINT'):
                text[node.targets[0].id] = ast.literal_eval(node.value)
    need(set(text) == {'ROWS', 'COMMON', 'FREE', 'PRINT'}, 'four rule strings')
    return text


def parse_rules(block):
    out = []
    for line in block.splitlines():
        words = line.split()
        out.append((frozenset(words[:-1]), words[-1]))
    return out


def rule_digest(rules):
    canon = sorted([sorted(p), c] for p, c in set(rules))
    return hashlib.sha256(json.dumps(canon, separators=(',', ':')).encode()).hexdigest()


def closure(seed, rules):
    # counter-based forward chaining (linear in total premise size)
    need_count = [len(p) for p, _ in rules]
    watch = defaultdict(list)
    for i, (p, _) in enumerate(rules):
        for x in p:
            watch[x].append(i)
    known = set(seed)
    stack = list(known)
    while stack:
        x = stack.pop()
        for i in watch[x]:
            need_count[i] -= 1
            if need_count[i] == 0:
                c = rules[i][1]
                if c not in known:
                    known.add(c)
                    stack.append(c)
    return known


def min_generators(nodes, rules, kmax=3):
    nodes = set(nodes)
    forced = sorted(v for v in nodes if v not in closure(nodes - {v}, rules))
    rest = sorted(nodes - set(forced))
    for k in range(kmax + 1):
        sols = [X for X in itertools.combinations(rest, k) if closure(set(forced) | set(X), rules) == nodes]
        if sols:
            return forced, k, sols
    raise Fail('no generating set within kmax')


def horn_scenarios(text):
    common, free, printed = parse_rules(text['COMMON']), parse_rules(text['FREE']), parse_rules(text['PRINT'])
    bmy3 = [(frozenset({BMY}), h) for h in ('AbcInequalityRationals', 'SzpiroConjecture', 'SzpiroConjectureSharp')]
    sub = [(frozenset({VOJ}), SUB)]
    return {'free': common + free, 'free+bmy': common + free + bmy3, 'free+sub': common + free + sub,
            'free+bmy+sub': common + free + bmy3 + sub, 'printed': common + printed}


def check_horn(nodes, rows, scen, expect=HASHES):
    reps = {n for n, (_, m) in rows.items() if m == 'B'}
    preps = {n for n, (_, m) in rows.items() if m in 'BP'}
    out = {}
    for key, rules in scen.items():
        h, size, minimum = expect[key]
        need(len(set(rules)) == size and rule_digest(rules) == h, 'rule digest ' + key)
        need(all(p <= nodes and c in nodes for p, c in rules), 'labels ' + key)
        forced, k, sols = min_generators(nodes, rules)
        need(len(forced) + k == minimum, f'minimum {key}: {len(forced)}+{k}')
        if key.startswith('free'):
            want = reps - ({SUB} if key.endswith('sub') else set())
            need(set(forced) == want and k == 0, 'forced set ' + key)
        else:
            need(set(forced) == preps - {'EffectiveMordell'} and k == 1 and
                 sorted(s[0] for s in sols) == ['EffectiveMordell', 'MordellPlaneCurves'], 'printed pair block')
        out[key] = (len(set(rules)), len(forced), k)
    return out


def stage_horn(repo, names, test):
    text = frozen_rules(repo)
    rows = {n: (int(i), m) for n, i, m in map(str.split, text['ROWS'].splitlines())}
    nodes = set(rows)
    need(sorted(nodes) == names and len(nodes) == 41, 'rule vertices are the 41 archive files')
    scen = horn_scenarios(text)
    res = check_horn(nodes, rows, scen)
    # control: the B4 arrow entered as a *printed* edge would wrongly lower K_exact to 27
    ctl = scen['printed'] + [(frozenset({VOJ}), SUB)]
    forced, k, _ = min_generators(nodes, ctl)
    need(len(forced) + k == 27, 'printed control')
    if test:
        bad = dict(scen)
        bad['free+sub'] = scen['free']
        rejects('horn: drop the proposed free edge', check_horn, nodes, rows, {'free+sub': bad['free+sub']},
                {'free+sub': (rule_digest(scen['free']), 48, 20)})
        rejects('horn: proposed edge counted as printed', check_horn, nodes, rows, {'printed': ctl},
                {'printed': (rule_digest(ctl), 18, 28)})
        e = dict(HASHES)
        e['free'] = (HASHES['free'][0][:-1] + '0', 48, 21)
        rejects('horn: one digest digit', check_horn, nodes, rows, {'free': scen['free']}, e)
    log('horn: (gates, forced, extra) =', res, '| printed+Vojta=>Sub control minimum 27')
    return res


# ----------------------------------------------------------------------------------------
# Exact rational linear algebra
# ----------------------------------------------------------------------------------------

def rref(rows, n):
    M = [list(map(Fr, r)) for r in rows]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    return M[:r], piv


def nullspace(rows, n):
    if not rows:
        return [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
    R, piv = rref(rows, n)
    out = []
    for f in (c for c in range(n) if c not in piv):
        v = [Fr(0)] * n
        v[f] = Fr(1)
        for i, c in enumerate(piv):
            v[c] = -R[i][f]
        out.append(v)
    return out


def canon(vectors, n):
    if not vectors:
        return ()
    R, _ = rref(vectors, n)
    return tuple(tuple(r) for r in R)


def meet(A, B, n):
    return canon(nullspace(nullspace(list(A), n) + nullspace(list(B), n), n), n) if A and B else ()


def join(A, B, n):
    return canon(list(A) + list(B), n)


def det(M):
    M = [list(map(Fr, r)) for r in M]
    n = len(M)
    d = Fr(1)
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            if M[i][c] != 0:
                f = M[i][c] / M[c][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return d


def matinv(M):
    n = len(M)
    A = [list(map(Fr, r)) + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    R, piv = rref(A, 2 * n)
    need(piv[:n] == list(range(n)), 'singular matrix')
    return [r[n:] for r in R]


def solve_exact(A, b):
    """Solve A x = b exactly (A: m x n Fractions). Returns one solution or None."""
    m, n = len(A), len(A[0]) if A else 0
    R, piv = rref([list(A[i]) + [b[i]] for i in range(m)], n + 1)
    if n in piv:
        return None
    x = [Fr(0)] * n
    for i, c in enumerate(piv):
        x[c] = R[i][n]
    return x


# ----------------------------------------------------------------------------------------
# B4.1: linear isolation lemma (7) and budget (8)
# ----------------------------------------------------------------------------------------

def plucker(vs, r):
    k = len(vs)
    return [det([[vs[j][i] for j in range(k)] for i in I]) for I in itertools.combinations(range(r), k)]


def section(r, k, Us, a):
    """Basis of W = cap_U F_U^{a_U} Lambda^k V, U given by canonical bases."""
    E = [[int(i == j) for j in range(r)] for i in range(r)]
    N = comb(r, k)
    anns = []
    for U, aU in zip(Us, a):
        if aU == 0:
            continue
        gens = []
        for I in itertools.combinations(range(len(U)), aU):
            for J in itertools.combinations(range(r), k - aU):
                gens.append(plucker([list(U[i]) for i in I] + [E[j] for j in J], r))
        anns += nullspace(gens, N)
    return nullspace(anns, N) if anns else nullspace([], N)


def dens(B, Us, ws, r):
    return Fr(sum(w * len(meet(B, U, r)) for U, w in zip(Us, ws)), len(B))


def scale_block(bases, ws, n, iters=6000, tol=1e-11):
    import numpy as np
    As = [np.array([[float(x) for x in v] for v in b]).T for b in bases if b]
    wl = [w for b, w in zip(bases, ws) if b]
    c = sum(w * A.shape[1] for A, w in zip(As, wl)) / n
    g = np.eye(n)
    ev = None
    for _ in range(iters):
        S = np.zeros((n, n))
        for A, w in zip(As, wl):
            Q, _ = np.linalg.qr(g @ A)
            S += w * (Q @ Q.T)
        if not np.isfinite(S).all():
            return None
        ev, Ue = np.linalg.eigh(S)
        if ev.min() <= 1e-14:
            return None
        if np.abs(ev / c - 1).max() < tol:
            break
        g = (Ue @ np.diag((ev / c) ** -0.5) @ Ue.T) @ g
        dg = abs(np.linalg.det(g))
        if not np.isfinite(dg) or dg <= 1e-300:
            return None
        g /= dg ** (1.0 / n)
    G = g.T @ g
    if not np.isfinite(G).all():
        return None
    G /= np.abs(G).max()        # projections do not depend on the scale of the metric
    return [[Fr(float(G[i][j])).limit_denominator(10 ** 12) for j in range(n)] for i in range(n)]


def metric_margin(G, bases, ws, level):
    """Exact test that level*G - sum_U w_U G P_U^G is positive definite (bases as column lists)."""
    n = len(G)
    S = [[level * G[i][j] for j in range(n)] for i in range(n)]
    for A, w in zip(bases, ws):
        if not A:
            continue
        m = len(A)
        GA = [[sum(G[i][l] * A[c][l] for l in range(n)) for c in range(m)] for i in range(n)]
        AtGA = [[sum(A[c1][l] * GA[l][c2] for l in range(n)) for c2 in range(m)] for c1 in range(m)]
        if det(AtGA) <= 0:
            return False
        inv = matinv(AtGA)
        for i in range(n):
            for j in range(n):
                S[i][j] -= w * sum(GA[i][x] * inv[x][y] * GA[j][y] for x in range(m) for y in range(m))
    return all(det([row[:q] for row in S[:q]]) > 0 for q in range(1, n + 1))


def coords(P_inv, v):
    return [sum(P_inv[i][j] * v[j] for j in range(len(v))) for i in range(len(v))]


def isolation_instance(r, Us, ws):
    """Return None if uncertifiable, else (k, dimW) after exact certificates."""
    n = r
    V = canon([[int(i == j) for j in range(n)] for i in range(n)], n)
    cands = {V}
    for U in Us:
        cands.add(U)
    for U1, U2 in itertools.combinations(Us, 2):
        for X in (meet(U1, U2, n), join(U1, U2, n)):
            if X:
                cands.add(X)
    for U1, U2, U3 in itertools.combinations(Us, 3):
        X = join(join(U1, U2, n), U3, n)
        cands.add(X)
    d = {B: dens(B, Us, ws, n) for B in cands}
    mu = max(d.values())
    M = ()
    for B, v in d.items():
        if v == mu:
            M = join(M, B, n) if M else B
    need(dens(M, Us, ws, n) == mu, 'maximizers closed under sum')
    k = len(M)
    if k == n:
        return None
    # basis adapted to M plus a coordinate complement
    _, piv = rref([list(x) for x in M], n)
    comp = [[Fr(int(i == j)) for i in range(n)] for j in range(n) if j not in piv]
    P = [list(x) for x in M] + comp          # rows = basis vectors
    Pinv_T = matinv([[P[j][i] for j in range(n)] for i in range(n)])  # inverse of column matrix
    newU = [[coords(Pinv_T, list(u)) for u in U] for U in Us]
    # M block: U cap M in M-coordinates; Q block: projections to the last n-k coordinates
    Mbl = []
    Qbl = []
    for U, NU in zip(Us, newU):
        UM = meet(U, M, n)
        Mbl.append([coords(Pinv_T, list(u))[:k] for u in UM])
        Qbl.append([list(x) for x in canon([v[k:] for v in NU], n - k)])
    nu = Fr(sum(w * len(b) for b, w in zip(Qbl, ws)), n - k)
    if nu >= mu:
        return None
    GM = scale_block(Mbl, ws, k)
    GQ = scale_block(Qbl, ws, n - k)
    if GM is None or GQ is None:
        return None
    eta = Fr(1, 2 * n * n)
    t = Fr(1, 10 ** 12)
    G = [[(t * GM[i][j] if i < k and j < k else (GQ[i - k][j - k] if i >= k and j >= k else Fr(0)))
          for j in range(n)] for i in range(n)]
    if not metric_margin(G, newU, ws, mu + eta):
        return None
    if not metric_margin(GQ, Qbl, ws, min(nu + eta, (mu + nu) / 2)):
        return None
    a = [len(meet(U, M, n)) for U in Us]
    W = section(n, k, Us, a)
    pk = plucker([list(x) for x in M], n)
    inW = solve_exact([[W[j][i] for j in range(len(W))] for i in range(len(pk))], pk) is not None if W else False
    return k, len(W), inW, a, mu, nu


def rand_vec(rng, n, lo=-3, hi=3):
    while True:
        v = [rng.randint(lo, hi) for _ in range(n)]
        if any(v):
            return v


def random_arrangement(rng, r):
    k = rng.randint(1, r - 1)
    while True:
        Mb = [rand_vec(rng, r) for _ in range(k)]
        if len(canon(Mb, r)) == k:
            break

    def comb_in_M():
        while True:
            cs = [rng.randint(-2, 2) for _ in range(k)]
            v = [sum(c * m[i] for c, m in zip(cs, Mb)) for i in range(r)]
            if any(v):
                return v
    raw = []
    for _ in range(k + 1 + rng.randint(0, 1)):
        raw.append(([comb_in_M()], rng.choice([2, 3])))
    for _ in range(rng.randint(1, 3)):
        raw.append(([comb_in_M(), rand_vec(rng, r)], 1))
    for _ in range(r - k + 1 + rng.randint(0, 2)):
        dim = rng.choice([1, 1, 2])
        raw.append(([rand_vec(rng, r) for _ in range(dim)], 1))
    Us = [canon(v, r) for v, _ in raw]
    ws = [w for _, w in raw]
    return Us, ws


def isolation_worker(args):
    r, seed = args
    rng = random.Random(seed)
    Us, ws = random_arrangement(rng, r)
    res = isolation_instance(r, Us, ws)
    return r, seed, res


def check_budget8(rmax=80, base=4):
    for r in range(2, rmax + 1):
        rhs = base ** r * (r + 1) ** 2
        for k in range(1, r):
            s = comb(r, k) - 1
            need(s * (r - 1) <= rhs, f'(8) slope r={r}')
            inter = s * math.lgamma(r) + math.lgamma(s + 1)
            need(inter <= rhs * (1 - 1e-9), f'(8) intercept r={r} k={k}')
            need(s <= 2 ** r and math.lgamma(s + 1) <= r * s + 1e-9 and math.lgamma(r) <= r * r, f'(8) shortcuts r={r}')
    need(comb(6, 3) - 1 == 19 and comb(6, 2) - 1 == 14, 'rank-six equation counts')


def stage_isolation(test, jobs):
    check_budget8()
    tasks = [(r, 1000 * r + s) for r in (3, 4, 5, 6) for s in range(40)]
    with ProcessPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(isolation_worker, tasks))
    cert = defaultdict(int)
    tried = defaultdict(int)
    ks = defaultdict(set)
    for r, seed, res in results:
        tried[r] += 1
        if res is None:
            continue
        k, dimW, inW, a, mu, nu = res
        need(dimW == 1 and inW, f'(7) fails r={r} seed={seed}: dim W={dimW}')
        cert[r] += 1
        ks[r].add(k)
    need(all(cert[r] >= 8 for r in (3, 4, 5, 6)), 'too few certified arrangements: %s' % dict(cert))
    if test:
        # mutated incidence vector: raising one a_U must empty the section (M no longer qualifies)
        for r, seed, res in results:
            if res is not None and res[0] >= 1:
                rng = random.Random(seed)
                Us, ws = random_arrangement(rng, r)
                k, _, _, a, _, _ = res
                i = next((i for i, x in enumerate(a) if x < min(k, len(Us[i]))), None)
                if i is None:
                    continue
                b = list(a)
                b[i] += 1
                W = section(r, k, Us, b)

                def chk(W=W):
                    need(len(W) == 1, 'mutated section dimension %d' % len(W))
                rejects('isolation: one incidence count raised', chk)
                break
        # (8) still holds with 2^r in place of 4^r (the printed constant is loose); dropping the
        # exponential factor altogether must fail already at rank six
        check_budget8(80, 2)
        rejects('budget (8): exponential factor dropped', check_budget8, 12, 1)
    log('isolation (7): certified/tried', {r: (cert[r], tried[r]) for r in sorted(tried)},
        'dims k', {r: sorted(ks[r]) for r in sorted(ks)}, '| (8) through r=80')
    return dict(cert)


# ----------------------------------------------------------------------------------------
# BMY ledger (B2) and fixed curves (B3), Prym counts (B1)
# ----------------------------------------------------------------------------------------

def bmy_bruteforce(mmax=48, bridge_cost=4):
    parts = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    minalpha = {}
    nbridge = defaultdict(set)
    count = 0
    for m in range(3, mmax + 1):
        for a in range(1, m):
            for b in range(a, m):
                for c in range(b, m):
                    d = (-(a + b + c)) % m
                    if d == 0 or d < c or gcd(gcd(a, b), gcd(c, m)) != 1:
                        continue
                    res = (a, b, c, d)
                    e = [m // gcd(m, x) for x in res]
                    u = [Fr(1, 2) - Fr(1, x) for x in e]
                    T = sum(u)
                    L = m * T
                    if L < 2:
                        continue  # genus >= 2 exactly when 2g-2 = L >= 2
                    K = L - m * sum(x * x for x in u)
                    need(K == m * (1 - sum(Fr(1, x * x) for x in e)), 'K_* identity')
                    r = sum(1 for x in e if x == 2)
                    cs = []
                    for (i, l), (p, q) in parts:
                        br = (e[i] == 2 and e[l] == 2) or (e[p] == 2 and e[q] == 2)
                        cs.append(bridge_cost if br else 1)
                    nbridge[r].add(sum(1 for x in cs if x != 1))
                    alphas = [x * T / 12 for x in cs]
                    D = 1 - K / L - sum(alphas)
                    need(D == sum(x * x for x in u) / T - T * sum(cs) / 12, 'Delta_* identity')
                    need(D >= 0, f'Delta_* < 0 at m={m} {res}')
                    need(min(alphas) >= Fr(1, 36), 'alpha_j >= 1/36')
                    minalpha[r] = min(minalpha.get(r, Fr(1)), min(alphas))
                    count += 1
    # r = 3 cannot occur: three residues m/2 force the fourth to be m/2 (then g = 1), so the
    # report's r = 3 entries (3 bridges, bound 1/18) are vacuous; r = 0, 1, 2 are checked here
    need(set(minalpha) == {0, 1, 2}, 'involution counts r in {0,1,2} only')
    for r, lb in zip(range(3), (Fr(1, 18), Fr(1, 24), Fr(1, 36))):
        need(minalpha[r] >= lb, f'min alpha bound r={r}')
    need({r: sorted(v) for r, v in nbridge.items()} == {0: [0], 1: [0], 2: [1]}, 'bridge counts by r')
    return count, {r: str(v) for r, v in minalpha.items()}


def check_slopes(common_num=12, extra_fee=1):
    for d0 in sorted({2 ** a * 3 ** b for a in range(21) for b in range(14) if 2 ** a * 3 ** b <= 10 ** 6}):
        s = 3
        need(Fr(36 * d0, 36 * d0 - s) == Fr(common_num * d0, common_num * d0 - 1), 'common slope')
        rad = (1 - Fr(s, 108 * d0)) / (1 - Fr(s, 36 * d0))
        need(rad == Fr(36 * d0 - 1, 36 * d0 - 3), 'radical slope')
    need(Fr(24, 23) == Fr(12 * 2, 12 * 2 - 1) and Fr(71, 69) == Fr(36 * 2 - 1, 36 * 2 - 3), 'd0=2 slopes')
    need((Fr(1, 1) / Fr(11, 12), Fr(35, 33)) == (Fr(12, 11), (1 - Fr(3, 108)) / (1 - Fr(3, 36))), 'd0=1 slopes')
    need(Fr(72, 68) == Fr(18, 17) and (1 - Fr(4, 216)) / (1 - Fr(4, 72)) == Fr(53, 51), 'd0=2 s=4 slopes')
    val = (24 * Fr(5, 6) - ((24 - Fr(24, 6)) - 3 * Fr(35, 36) + extra_fee)) / 2
    need(val == Fr(23, 24), 'normalized 23/24')
    for D in (10 ** 3, 10 ** 6):
        need(abs((Fr(1, 12 * D - 1)) / Fr(1, 12 * D) - 1) < Fr(1, D) and abs(Fr(2, 36 * D - 3) / Fr(1, 18 * D) - 1) < Fr(1, D), 'asymptotic losses')


def stage_bmy(test):
    import sympy as sp
    count, mins = bmy_bruteforce()
    G, e, k, b, m, T, c = sp.symbols('G e k b m T c', positive=True)
    L = 2 * G
    s = b / (e * k)
    alpha = G ** 2 / (3 * b * L)
    p1 = 1 - 1 / e + 3 * s / (L * e)
    need(sp.simplify(p1 - (1 - alpha * k) - (G * e * k - 3 * b) ** 2 / (3 * b * L * e ** 2 * k)) == 0, 'gap identity')
    p2 = 1 - 1 / e + (L - G ** 2 / (3 * s)) / (L * e)
    need(sp.simplify(p2 - (1 - alpha * k)) == 0, 'second branch')
    need(sp.simplify(alpha.subs({G: m * T / 2, b: m / c}) - c * T / 12) == 0, 'alpha = cT/12')
    check_slopes()
    x, v, w, r, z, sv = sp.symbols('x v w r z s')
    f = x ** 2 * (3 - 2 * x)
    need(sp.expand(1 - f - (1 - x) ** 2 * (1 + 2 * x)) == 0, '1-f factorization')
    need(sp.factor_list(f)[1] == [(x, 2), (3 - 2 * x, 1)] or sp.roots(f, x) == {0: 2, sp.Rational(3, 2): 1}, 'zeros of f')
    need(sp.roots(1 - f, x) == {1: 2, sp.Rational(-1, 2): 1}, 'ones of f')
    branch_x = {0, 1, sp.Rational(-1, 2)}
    # passports of f o x where x is the double cover branched at 0,1,-1/2,oo
    def passport(rts):
        out = []
        for root, mult in rts.items():
            out += [2 * mult] if root in branch_x else [mult, mult]
        return sorted(out, reverse=True)
    need(passport(sp.roots(f, x)) == [4, 1, 1] and passport(sp.roots(1 - f, x)) == [4, 2], 'passports 0,1')
    need(sum(t - 1 for t in [4, 1, 1, 4, 2, 6]) == 2 * 6 + 2 * 1 - 2, 'no other branching (Riemann-Hurwitz)')
    need(sp.Rational(3, 2) * sp.Rational(1, 2) * 4 == 3, 'origin (3/2, sqrt3) on Y')
    # double and triple building blocks
    A = -(r - 1) ** 2 / (4 * r)
    need(sp.simplify(1 - A - (r + 1) ** 2 / (4 * r)) == 0, 'A and 1-A')
    need(sp.simplify(1 - ((r - sp.I) / (r + sp.I)) ** 4 - 8 * sp.I * r * (r ** 2 - 1) / (r + sp.I) ** 4) == 0, 'B(r)')
    need(sp.expand((w ** 4 - 1) - (w - 1) * (w + 1) * (w ** 2 + 1)) == 0, 'triple base')
    need(3 * (-2) + 3 * 2 == 0, 'triple genus one')
    # over B=0: w^4=1; w=1 is unramified in the cyclic triple cover (three sheets, simple zeros),
    # w=-1,+-i are totally ramified (index 3); over 1 and oo: w=0, w=oo unramified, w^4 contact 4
    branch_w = set(sp.roots(w ** 3 + w ** 2 + w + 1, w))
    pas0 = []
    for wr in sp.roots(w ** 4 - 1, w):
        pas0 += [3] if wr in branch_w else [1, 1, 1]
    need(sorted(pas0, reverse=True) == [3, 3, 3, 1, 1, 1] and 0 not in branch_w and 3 * 4 * 3 == 36, 'triple passports and degree 36')
    if test:
        rejects('bmy: extra left different not paid', check_slopes, 12, 0)
        rejects('bmy: common slope numerator 11', check_slopes, 11, 1)
        rejects('bmy: bridge cost erased (c_j=1/4)', bmy_bruteforce, 12, Fr(1, 4))
    log('bmy: %d packets m<=48 with Delta_*>=0, alpha>=1/36; min alpha by r' % count, mins,
        '| slopes 24/23, 71/69 and 12d/(12d-1), (36d-1)/(36d-3) for all 2^a3^b<=1e6')
    return count


def psl_group(N, gens):
    def mul(A, B):
        return ((A[0] * B[0] + A[1] * B[2]) % N, (A[0] * B[1] + A[1] * B[3]) % N,
                (A[2] * B[0] + A[3] * B[2]) % N, (A[2] * B[1] + A[3] * B[3]) % N)

    def norm(A):
        B = tuple((-x) % N for x in A)
        return min(A, B)
    I = norm((1, 0, 0, 1))
    seen = {I}
    frontier = [I]
    while frontier:
        nxt = []
        for X in frontier:
            for g in gens:
                Y = norm(mul(X, g))
                if Y not in seen:
                    seen.add(Y)
                    nxt.append(Y)
        frontier = nxt
    return seen, mul, norm


def check_groups(gen_power=2):
    N = 8
    T = (1, gen_power, 0, 1)
    S = (0, N - 1, 1, 0)
    Sinv = (0, 1, N - 1, 0)
    H, mul, norm = psl_group(N, [T, mul_(S, mul_(T, Sinv, N), N)])
    need(len(H) == 32, 'order 32')
    a, b = norm(T), norm(mul(S, mul(T, Sinv)))

    def inv(A):
        return norm((A[3], (-A[1]) % N, (-A[2]) % N, A[0]))
    comm = norm(mul(mul(a, b), mul(inv(a), inv(b))))
    need(comm == norm((5, 0, 0, 5)), 'commutator 5I')
    # derived subgroup and abelianization
    D, _, _ = psl_group(N, [comm])
    need(len(D) == 2, 'derived subgroup of order two')
    der = set()
    for x in H:
        for y in H:
            der.add(norm(mul(mul(x, y), mul(inv(x), inv(y)))))
    need(der == D, 'derived subgroup generated by the commutator')

    def order_mod_D(x):
        y, o = x, 1
        while y not in D:
            y, o = norm(mul(y, x)), o + 1
        return o
    need(order_mod_D(a) == 4 and order_mod_D(b) == 4 and max(order_mod_D(x) for x in H) == 4, 'C4 x C4')
    # level six and twelve
    G6, _, _ = psl_group(6, [(1, 1, 0, 1), (0, 5, 1, 0)])
    need(len(G6) == 72, 'PSL2(Z/6) order 72')
    G12, m12, n12 = psl_group(12, [(1, 1, 0, 1), (0, 11, 1, 0)])
    need(len(G12) == 576, 'PSL2(Z/12) order 576')
    ker = [x for x in G12 if all((x[i] - (1, 0, 0, 1)[i]) % 6 == 0 for i in range(4)) or
           all((x[i] + (1, 0, 0, 1)[i]) % 6 == 0 for i in range(4))]
    need(len(ker) == 8, 'kernel of order 8')
    need(all(n12(m12(x, x)) == n12((1, 0, 0, 1)) for x in ker), 'elementary abelian')
    mus = 72
    need(1 + Fr(mus, 12) - Fr(mus // 6, 2) == 1, 'genus of X(6)')
    # cusp inertia directions: gamma T^6 gamma^{-1} = I + 6 A with A = col(a,c) row(-c,a) mod 2
    dirs = set()
    for (aa, cc) in ((1, 0), (0, 1), (1, 1)):
        Am = ((-aa * cc) % 2, (aa * aa) % 2, (-cc * cc) % 2, (aa * cc) % 2)
        dirs.add(Am)
    need(dirs == {(0, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 1)}, 'inertia directions')
    rows = [list(x) for x in dirs]
    # independence over F2
    span = {(0, 0, 0, 0)}
    for v in rows:
        span |= {tuple((s[i] + v[i]) % 2 for i in range(4)) for s in span}
    need(len(span) == 8, 'three independent inertia directions')
    need(32 // 16 == 2 and 576 // 72 == 8, 'covering degrees X(8)->F4 and X(12)->X(6)')


def mul_(A, B, N):
    return ((A[0] * B[0] + A[1] * B[2]) % N, (A[0] * B[1] + A[1] * B[3]) % N,
            (A[2] * B[0] + A[3] * B[2]) % N, (A[2] * B[1] + A[3] * B[3]) % N)


def two_squares(p):
    for a in range(1, math.isqrt(p) + 1):
        b2 = p - a * a
        b = math.isqrt(b2)
        if b * b == b2:
            return a, b


def check_counts(scale=1):
    for p in range(13, 400):
        if p % 12 not in (1, 5, 11) or any(p % q == 0 for q in range(2, math.isqrt(p) + 1)):
            continue
        fourth = defaultdict(int)
        sq = defaultdict(int)
        for W in range(p):
            fourth[pow(W, 4, p)] += 1
            sq[W * W % p] += 1
        nC = 1 + sum(fourth[(X ** 3 + 1) % p] for X in range(p))
        nE = 1 + sum(sq[(X ** 3 + 1) % p] for X in range(p))
        aC, aE = p + 1 - nC, p + 1 - nE
        if p % 3 == 2:
            need(aC == 0, 'supersingular count')
            continue
        a, b = two_squares(p)
        traces = {2 * a, -2 * a, 2 * b, -2 * b}
        need(scale * (aC - aE) in {t1 + t2 for t1 in traces for t2 in traces}, f'J(D8) decomposition at p={p}')


def stage_fixed(test):
    import sympy as sp
    X, W, Z, s, z, u, v = sp.symbols('X W Z s z u v')
    s3 = sp.sqrt(3)
    need(sp.expand((2 - X) ** 3 + (X + 1) ** 3 - 9 * (X ** 2 - X + 1)) == 0, 'cubic identity')
    Xp, Wp = (2 - X) / (X + 1), s3 * W / (X + 1)
    curve = lambda a, b: b ** 4 - a ** 3 - 1

    def on_curve(expr):
        num = sp.numer(sp.together(sp.expand(expr)))
        return sp.expand(sp.rem(sp.expand(num), W ** 4 - X ** 3 - 1, W)) == 0
    need(on_curve(curve(Xp, Wp)), 'tau preserves D8')
    need(sp.simplify(((2 - Xp) / (Xp + 1)) - X) == 0 and sp.simplify(s3 * Wp / (Xp + 1) - W) == 0, 'tau involution')
    # fixed points of tau and sigma*tau
    for sign in (1, -1):
        sols = sp.solve([X * (X + 1) - (2 - X), ], [X], dict=True)
        cnt = 0
        for so in sols:
            x0 = so[X]
            if sp.simplify(x0 + 1 - sign * s3) == 0:
                cnt += 4  # W free with W^4 = x0^3+1 != 0
                need(sp.simplify(x0 ** 3 + 1) != 0, 'nonbranch fixed abscissa')
        need(cnt == 4, 'four fixed points')
    need(2 * 3 - 2 == 2 * (2 * 1 - 2) + 4, 'quotient genus one (Riemann-Hurwitz)')
    U = W / (X + 1 + s3)
    Vv = (X + 1 - s3) / (X + 1 + s3)
    lhs = 16 * s3 * U ** 4
    rhs = (1 - Vv ** 2) * ((2 - s3) + (2 + s3) * Vv ** 2)
    need(on_curve(lhs - rhs), '16 s u^4 identity')
    need(not on_curve(lhs - (1 - Vv ** 2) * ((2 + s3) + (2 - s3) * Vv ** 2)), 'reversed quadratic is a different curve')
    need(sp.simplify(Wp / (Xp + 1 + s3) - U) == 0, 'tau fixes u')
    need(sp.simplify((Xp + 1 - s3) / (Xp + 1 + s3) + Vv) == 0, 'tau negates v')
    xi = (1 + sp.sqrt(-3)) / 2
    Xz = (1 + xi) * z - 1
    need(sp.expand(sp.simplify(Xz ** 3 + 1 - (1 + xi) ** 3 * z * (z - 1) * (z - (1 - xi)))) == 0, 'X^3+1 factorization')
    Fq = X ** 3 * Z + Z ** 4 - W ** 4
    gb = sp.groebner([sp.diff(Fq, t) for t in (X, W, Z)] + [Fq], X, W, Z, order='grevlex')
    need(gb.contains(X ** 5) and gb.contains(W ** 3) and gb.contains(Z ** 4), 'D8 smooth (singular ideal is irrelevant)')
    check_counts()
    check_groups()
    # Prym bookkeeping
    labels = set()
    for size in (2, 4, 6):
        for S in itertools.combinations(range(8), size):
            Sc = tuple(sorted(set(range(8)) - set(S)))
            labels.add(frozenset({S, Sc}))
    need(len(labels) == 63 == 2 ** 6 - 1 and sum(1 for x in labels if min(map(len, x)) == 2) == 28
         and sum(1 for x in labels if min(map(len, x)) == 4) == 35, '63 = 28 + 35')
    # Recillas: S4 acting on pairs, partitions and (pair, member) incidences
    letters = range(4)
    pairs = [frozenset(p) for p in itertools.combinations(letters, 2)]
    partitions = {frozenset({p, frozenset(letters) - p}) for p in pairs}
    inc = [(p, x) for p in pairs for x in p]
    tr = {0: 1, 1: 0, 2: 2, 3: 3}

    def cycles(objs, act):
        seen, cyc = set(), []
        for o in objs:
            if o in seen:
                continue
            n_, y = 0, o
            while y not in seen:
                seen.add(y)
                y = act(y)
                n_ += 1
            cyc.append(n_)
        return sorted(cyc)
    cp = cycles(pairs, lambda p: frozenset(tr[i] for i in p))
    cq = cycles(list(partitions), lambda q: frozenset(frozenset(tr[i] for i in p) for p in q))
    ci = cycles(inc, lambda e: (frozenset(tr[i] for i in e[0]), tr[e[1]]))
    need(cp == [1, 1, 2, 2] and cq == [1, 2], 'cycle types 1^2 2^2 and 1 2')
    R = 4 * (-2) * -1 + (2 * 2 - 2)  # branch values of the simply branched tetragonal pencil
    need(R == 10, 'ten branch values')
    g5 = (6 * (-2) + 10 * sum(c - 1 for c in cp)) // 2 + 1
    g3 = (3 * (-2) + 10 * sum(c - 1 for c in cq)) // 2 + 1
    two = 12 * (-2) + 10 * sum(c - 1 for c in ci)
    need((g5, g3, two) == (5, 3, 26) and two == 2 * 8 + 10, 'Recillas genera and 2g-2 = 26')
    need(two != 4 * (2 * g3 - 2), 'incidence curve not etale over the trigonal curve')
    if test:
        rejects('fixed: J(D8) traces with doubled E0 term', check_counts, 2)
        rejects('fixed: T instead of T^2 in the level-8 generators', check_groups, 1)
    log('fixed: D8 tau/16su^4/factorization identities, smoothness, counts p<400, groups 32/72/576/8, Prym 63 and Recillas 26')


# ----------------------------------------------------------------------------------------
# B5 Lang-Silverman degree-16 packets
# ----------------------------------------------------------------------------------------

LANG_GP = r'''
pk(p, prove)={my(qs=vector(p-1,i,nextprime(2^(p^2+i)+1)),R,A,Q,D,ok=1);
 for(i=1,p-1, if(qs[i]>=2^(p^2+i+1), ok=0); if(prove && !isprime(qs[i]), ok=0));
 R=prod(i=1,p-1,qs[i]); A=R^p; Q=nextprime(A+1); if(Q>=2*A, ok=0);
 if(prove, if(!isprime(Q), ok=0), if(!ispseudoprime(Q), ok=0));
 D=(2*A-Q)^2-4*A^2; if(D!=Q*(Q-4*A) || D>=0 || valuation(D,Q)!=1, ok=0);
 for(i=1,p-1, if(kronecker(D,qs[i])!=1 || (Q % qs[i])==0, ok=0));
 [ok, qs, #binary(Q), #binary(A)]}
'''


def lang_bernoulli(p, qs, mutate_l=None):
    import mpmath as mp
    mp.mp.dps = 60
    w = [mp.log(q) for q in qs]
    tot = mp.fsum(w)
    w = [x / tot for x in w]
    need(max(abs(x * (p - 1) - 1) for x in w) < mp.mpf(1) / p, 'relative weight deviation < 1/p')
    B2 = lambda t: t * t - t + mp.mpf(1) / 6
    for l in range(1, p):
        ll = mutate_l if mutate_l is not None else l
        S = mp.fsum(wi * B2(mp.mpf((ll * i) % p) / p) for wi, i in zip(w, range(1, p))) / 2
        need(S < -mp.mpf(10) ** -40, f'Bernoulli sum negative p={p} l={l}')
    mean = sum(Fr((i * i) - i * p, p * p) + Fr(1, 6) for i in range(1, p)) / (p - 1)
    need(mean == Fr(-1, 6 * p), 'unweighted mean -1/(6p)')
    logR = mp.fsum(mp.log(q) for q in qs)
    H = p * logR
    need(H / 12 > 1, 'H/12 > 1')
    for m in range(2, 2000):
        need(H / 12 + logR / 2 + mp.log(m) < m * m * H / 12, 'intersection chain (14)')
    return float(H)


def stage_lang(test, jobs):
    import sympy as sp
    t, a = sp.symbols('t a')
    a1, a2, a3, a4, a6 = 1, 0, 0, 0, t
    b2, b4, b6 = a1 ** 2 + 4 * a2, a1 * a3 + 2 * a4, a3 ** 2 + 4 * a6
    b8 = a1 ** 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ** 2 - a4 ** 2
    c4, c6 = b2 ** 2 - 24 * b4, -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    Dl = -b2 ** 2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6
    need(c4 == 1 and sp.expand(c6 + 1 + 864 * t) == 0 and sp.expand(Dl + t * (1 + 432 * t)) == 0, 'Tate model invariants')
    need(sp.expand(sp.Rational(1728) * Dl - (c4 ** 3 - c6 ** 2)) == 0, '1728 Delta = c4^3 - c6^2')
    out = {}
    packets = {}
    for p, prove in ((3, 1), (5, 1), (7, 0)):
        res = gp(LANG_GP + 'print("OUT ", Str(pk(%d,%d)));' % (p, prove), timeout=3600)[0]
        ok, qs, bitsQ, bitsA = res
        need(ok == 1, f'packet p={p}')
        H = lang_bernoulli(p, qs)
        packets[p] = qs
        out[p] = (bitsQ, bitsA, 'proven' if prove else 'BPSW', round(H, 3))
        need(bitsA <= bitsQ <= bitsA + 1 and bitsA >= p * ((p - 1) * p * p + p * (p - 1) // 2), 'prime window sizes')
    if test:
        rejects('lang: multiplier divisible by p', lang_bernoulli, 5, packets[5], 5)
    log('lang: packets (bits Q, bits A, primality, H)', out, '| c4=1, c6=-1-864t, Delta=-t(1+432t)')
    return out


# ----------------------------------------------------------------------------------------
# Exact LP: max a.u s.t. C u = 0, |u_i| <= 1  (HiGHS proposes; exact arithmetic certifies)
# ----------------------------------------------------------------------------------------

def exact_box_lp(C, a):
    """max a.u s.t. C u = 0, |u_i| <= 1. HiGHS proposes a vertex; exact arithmetic certifies
    a primal point and a dual vector with equal objective (zero duality gap)."""
    import numpy as np
    from scipy.optimize import linprog
    d, M = len(C), len(a)
    Cf_ = np.array(C, dtype=float)
    res = linprog(-np.array(a, dtype=float), A_eq=Cf_, b_eq=np.zeros(d),
                  bounds=[(-1, 1)] * M, method='highs-ds')
    need(res.status == 0, 'HiGHS status')
    x = res.x
    sat = [i for i in range(M) if abs(abs(x[i]) - 1) < 1e-7]
    sgn = {i: (1 if x[i] > 0 else -1) for i in sat}
    frac = [i for i in range(M) if i not in sgn and abs(x[i]) > 1e-9]
    zero = [i for i in range(M) if i not in sgn and abs(x[i]) <= 1e-9]
    cols = frac + zero
    Cf = [[Fr(C[r][i]) for i in frac] for r in range(d)]
    rhs = [-sum(Fr(C[r][i]) * sgn[i] for i in sat) for r in range(d)]
    uf = solve_exact(Cf, rhs) if frac else ([] if all(v == 0 for v in rhs) else None)
    need(uf is not None, 'exact primal solve')
    u = [Fr(0)] * M
    for i in sat:
        u[i] = Fr(sgn[i])
    for i, val in zip(frac, uf):
        u[i] = val
    need(all(abs(val) <= 1 for val in u), 'primal box')
    need(all(sum(Fr(C[r][i]) * u[i] for i in range(M)) == 0 for r in range(d)), 'primal kernel')
    primal = sum(Fr(a[i]) * u[i] for i in range(M))

    def dual_value(y):
        resid = [Fr(a[i]) - sum(Fr(C[r][i]) * y[r] for r in range(d)) for i in range(M)]
        return sum(abs(z) for z in resid)
    y = solve_exact([[Fr(C[r][i]) for r in range(d)] for i in frac], [Fr(a[i]) for i in frac]) if frac else [Fr(0)] * d
    if y is None or dual_value(y) != primal:
        # degenerate vertex: solve the dual LP min ||a - C^T y||_1 and exactify on its tight set
        dres = linprog(np.concatenate([np.zeros(d), np.ones(M)]),
                       A_ub=np.block([[-Cf_.T, -np.eye(M)], [Cf_.T, -np.eye(M)]]),
                       b_ub=np.concatenate([-np.array(a, dtype=float), np.array(a, dtype=float)]),
                       bounds=[(None, None)] * d + [(0, None)] * M, method='highs-ds')
        need(dres.status == 0, 'dual HiGHS status')
        yf = dres.x[:d]
        tight = [i for i in range(M) if abs(a[i] - Cf_[:, i] @ yf) < 1e-8]
        y = solve_exact([[Fr(C[r][i]) for r in range(d)] for i in tight], [Fr(a[i]) for i in tight])
        need(y is not None, 'exact dual solve')
    need(dual_value(y) == primal, 'exact LP duality gap zero')
    return primal, u, y


def lemma_construct(C, a, u_full, D_full, l, prefix):
    """Constructive form of the vertex argument of (15): scale a full optimizer by l/M, then
    repeatedly move along a kernel direction supported on d+2 fractional entries with fixed
    signed sum (objective nondecreasing) until at most d+1 entries are fractional."""
    M, d = len(a), len(C)
    u = [x * Fr(l, M) for x in u_full]
    need(sum(abs(x) for x in u) <= l, 'scaled l1 budget')
    while True:
        frac = [i for i in range(M) if 0 < abs(u[i]) < 1]
        if len(frac) <= d + 1:
            break
        F_ = frac[:d + 2]
        rows = [[Fr(C[r][i]) for i in F_] for r in range(d)] + [[Fr(1 if u[i] > 0 else -1) for i in F_]]
        ns = nullspace(rows, len(F_))
        need(ns, 'perturbation direction exists')
        delta = ns[0]
        if sum(Fr(a[i]) * dl for i, dl in zip(F_, delta)) < 0:
            delta = [-x for x in delta]
        step = None
        for i, dl in zip(F_, delta):
            if dl == 0:
                continue
            lim = (Fr(1 if u[i] > 0 else -1) - u[i]) / dl if (dl > 0) == (u[i] > 0) else -u[i] / dl
            step = lim if step is None or lim < step else step
        for i, dl in zip(F_, delta):
            u[i] += step * dl
    val = sum(Fr(a[i]) * u[i] for i in range(M))
    need(val >= Fr(l, M) * D_full, 'value preserved')
    need(sum(abs(x) for x in u) <= l and all(abs(x) <= 1 for x in u), 'budget and box')
    need(all(sum(Fr(C[r][i]) * u[i] for i in range(M)) == 0 for r in range(d)), 'kernel')
    sat = sum(1 for x in u if abs(x) == 1)
    nfrac = sum(1 for x in u if 0 < abs(x) < 1)
    need(nfrac <= d + 1 and sat <= l, 'vertex counts')
    S = sorted({i for i in range(M) if u[i] != 0} | set(prefix))
    need(len(S) <= l + d + 1 + len(prefix), 'support bound')
    return val, len(S), nfrac, sat


def budget_support(C, a, l):
    """HiGHS basic solution of the l1-budgeted LP in split variables; returns its support."""
    import numpy as np
    from scipy.optimize import linprog
    d, M = len(C), len(a)
    Cf_ = np.array(C, dtype=float)
    af = np.array(a, dtype=float)
    res = linprog(np.concatenate([-af, af]), A_eq=np.hstack([Cf_, -Cf_]), b_eq=np.zeros(d),
                  A_ub=np.ones((1, 2 * M)), b_ub=[l], bounds=[(0, 1)] * (2 * M), method='highs-ds')
    need(res.status == 0, 'budget HiGHS status')
    u = res.x[:M] - res.x[M:]
    return [i for i in range(M) if abs(u[i]) > 1e-9], -res.fun


MOD_GP = r'''
mod(N,M,prsets)={my(mfn=mfinit([N,2],0),L=mfeigenbasis(mfn),P=mffields(mfn),idx=0,pr,f,a,mf,B,g,pm,H,c,K);
 mf=mfinit([N,2],1); g=mfdim(mf);
 for(t=1,#prsets, pr=prsets[t]; H=vector(#pr,j,mfheckemat(mf,pr[j]));
   for(i=1,#P, if(!idx && poldegree(P[i])==1, c=liftall(mfcoefs(L[i],vecmax(pr)));
     K=matconcat(vector(#pr,j,H[j]-c[pr[j]+1]*matid(g))~); if(#matker(K)==1, idx=i)));
   if(idx, break));
 if(!idx, error("no distinguished rational newform"));
 pm=vecmax(pr); f=L[idx]; a=liftall(mfcoefs(f,M)); a=vector(M,i,a[i+1]);
 B=mfcoefs(mf,pm*M);
 print("OUT ", Str([g, mfsturm(mf), a, pr, idx]));
 for(j=1,g, c=B[,j]*denominator(B[,j]); print("OUT ", Str(vector(pm*M+1,i,c[i]))));}
'''


def stage_sflemma(test):
    rng = random.Random(20261212)
    n_ok = 0
    n_skip = 0
    for trial in range(80):
        d = rng.randint(1, 6)
        M = rng.randint(d + 8, 70)
        C = [[rng.randint(-5, 5) for _ in range(M)] for _ in range(d)]
        a = [rng.randint(-9, 9) for _ in range(M)]
        try:
            D, u, _ = exact_box_lp(C, a)
        except Fail:
            n_skip += 1
            continue
        Bp = rng.randint(0, 4)
        l = rng.randint(1, M - d - 1 - Bp)
        lemma_construct(C, a, u, D, l, list(range(Bp)))
        n_ok += 1
    need(n_ok >= 60, 'random LP instances')
    # exponent arithmetic of (15)
    e_M, e_s, e_D = Fr(3, 2), Fr(5, 4), Fr(9, 4)
    need(e_s - e_M + e_D == 2 and e_s + e_M / 2 == 2, 'exponent 2 and Deligne cap')
    beta = Fr(1, 2)
    need(Fr(3, 2) * (1 + beta) == e_D and e_s * Fr(3, 2) == Fr(15, 8) and 1 + e_M / 2 == Fr(7, 4), 'round-4 and mass exponents')
    need(e_s + Fr(3, 4) == 2, 'integral separator degree bound N^2')
    mods = {}
    for N, prsets in ((67, [[2, 3], [2, 3, 5]]), (210, [[11, 13], [11, 13, 17], [11, 13, 17, 19]])):
        M = math.isqrt(N ** 3)
        M += (M * M < N ** 3)
        sN = 1
        while sN ** 4 < N ** 5:
            sN += 1
        res = gp(MOD_GP + 'mod(%d,%d,%s);' % (N, M, json.dumps(prsets)), timeout=7200)
        g, sturm, aE, primes, idx = res[0]
        cols = res[1:]
        need(len(cols) == g and aE[0] == 1, 'basis size and normalized target')
        rows = []
        for pp in primes:
            ap = aE[pp - 1]
            for col in cols:
                rows.append([col[pp * n] + (pp * col[n // pp] if n % pp == 0 else 0) - ap * col[n] for n in range(1, M + 1)])
        Rr, _ = rref(rows, M)
        need(len(Rr) == g - 1, f'complement rank N={N}')
        Cm = []
        for r in Rr:
            den = 1
            for x in r:
                den = den * x.denominator // gcd(den, x.denominator)
            Cm.append([int(x * den) for x in r])
        aI = [int(x) for x in aE]
        D, u, _ = exact_box_lp(Cm, aI)
        l = sN - sturm - (g - 1) - 1
        need(l > 0, 'l positive')
        supp, bval = budget_support(Cm, aI, l)
        need(len(supp) <= l + g, 'budget vertex support <= l + d + 1')
        S = sorted(set(supp) | set(range(sturm)))
        need(len(S) <= sN, 'support within s')
        DS, _, _ = exact_box_lp([[r[i] for i in S] for r in Cm], [aI[i] for i in S])
        need(DS >= Fr(l, M) * D, '(15) inequality D(S) >= l/M D([1,M])')
        mods[N] = dict(M=M, s=sN, sturm=sturm, g=g, primes=primes, newform=idx, D=round(float(D), 3), DS=round(float(DS), 3),
                       bound=round(float(Fr(l, M) * D), 3), support=len(S))
    if test:
        d, M = 3, 30
        while True:
            C = [[rng.randint(-5, 5) for _ in range(M)] for _ in range(d)]
            a = [rng.randint(-9, 9) for _ in range(M)]
            try:
                D, u, _ = exact_box_lp(C, a)
                break
            except Fail:
                continue
        Cb = [list(r) for r in C]
        Cb[0][next(i for i in range(M) if u[i] != 0)] += 1
        rejects('sflemma: corrupted complement row', lemma_construct, Cb, a, u, D, 10, [0, 1])
        rejects('sflemma: claimed value 2D above the box optimum', lemma_construct, C, a, u, D * Fr(2 * M, 10), 10, [0, 1])
    log('sflemma: %d random exact LPs (%d degenerate skipped); modular instances' % (n_ok, n_skip), mods)
    return mods


# ----------------------------------------------------------------------------------------
# Frey masses and all-cusp jumps (ef917bc Sec. 3.2 and 6.1)
# ----------------------------------------------------------------------------------------

FREY = [
    (3, 2534, 7, 32761, 49500, (104, 420), (405, 3111), (1651, 24751)),
    (9, 1110, 37, 32768, 49280, (76, 432), (291, 3081), (1183, 24661)),
    (10, 1110, 640, 729, 1728, (8, 15), (34, 111), (135, 865)),
    (11, 1218, 343, 59049, 120960, (132, 1031), (516, 7588), (2138, 60498)),
    (15, 2730, 7168, 78125, 430080, (365, 3646), (1410, 26920), (5690, 215115)),
    (16, 2730, 1, 4095, 8192, (24, 73), (106, 523), (452, 4128)),
    (17, 2730, 875, 2197, 6912, (21, 61), (87, 437), (339, 3457)),
    (18, 4290, 121, 255879, 1161216, (725, 9855), (2785, 72598), (11198, 580700)),
    (19, 4290, 507, 32768, 168960, (221, 1440), (870, 10570), (3516, 84502)),
    (20, 4290, 64, 6591, 13824, (33, 121), (131, 866), (561, 6931)),
    (21, 53130, 121, 48234375, 1579253760, (97119, 13383533), (372074, 98703467), (1503534, 789628748)),
    (22, 53130, 15625, 48384, 3833856, (1624, 32491), (6232, 239672), (25309, 1917034)),
    (23, 39270, 33, 2000000, 18579456, (4891, 157454), (18806, 1161538), (76421, 9289829)),
    (24, 39270, 32768, 859375, 61501440, (10460, 521207), (40086, 3843848), (162222, 30751117)),
    (25, 39270, 7168, 46875, 1327104, (834, 11288), (3194, 82949), (12911, 663581)),
]
ID21 = {'pred': (13383461, 98703303, 789626780), 'labels': (303204, 1161705, 4694459),
        'third': (17710, 55280, 1064133, 1485), 'w1': (1997346, 622718744, 3),
        'shell': (12246437, 806631, 898447720, 66576, 9302742228)}

MASS_GP = r'''
massA(L)=sumdiv(gN,d,gS[L\d+1]);
labs(L)=sumdiv(gN,d,L\d);
firstK(K,mf,top)={my(lo=0,hi=top,m); if(K*massA(hi)<mf,error("range"));
 while(hi-lo>1, m=(lo+hi)\2; if(K*massA(m)<mf,lo=m,hi=m)); [hi,massA(hi-1),massA(hi),labs(hi)]}
run(N,a,b,mf,shell)={my(E=0,cnt=0,c=a+b,M1,top,v);
 if(gcd(a,b)!=1, error("triple"));
 foreach([1,-1,2,-2],d, my(F=ellinit([0,d*(b-a),0,-d^2*a*b,0])); if(ellglobalred(F)[1]==N, E=F; cnt++));
 if(cnt!=1, error("twist"));
 E=ellminimalmodel(E);
 M1=sqrtnint(N^4,3); if(M1^3<N^4, M1++);
 top=max(M1,N\3); top=max(top, 3*10^6*(N==53130)); if(N<53130, top=max(top, 200000));
 v=ellan(E,top); gS=vectorsmall(top+1); for(n=1,top,gS[n+1]=gS[n]+abs(v[n])); gN=N;
 print("OUT ", Str([ellglobalred(E)[1], [firstK(118,mf,top),firstK(16,mf,top),firstK(2,mf,top)],
   [N\3, labs(N\3), massA(N\3)], [M1, gS[M1+1]], vector(5,i,ellap(E,prime(i+12))), [E.a1,E.a2,E.a3,E.a4,E.a6]]));
 if(shell, my(M=sqrtint(N^3),s,z=0,ms=0,full=0); if(M^2<N^3,M++); s=sqrtnint(N^5,4); if(s^4<N^5,s++);
   v=0; v=ellan(E,M);
   for(n=1,M, my(t=abs(v[n])); full+=t; if(n>M-s, ms+=t; if(t==0,z++)));
   print("OUT ", Str([M,s,ms,z,full])));
 }
'''


def naive_ap(ainv, p):
    """p + 1 - #E(F_p) by direct count of the (possibly singular) Weierstrass cubic."""
    a1, a2, a3, a4, a6 = ainv
    cnt = 1
    for x in range(p):
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y - x ** 3 - a2 * x * x - a4 * x - a6) % p == 0:
                cnt += 1
    return p + 1 - cnt


def mass_row(row):
    ID, N, a, b, mf = row[:5]
    shell = 1 if ID == 21 else 0
    res = gp(MASS_GP + 'run(%d,%d,%d,%d,%d);' % (N, a, b, mf, shell), timeout=7200)
    return ID, res


def check_mass(rows, results):
    for row in rows:
        ID, N, a, b, mf, *jumps = row
        res = results[ID]
        level, firsts, third, w1, aps, ainv = res[0]
        need([naive_ap(ainv, p) for p in (41, 43, 47, 53, 59)] == list(aps), f'naive point counts ID {ID}')
        need(level == N, f'level {ID}')
        for (L, Apred, AL, lab), (L0, A0), K in zip(firsts, jumps, (118, 16, 2)):
            need((L, AL) == (L0, A0), f'jump ID {ID} K={K}: {L}:{AL} vs {L0}:{A0}')
            need(K * Apred < mf <= K * AL, f'jump inequality ID {ID} K={K}')
        if ID == 21:
            need(tuple(f[1] for f in firsts) == ID21['pred'] and tuple(f[3] for f in firsts) == ID21['labels'], 'ID 21 predecessors/labels')
            L3, lab3, A3 = third
            need((L3, lab3, A3) == ID21['third'][:3] and -(-mf // A3) == ID21['third'][3], 'ID 21 at 1/3')
            need(tuple(w1) == ID21['w1'][:2] and -(-mf // w1[1]) == ID21['w1'][2], 'ID 21 W1 mass')
            M, s, ms, z, full = res[1]
            need((M, s, ms, z, full) == ID21['shell'], 'record shell')
            need(ms < mf <= 2 * ms and 2 * ms == 1796895440, 'shell mass test')
            need(sum(d for d in range(1, N + 1) if N % d == 0) // 3 == 55296 != lab3, '55296 is the floor-free count')


def stage_sfmass(test, jobs):
    with ProcessPoolExecutor(max_workers=jobs) as ex:
        out = dict(ex.map(mass_row, FREY))
    check_mass(FREY, out)
    if test:
        bad = [list(r) for r in FREY]
        bad[10][5] = (97118, 13383533)
        rejects('sfmass: jump 97119 -> 97118', check_mass, [tuple(bad[10])], out)
        bad = dict(ID21)
        ID21['shell'] = (12246437, 806631, 898447721, 66576, 9302742228)
        try:
            rejects('sfmass: shell mass +1', check_mass, [FREY[10]], out)
        finally:
            ID21.update(bad)
        bad = [list(r) for r in FREY]
        bad[0][4] = 118 * 420 + 1
        rejects('sfmass: modular degree above 118*A(L) (row 3)', check_mass, [tuple(bad[0])], out)
    log('sfmass: 45 jumps on 15 rows, ID-21 predecessors/labels/third/W1, shell', out[21][1])
    return out


# ----------------------------------------------------------------------------------------
# Weight-16 level-6 phase bound (ef917bc Sec. 1.4)
# ----------------------------------------------------------------------------------------

W16_U = [-138, -1505, 385, -859, -635, -496, -1358, 1128, -320, -60, 1842, -1215, -1554, -657,
         -568, 1478, 1482, -653, -841, -134, -440, -598, -62, -161, -158, 19, -29, 59, 69, 6, 36, 15]
W16_W = [931, -580, -848, -366, 105, 986, 895, -1084, 72, -268, 790, -454, 873, -56, -889, 824,
         -250, -346, -662, 894, 534, 739, 202, 220, 289, -93, -26, -270, 37, -79, -10, -90]

W16_GP = r'''
mf=mfinit([6,16],1); g=mfdim(mf); C=mfcoefs(mf,352);
print("OUT ", Str([g, vector(g,j,Vec(C[,j]*denominator(C[,j])))]));
A=matrix(g,32,i,n,C[n+1,i]*denominator(C[,i]));
B=matkerint(A); print("OUT ", Str(vector(#B,j,Vec(B[,j]))));
print("OUT ", Str(matsnf(matconcat([B, matrix(32,32-#B)]))));
HU=mathnf(A,1); print("OUT ", Str([vector(#HU[1],j,Vec(HU[1][,j])), vector(#HU[2],j,Vec(HU[2][,j]))]));
G=(B~*B)^-1; Gs=G*denominator(G);
U1=qflllgram(Gs,1); J=matindexrank(B)[1];
print("OUT ", Str([vector(#U1,j,Vec(U1[,j])), Vec(J)]));
R=U1~*Gs*U1; m0=qfminim(R,,0,2)[2]; V=U1*qfminim(R,3*m0,400,2)[3];
print("OUT ", Str([round(m0), vector(#V,j,Vec(V[,j]))]));
print("OUT ", Str(Vec(charpoly(mfheckemat(mf,5)))));
'''


def w16_eigen(cols, A, uvec):
    """Hecke eigen-functional test at p=5,7,11 (a_n(T_p g) = a_{pn}(g) + p^15 a_{n/p}(g))."""
    rho = [sum(A[i][n] * uvec[n] for n in range(32)) for i in range(13)]
    need(any(rho), 'nonzero response')
    j0 = next(i for i in range(13) if rho[i])
    lam = {}
    for p in (5, 7, 11):
        lt = [sum(uvec[n - 1] * (c[p * n] + (p ** 15 * c[n // p] if n % p == 0 else 0)) for n in range(1, 33)) for c in cols]
        lp = Fr(lt[j0], rho[j0])
        need(all(Fr(lt[i]) == lp * rho[i] for i in range(13)), f'eigenfunctional at p={p}')
        lam[p] = lp
    return rho, lam


def w16_primitive(H, U, A, rho):
    n = 13
    AU = [[sum(A[i][k] * U[j][k] for k in range(32)) for j in range(32)] for i in range(n)]
    need(all(AU[i][j] == 0 for i in range(n) for j in range(32 - n)), 'A U = [0|H]: zero block')
    need(all(AU[i][32 - n + j] == H[j][i] for i in range(n) for j in range(n)), 'A U = [0|H]: H block')
    Hm = [[Fr(H[j][i]) for j in range(n)] for i in range(n)]
    for k in range(32):
        c = solve_exact(Hm, [Fr(A[i][k]) for i in range(n)])
        need(c is not None and all(x.denominator == 1 for x in c), 'column of A in the H lattice')
    c = solve_exact(Hm, [Fr(x) for x in rho])
    need(c is not None and all(x.denominator == 1 for x in c), 'response in the image lattice')
    gg = 0
    for x in c:
        gg = gcd(gg, int(x))
    need(gg == 1, 'response primitive in the image lattice')


def w16_dual(B, k, rowset=None):
    """Exact representative y with B y = k (B: 19 x 32 rows = kernel basis vectors)."""
    import numpy as np
    from scipy.optimize import linprog
    if rowset is None:
        Bm = np.array(B, dtype=float)
        res = linprog(np.ones(64), A_eq=np.hstack([Bm, -Bm]), b_eq=np.array(k, dtype=float),
                      bounds=[(0, None)] * 64, method='highs-ds')
        if res.status != 0:
            return None
        y = res.x[:32] - res.x[32:]
        rowset = [i for i in range(32) if abs(y[i]) > 1e-9]
    sol = solve_exact([[Fr(B[r][i]) for i in rowset] for r in range(len(B))], [Fr(x) for x in k])
    if sol is None:
        return None
    yy = [Fr(0)] * 32
    for i, val in zip(rowset, sol):
        yy[i] = val
    need(all(sum(B[r][i] * yy[i] for i in range(32)) == k[r] for r in range(len(B))), 'dual pairing integral')
    return yy


def w16_losses(duals, uvec, jmax=823):
    yu = [sum(y[i] * uvec[i] for i in range(32)) for y in duals]
    yn = [sum(abs(x) for x in y) for y in duals]

    def fd(q):
        f = q - (q.numerator // q.denominator)
        return min(f, 1 - f)
    return [max(fd(j * a) / n for a, n in zip(yu, yn)) for j in range(1, jmax + 1)]


def w16_real_lp(B, uvec):
    """D_c = max{c : x = c u + B^t z, |x_i| <= 1} with an exact primal point and an exact dual
    y (B y = 0, u.y = 1) of equal value ||y||_1; then h = 1/D_c."""
    import numpy as np
    from scipy.optimize import linprog
    n, r = len(uvec), len(B)
    P = np.column_stack([np.array(uvec, dtype=float)] + [np.array(b, dtype=float) for b in B])  # 32 x 20
    obj = np.zeros(r + 1)
    obj[0] = -1
    res = linprog(obj, A_ub=np.vstack([P, -P]), b_ub=np.ones(2 * n), bounds=[(None, None)] * (r + 1), method='highs-ds')
    need(res.status == 0, 'w16 primal HiGHS status')
    x = P @ res.x
    T = [i for i in range(n) if abs(abs(x[i]) - 1) < 1e-7]
    sg = {i: (1 if x[i] > 0 else -1) for i in T}
    Pf = [[Fr(uvec[i])] + [Fr(b[i]) for b in B] for i in range(n)]
    sol = solve_exact([Pf[i] for i in T], [Fr(sg[i]) for i in T])
    need(sol is not None, 'w16 exact primal vertex')
    xe = [sum(Pf[i][j] * sol[j] for j in range(r + 1)) for i in range(n)]
    need(all(abs(v) <= 1 for v in xe), 'w16 primal feasible')
    c = sol[0]
    # dual: min ||y||_1, B y = 0, u.y = 1
    Aeq = np.vstack([np.array(B, dtype=float), np.array(uvec, dtype=float)[None, :]])
    beq = np.zeros(r + 1)
    beq[-1] = 1
    dres = linprog(np.ones(2 * n), A_eq=np.hstack([Aeq, -Aeq]), b_eq=beq, bounds=[(0, None)] * (2 * n), method='highs-ds')
    need(dres.status == 0, 'w16 dual HiGHS status')
    yf = dres.x[:n] - dres.x[n:]
    Sy = [i for i in range(n) if abs(yf[i]) > 1e-12]
    rows = [[Fr(b[i]) for i in Sy] for b in B] + [[Fr(uvec[i]) for i in Sy]]
    ys = solve_exact(rows, [Fr(0)] * r + [Fr(1)])
    need(ys is not None, 'w16 exact dual')
    y = [Fr(0)] * n
    for i, v in zip(Sy, ys):
        y[i] = v
    need(all(sum(b[i] * y[i] for i in range(n)) == 0 for b in B) and sum(uvec[i] * y[i] for i in range(n)) == 1, 'w16 dual feasible')
    need(sum(abs(v) for v in y) == c, 'w16 exact LP duality gap zero')
    return c, len(T)


def stage_w16(repo, test):
    src = (repo / CHK_EF).read_bytes()
    need(hashlib.sha256(src).hexdigest() == DIGESTS[CHK_EF], 'ef917bc checker digest')
    lits = {}
    for node in ast.walk(ast.parse(src)):
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name) and node.targets[0].id in ('u', 'w'):
            try:
                val = ast.literal_eval(node.value)
            except Exception:
                continue
            if isinstance(val, list) and len(val) == 32:
                lits[node.targets[0].id] = val
    need(lits.get('u') == W16_U and lits.get('w') == W16_W, 'lift vectors equal the pinned literals')
    res = gp(W16_GP, timeout=3600)
    (g, cols), Bv, snf, (Hc, Uc), (U1, J), (m0, Vq), cp = res
    need(g == 13 and len(cols) == 13, 'dim S_16(Gamma0(6)) = 13')
    A = [[c[n] for n in range(1, 33)] for c in cols]
    B = [list(v) for v in Bv]
    need(len(B) == 19 and all(len(v) == 32 for v in B), 'kernel rank 19')
    need(all(sum(A[i][n] * v[n] for n in range(32)) == 0 for i in range(13) for v in B), 'kernel')
    nz = [x for x in snf if x != 0]
    need(len(nz) == 19 and all(abs(x) == 1 for x in nz), 'saturated kernel basis (elementary divisors 1)')
    rho, lam = w16_eigen(cols, A, W16_U)
    need([sum(A[i][n] * W16_W[n] for n in range(32)) for i in range(13)] == [533 * x for x in rho], 'Aw = 533 Au')
    need(max(map(abs, W16_U)) == 1842 and max(map(abs, W16_W)) == 1084, 'heights of the two lifts')
    w16_primitive(Hc, Uc, A, rho)
    need(all(x.denominator == 1 for x in lam.values()), 'integral eigenvalues')
    # target eigenform: the joint eigenvector of T5, T7, T11 with the functional's eigenvalues
    stack = []
    for p in (5, 7, 11):
        Mp = []
        for c in cols:
            tp = [Fr(c[p * n] + (p ** 15 * c[n // p] if n % p == 0 else 0)) for n in range(1, 33)]
            m = solve_exact([[Fr(A[k][n]) for k in range(13)] for n in range(32)], tp)
            need(m is not None, f'T_{p} preserves the span')
            Mp.append(m)
        stack += [[Mp[i][k] - (lam[p] if i == k else 0) for i in range(13)] for k in range(13)]
    ns = nullspace(stack, 13)
    need(len(ns) == 1, 'joint eigenspace is a line')
    f = [sum(ns[0][k] * A[k][n] for k in range(13)) for n in range(32)]
    need(f[0] != 0, 'a_1 of target nonzero')
    f = [x / f[0] for x in f]
    need(all(x.denominator == 1 for x in f), 'normalized target has integral coefficients')
    rM = sum(f[n] * W16_U[n] for n in range(32))
    need(rM == 15552000000, 'r_M = 15552000000')
    l5 = int(lam[5])
    cpv = [int(x) for x in cp]
    mult, poly = 0, cpv[:]
    while True:
        val = 0
        for x in poly:
            val = val * l5 + x
        if val != 0:
            break
        mult += 1
        q, acc = [], 0
        for x in poly[:-1]:
            acc = acc * l5 + x
            q.append(acc)
        poly = q
    need(mult == 1, 'lambda_5 simple in charpoly(T5)')
    # exact real LP: D_c = max{c : A x = c rho, |x| <= 1} = max{c : x = c u + B^t z, |x| <= 1}
    # (A u = rho and the rows of B span ker A); h = 1/D_c
    Dc, ntight = w16_real_lp(B, W16_U)
    h = 1 / Dc
    need(Fr(13157, 10000) < h < Fr(13159, 10000), 'h = 1.3158...')
    need(206 * h > 271 and 824 * h > 1084, 'real bound beyond j=206 and j=824')
    # replication of the report's 19 coordinate phases: LLL dual basis, representatives on row minor J
    Jr = [j - 1 for j in J]
    duals19 = [w16_dual(B, k, Jr) for k in U1]
    need(all(d is not None for d in duals19) and len(duals19) == 19, '19 coordinate phases')
    L19 = w16_losses(duals19, W16_U)
    b19 = [max(x, (j + 1) * h) for j, x in enumerate(L19)]
    m19 = min(b19)
    need(m19 > 270 and b19.index(m19) + 1 == 200 and L19[0] > 369 and L19[532] > 288, '19-phase figures')
    # independent pool: qfminim short dual vectors with LP-minimal l1 representatives
    pool = [d for d in (w16_dual(B, list(k)) for k in Vq) if d is not None] + duals19
    need(len(pool) >= 200, 'dual pool size')
    Lp = w16_losses(pool, W16_U)
    bp = [max(x, (j + 1) * h) for j, x in enumerate(Lp)]
    mp = min(bp)
    need(mp >= m19 and Lp[0] <= 1842 and Lp[532] <= 1084, 'pool bounds consistent with explicit lifts')
    if test:
        bad = list(W16_U)
        bad[3] += 1
        rejects('w16: one lift coordinate changed', w16_eigen, cols, A, bad)
        rejects('w16: doubled lift not primitive', w16_primitive, Hc, Uc, A, [2 * x for x in rho])
        k0 = list(U1[0])
        k0[0] += 1
        yb = list(duals19[0])
        yb[Jr[0]] += Fr(1, 7)

        def dual_ok(y=yb):
            need(all((sum(B[r][i] * y[i] for i in range(32))).denominator == 1 for r in range(19)), 'mutated dual')
        rejects('w16: corrupted dual vector', dual_ok)
    log('w16: r_M=%d, h=%s ~ %.6f (%d tight), eigenvalues %s; 19 phases: k(1)>%.3f k(533)>%.3f min %.4f at j=%d; pool of %d: k(1)>%.3f k(533)>%.3f min %.4f at j=%d'
        % (rM, h, float(h), ntight, {p: int(x) for p, x in lam.items()}, float(L19[0]), float(L19[532]), float(m19), b19.index(m19) + 1,
           len(pool), float(Lp[0]), float(Lp[532]), float(mp), bp.index(mp) + 1))
    return float(h), float(m19), float(mp)


# ----------------------------------------------------------------------------------------
# Old-level rank formula and label counts (ef917bc Sec. 4)
# ----------------------------------------------------------------------------------------

OLD = {30: (3, 22, 5), 42: (5, 30, 9), 66: (9, 46, 23), 70: (9, 44, 17), 78: (11, 54, 21),
       105: (13, 62, 23), 110: (15, 68, 33), 210: (41, 188, 125)}


def check_old(dims, power=2):
    for N, (g, J, a) in OLD.items():
        divs = [d for d in range(1, N + 1) if N % d == 0]
        tau = lambda n: sum(1 for d in range(1, n + 1) if n % d == 0)
        need(sum(dims[L] * tau(N // L) for L in divs) == g, f'genus {N}')
        need(sum(Q // 3 for Q in divs) == J, f'labels {N}')
        need(sum(dims[L] * tau(N // L) ** power for L in divs) == a, f'full rank {N}')


def stage_oldrank(test):
    Ls = sorted({d for N in OLD for d in range(1, N + 1) if N % d == 0})
    res = gp('print("OUT ", Str([%s]));' % ','.join('mfdim([%d,2],0)' % L for L in Ls) +
             'print("OUT ", Str([%s]));' % ','.join('mfdim([%d,2],1)' % N for N in OLD))
    dims = dict(zip(Ls, res[0]))
    need(res[1] == [OLD[N][0] for N in OLD], 'cusp dimensions')
    check_old(dims)
    if test:
        rejects('oldrank: tau instead of tau^2', check_old, dims, 1)
    log('oldrank: (g, J, a) =', OLD)


# ----------------------------------------------------------------------------------------
# 54988fc B3: Laguerre saddle and exponents
# ----------------------------------------------------------------------------------------

def K_exact(j, x):
    if j == 0:
        return Fr(1)
    tot = Fr(0)
    term_fact = 1
    xp = Fr(1)
    for k in range(1, j + 1):
        xp *= x
        term_fact *= k
        tot += comb(j - 1, k - 1) * xp / term_fact
    return tot


def saddle_check(t, ns=(100, 200, 400, 800), aa=(0, 1, 2, -1), sign=-1, cap=12):
    """(S): n*(ratio-1) must stay bounded and converge (O(1/n) error) for each fixed a."""
    import mpmath as mp
    mp.mp.dps = 80
    tt = mp.mpf(t.numerator) / t.denominator
    u = 2 * tt - 1 - 2 * mp.sqrt(tt * tt - tt)
    need(abs((1 + u) ** 2 / (4 * u) - tt) < mp.mpf(10) ** -60 and 0 < u < 1, 'u(t)')
    f = 1 + u - mp.log(u)
    bb = (1 - u) / (1 + u)
    errs = []
    for a in aa:
        seq = []
        for n in ns:
            K = K_exact(n + a, -4 * n * t)
            approx = (-1) ** n * mp.e ** (n * f) / mp.sqrt(2 * mp.pi * n * bb) * (sign * u) ** (-a)
            seq.append((mp.mpf(K.numerator) / K.denominator / approx - 1) * n)
        need(all(abs(x) < cap for x in seq), f'(S) n|ratio-1| < {cap} at t={t} a={a}')
        inc = [abs(seq[i + 1] - seq[i]) for i in range(len(seq) - 1)]
        need(all(inc[i + 1] <= mp.mpf(3) / 4 * inc[i] + mp.mpf(10) ** -6 for i in range(len(inc) - 1)), f'(S) error constant converging t={t} a={a}')
        errs.append((float(t), a, [round(float(x), 4) for x in seq]))
    return errs


def stage_laguerre(test):
    import sympy as sp
    import mpmath as mp
    z, x = sp.symbols('z x')
    ser = sp.series(sp.exp(x * z / (1 - z)), z, 0, 9).removeO()
    for j in range(9):
        need(sp.expand(ser.coeff(z, j) - sum(sp.binomial(j - 1, k - 1) * x ** k / sp.factorial(k) for k in range(1, j + 1)) - (1 if j == 0 else 0)) == 0, 'binomial formula')
    u, t = sp.symbols('u t', positive=True)
    tu = (1 + u) ** 2 / (4 * u)
    fu = 1 + u - sp.log(u)
    need(sp.simplify(sp.diff(fu, u) / sp.diff(tu, u) - 4 * u / (1 + u)) == 0, "f'(t) = 4u/(1+u)")
    us = sp.Rational(3, 5)
    need(tu.subs(u, us) == sp.Rational(16, 15) and sp.simplify(fu.subs(u, us) - sp.Rational(3, 2) * sp.Rational(16, 15) - sp.log(sp.Rational(5, 3))) == 0, 't* and lambda = log(5/3)')
    need((4 * u / (1 + u)).subs(u, us) == sp.Rational(3, 2), 'stationary at u*=3/5')
    need((2 - 4 * u / (1 + u)).subs(u, us) == sp.Rational(1, 2) and (2 - 4 * u / (1 + u)).subs(u, sp.Rational(1, 3)) == 1, 's_u values')
    mp.mp.dps = 60
    lam = mp.log(mp.mpf(5) / 3)
    need(mp.log(3) - 4 * mp.mpf(16) / 75 < lam - mp.mpf('0.26'), 'discard exponent below lambda')
    need(9 ** 10 < 2 ** 33 and all(Fr(16, 10) * (2 * r + 3) > Fr(22, 10) * (r + 1) for r in range(0, 1000)), '9^10<2^33 and 1.6d > 2.2(r+1)')
    need(2 - Fr(4, 10) >= Fr(8, 5), 'Re s >= 8/5 on |z|=1/9 at kappa=4')
    # each retained summand: f(t) - 2t < lambda - 1/2 for t near t* (t > 1)
    for tv in (mp.mpf(16) / 15 + d for d in (mp.mpf('-0.05'), 0, mp.mpf('0.05'))):
        uu = 2 * tv - 1 - 2 * mp.sqrt(tv * tv - tv)
        need((1 + uu - mp.log(uu)) - 2 * tv < lam - mp.mpf(1) / 2, 'summand exponent')
        need((1 + uu - mp.log(uu)) - 3 * tv / 2 <= lam + mp.mpf(10) ** -50, 'lambda is the maximum')
    errs = saddle_check(Fr(16, 15)) + saddle_check(Fr(13, 10)) + saddle_check(Fr(2))
    if test:
        rejects('laguerre: (+u)^(-a) in place of (-u)^(-a)', saddle_check, Fr(16, 15), (200, 400), (1,), 1)

        def tstar(v=sp.Rational(17, 15)):
            need(sp.simplify(fu.subs(u, sp.solve(sp.Eq(tu, v), u)[0]) - sp.Rational(3, 2) * v - sp.log(sp.Rational(5, 3))) == 0, 'lambda at mutated t')
        rejects('laguerre: t*=17/15', tstar)
    log('laguerre: (S) n*(ratio-1) at n=100,200,400,800 (bounded, converging):', errs,
        '| t*=16/15, lambda=log(5/3)=%.6f; exponents and net arithmetic' % float(lam))


# ----------------------------------------------------------------------------------------
# 54988fc B5/B6/B7: ideal-class arithmetic
# ----------------------------------------------------------------------------------------

FAMILY_GP = r'''
fam(q,A)={my(r=q^A+1,c,D,f,g);
 while(1, if(r%4==3 && r%q && issquarefree(r) && issquarefree(q^2*r-1), break); r++);
 if(r>=2*q^A, error("window")); c=q^2*r-1; D=coredisc(-c);
 if(D!=-4*c || kronecker(D,q)!=1, error("field"));
 f=qfbprimeform(D,q); g=qfbred(f^8); [r, c, D, Vec(g)[1], q^8]}
'''

ROWS6 = [(2 ** 69, 0.40547, 5, 390625), (2 ** 129, 0.40547, 5, 390625), (2 ** 189, 2.60269, 5, 390625),
         (2 ** 249, 0.40547, 25, 152587890625), (2 ** 339, 0.40547, 17, 6975757441),
         (10 ** 33, 0.09531, 43, 11688200277601)]

ROW_GP = r"""
default(factor_proven,1);
pf(x,hint)={my(P=List(),F,E);
 if(hint, my(b=hint[1],m=hint[2]); fordiv(2*m,d, if(m%d, F=factor(polcyclo(d,b))[,1]; for(i=1,#F,listput(P,F[i])))),
   F=factor(x)[,1]; for(i=1,#F,listput(P,F[i])));
 P=Set(Vec(P)); E=vector(#P,i,valuation(x,P[i]));
 if(prod(i=1,#P,P[i]^E[i])!=x || vecprod(apply(isprime,P))!=1, error("factorization")); [P,E]}
row(a,hc,hN)={my(c=a+1,N=a+c,fa=pf(a,0),fc=pf(c,hc),fN=pf(N,hN),R,Q=1,radN=1,s=-1,D,qf=0,mu=1);
 R=vecprod(fa[1])*vecprod(fc[1]);
 for(i=1,#fN[1], Q*=fN[1][i]^(fN[2][i]\2); radN*=fN[1][i]);
 for(i=1,#fa[1], s*=fa[1][i]^(fa[2][i]%2)); for(i=1,#fc[1], s*=fc[1][i]^(fc[2][i]%2));
 D=if(s%4==1, s, 4*s);
 for(i=1,#fN[1], my(p=fN[1][i],k=fN[2][i]\2); if(k, if(kronecker(D,p)!=1,error("split"));
   my(g=qfbpow(qfbprimeform(D,p),8*k)); qf=if(qf,qfbcomp(qf,g),g)));
 if(qf, qf=qfbred(qf); mu=Vec(qf)[1]);
 [c, fa, fc, fN, R, Q, N/radN, D, mu, if(qf,Vec(qf)[1..3],0)]}
"""
ROW_HINTS = [((2, k), (2, k + 1)) for k in (69, 129, 189, 249, 339)] + [((10, 33), 0)]


def check_rows6(results, swap=False):
    import mpmath as mp
    mp.mp.dps = 50
    for (a, logcr, Q0, mu0), (c, fa, fc, fN, R, Q, NoverRad, D, mu, form) in zip(ROWS6, results):
        need(c == a + 1, 'c = a + 1')
        for x, (P, E) in ((a, fa), (c, fc), (a + c, fN)):
            need(math.prod(pp ** e for pp, e in zip(P, E)) == x and all(e > 0 for e in E), 'factorization product')
        need(R == math.prod(fa[0]) * math.prod(fc[0]), 'radical of abc')
        need(Q == math.prod(pp ** (e // 2) for pp, e in zip(*fN)) and NoverRad == (a + c) // math.prod(fN[0]), 'square part of a+c')
        sq = -math.prod(pp ** (e % 2) for pp, e in zip(*fa)) * math.prod(pp ** (e % 2) for pp, e in zip(*fc))
        need(D == (sq if sq % 4 == 1 else 4 * sq), 'fundamental discriminant of Q(sqrt(-ac))')
        lc = mp.log(mp.mpf(c) / mp.mpf(int(R)))
        need(abs(lc - logcr) < 5e-6, f'log(c/R) {float(lc)} vs {logcr}')
        need(Q == Q0 and mu == mu0, f'Q, mu at a={a}')
        charge = mp.log(mu) / 2
        coarse = 2 * mp.log(int(NoverRad))
        refined = 4 * mp.log(Q)
        if swap:
            coarse, refined = refined, coarse
        need(abs(charge - refined) < 1e-30 and charge > coarse, 'charge equals refined, exceeds coarse')
        need(lc > 0, 'R < c')
    D = int(results[5][7])
    need(D == -330578512396694214876033057851240, 'Delta_F last row')
    A, B, C = results[5][9]
    need((A, abs(B), C) == (11688200277601, 4842210479734, 7070774969462358099) and B * B - 4 * A * C == D, 'reduced form last row')


def check_b7(base=512):
    lb = math.log(base)
    for delta in (1.0, 0.5, 0.1, 1e-3, 1e-6):
        L0 = 16 + 2 * math.log(1 / delta)
        for L in (L0, L0 + 1, 2 * L0, 10 * L0, 1e3 * L0):
            need((lb - 5) * L > 2 * lb + math.log(1 / delta), 'B7 dyadic inequality')
            need(2 * L - 4 - 2 * math.log(3 * L) - math.log(3) - math.log(1 / delta) > L / 2 + 1, 'B7 shorter scale')
            need((12 - 3 * delta) / 9 >= 1, 'ratio at least one')
    need(0.69 < math.log(2) < 0.70, 'log 2 bracket')
    for n in range(1, 60):
        for j in range(1, n + 1):
            need(comb(n - 1, j - 1) * j ** (j - 1) >= n ** (j - 1), 'binomial ratio bound')
    for j in range(1, 3000):
        need(math.lgamma(j + 1) <= j * math.log(j) - j + 1 + math.log(j) + 1e-9, 'log j! bound')
    need(sum(1 if d == 1 else -1 for d in (1, 2)) == 0, 'opposite Mobius weights on the dyadic diagonal')


def gp_row(call):
    return gp(ROW_GP + call, timeout=7200)


def stage_ideal(test, jobs):
    import sympy as sp
    v, a, c = sp.symbols('v a c', positive=True)
    y = (1 - v) ** 2 / (2 * (1 + v ** 2))
    t4 = 1 - v ** 4
    w4 = t4 / (1 + v) ** 4
    need(sp.simplify(w4 - ((1 - v) / (1 + v)) / (2 * (1 - y))) == 0, 'w^4 identity')
    need(sp.simplify(w4 ** 2 - y / (4 * (1 - y) ** 3)) == 0, 'w^8 identity')
    b = c - a
    need(sp.expand(b ** 2 + 4 * a * c - (a + c) ** 2) == 0, '|u| = 1')
    fam = {}
    for q in (3, 5, 7, 11):
        r, cc, D, mu, q8 = gp(FAMILY_GP + 'print("OUT ", Str(fam(%d,16)));' % q)[0]
        need(mu == q8 == q ** 8, f'counterfamily minimum q^8 at q={q}')
        fam[q] = (r, cc)
    ctl = gp(FAMILY_GP.replace('error("window")', '0') + 'print("OUT ", Str(fam(5,2)));')[0]
    need(ctl[3] < 5 ** 8, 'A=2 control: class minimum drops below q^8')
    calls = []
    for r, (hc, hN) in zip(ROWS6, ROW_HINTS):
        calls.append('print("OUT ", Str(row(%d,%s,%s)));' % (r[0], list(hc) if hc else 0, list(hN) if hN else 0))
    with ProcessPoolExecutor(max_workers=min(jobs, 6)) as ex:
        res = [x[0] for x in ex.map(gp_row, calls)]
    check_rows6(res)
    # (U) arithmetic at A = 64m and the powers argument
    for q in (3, 5, 7):
        for m in (1, 2, 3):
            c_min = q ** 2 * q ** (64 * m) - 1
            need(math.log(c_min / 2) / 16 > 4 * m * math.log(q), '(U) minimum is the line term at A=64m')
            need(4 * m * math.log(q) / 8 == m * math.log(q) / 2, 'E_m >= (m/2) log q')
    check_b7()
    if test:
        rejects('ideal: coarse and refined swapped', check_rows6, res, True)
        rejects('ideal: 256 in place of 512 in B7', check_b7, 256)

        def w8bad():
            need(sp.simplify(w4 ** 2 - y / (4 * (1 - y) ** 2)) == 0, 'w^8 mutated')
        rejects('ideal: (1-y)^2 in the w^8 identity', w8bad)
    log('ideal: w-identities, |u|=1, counterfamily q^8 at q=3,5,7,11 (A=16), A=2 control %d<5^8,' % ctl[3],
        'six coarse failures (Q, mu) =', [(r[5], r[8]) for r in res], '| (U), B7')
    return fam


# ----------------------------------------------------------------------------------------

STAGES = ['custody', 'horn', 'isolation', 'bmy', 'fixed', 'lang', 'sflemma', 'sfmass', 'w16', 'oldrank', 'laguerre', 'ideal']


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--repo', default='.')
    ap.add_argument('--work', required=True)
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--selftest', action='store_true')
    ap.add_argument('--only', default=','.join(STAGES))
    args = ap.parse_args()
    repo = Path(args.repo).resolve()
    work = Path(args.work)
    work.mkdir(parents=True, exist_ok=True)
    os.chdir(work)
    only = args.only.split(',')
    for s in only:
        need(s in STAGES, 'unknown stage ' + s)
    t = args.selftest
    log('python', sys.version.split()[0], '| stages', only, '| selftest', t)
    names = stage_custody(repo, t) if 'custody' in only else None
    if 'horn' in only:
        if names is None:
            with tarfile.open(repo / TAR) as tf:
                names = sorted(Path(m.name).stem for m in tf if m.isfile())
        stage_horn(repo, names, t)
    if 'isolation' in only:
        stage_isolation(t, args.jobs)
    if 'bmy' in only:
        stage_bmy(t)
    if 'fixed' in only:
        stage_fixed(t)
    if 'lang' in only:
        stage_lang(t, args.jobs)
    if 'sflemma' in only:
        stage_sflemma(t)
    if 'sfmass' in only:
        stage_sfmass(t, args.jobs)
    if 'w16' in only:
        stage_w16(repo, t)
    if 'oldrank' in only:
        stage_oldrank(t)
    if 'laguerre' in only:
        stage_laguerre(t)
    if 'ideal' in only:
        stage_ideal(t, args.jobs)
    if t:
        log('selftest: %d mutations rejected at their guards:' % len(MUTATIONS), MUTATIONS)
    log('PASS: finite and certified checks only; no universal theorem is tested')


if __name__ == '__main__':
    try:
        main()
    except Fail as e:
        log('FAIL:', e)
        sys.exit(1)
