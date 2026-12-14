#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Standalone verifier for the Wave 20 hindsight-archaeology report (Fable 5.2, Bedrock).

Report: attacks/wave-20/fable52_bedrock_w20_hindsight_archaeology_persistent_dreamers.md

Python 3 standard library only.  All arithmetic is exact (int, Fraction, and a
small Q(sqrt 5) class).  Nothing here is a proof of an archive statement; the
script checks the finite and symbolic claims that the report labels as
machine-checked, and it runs mutations that must be rejected.

Sections
  A  A_5: character table, the 59 subgroups, marks kernel = Z*theta, the
     degree-37 compositum character, the two Phase-2 Lab witnesses.
  B  Cyclic groups: the two Dedekind clauses force orbit-sum orders exactly
     when the degree has at most two prime factors (n <= NMAX).
  C  S_3: three reflection lines; the third-order inclusion-exclusion law
     fails for a genuine module; U_{2,3} is realised by S_3.
  D  Polymatroid dictionary: Boolean lattices B_3, B_4 (formal models on
     C_30, C_210), Ingleton forms, exact cone membership.
  E  Groups SL_2(3), A_5, S_5 and (with --full) SL_2(5): law characters are
     genuine, DED-T1 cone census with certificates, third mixed differences
     on pairwise permutable triples (also relative to the common
     intersection, with cone membership), Ingleton characters and their
     membership (S_5 Ingleton sweep only with --full).
  F  Tate phases: Kummer lemma and ramification index, Bernoulli
     distribution, mean over multiples, Fejer positivity, the B5 phase
     pattern, the energy identity and the phase-denominator bound.
  G  Row 18 configurations: matroids, weight test, boundary witnesses.
  W  Weight gap: replay of the Gram matrix and the eigenvalue gap of bundle
     01b section 1.41.

Usage
  python3 -B fable52_bedrock_w20_hindsight_archaeology_check.py [--full]
          [--only A,B,...] [--no-mutations]
Exit status 0 iff every check passes and every mutation is rejected.
"""
import argparse
import itertools
import sys
import time
from fractions import Fraction as Fr
from math import gcd

CHECKS = []          # (section, name, ok, detail)
MUTATIONS = []       # (name, rejected)
INFO = []            # free-form result lines


def check(section, name, ok, detail=""):
    CHECKS.append((section, name, bool(ok), detail))
    return bool(ok)


def info(line):
    INFO.append(line)


# ----------------------------------------------------------------------------
# exact helpers
# ----------------------------------------------------------------------------
class Q5:
    """a + b*sqrt(5) with rational a, b."""
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a = Fr(a)
        self.b = Fr(b)

    def __add__(self, o):
        o = o if isinstance(o, Q5) else Q5(o)
        return Q5(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Q5(-self.a, -self.b)

    def __sub__(self, o):
        o = o if isinstance(o, Q5) else Q5(o)
        return Q5(self.a - o.a, self.b - o.b)

    def __rsub__(self, o):
        return Q5(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, Q5) else Q5(o)
        return Q5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __eq__(self, o):
        o = o if isinstance(o, Q5) else Q5(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def rational(self):
        return self.b == 0

    def __repr__(self):
        return "(%s%+s*r5)" % (self.a, self.b)


PHI = Q5(Fr(1, 2), Fr(1, 2))
PHIc = Q5(Fr(1, 2), Fr(-1, 2))


def rank_fr(rows):
    """Rank of a list of rows of Fractions (Gaussian elimination)."""
    m = [list(map(Fr, r)) for r in rows]
    rk = 0
    ncol = len(m[0]) if m else 0
    for c in range(ncol):
        piv = None
        for r in range(rk, len(m)):
            if m[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        pv = m[rk][c]
        m[rk] = [x / pv for x in m[rk]]
        for r in range(len(m)):
            if r != rk and m[r][c] != 0:
                fct = m[r][c]
                m[r] = [x - fct * y for x, y in zip(m[r], m[rk])]
        rk += 1
        if rk == len(m):
            break
    return rk


def cone_member(gens, target):
    """Exact test: is target a nonnegative rational combination of gens?

    Phase-1 simplex with Bland's rule on  sum_j x_j g_j + a = target.
    Returns (True, coefficients) or (False, None).
    """
    m = len(target)
    n = len(gens)
    rows = []
    for i in range(m):
        s = 1 if target[i] >= 0 else -1
        row = [s * Fr(g[i]) for g in gens]
        row += [Fr(1) if k == i else Fr(0) for k in range(m)]
        row.append(s * Fr(target[i]))
        rows.append(row)
    basis = [n + i for i in range(m)]
    width = n + m + 1
    obj = [Fr(0)] * width
    for row in rows:
        for j in range(n):
            obj[j] -= row[j]
        obj[-1] -= row[-1]
    while True:
        enter = None
        for j in range(n):
            if obj[j] < 0:
                enter = j
                break
        if enter is None:
            break
        leave = None
        best = None
        for i in range(m):
            if rows[i][enter] > 0:
                ratio = rows[i][-1] / rows[i][enter]
                if best is None or ratio < best or (ratio == best and basis[i] < basis[leave]):
                    best = ratio
                    leave = i
        if leave is None:
            return (False, None)  # cannot happen for a bounded phase-1 problem
        pv = rows[leave][enter]
        rows[leave] = [x / pv for x in rows[leave]]
        for i in range(m):
            if i != leave and rows[i][enter] != 0:
                fct = rows[i][enter]
                rows[i] = [x - fct * y for x, y in zip(rows[i], rows[leave])]
        if obj[enter] != 0:
            fct = obj[enter]
            obj = [x - fct * y for x, y in zip(obj, rows[leave])]
        basis[leave] = enter
    if obj[-1] != 0:
        return (False, None)
    coeff = [Fr(0)] * n
    for i in range(m):
        if basis[i] < n:
            coeff[basis[i]] = rows[i][-1]
    return (True, coeff)


def dedupe(vectors):
    seen = set()
    out = []
    for v in vectors:
        t = tuple(v)
        if any(t) and t not in seen:
            seen.add(t)
            out.append(t)
    return out


# ----------------------------------------------------------------------------
# finite groups with a multiplication table
# ----------------------------------------------------------------------------
class Group:
    def __init__(self, name, elements, mul, key):
        self.name = name
        self.elts = list(elements)
        self.n = len(self.elts)
        self.idx = {x: i for i, x in enumerate(self.elts)}
        self.tab = [[self.idx[mul(x, y)] for y in self.elts] for x in self.elts]
        self.e = None
        for i in range(self.n):
            if all(self.tab[i][j] == j for j in range(self.n)):
                self.e = i
        self.inv = [None] * self.n
        for i in range(self.n):
            for j in range(self.n):
                if self.tab[i][j] == self.e:
                    self.inv[i] = j
        self.order = []
        for i in range(self.n):
            k, x = 1, i
            while x != self.e:
                x = self.tab[x][i]
                k += 1
            self.order.append(k)
        self.key = [key(self, i) for i in range(self.n)]
        self._subgroups()

    def closure(self, gens):
        seen = {self.e}
        stack = [self.e]
        tab = self.tab
        while stack:
            x = stack.pop()
            row = tab[x]
            for g in gens:
                y = row[g]
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        return frozenset(seen)

    def _subgroups(self):
        found = set()
        for i in range(self.n):
            for j in range(i, self.n):
                found.add(self.closure((i, j)))
        self.subs = sorted(found, key=lambda s: (len(s), sorted(s)))
        self.sidx = {s: k for k, s in enumerate(self.subs)}
        ns = len(self.subs)
        self.meet = [[self.sidx[self.subs[a] & self.subs[b]] for b in range(ns)] for a in range(ns)]
        self.join = [[0] * ns for _ in range(ns)]
        for a in range(ns):
            for b in range(a, ns):
                # the join is the subgroup generated by the union
                u = self.subs[a] | self.subs[b]
                jj = self.sidx[self.closure(tuple(u))]
                self.join[a][b] = self.join[b][a] = jj
        # conjugacy classes of subgroups
        cls = {}
        reps = []
        for a in range(ns):
            if a in cls:
                continue
            reps.append(a)
            for g in range(self.n):
                gi = self.inv[g]
                c = frozenset(self.tab[self.tab[g][h]][gi] for h in self.subs[a])
                cls[self.sidx[c]] = a
        self.sub_class = cls
        self.sub_reps = reps


def perm_mul(p, q):
    return tuple(p[i] for i in q)


def perm_sign(p):
    s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                s = -s
    return s


def mat_mul(q):
    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a * e + b * g) % q, (a * f + b * h) % q, (c * e + d * g) % q, (c * f + d * h) % q)
    return mul


def sl2(q):
    return [(a, b, c, d) for a in range(q) for b in range(q) for c in range(q) for d in range(q)
            if (a * d - b * c) % q == 1]


def key_order(G, i):
    return G.order[i]


def key_signed_order(G, i):
    """Element order with the sign of the permutation (separates the classes of S_5)."""
    return G.order[i] * perm_sign(G.elts[i])


# rational irreducible characters (Galois-orbit sums), indexed by element order
RAT_A5 = {
    "1": {1: 1, 2: 1, 3: 1, 5: 1},
    "psi6=3+3'": {1: 6, 2: -2, 3: 0, 5: 1},
    "4": {1: 4, 2: 0, 3: 1, 5: -1},
    "5": {1: 5, 2: 1, 3: -1, 5: 0},
}
RAT_SL23 = {
    "1": {1: 1, 2: 1, 3: 1, 4: 1, 6: 1},
    "w+w^2": {1: 2, 2: 2, 3: -1, 4: 2, 6: -1},
    "3": {1: 3, 2: 3, 3: 0, 4: -1, 6: 0},
    "2a": {1: 2, 2: -2, 3: -1, 4: 0, 6: 1},
    "2b+2c": {1: 4, 2: -4, 3: 1, 4: 0, 6: -1},
}
RAT_SL25 = {
    "1": {1: 1, 2: 1, 3: 1, 4: 1, 5: 1, 6: 1, 10: 1},
    "psi6=3+3'": {1: 6, 2: 6, 3: 0, 4: -2, 5: 1, 6: 0, 10: 1},
    "4": {1: 4, 2: 4, 3: 1, 4: 0, 5: -1, 6: 1, 10: -1},
    "5": {1: 5, 2: 5, 3: -1, 4: 1, 5: 0, 6: -1, 10: 0},
    "psi2=2+2'": {1: 4, 2: -4, 3: -2, 4: 0, 5: -1, 6: 2, 10: 1},
    "4'": {1: 4, 2: -4, 3: 1, 4: 0, 5: -1, 6: -1, 10: 1},
    "6'": {1: 6, 2: -6, 3: 0, 4: 0, 5: 1, 6: 0, 10: -1},
}
# S_5: every character is rational; classes are keyed by signed element order
# (1, -2 transpositions, 2 double transpositions, 3, -4, 5, -6)
RAT_S5 = {
    "1": {1: 1, -2: 1, 2: 1, 3: 1, -4: 1, 5: 1, -6: 1},
    "sgn": {1: 1, -2: -1, 2: 1, 3: 1, -4: -1, 5: 1, -6: -1},
    "4": {1: 4, -2: 2, 2: 0, 3: 1, -4: 0, 5: -1, -6: -1},
    "4'": {1: 4, -2: -2, 2: 0, 3: 1, -4: 0, 5: -1, -6: 1},
    "5": {1: 5, -2: 1, 2: 1, 3: -1, -4: -1, 5: 0, -6: 1},
    "5'": {1: 5, -2: -1, 2: 1, 3: -1, -4: 1, 5: 0, -6: -1},
    "6": {1: 6, -2: 0, 2: -2, 3: 0, -4: 0, 5: 1, -6: 0},
}


class RatChars:
    """Multiplicity vectors of permutation characters on rational irreducibles."""

    def __init__(self, G, table):
        self.G = G
        self.names = list(table)
        self.table = table
        cnt = {}
        for i in range(G.n):
            cnt[G.key[i]] = cnt.get(G.key[i], 0) + 1
        self.cnt = cnt
        self.norm = {}
        self.ok_orth = True
        for x in self.names:
            for y in self.names:
                ip = Fr(sum(cnt[k] * table[x][k] * table[y][k] for k in cnt), G.n)
                if x == y:
                    self.norm[x] = ip
                    if ip not in (1, 2):
                        self.ok_orth = False
                elif ip != 0:
                    self.ok_orth = False
        self.ok_complete = sum(Fr(table[x][1] ** 2) / self.norm[x] for x in self.names) == G.n \
            if all(self.norm[x] != 0 for x in self.names) else False
        self.vec = []
        self.ok_int = True
        for H in G.subs:
            v = []
            for x in self.names:
                val = Fr(sum(table[x][G.key[h]] for h in H), len(H)) / self.norm[x]
                if val.denominator != 1 or val < 0:
                    self.ok_int = False
                v.append(int(val) if val.denominator == 1 else val)
            self.vec.append(tuple(v))

    def law_generators(self):
        G = self.G
        ns = len(G.subs)
        gens = []
        kinds = []
        for a in range(ns):
            for b in range(ns):
                if a != b and G.subs[a] < G.subs[b]:
                    gens.append(tuple(x - y for x, y in zip(self.vec[a], self.vec[b])))
                    kinds.append(("Q", a, b))
        for a in range(ns):
            for b in range(a + 1, ns):
                m, j = G.meet[a][b], G.join[a][b]
                gens.append(tuple(self.vec[m][k] + self.vec[j][k] - self.vec[a][k] - self.vec[b][k]
                                  for k in range(len(self.names))))
                kinds.append(("C", a, b))
        return gens, kinds


# ----------------------------------------------------------------------------
# Section A: A_5
# ----------------------------------------------------------------------------
def build_a5():
    elts = [p for p in itertools.permutations(range(5)) if perm_sign(p) == 1]
    return Group("A5", elts, perm_mul, key_order)


def a5_classes(G):
    """Conjugacy classes in the order 1A, 2A, 3A, 5A, 5B (5A contains i -> i+1)."""
    seen = {}
    classes = []
    for i in range(G.n):
        if i in seen:
            continue
        c = set()
        for g in range(G.n):
            c.add(G.tab[G.tab[g][i]][G.inv[g]])
        for x in c:
            seen[x] = len(classes)
        classes.append(frozenset(c))
    g0 = G.idx[(1, 2, 3, 4, 0)]
    order = []
    for want in (1, 2, 3):
        order += [k for k, c in enumerate(classes) if G.order[next(iter(c))] == want]
    order.append(seen[g0])
    order.append(seen[G.tab[g0][g0]])
    return [classes[k] for k in order], g0


def a5_table(mut=None):
    chi3_5a, chi3_5b = PHI, PHIc
    if mut == "table":
        chi3_5b = PHI
    return {
        "1": [Q5(1), Q5(1), Q5(1), Q5(1), Q5(1)],
        "3": [Q5(3), Q5(-1), Q5(0), chi3_5a, chi3_5b],
        "3'": [Q5(3), Q5(-1), Q5(0), PHIc, PHI],
        "4": [Q5(4), Q5(0), Q5(1), Q5(-1), Q5(-1)],
        "5": [Q5(5), Q5(1), Q5(-1), Q5(0), Q5(0)],
    }


IRR = ["1", "3", "3'", "4", "5"]


def section_a(mut=None):
    S = "A"
    G = build_a5()
    classes, g0 = a5_classes(G)
    sizes = [len(c) for c in classes]
    tab = a5_table(mut)

    def ip(u, v):
        tot = Q5(0)
        for k in range(5):
            tot = tot + sizes[k] * (u[k] * v[k])
        return tot * Q5(Fr(1, 60))

    orth = sizes == [1, 15, 20, 12, 12] and all(
        ip(tab[x], tab[y]) == (1 if x == y else 0) for x in IRR for y in IRR)
    check(S, "A1 character table of A_5 is orthonormal (exact, Q(sqrt5))", orth)

    by_order = {}
    for H in G.subs:
        by_order[len(H)] = by_order.get(len(H), 0) + 1
    want = {1: 1, 2: 15, 3: 10, 4: 5, 5: 6, 6: 10, 10: 6, 12: 5, 60: 1}
    check(S, "A2 A_5 has 59 subgroups in 9 classes with the expected counts",
          len(G.subs) == 59 and by_order == want and len(G.sub_reps) == 9, str(by_order))

    cls_of = {}
    for k, c in enumerate(classes):
        for x in c:
            cls_of[x] = k

    def perm_char(H):
        cnt = [0] * 5
        for h in H:
            cnt[cls_of[h]] += 1
        return [Q5(Fr(60 * cnt[k], len(H) * sizes[k])) for k in range(5)]

    pis = [perm_char(H) for H in G.subs]
    theta = [tab["3"][k] - tab["3'"][k] for k in range(5)]
    if mut == "theta":
        theta = [tab["3"][k] - tab["4"][k] for k in range(5)]
    check(S, "A3 theta = chi_3 - chi_3' pairs to 0 with all 59 permutation characters",
          all(ip(theta, p) == 0 for p in pis))
    rk = rank_fr([[x.a for x in p] for p in pis])
    check(S, "A4 the permutation characters span rank 4 = 5 - 1 (marks kernel is Z*theta)",
          rk == 4 and all(x.rational() for p in pis for x in p), "rank %d" % rk)

    # marks: dimension of fixed spaces
    marks = {x: [ip(tab[x], p) for p in pis] for x in IRR}
    same = all(marks["3"][k] == marks["3'"][k] for k in range(59))
    integral = all(m.rational() and m.a.denominator == 1 and m.a >= 0 for x in IRR for m in marks[x])
    check(S, "A5 chi_3 and chi_3' have equal fixed-space dimensions on every subgroup", same and integral)

    # degree-37 compositum character
    c5 = [k for k, H in enumerate(G.subs) if len(H) == 5]
    triv = G.sidx[frozenset([G.e])]
    top = len(G.subs) - 1
    pairs_ok = all(G.join[a][b] == top and G.meet[a][b] == triv
                   for a in c5 for b in c5 if a < b)
    coeff37 = {"1": 0, "3": 1, "3'": 1, "4": 4, "5": 3}
    if mut == "chi37":
        coeff37 = {"1": 0, "3": 1, "3'": 1, "4": 4, "5": 4}
    chi37 = [sum((coeff37[x] * tab[x][k] for x in IRR), Q5(0)) for k in range(5)]
    law = [pis[triv][k] + pis[top][k] - 2 * pis[c5[0]][k] for k in range(5)]
    check(S, "A6 Reg + 1 - 2*pi_{C5} = chi_3 + chi_3' + 4 chi_4 + 3 chi_5 (degree 37), "
             "the compositum character of all 15 pairs of Sylow 5-subgroups",
          pairs_ok and len(c5) == 6 and all(chi37[k] == law[k] for k in range(5)) and chi37[0] == 37)

    # the witnesses of bundle 01b L1101 and L1153, coordinates (m_1, m_3, m_3', m_4, m_5)
    def value(theta_coeff, k):
        return sum((theta_coeff[i] * tab[IRR[i]][k] for i in range(5)), Q5(0))

    def r37(c):
        return c[1] + c[2] + 4 * c[3] + 3 * c[4]

    wit = {(1, 1, 1, -1, 0): (-2, 3, -16), (1, 2, 1, -1, 0): (-1, 6, -125), (1, 1, 2, -1, 0): (-1, 6, -125)}
    if mut == "r37":
        wit[(1, 1, 1, -1, 0)] = (-1, 3, -16)
    ok = True
    for c, (R, deg, gval) in wit.items():
        d = value(c, 0)
        b = d.a - c[0]
        ok = ok and r37(c) == R and d == deg and c[3] * 0 + R * b ** 3 == gval
        ok = ok and sum(x * x for x in c) <= deg * deg      # Foote-Murty
    check(S, "A7 witnesses: R_37 = -2, -1, -1; degrees 3, 6, 6; (G) = R_37*b^3 = -16, -125, -125", ok)

    # Heilbronn test on cyclic subgroups, exact
    cos5 = {0: Q5(1), 1: Q5(Fr(-1, 4), Fr(1, 4)), 2: Q5(Fr(-1, 4), Fr(-1, 4))}
    cos5[3], cos5[4] = cos5[2], cos5[1]

    def cyc_mults(c, g):
        n = G.order[g]
        vals = []
        x = G.e
        for _ in range(n):
            vals.append(value(c, cls_of[x]))
            x = G.tab[x][g]
        out = []
        for j in range(n):
            tot = Q5(0)
            for a_ in range(n):
                if n == 5:
                    w = cos5[(j * a_) % 5]
                elif n == 3:
                    w = Q5(1) if (j * a_) % 3 == 0 else Q5(Fr(-1, 2))
                elif n == 2:
                    w = Q5(1) if (j * a_) % 2 == 0 else Q5(-1)
                else:
                    w = Q5(1)
                tot = tot + vals[a_] * w
            out.append(tot * Q5(Fr(1, n)))
        return out

    def heilbronn(c):
        for g in range(G.n):
            for m in cyc_mults(c, g):
                if not (m.rational() and m.a.denominator == 1 and m.a >= 0):
                    return False
        return True

    check(S, "A8 the three witnesses restrict to genuine characters on every cyclic subgroup",
          all(heilbronn(c) for c in wit))
    check(S, "A9 theta itself fails the cyclic test (it is not Heilbronn-admissible)",
          not heilbronn((0, 1, -1, 0, 0)))
    a4 = [k for k, H in enumerate(G.subs) if len(H) == 12][0]
    quot = [pis[a4][k] - pis[top][k] for k in range(5)]
    check(S, "A10 pi_{A4} - 1 = chi_4, so each witness violates the Quotient clause for the quintic field",
          all(quot[k] == tab["4"][k] for k in range(5)) and all(c[3] == -1 for c in wit))
    return G


# ----------------------------------------------------------------------------
# Section B: cyclic groups
# ----------------------------------------------------------------------------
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


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def mobius(n):
    r = 1
    for p in prime_factors(n):
        if (n // p) % p == 0:
            return 0
        r = -r
    return r


def lcm(a, b):
    return a * b // gcd(a, b)


def section_b(nmax, mut=None):
    S = "B"
    ok_small = True
    ok_big = True
    n_small = n_big = 0
    bad = None
    for n in range(2, nmax + 1):
        ps = prime_factors(n)
        divs = divisors(n)
        pos = {d: i for i, d in enumerate(divs)}
        if len(ps) <= 2:
            n_small += 1
            # the Mobius inverse n_d, as a linear form in f, is one law form
            for d in divs:
                if d == 1:
                    continue
                form = [0] * len(divs)
                for e in divs:
                    if d % e == 0:
                        form[pos[e]] += mobius(d // e)
                pd = prime_factors(d)
                law = [0] * len(divs)
                if len(pd) == 1:
                    law[pos[d]] += 1
                    law[pos[d // pd[0]]] -= 1
                else:
                    a_, b_ = d // pd[0], d // pd[1]
                    law[pos[lcm(a_, b_)]] += 1
                    law[pos[gcd(a_, b_)]] += 1
                    law[pos[a_]] -= 1
                    law[pos[b_]] -= 1
                if form != law:
                    ok_small = False
                    bad = (n, d)
        else:
            n_big += 1
            p, q, r = ps[:3]
            coef = {p * q: 1, p * r: 1, q * r: 1, p * q * r: -1}
            if mut == "countermodel" and n == 30:
                coef = {p * r: 1, q * r: 1, p * q * r: -1}
            f = {d: sum(c for e, c in coef.items() if d % e == 0) for d in divs}
            shape = all(f[d] == max(sum(1 for s in (p, q, r) if d % s == 0) - 1, 0) for d in divs)
            laws = True
            for a_ in divs:
                for b_ in divs:
                    if b_ % a_ == 0 and f[b_] < f[a_]:
                        laws = False
                    if f[lcm(a_, b_)] + f[gcd(a_, b_)] < f[a_] + f[b_]:
                        laws = False
            third = (f[p * q * r] - f[p * q] - f[p * r] - f[q * r] + f[p] + f[q] + f[r] - f[1])
            if not (laws and third == -1 and (shape or mut == "countermodel")):
                ok_big = False
                bad = (n,)
    check(S, "B1 omega(n) <= 2: every Mobius inverse n_d equals one Quotient or Compositum form "
             "(%d values of n <= %d)" % (n_small, nmax), ok_small, str(bad))
    check(S, "B2 omega(n) >= 3: the model f(d) = max(#{p,q,r | d} - 1, 0) obeys every pair law "
             "and has third mixed difference -1 (%d values of n <= %d)" % (n_big, nmax), ok_big, str(bad))
    # the n = 30 order form is not a single law form, and not a nonnegative combination
    divs = divisors(30)
    pos = {d: i for i, d in enumerate(divs)}
    form = [0] * 8
    for e in divs:
        form[pos[e]] += mobius(30 // e)
    gens = []
    for a_ in divs:
        for b_ in divs:
            if b_ % a_ == 0 and a_ != b_:
                v = [0] * 8
                v[pos[b_]] += 1
                v[pos[a_]] -= 1
                gens.append(v)
            v = [0] * 8
            v[pos[lcm(a_, b_)]] += 1
            v[pos[gcd(a_, b_)]] += 1
            v[pos[a_]] -= 1
            v[pos[b_]] -= 1
            gens.append(v)
    gens = dedupe(gens)
    mem, _ = cone_member(gens, form)
    if mut == "c30member":
        mem = not mem
    check(S, "B3 for n = 30 the order form n_30 is not in the cone of pair-law forms (exact LP)", not mem)


# ----------------------------------------------------------------------------
# Section C: S_3
# ----------------------------------------------------------------------------
def mat2_mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def section_c(mut=None):
    S = "C"
    I2 = ((Fr(1), Fr(0)), (Fr(0), Fr(1)))
    s = ((Fr(0), Fr(1)), (Fr(1), Fr(0)))
    t = ((Fr(0), Fr(-1)), (Fr(1), Fr(-1)))
    t2 = mat2_mul(t, t)
    refl = [s, mat2_mul(s, t), mat2_mul(s, t2)]
    if mut == "s3":
        refl = [s, mat2_mul(s, t), s]
    okgrp = mat2_mul(t, t2) == I2 and all(mat2_mul(r, r) == I2 for r in refl)

    def image(M):       # rows spanning (M - 1)V
        return [[M[0][0] - 1, M[1][0]], [M[0][1], M[1][1] - 1]]

    def fixed_dim(Ms):
        rows = []
        for M in Ms:
            rows += [[M[0][0] - 1, M[0][1]], [M[1][0], M[1][1] - 1]]
        return 2 - rank_fr(rows)

    B = [image(M) for M in refl]

    def r(Sset):
        rows = []
        for i in Sset:
            rows += B[i]
        return rank_fr(rows) if rows else 0

    u23 = all(r(Sset) == min(len(Sset), 2) for k in range(1, 4)
              for Sset in itertools.combinations(range(3), k))
    check(S, "C1 the three reflections of the 2-dimensional S_3-module give r(S) = min(|S|, 2) = U_{2,3}",
          okgrp and u23)
    a = [fixed_dim([M]) for M in refl]
    ab = [fixed_dim([refl[i], refl[j]]) for i, j in ((0, 1), (0, 2), (1, 2))]
    abc = fixed_dim(refl)
    ie3 = sum(a) - sum(ab) + abc
    check(S, "C2 fixed lines: inclusion-exclusion gives 3 > 2 = dim V, so the third-order law fails "
             "for a genuine nonabelian module (defect 1)", a == [1, 1, 1] and ab == [0, 0, 0]
          and abc == 0 and ie3 == 3 and ie3 - 2 == 1)


# ----------------------------------------------------------------------------
# Section D: Boolean lattices (formal models on squarefree cyclic groups)
# ----------------------------------------------------------------------------
def boolean_laws(k):
    full = (1 << k) - 1
    dim = full
    gens = []
    for A in range(full + 1):
        for B in range(full + 1):
            if A & B == A and A != B:
                v = [0] * dim
                v[B - 1] += 1
                if A:
                    v[A - 1] -= 1
                gens.append(v)
            v = [0] * dim
            for M, sgn in ((A, 1), (B, 1), (A | B, -1), (A & B, -1)):
                if M:
                    v[M - 1] += sgn
            gens.append(v)
    return dedupe(gens)


def ingleton_form(k, A):
    dim = (1 << k) - 1
    v = [0] * dim

    def add(masks, sgn):
        M = 0
        for m in masks:
            M |= m
        if M:
            v[M - 1] += sgn

    a, b, c, d = A
    for pr in ((a, b), (a, c), (a, d), (b, c), (b, d)):
        add(pr, 1)
    for tr in ((a,), (b,), (a, b, c), (a, b, d), (c, d)):
        add(tr, -1)
    return tuple(v)


def section_d(mut=None):
    S = "D"
    # D1: C_30 Dream Seat model equals U_{2,3}
    coef = {6: 1, 10: 1, 15: 1, 30: -1}
    f = {d: sum(c for e, c in coef.items() if d % e == 0) for d in divisors(30)}
    primes = [2, 3, 5]
    ok = True
    for A in range(8):
        hA = 1
        for i in range(3):
            if A >> i & 1:
                hA *= primes[i]
        rho = f[30] - f[30 // hA]
        ok = ok and rho == min(bin(A).count("1"), 2)
    check(S, "D1 the C_30 model (n_6 = n_10 = n_15 = 1, n_30 = -1) is rho(A) = min(|A|, 2), "
             "the rank function of U_{2,3}", ok)

    # D2: on B_3 every Ingleton form follows from the pair laws
    laws3 = boolean_laws(3)
    forms = dedupe(ingleton_form(3, A) for A in itertools.product(range(8), repeat=4))
    allin = all(cone_member(laws3, fm)[0] for fm in forms)
    check(S, "D2 Boolean lattice B_3 (C_30): all %d distinct Ingleton forms lie in the pair-law cone"
          % len(forms), allin)

    # D3: on B_4 the Ingleton form at the four atoms does not; explicit model
    laws4 = boolean_laws(4)
    fm = ingleton_form(4, (1, 2, 4, 8))
    mem, _ = cone_member(laws4, fm)
    r34 = 4
    if mut == "vamos":
        r34 = 3
    rho = {0: 0}
    for A in range(1, 16):
        sz = bin(A).count("1")
        if sz == 1:
            rho[A] = 2
        elif sz == 2:
            rho[A] = r34 if A == 12 else 3
        else:
            rho[A] = 4
    poly = all(rho[A] <= rho[B] for A in range(16) for B in range(16) if A & B == A) and all(
        rho[A | B] + rho[A & B] <= rho[A] + rho[B] for A in range(16) for B in range(16))
    val = sum(fm[M - 1] * rho[M] for M in range(1, 16))
    check(S, "D3 Boolean lattice B_4 (C_210): the Ingleton form at the four prime-order subgroups is "
             "not in the pair-law cone; explicit law-abiding model with value -1",
          (not mem) and poly and val == -1, "value %d" % val)
    # the same model in zeta language: orders F(H_A) = 4 - rho(A) are >= 0
    check(S, "D4 the B_4 model has nonnegative formal zeta orders F(H_A) = 4 - rho(A) and F(G) = 0",
          all(4 - rho[A] >= 0 for A in range(16)) and 4 - rho[15] == 0)
    # third-order Mobius positivity also fails for it (so it is no abelian module)
    mob = {}
    for D in range(1, 16):
        # N_D = sum over A subset of D of (-1)^(|D|-|A|+1) * rho(complement-type hitting inversion)
        tot = 0
        for A in range(16):
            if A & D == A:
                tot += (-1) ** (bin(D).count("1") - bin(A).count("1")) * (rho[15] - rho[15 ^ A])
        mob[D] = tot
    recon = all(rho[A] == sum(mob[D] for D in range(1, 16) if D & A) for A in range(16))
    check(S, "D5 hitting decomposition rho(A) = sum_{D meets A} N_D reconstructs the model; some N_D < 0",
          recon and min(mob.values()) < 0, "min N_D = %d" % min(mob.values()))


# ----------------------------------------------------------------------------
# Section E: nonabelian census
# ----------------------------------------------------------------------------
def census(G, table, full, S, mut=None, ingleton=True):
    RC = RatChars(G, table)
    names = RC.names
    dim = len(names)
    check(S, "E[%s] rational table orthogonal and complete; fixed dimensions integral" % G.name,
          RC.ok_orth and RC.ok_complete and RC.ok_int)
    gens_raw, kinds = RC.law_generators()
    genuine = all(min(v) >= 0 for v in gens_raw)
    check(S, "E[%s] every Quotient and Compositum character is genuine (%d law instances)"
          % (G.name, len(gens_raw)), genuine)
    gens = dedupe(gens_raw)
    members = {}
    for i, x in enumerate(names):
        if x == "1":
            continue
        e = [0] * dim
        e[i] = 1
        members[x] = cone_member(gens, e)[0]
    info("DED-T1 %-8s %d subgroups, %d distinct law characters; in the pair-law cone: %s; not: %s"
         % (G.name, len(G.subs), len(gens),
            ", ".join(x for x in members if members[x]) or "-",
            ", ".join(x for x in members if not members[x]) or "-"))

    # certificates for non-members: integer order vectors obeying every law
    certs = {}
    for i, x in enumerate(names):
        if x == "1" or members[x]:
            continue
        found = None
        for y in itertools.product((0, 1, 2, -1), repeat=dim - 1):
            yy = (0,) + y
            if yy[i] >= 0:
                continue
            if all(sum(a * b for a, b in zip(yy, g)) >= 0 for g in gens):
                found = yy
                break
        certs[x] = found
    okc = all(certs[x] is not None for x in certs)
    check(S, "E[%s] each irreducible outside the pair-law cone has an explicit law-abiding order vector "
             "with a negative entry" % G.name, okc,
          "; ".join("%s: %s" % (x, certs[x]) for x in certs))
    for x in certs:
        info("   certificate %-8s %-10s orders %s on %s" % (G.name, x, certs[x], names))

    # third mixed differences pi_1 - sum pi_{H_i} + sum pi_{<H_i,H_j>} - pi_{<H_1,H_2,H_3>}.
    # They are genuine on pairwise permutable triples (H_i H_j = H_j H_i), where the
    # averaging idempotents commute, and need not be genuine otherwise.
    ns3 = len(G.subs)
    BASE3 = 16
    BIAS3 = sum((1 << (BASE3 - 1)) << (BASE3 * k) for k in range(dim))
    P3 = [sum(v[k] << (BASE3 * k) for k in range(dim)) for v in RC.vec]
    J3 = G.join
    size = [len(H) for H in G.subs]
    every = (mut == "permutable")
    permutable = [[every or size[J3[a][b]] * size[G.meet[a][b]] == size[a] * size[b] for b in range(ns3)]
                  for a in range(ns3)]
    triv3 = P3[G.sidx[frozenset((G.e,))]]
    top3 = triv3 + BIAS3
    M3 = G.meet
    seen3 = ({}, {})
    sharp3 = {}
    cnt3 = [0, 0]
    for a in range(ns3):
        Ja, pa = J3[a], permutable[a]
        for b in range(a + 1, ns3):
            jab = Ja[b]
            Jb, Jab, pb, pab = J3[b], J3[jab], permutable[b], pa[b]
            base = top3 - P3[a] - P3[b] + P3[jab]
            for c in range(b + 1, ns3):
                val = base - P3[c] + P3[Ja[c]] + P3[Jb[c]] - P3[Jab[c]]
                which = 0 if (pab and pa[c] and pb[c]) else 1
                cnt3[which] += 1
                if val not in seen3[which]:
                    seen3[which][val] = (a, b, c)
                if which == 0:
                    # sharp form: pi_1 replaced by pi_N, N the intersection of the three subgroups
                    sval = val - triv3 + P3[M3[M3[a][b]][c]]
                    if sval not in sharp3:
                        sharp3[sval] = (a, b, c)
    mask3 = (1 << BASE3) - 1

    def negatives(table3):
        return sum(1 for val in table3
                   if min(((val >> (BASE3 * k)) & mask3) - (1 << (BASE3 - 1)) for k in range(dim)) < 0)

    bad_perm, bad_other = negatives(seen3[0]), negatives(seen3[1])
    check(S, "E[%s] third mixed difference is a genuine character on all %d pairwise permutable triples "
             "of subgroups (%d distinct characters)" % (G.name, cnt3[0], len(seen3[0])), bad_perm == 0,
          "other triples: %d, distinct characters %d, of which %d have a negative multiplicity"
          % (cnt3[1], len(seen3[1]), bad_other))
    # The sharp form is a law of modules as well.  Is it a new law, or a consequence of the pair laws?
    sharp_vecs = [tuple(((val >> (BASE3 * k)) & mask3) - (1 << (BASE3 - 1)) for k in range(dim)) for val in sharp3]
    sharp_nz = [v for v in sharp_vecs if any(v)]
    gens_q = dedupe([v for v, k in zip(gens_raw, kinds) if k[0] == "Q"])
    cone3 = gens_q if mut == "sharpq" else gens
    bad_sharp = sum(1 for v in sharp_vecs if min(v) < 0)
    out_pair = sum(1 for v in sharp_nz if not cone_member(cone3, v)[0])
    out_quot = sum(1 for v in sharp_nz if not cone_member(gens_q, v)[0])
    check(S, "E[%s] sharp third mixed difference (relative to the common intersection): all %d distinct nonzero "
             "characters on pairwise permutable triples are genuine and lie in the pair-law cone"
          % (G.name, len(sharp_nz)), bad_sharp == 0 and out_pair == 0,
          "negative: %d, outside the pair-law cone: %d, outside the Quotient-only cone: %d"
          % (bad_sharp, out_pair, out_quot))

    if not ingleton:
        return members, certs, [], gens, names

    # Ingleton characters
    ns = len(G.subs)
    BASE = 16
    BIAS = sum((1 << (BASE - 1)) << (BASE * k) for k in range(dim))
    P = [sum(v[k] << (BASE * k) for k in range(dim)) for v in RC.vec]
    J = G.join
    seen = {}
    reps = G.sub_reps
    brange = range(ns)
    count = 0
    swap = (mut == "ingleton")
    for a in reps:
        Ja = J[a]
        Pa = P[a]
        for b in brange:
            jab = Ja[b]
            Jb = J[b]
            Jab = J[jab]
            base = Pa + P[b] - P[jab] + BIAS
            for c in range(ns):
                jac = Ja[c]
                jbc = Jb[c]
                jabc = Jab[c]
                Jc = J[c]
                part = base + P[jabc] - P[jac] - P[jbc]
                for d in range(c, ns):
                    if swap:
                        val = part + P[Jab[d]] - P[Jc[d]] - P[Ja[d]] + P[Jb[d]]
                    else:
                        val = part + P[Jab[d]] + P[Jc[d]] - P[Ja[d]] - P[Jb[d]]
                    count += 1
                    if val not in seen:
                        seen[val] = (a, b, c, d)
    vecs = {}
    neg = 0
    mask = (1 << BASE) - 1
    for val, wit in seen.items():
        v = tuple(((val >> (BASE * k)) & mask) - (1 << (BASE - 1)) for k in range(dim))
        if min(v) < 0:
            neg += 1
        vecs[v] = wit
    check(S, "E[%s] Ingleton characters are genuine on all %d subgroup 4-tuples (first subgroup over "
             "class representatives, third <= fourth by index): %d distinct characters" % (G.name, count, len(vecs)),
          neg == 0, "%d with a negative multiplicity" % neg)
    outside = []
    for v, wit in vecs.items():
        if not any(v):
            continue
        if not cone_member(gens, v)[0]:
            outside.append((v, wit))
    info("INGLETON %-8s %d distinct nonzero Ingleton characters; outside the pair-law cone: %d"
         % (G.name, sum(1 for v in vecs if any(v)), len(outside)))
    for v, wit in outside[:6]:
        info("   outside: %s  subgroup orders %s" % (dict(zip(names, v)), [len(G.subs[i]) for i in wit]))
    return members, certs, outside, gens, names


def section_e(full, mut=None):
    S = "E"
    out = {}
    G3 = Group("SL2(3)", sl2(3), mat_mul(3), key_order)
    check(S, "E0 SL_2(3) has 15 subgroups", len(G3.subs) == 15, str(len(G3.subs)))
    out["SL2(3)"] = census(G3, RAT_SL23, full, S, mut=mut if mut == "sharpq" else None)
    GA = build_a5()
    out["A5"] = census(GA, RAT_A5, full, S, mut=mut)
    m, c, o, g, nm = out["A5"]
    check(S, "E1 A_5: psi_6, chi_4 and chi_5 all lie in the pair-law cone (DED-T1 prediction of the "
             "Dream Seat) and no Ingleton character lies outside it", all(m.values()) and not o)
    if mut in (None, "s5table"):
        tbl5 = RAT_S5
        if mut == "s5table":
            tbl5 = {k: dict(v) for k, v in RAT_S5.items()}
            tbl5["4'"][-2] = 2
        GS = Group("S5", list(itertools.permutations(range(5))), perm_mul, key_signed_order)
        check(S, "E6 S_5 has 156 subgroups in 19 classes", len(GS.subs) == 156 and len(GS.sub_reps) == 19,
              "%d, %d" % (len(GS.subs), len(GS.sub_reps)))
        if mut == "s5table":
            RC = RatChars(GS, tbl5)
            check(S, "E[S5] rational table orthogonal and complete; fixed dimensions integral",
                  RC.ok_orth and RC.ok_complete and RC.ok_int)
            return out
        out["S5"] = census(GS, tbl5, full, S, ingleton=full)
        m5, c5, o5, g5, nm5 = out["S5"]
        RC = RatChars(GS, tbl5)
        raw, kinds = RC.law_generators()
        gq = dedupe([v for v, k in zip(raw, kinds) if k[0] == "Q"])
        gc = dedupe([v for v, k in zip(raw, kinds) if k[0] == "C"])
        inq, inc = {}, {}
        for i, x in enumerate(nm5):
            if x == "1":
                continue
            e = [0] * len(nm5)
            e[i] = 1
            inq[x] = cone_member(gq, e)[0]
            inc[x] = cone_member(gc, e)[0]
        check(S, "E7 S_5: every nontrivial irreducible lies in the pair-law cone; the Quotient-only cone "
                 "misses exactly 4' and 5, which the Compositum clause supplies"
                 + ("; no Ingleton character lies outside the cone" if full else ""),
              all(m5.values()) and not o5
              and sorted(x for x in inq if not inq[x]) == ["4'", "5"] and inc["4'"] and inc["5"],
              "Quotient-only: %s; Compositum-only: %s"
              % (", ".join(x for x in inq if inq[x]), ", ".join(x for x in inc if inc[x])))
        # explicit identities
        by = lambda n: [k for k, H in enumerate(GS.subs) if len(H) == n]
        top = by(120)[0]
        a5 = by(60)[0]
        s4 = by(24)[0]
        f20 = by(20)[0]
        a4 = GS.meet[s4][a5]
        d5 = GS.meet[f20][a5]
        c5s = [k for k in by(5) if GS.subs[k] <= GS.subs[f20]]
        V = RC.vec
        unit = lambda x: tuple(1 if y == x else 0 for y in nm5)
        sub = lambda *terms: tuple(sum(c * V[k][j] for c, k in terms) for j in range(len(nm5)))
        ids = [
            sub((1, a5), (-1, top)) == unit("sgn"),
            sub((1, s4), (-1, top)) == unit("4"),
            sub((1, a4), (1, top), (-1, s4), (-1, a5)) == unit("4'"),
            sub((1, d5), (1, top), (-1, f20), (-1, a5)) == unit("5"),
            sub((1, f20), (-1, top)) == unit("5'"),
            len(c5s) == 1 and sub((1, c5s[0]), (-1, d5)) == tuple(2 * t for t in unit("6")),
            len(GS.subs[a4]) == 12 and len(GS.subs[d5]) == 10,
        ]
        check(S, "E8 S_5 identities: sgn = pi(A5)-pi(S5), 4 = pi(S4)-pi(S5), 4' = C(S4,A5), 5 = C(F20,A5), "
                 "5' = pi(F20)-pi(S5), 2*6 = pi(C5)-pi(D5)", all(ids), str(ids))
    if full or mut in ("sl25table", "cert"):
        tbl = RAT_SL25
        if mut == "sl25table":
            tbl = {k: dict(v) for k, v in RAT_SL25.items()}
            tbl["4'"][3] = -1
        G5 = Group("SL2(5)", sl2(5), mat_mul(5), key_order)
        check(S, "E2 SL_2(5) has 76 subgroups in 12 classes", len(G5.subs) == 76 and len(G5.sub_reps) == 12,
              "%d, %d" % (len(G5.subs), len(G5.sub_reps)))
        if mut == "sl25table":
            RC = RatChars(G5, tbl)
            check(S, "E[SL2(5)] rational table orthogonal and complete; fixed dimensions integral",
                  RC.ok_orth and RC.ok_complete and RC.ok_int)
            return out
        out["SL2(5)"] = census(G5, tbl, full, S)
        m, c, o, g, nm = out["SL2(5)"]
        check(S, "E3 SL_2(5): 6' lies in the pair-law cone; psi_2 = 2+2' and 4' do not",
              m["6'"] and not m["psi2=2+2'"] and not m["4'"])
        # hand certificates of the report, faithful coordinates (psi_2, 4', 6')
        hand = {"4'": (0, 0, 0, 0, 2, -1, 1), "psi2=2+2'": (0, 0, 0, 0, -1, 1, 1)}
        if mut == "cert":
            hand["4'"] = (0, 0, 0, 0, 2, -1, 0)
        okh = all(all(sum(a * b for a, b in zip(y, gg)) >= 0 for gg in g) for y in hand.values())
        check(S, "E4 SL_2(5): the formal orders (psi_2, 4', 6') = (2, -1, 1) and (-1, 1, 1) obey every "
                 "Quotient and Compositum law", okh)
        fa = sorted(set((v[4], v[5], v[6]) for v in g if (v[4], v[5], v[6]) != (0, 0, 0)))
        facets = all(c6 >= a2 and c6 >= b4 - a2 and a2 >= 0 and b4 >= 0 for a2, b4, c6 in fa)
        check(S, "E5 SL_2(5): faithful parts of all law characters satisfy 6' >= psi_2 and "
                 "6' >= 4' - psi_2 (the four dual inequalities of the report)", facets, str(fa))
    return out


# ----------------------------------------------------------------------------
# Section F: Tate phases
# ----------------------------------------------------------------------------
def B2(t):
    t = Fr(t)
    t = t - (t.numerator // t.denominator)
    return t * t - t + Fr(1, 6)


def section_f(mut=None):
    S = "F"
    ok = True
    for n in range(1, 41):
        for k in range(n):
            for m in range(1, 41):
                lhs = any((k + j * n) % m == 0 for j in range(m))
                g = m if mut == "kummer" else gcd(m, n)
                if lhs != (k % g == 0):
                    ok = False
    check(S, "F1 Kummer lemma on the Tate lattice: m | k + j n is solvable iff gcd(m, n) | k "
             "(n, m <= 40)", ok)
    ok = True
    for n in range(1, 31):
        for k in range(n):
            t = Fr(k, n)
            for b in range(1, 13):
                if sum(B2(t + Fr(j, b)) for j in range(b)) != B2(b * t) / b:
                    ok = False
    check(S, "F2 Bernoulli distribution: sum_j B_2(t + j/b) = B_2(b t)/b (etale isogeny rule "
             "(n, t) -> (n/b, b t))", ok)
    ok = True
    for n in range(1, 61):
        for k in range(n):
            e = n // gcd(n, k)
            mean = sum(B2(Fr(m * k, n)) for m in range(e)) / e
            want = Fr(1, 6 * e) if mut == "mean" else Fr(1, 6 * e * e)
            if mean != want or Fr(n, 2) * mean != Fr(gcd(n, k) ** 2, 12 * n) and mut != "mean":
                ok = False
    check(S, "F3 mean over multiples: (1/e) sum_m B_2(m k/n) = 1/(6 e^2), so the mean local height "
             "is gcd(n,k)^2 log Nv/(12 n) (n <= 60)", ok)
    ok = True
    eq = True
    for n in range(1, 13):
        for k in range(n):
            e = n // gcd(n, k)
            for N in range(1, 13):
                tot = sum(B2(Fr((i - j) * k, n)) for i in range(N) for j in range(N))
                bound = Fr(N * N, 3 * e * e) if mut == "fejer" else Fr(N * N, 6 * e * e)
                if tot < bound:
                    ok = False
                if N % e == 0 and tot != Fr(N * N, 6 * e * e):
                    eq = False
    check(S, "F4 Fejer positivity: sum_{i,j<=N} B_2((i-j)t) >= N^2/(6 e^2), with equality when e | N",
          ok and eq)
    ok = True
    for p in (3, 5, 7, 11, 13):
        tot = sum(B2(Fr(i, p)) for i in range(1, p))
        ok = ok and tot == Fr(1 - p, 6 * p) and all(B2(Fr(p * i, p)) == Fr(1, 6) for i in range(1, p))
    ok = ok and B2(Fr(1, 2)) == Fr(-1, 12) == Fr(1, 6) - Fr(1, 4) and B2(Fr(1, 3)) + B2(Fr(2, 3)) == Fr(-1, 9)
    check(S, "F5 B5 pattern: phases i/p sum to (1-p)/(6p) < 0; after multiplication by p every phase "
             "is 0; B_2(1/2) = 1/6 - 1/4 = -1/12; doubling does not repair phase 1/3", ok)
    # ramification index of the Kummer extension: the value group generated by n/m and k/m
    ok = True
    for n in range(1, 25):
        for k in range(n):
            for m in range(1, 25):
                both = len({(a * n + b * k) % m for a in range(m) for b in range(m)})
                tors = len({(a * n) % m for a in range(m)})
                if both != m // gcd(m, gcd(n, k)) or tors != m // gcd(m, n):
                    ok = False
                if both % tors != 0 or both // tors != gcd(m, n) // gcd(m, gcd(n, k)):
                    ok = False
            e = n // gcd(n, k)
            both = len({(a * n + b * k) % n for a in range(n) for b in range(n)})
            if both != e:
                ok = False
    check(S, "F6 Kummer ramification: adjoining the m-th roots of q and u gives value group index "
             "m/gcd(m,n,k) against m/gcd(m,n) for q alone; at m = n the quotient is the phase "
             "denominator e = n/gcd(n,k) (n, m <= 24)", ok)
    ok = all(sum((i - j) ** 2 for i in range(N) for j in range(N)) * 6 == N * N * (N * N - 1)
             for N in range(1, 61))
    check(S, "F7 energy identity: sum_{i != j <= N} (i-j)^2 = N^2 (N^2-1)/6 (N <= 60)", ok)
    import math
    ok = True
    worst = None
    const = Fr(1, 8) if mut == "pdconst" else Fr(1, 72)
    for num, den in [(1, kk) for kk in range(1, 41)] + [(2, 3), (3, 4), (5, 7), (9, 10), (99, 100)]:
        eta = Fr(num, den)
        N = -((-2 * den) // num)                     # ceil(2/eta)
        if not (Fr(2) / eta <= N < Fr(3) / eta and N >= 2):
            ok = False
        L3 = Fr(math.ceil(math.log(3.0 * den / num) * 1000) + 1, 1000)   # rational upper bound for log(3/eta)
        if not (math.log(N) < float(L3)):
            ok = False
        for extra in (0, 1, 50, 100000):
            h = 77 + 12 * L3 + extra
            delta = eta * h
            energy = Fr(6, N * N * (N * N - 1)) * (Fr(N * N, 12) * delta - Fr(N, 12) * h
                                                   - Fr(N, 2) * L3 - Fr(16, 5) * N)
            closed = (delta - (h + 6 * L3 + Fr(192, 5)) / N) / (2 * (N * N - 1))
            if energy != closed or closed < const * eta ** 3 * h:
                ok = False
            ratio = closed / (eta ** 3 * h)
            if worst is None or ratio < worst:
                worst = ratio
    check(S, "F8 phase-denominator bound: the energy inequality equals "
             "[delta - (h + 6 log N + 192/5)/N]/(2(N^2-1)); with N = ceil(2/eta), delta >= eta h and "
             "h >= 77 + 12 log(3/eta) it is at least eta^3 h/72 (45 values of eta)", ok,
          "smallest ratio to eta^3 h on the grid: %s" % (float(worst) if worst is not None else None))


# ----------------------------------------------------------------------------
# Section G: Row 18 configurations
# ----------------------------------------------------------------------------
def matroid_rank(forms):
    n = len(forms)
    rk = {}
    for M in range(1 << n):
        rows = [forms[i] for i in range(n) if M >> i & 1]
        rk[M] = rank_fr(rows) if rows else 0
    return rk


def section_g(mut=None):
    S = "G"
    U34 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
    SPL = [(1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1)]

    def analyse(forms):
        rk = matroid_rank(forms)
        n = len(forms)
        full = (1 << n) - 1
        r = rk[full]
        connected = not any(rk[M] + rk[full ^ M] == r for M in range(1, full))
        worst = None
        for M in range(1, full):
            # flats only
            if any(rk[M | (1 << i)] == rk[M] for i in range(n) if not M >> i & 1):
                continue
            slope = Fr(bin(M).count("1"), n) - Fr(rk[M], r)
            if worst is None or slope > worst[0]:
                worst = (slope, M)
        return connected, worst

    c1, w1 = analyse(U34)
    c2, w2 = analyse(SPL)
    stable2 = w2[0] < 0
    if mut == "split":
        stable2 = True
    check(S, "G1 X,Y,Z,X+Y+Z: connected and stable (every proper flat has |F|/4 < rk F/3)",
          c1 and w1[0] < 0, "worst excess %s" % w1[0])
    check(S, "G2 X,Y,X+Y,Z: disconnected (Z is a coloop) and unstable; the destabilising flat is "
             "{X,Y,X+Y} with 3/4 > 2/3", (not c2) and (not stable2) and w2 == (Fr(1, 12), 0b0111),
          "worst excess %s at mask %s" % (w2[0], bin(w2[1])))

    def padic(x, p):
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        return v

    ok = True
    for a, b in ((7, 12), (25, 27), (32, 49), (121, 128)):
        x = (a, b, a * b)
        H = a * b
        lhs = Fr(a * b * a * b, H ** 3)                      # frame X, Y, Z at infinity
        for p in prime_factors(a * b):
            if a % p == 0:
                lhs *= Fr(1, p ** (2 * padic(a, p)))         # frame X, X+Y, Z
            else:
                lhs *= Fr(1, p ** (2 * padic(b, p)))         # frame Y, X+Y, Z
        ok = ok and lhs == Fr(1, H ** 3)
        bound = min(a, b)
        small = any(y1 * x[0] + y2 * x[1] + y3 * x[2] == 0
                    for y1 in range(-bound + 1, bound) for y2 in range(-bound + 1, bound)
                    for y3 in range(-3, 4) if (y1, y2, y3) != (0, 0, 0))
        ok = ok and not small
    check(S, "G3 split witness x = (a, b, ab): the frame product over the primes of ab is exactly "
             "H(x)^-3, and no normal with |y1|, |y2| < min(a, b) exists", ok)
    ok = True
    for a, b in ((3, 5), (7, 9), (8, 13), (11, 16)):
        z = (a * a, a * b, b * (a + b))
        if mut == "conic":
            z = (a * a, a * b, b * b)
        ok = ok and sum(z) == (a + b) ** 2 and z[0] * z[2] - z[0] * z[1] - z[1] * z[1] == 0
        m = max(a, b)
        small = any(y1 * z[0] + y2 * z[1] + y3 * z[2] == 0
                    for y1 in range(-m + 1, m) for y2 in range(-m + 1, m) for y3 in range(-m + 1, m)
                    if (y1, y2, y3) != (0, 0, 0))
        ok = ok and not small
    check(S, "G4 connected witness z = (a^2, ab, b(a+b)) of errata row 176: X+Y+Z = (a+b)^2, the "
             "conic XZ - XY - Y^2 vanishes, no normal of house < max(a, b)", ok)


# ----------------------------------------------------------------------------
# Section W: Gram matrix and eigenvalue gap of bundle 01b section 1.41
# ----------------------------------------------------------------------------
def section_w(mut=None):
    S = "W"
    ok = True
    for p in (2, 3, 5, 7):
        for h in (1, 2, 3):
            n = p + 1
            diag = Fr(p, p + 1) ** h
            off = Fr(-1, p + 1) ** h
            M = [[diag if i == j else off for j in range(n)] for i in range(n)]
            rk = rank_fr(M)
            want = n if (h >= 2 or mut == "gram") else p
            if rk != want:
                ok = False
            if diag - off == 0 or (diag + p * off == 0) != (h == 1):
                ok = False
    check(S, "W1 Gram matrix of the projected Hecke slots: rank p for h = 1, rank p+1 for h >= 2 "
             "(eigenvalues a-b and a+pb)", ok)
    ok = all((p + 1) ** 2 > 4 * p and (p * p + p) ** 2 != 4 * p ** 3 for p in range(2, 5000))
    check(S, "W2 eigenvalue gap: p + 1 > 2 sqrt(p) and p^2 + p != 2 p sqrt(p) for 2 <= p < 5000", ok)


# ----------------------------------------------------------------------------
# driver
# ----------------------------------------------------------------------------
MUTATION_LIST = [
    ("M01 A_5 table with chi_3(5B) = phi", "A", "table", "A1"),
    ("M02 theta replaced by chi_3 - chi_4", "A", "theta", "A3"),
    ("M03 degree-37 character with coefficient 4 on chi_5", "A", "chi37", "A6"),
    ("M04 witness (1,1,1,-1,0) claimed to have R_37 = -1", "A", "r37", "A7"),
    ("M05 C_30 model without n_6", "B", "countermodel", "B2"),
    ("M06 claim that n_30 lies in the pair-law cone", "B", "c30member", "B3"),
    ("M07 S_3 with a repeated reflection", "C", "s3", "C1"),
    ("M08 B_4 model with r(34) = 3", "D", "vamos", "D3"),
    ("M09 Ingleton expression with two terms swapped (A_5)", "E", "ingleton", "E[A5] Ingleton"),
    ("M10 SL_2(5) table with 4'(order 3) = -1", "E", "sl25table", "E[SL2(5)] rational"),
    ("M11 SL_2(5) certificate (2,-1,0)", "E", "cert", "E4"),
    ("M12 Kummer lemma with gcd(m, n) replaced by m", "F", "kummer", "F1"),
    ("M13 mean over multiples 1/(6e)", "F", "mean", "F3"),
    ("M14 Fejer bound N^2/(3 e^2)", "F", "fejer", "F4"),
    ("M15 split configuration claimed stable", "G", "split", "G2"),
    ("M16 conic witness with Z = b^2", "G", "conic", "G4"),
    ("M17 Gram matrix claimed nonsingular for h = 1", "W", "gram", "W1"),
    ("M18 S_5 table with 4'(transposition) = 2", "E", "s5table", "E[S5] rational"),
    ("M19 phase-denominator bound claimed with constant 1/8", "F", "pdconst", "F8"),
    ("M20 third mixed difference claimed on all triples of subgroups (A_5)", "E", "permutable", "E[A5] third"),
    ("M21 sharp third differences claimed to follow from the Quotient clause alone (SL_2(3))", "E", "sharpq",
     "E[SL2(3)] sharp"),
]


def run_section(sec, full, nmax, mut=None):
    if sec == "A":
        section_a(mut)
    elif sec == "B":
        section_b(nmax, mut)
    elif sec == "C":
        section_c(mut)
    elif sec == "D":
        section_d(mut)
    elif sec == "E":
        section_e(full, mut)
    elif sec == "F":
        section_f(mut)
    elif sec == "G":
        section_g(mut)
    elif sec == "W":
        section_w(mut)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--full", action="store_true", help="include SL_2(5) and a larger cyclic range")
    ap.add_argument("--only", default="", help="comma-separated section letters")
    ap.add_argument("--no-mutations", action="store_true")
    args = ap.parse_args()
    secs = [s for s in "ABCDEFGW" if not args.only or s in args.only.split(",")]
    nmax = 3000 if args.full else 700
    t0 = time.time()
    for sec in secs:
        t1 = time.time()
        run_section(sec, args.full, nmax)
        info("section %s: %.1f s" % (sec, time.time() - t1))
    base = list(CHECKS)
    base_info = list(INFO)
    if not args.no_mutations:
        for name, sec, tag, target in MUTATION_LIST:
            if sec not in secs:
                continue
            if tag in ("sl25table", "cert") and not args.full:
                continue
            del CHECKS[:]
            del INFO[:]
            try:
                run_section(sec, args.full, min(nmax, 60) if sec == "B" else nmax, tag)
                hit = [c for c in CHECKS if c[1].startswith(target)]
                rejected = bool(hit) and any(not c[2] for c in hit)
            except Exception as exc:        # a mutation that crashes is not a rejection
                rejected = False
                name += " [exception %r]" % (exc,)
            MUTATIONS.append((name, rejected))
    del CHECKS[:]
    CHECKS.extend(base)
    for sec, name, ok, detail in CHECKS:
        print("%s  %s%s" % ("PASS" if ok else "FAIL", name, ("  [" + detail + "]") if detail and (not ok or sec in "BDEFG") else ""))
    print()
    for line in base_info:
        print(line)
    print()
    for name, rej in MUTATIONS:
        print("%s  %s" % ("REJECTED" if rej else "ACCEPTED (bad)", name))
    npass = sum(1 for c in CHECKS if c[2])
    nrej = sum(1 for m in MUTATIONS if m[1])
    mode = "full" if args.full else "default"
    print()
    print("SUMMARY mode=%s checks %d/%d mutations %d/%d seconds %.1f"
          % (mode, npass, len(CHECKS), nrej, len(MUTATIONS), time.time() - t0))
    okall = npass == len(CHECKS) and nrej == len(MUTATIONS)
    print("RESULT %s" % ("OK" if okall else "FAILED"))
    return 0 if okall else 1


if __name__ == "__main__":
    sys.exit(main())
