#!/usr/bin/env python3
"""Stress-test verifier for the Wave 20 hostile referee audit of openai/math
Family 384 (ERH for Dedekind zeta functions) and three Family 382 corollaries
(Schanuel, Mumford-Tate, odd zeta values) at commit 0a7d702b.

Standard library only.  Exact arithmetic unless a check is marked "float".

Stages
  A  custody        SHA-256 of the staged manuscripts, of the statements TAR and
                    of four archive members (each part runs only if its path exists)
  B  heilbronn_a5   A_5 built from permutations; character table certified by the
                    class-algebra identity; every monomial row (U, lambda);
                    the Heilbronn cone and the virtual pole (1,1,1,-1,0)
  C  heilbronn_2a5  the same for 2.A_5 = SL(2,5); virtual pole of an icosahedral doublet
  D  quintic_41959  discriminant, total reality and A_5 cycle types of the quintic
  E  crossing       Pascal / Cauchy-Binet unimodularity, the delta-shift identity and
                    the fermionic state count behind the shifted crossing theorem
  F  dwork          valuations of Dwork's splitting function, the root of unity E(1),
                    Legendre's formula, the Bose and Fermi constants
  G  prices         soft direct-sum law, superadditivity of geometric means of
                    flattening ranks, Schoenhage consistency of three-site prices
  H  frontend       Gaussian isolation of an off-line zero, decoy dichotomy,
                    exponent bookkeeping of the square-root barrier, a prime band sum
  I  lean_receipts  recorded import-closure scan receipts (only if the directory exists)
  J  bridge         exact extreme rays of the Heilbronn cones of A_5 and 2.A_5, the join-meet
                    and quotient characters of Dedekind's conjecture, the four-point forms
                    Q_2 and Q_3, thresholds, the Ellenberg-Venkatesh exponent grid
  K  erh_bridge     upstream declarations consumed by an adapter to the archive ERH statement,
                    comparator coverage, frozen interface digests (each part only if present)
  M  mutations      planted adversarial alterations; each must be detected

Exit status 0 if and only if every check passes and every mutation is detected.
"""
import argparse
import cmath
import hashlib
import itertools
import json
import math
import os
import sys
import tarfile
from fractions import Fraction as Fr

CHECKS = []


def check(stage, name, ok, detail=""):
    CHECKS.append((stage, name, bool(ok), str(detail)))
    return bool(ok)


# ----------------------------------------------------------------------------
# A. custody
# ----------------------------------------------------------------------------
PIN = "0a7d702ba75db81ba09de7600adeefcd637588c1"
SUFFIX = "-December-11-2026/build/main.tex"
MANUSCRIPTS = {
    "The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions":
        ("7231eac3da04b6f8792231b635667fc9b011441e90845778a89990e4068f2916", 11823),
    "Schanuels-conjecture":
        ("218a8c9d38e1e45471a53dfa1a6af6c65a326044dfc7270b7ccad92f01df1339", 1877),
    "The-Mumford-Tate-conjecture-for-abelian-varieties":
        ("cec25fbb8b544ac480f825ecb022b84359295c1e5a9f9f9bbfd8794d1ff8289c", 1725),
    "Algebraic-independence-of-odd-zeta-values":
        ("8926d8010bab95f3323a47235a1eb4ebc5da514a67d92d0773b35387dfb0a6ca", 1706),
    "Monodromy-and-algebraic-relations-among-periods":
        ("b0c0509595cf158f7e3b9b899a7c7e4a90856951845668f02911aaa53deb5bfd", 10231),
    "The-conjectures-of-Leopoldt-and-Gross-Kuzmin":
        ("dd6de4c3a95a5da486217122971425c2b0197d088c560a6e9a50491f53c12ab4", 7696),
    "The-p-adic-Schanuel-conjecture":
        ("468e894c7680fa9ad403f9ec79f5a1a415cb226aeb391cfb5befaafb0802c83b", 13705),
    "Adelic-comparison-for-tensors-and-Hodge-filtrations":
        ("d64a5cd89ef50873c2619a3e85d5bc05fe3cc1f5b1ad7ab1a95e39b751949f9c", 16844),
    "Arithmetic-tensor-geometry":
        ("e2535996d9b9d318fd527f56fff8e0480a20027220c37a196bc02f98a44dee23", 8156),
}
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
ARCHIVE_MEMBERS = {
    "ExtendedRiemannHypothesis.lean": "babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f",
    "ArtinHolomorphy.lean": "0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84",
    "DedekindConjecture.lean": "80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4",
    "ClassGroupsAndFields.lean": "f9639ab93cd0eabaa42d1cdc0296d9b809e9c266a888864785048431947370af",
}


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def digest_matches(data, want):
    return sha256_bytes(data) == want


def stage_custody(staged, tar_path):
    info = {"staged": False, "tar": False}
    if staged and os.path.isdir(staged):
        info["staged"] = True
        for stem, (want, nlines) in sorted(MANUSCRIPTS.items()):
            path = os.path.join(staged, stem + SUFFIX)
            if not os.path.isfile(path):
                check("A", "manuscript present: " + stem, False, path)
                continue
            data = open(path, "rb").read()
            check("A", "sha256 " + stem, digest_matches(data, want), sha256_bytes(data))
            check("A", "line count " + stem, data.count(b"\n") in (nlines, nlines - 1), data.count(b"\n"))
    if tar_path and os.path.isfile(tar_path):
        info["tar"] = True
        data = open(tar_path, "rb").read()
        check("A", "sha256 statements TAR", digest_matches(data, TAR_SHA), sha256_bytes(data))
        with tarfile.open(tar_path) as tf:
            names = {os.path.basename(m.name): m for m in tf.getmembers() if m.isfile()}
            for name, want in sorted(ARCHIVE_MEMBERS.items()):
                if name not in names:
                    check("A", "archive member " + name, False, "missing")
                    continue
                blob = tf.extractfile(names[name]).read()
                check("A", "sha256 archive member " + name, digest_matches(blob, want), sha256_bytes(blob))
                if name == "ExtendedRiemannHypothesis.lean":
                    text = blob.decode("utf-8")
                    check("A", "archive ERH asks for zeros with 0 < Re s (no upper bound)",
                          "0 < s.re → Z s = 0 → s.re = 1 / 2" in text)
                    check("A", "archive ERH uses Z = (s - 1) * dedekindZeta on 1 < Re s",
                          "Z s = (s - 1) * NumberField.dedekindZeta F s" in text)
    return info


# ----------------------------------------------------------------------------
# Z[phi] arithmetic, phi^2 = phi + 1; an element is a pair (a, b) = a + b*phi
# ----------------------------------------------------------------------------
def zadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def zmul(x, y):
    a, b = x
    c, d = y
    return (a * c + b * d, a * d + b * c + b * d)


def zscale(k, x):
    return (k * x[0], k * x[1])


ONE = (1, 0)
PHI = (0, 1)
PHIC = (1, -1)          # 1 - phi, the conjugate of phi


def zint(k):
    return (k, 0)


# ----------------------------------------------------------------------------
# finite groups given by a multiplication table
# ----------------------------------------------------------------------------
class Group:
    def __init__(self, elements, mulfun):
        self.el = list(elements)
        self.idx = {g: i for i, g in enumerate(self.el)}
        n = len(self.el)
        self.n = n
        self.mul = [[self.idx[mulfun(a, b)] for b in self.el] for a in self.el]
        self.e = next(i for i in range(n) if all(self.mul[i][j] == j for j in range(n)))
        self.inv = [next(j for j in range(n) if self.mul[i][j] == self.e) for i in range(n)]
        self.cls = [None] * n
        self.classes = []
        for g in range(n):
            if self.cls[g] is None:
                orb = sorted({self.mul[self.mul[x][g]][self.inv[x]] for x in range(n)})
                for h in orb:
                    self.cls[h] = len(self.classes)
                self.classes.append(orb)

    def order(self, g):
        k, x = 1, g
        while x != self.e:
            x = self.mul[x][g]
            k += 1
        return k

    def closure(self, gens):
        seen = {self.e}
        stack = [self.e]
        while stack:
            x = stack.pop()
            for g in gens:
                y = self.mul[x][g]
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        return frozenset(seen)

    def subgroups(self):
        subs = {self.closure([])}
        for g in range(self.n):
            subs.add(self.closure([g]))
        for g, h in itertools.combinations(range(self.n), 2):
            subs.add(self.closure([g, h]))
        return subs

    def generators(self, sub):
        gens, cur = [], frozenset([self.e])
        for u in sorted(sub):
            if u not in cur:
                gens.append(u)
                cur = self.closure(gens)
        return gens

    def derived(self, sub):
        comm = {self.mul[self.mul[a][b]][self.inv[self.mul[b][a]]] for a in sub for b in sub}
        return self.closure(sorted(comm))


def linear_characters(G, sub, P, root):
    """All homomorphisms sub -> F_P^* (P - 1 divisible by the exponent of sub/sub')."""
    der = G.derived(sub)
    gens = G.generators(sub)
    choices = []
    for g in gens:
        k, x = 1, g
        while x not in der:
            x = G.mul[x][g]
            k += 1
        z = pow(root, (P - 1) // k, P)
        choices.append([pow(z, t, P) for t in range(k)])
    out = []
    for images in itertools.product(*choices):
        val = {G.e: 1}
        stack = [G.e]
        ok = True
        while stack and ok:
            x = stack.pop()
            for g, im in zip(gens, images):
                y = G.mul[x][g]
                v = val[x] * im % P
                if y in val:
                    if val[y] != v:
                        ok = False
                        break
                else:
                    val[y] = v
                    stack.append(y)
        if ok and len(val) == len(sub):
            out.append(val)
    return out, len(sub) // len(der)


def primitive_root(P):
    for z in range(2, P):
        if all(pow(z, (P - 1) // q, P) != 1 for q in (2, 3, 5)):
            return z
    raise ValueError


def phi_mod(P):
    for r in range(2, P):
        if (r * r - r - 1) % P == 0:
            return r
    raise ValueError


def monomial_rows(G, table, colof, P, subs):
    """Set of vectors (<chi|_U, lambda>)_chi over all subgroups U and linear lambda,
    computed in F_P; every entry is an integer in [0, chi(1)]."""
    root, r = primitive_root(P), phi_mod(P)
    red = [[(a + b * r) % P for (a, b) in row] for row in table]
    rows, bad, nsub, counted = set(), 0, 0, True
    for sub in subs:
        nsub += 1
        chars, index = linear_characters(G, sub, P, root)
        if len(chars) != index:
            counted = False
        inv_order = pow(len(sub), P - 2, P)
        for lam in chars:
            vec = []
            for k, row in enumerate(red):
                s = 0
                for u in sub:
                    s += row[colof[G.cls[u]]] * pow(lam[u], P - 2, P)
                m = s * inv_order % P
                if m > table[k][0][0]:
                    bad += 1
                vec.append(m)
            rows.add(tuple(vec))
    return rows, bad, nsub, counted


def class_algebra_ok(G, table, colof):
    """|G| chi(g) chi(h) = chi(1) sum_x chi(g x h x^-1) for all class representatives:
    exact in Z[phi]; characterises irreducible characters among class functions."""
    reps = [c[0] for c in G.classes]
    for row in table:
        deg = row[0][0]
        for g in reps:
            for h in reps:
                lhs = zscale(G.n, zmul(row[colof[G.cls[g]]], row[colof[G.cls[h]]]))
                acc = (0, 0)
                for x in range(G.n):
                    y = G.mul[G.mul[g][x]][G.mul[h][G.inv[x]]]
                    acc = zadd(acc, row[colof[G.cls[y]]])
                if lhs != zscale(deg, acc):
                    return False
    return True


def orthonormal_ok(G, table, colof):
    size = {}
    for c in G.classes:
        size[colof[G.cls[c[0]]]] = len(c)
    for i, a in enumerate(table):
        for j, b in enumerate(table):
            acc = (0, 0)
            for col, s in size.items():
                acc = zadd(acc, zscale(s, zmul(a[col], b[col])))   # all characters are real
            if acc != ((G.n, 0) if i == j else (0, 0)):
                return False
    return True


def dot(n, row):
    return sum(a * b for a, b in zip(n, row))


def in_cone(n, rows):
    for row in rows:
        if dot(n, row) < 0:
            return False
    return True


def theta_values(n, table):
    vals = []
    for col in range(len(table[0])):
        acc = (0, 0)
        for k, row in zip(n, table):
            acc = zadd(acc, zscale(k, row[col]))
        vals.append(acc)
    return vals


# --- A_5 -------------------------------------------------------------------
def build_a5():
    def even(p):
        return sum(1 for i in range(5) for j in range(i) if p[j] > p[i]) % 2 == 0
    els = [p for p in itertools.permutations(range(5)) if even(p)]
    G = Group(els, lambda p, q: tuple(p[q[i]] for i in range(5)))
    five_a = G.cls[G.idx[(1, 2, 3, 4, 0)]]
    colof = {}
    for ci, c in enumerate(G.classes):
        o = G.order(c[0])
        colof[ci] = {1: 0, 2: 1, 3: 2}.get(o, 3 if ci == five_a else 4)
    return G, colof


A5_TABLE = [
    [zint(1), zint(1), zint(1), zint(1), zint(1)],
    [zint(3), zint(-1), zint(0), PHI, PHIC],
    [zint(3), zint(-1), zint(0), PHIC, PHI],
    [zint(4), zint(0), zint(1), zint(-1), zint(-1)],
    [zint(5), zint(1), zint(-1), zint(0), zint(0)],
]
A5_WITNESS = (1, 1, 1, -1, 0)


def cone_stats(rows, table, box, dim):
    degs = [row[0][0] for row in table]
    cone = neg = 0
    fm_ok = pointed = True
    min_neg = None
    for n in itertools.product(box, repeat=dim):
        if not in_cone(n, rows):
            continue
        cone += 1
        t1 = dot(n, degs)
        if sum(k * k for k in n) > t1 * t1:
            fm_ok = False
        if t1 == 0 and any(n):
            pointed = False
        if min(n) < 0:
            neg += 1
            if min_neg is None or t1 < min_neg[0]:
                min_neg = (t1, n)
    return cone, neg, fm_ok, pointed, min_neg


def stage_a5(state):
    G, colof = build_a5()
    state["a5"] = (G, colof)
    check("B", "A_5 has 60 elements and class sizes 1,15,20,12,12",
          G.n == 60 and sorted(len(c) for c in G.classes) == [1, 12, 12, 15, 20])
    check("B", "A_5 table: class-algebra identity (exact, Z[phi])", class_algebra_ok(G, A5_TABLE, colof))
    check("B", "A_5 table: orthonormal rows (exact)", orthonormal_ok(G, A5_TABLE, colof))
    subs = G.subgroups()
    rows61, bad61, nsub, counted = monomial_rows(G, A5_TABLE, colof, 61, subs)
    rows181, bad181, _, _ = monomial_rows(G, A5_TABLE, colof, 181, subs)
    state["a5_rows"] = rows61
    check("B", "A_5 has 59 subgroups", nsub == 59, nsub)
    check("B", "linear characters counted: |Hom(U, C*)| = |U/U'| for every U", counted)
    check("B", "monomial multiplicities lie in [0, chi(1)] (mod 61 and mod 181)", bad61 == 0 and bad181 == 0)
    check("B", "monomial rows agree modulo 61 and modulo 181", rows61 == rows181, len(rows61))
    check("B", "regular row (1,3,3,4,5) and trivial row (1,0,0,0,0) present",
          (1, 3, 3, 4, 5) in rows61 and (1, 0, 0, 0, 0) in rows61)
    check("B", "index-5 row: zeta of the quintic field = zeta * L(chi_4)", (1, 0, 0, 1, 0) in rows61)
    w = A5_WITNESS
    check("B", "witness (1,1,1,-1,0): every monomial row is nonnegative", in_cone(w, rows61))
    vals = theta_values(w, A5_TABLE)
    check("B", "witness class values are (3,-1,0,3,3)", vals == [zint(3), zint(-1), zint(0), zint(3), zint(3)], vals)
    check("B", "witness: |Theta(g)| <= Theta(1) and sum n^2 = 4 <= 9",
          all(abs(v[0]) <= 3 and v[1] == 0 for v in vals) and sum(k * k for k in w) == 4)
    check("B", "witness: order of zeta_F/zeta = n(chi_4) = -1 (virtual pole), order of zeta_F = 0",
          w[3] == -1 and dot(w, (1, 0, 0, 1, 0)) == 0)
    cone, neg, fm_ok, pointed, min_neg = cone_stats(rows61, A5_TABLE, range(-2, 3), 5)
    state["a5_cone"] = (cone, neg, min_neg, len(rows61))
    check("B", "box [-2,2]^5: cone points with a negative coordinate exist", neg >= 1, (cone, neg, min_neg))
    check("B", "box [-2,2]^5: sum n^2 <= Theta(1)^2 on the whole cone (Heilbronn, Foote-Murty)", fm_ok)
    check("B", "box [-2,2]^5: Theta(1) = 0 forces Theta = 0 (off-line exclusion from ERH for the closure)", pointed)
    check("B", "no cone point with a negative coordinate has Theta(1) < 3 in the box",
          min_neg is not None and min_neg[0] == 3, min_neg)


# --- 2.A_5 = SL(2,5) ---------------------------------------------------------
def build_sl25():
    els = [(a, b, c, d) for a in range(5) for b in range(5) for c in range(5) for d in range(5)
           if (a * d - b * c) % 5 == 1]

    def mm(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a * e + b * g) % 5, (a * f + b * h) % 5, (c * e + d * g) % 5, (c * f + d * h) % 5)
    G = Group(els, mm)
    five_a = G.cls[G.idx[(1, 1, 0, 1)]]
    ten_a = G.cls[G.idx[(4, 4, 0, 4)]]
    colof = {}
    for ci, c in enumerate(G.classes):
        o = G.order(c[0])
        if o == 5:
            colof[ci] = 5 if ci == five_a else 6
        elif o == 10:
            colof[ci] = 7 if ci == ten_a else 8
        else:
            colof[ci] = {1: 0, 2: 1, 3: 2, 6: 3, 4: 4}[o]
    return G, colof


PM1 = (-1, 1)            # phi - 1
MPHI = (0, -1)           # -phi
SL25_TABLE = [
    [zint(1)] * 9,
    [zint(3), zint(3), zint(0), zint(0), zint(-1), PHI, PHIC, PHI, PHIC],
    [zint(3), zint(3), zint(0), zint(0), zint(-1), PHIC, PHI, PHIC, PHI],
    [zint(4), zint(4), zint(1), zint(1), zint(0), zint(-1), zint(-1), zint(-1), zint(-1)],
    [zint(5), zint(5), zint(-1), zint(-1), zint(1), zint(0), zint(0), zint(0), zint(0)],
    [zint(2), zint(-2), zint(-1), zint(1), zint(0), PM1, MPHI, PHIC, PHI],
    [zint(2), zint(-2), zint(-1), zint(1), zint(0), MPHI, PM1, PHI, PHIC],
    [zint(4), zint(-4), zint(1), zint(-1), zint(0), zint(-1), zint(-1), zint(1), zint(1)],
    [zint(6), zint(-6), zint(0), zint(0), zint(0), zint(1), zint(1), zint(-1), zint(-1)],
]


def stage_sl25(state):
    G, colof = build_sl25()
    state["sl25"] = (G, colof)
    check("C", "SL(2,5) has 120 elements and 9 classes of sizes 1,1,12,12,12,12,20,20,30",
          G.n == 120 and sorted(len(c) for c in G.classes) == [1, 1, 12, 12, 12, 12, 20, 20, 30])
    check("C", "SL(2,5) table: class-algebra identity (exact, Z[phi])", class_algebra_ok(G, SL25_TABLE, colof))
    check("C", "SL(2,5) table: orthonormal rows (exact)", orthonormal_ok(G, SL25_TABLE, colof))
    subs = G.subgroups()
    rows61, bad61, nsub, counted = monomial_rows(G, SL25_TABLE, colof, 61, subs)
    rows181, bad181, _, _ = monomial_rows(G, SL25_TABLE, colof, 181, subs)
    state["sl25_rows"] = rows61
    check("C", "SL(2,5) has 76 subgroups", nsub == 76, nsub)
    check("C", "linear characters counted for every subgroup", counted)
    check("C", "monomial multiplicities lie in [0, chi(1)] (mod 61 and mod 181)", bad61 == 0 and bad181 == 0)
    check("C", "monomial rows agree modulo 61 and modulo 181", rows61 == rows181, len(rows61))
    lifted = A5_WITNESS + (0, 0, 0, 0)
    check("C", "lifted A_5 witness passes every monomial row of 2.A_5", in_cone(lifted, rows61))
    degs = [row[0][0] for row in SL25_TABLE]
    best = None
    count = 0
    for rest in itertools.product(range(0, 3), repeat=8):
        n = rest[:5] + (-1,) + rest[5:]
        if in_cone(n, rows61):
            count += 1
            t1 = dot(n, degs)
            if best is None or (t1, n) < best:
                best = (t1, n)
    state["sl25_doublet"] = (count, best)
    check("C", "an icosahedral doublet can carry a virtual pole: cone point with n(chi_2) = -1 exists",
          count >= 1, (count, best))
    if best:
        n = best[1]
        vals = theta_values(n, SL25_TABLE)
        check("C", "minimal doublet-pole witness satisfies sum n^2 <= Theta(1)^2",
              sum(k * k for k in n) <= best[0] ** 2, (best, vals))
    cone, neg, fm_ok, pointed, min_neg = cone_stats(rows61, SL25_TABLE, range(-1, 2), 9)
    state["sl25_cone"] = (cone, neg, min_neg, len(rows61))
    check("C", "box [-1,1]^9: sum n^2 <= Theta(1)^2 on the whole cone", fm_ok, (cone, neg))
    check("C", "box [-1,1]^9: Theta(1) = 0 forces Theta = 0", pointed)


# ----------------------------------------------------------------------------
# D. the quintic t^5 - t^4 - 18 t^3 - 15 t^2 + 13 t + 3
# ----------------------------------------------------------------------------
QUINTIC = [3, 13, -15, -18, -1, 1]          # coefficients, constant term first


def det_bareiss(M):
    M = [row[:] for row in M]
    n = len(M)
    sign, prev = 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if swap is None:
                return 0
            M[k], M[swap] = M[swap], M[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def discriminant(f):
    n = len(f) - 1
    df = [i * f[i] for i in range(1, n + 1)]
    hi_f, hi_d = f[::-1], df[::-1]
    size = 2 * n - 1
    rows = []
    for i in range(n - 1):
        rows.append([0] * i + hi_f + [0] * (size - i - n - 1))
    for i in range(n):
        rows.append([0] * i + hi_d + [0] * (size - i - n))
    res = det_bareiss(rows)
    return (-1) ** (n * (n - 1) // 2) * res // f[-1]


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def poly_rem(a, b):
    a = a[:]
    while len(a) >= len(b) and any(a):
        q = a[-1] / b[-1]
        for i in range(len(b)):
            a[len(a) - len(b) + i] -= q * b[i]
        a.pop()
    while a and a[-1] == 0:
        a.pop()
    return a


def sturm_real_roots(f):
    p0 = [Fr(c) for c in f]
    p1 = [Fr(i * f[i]) for i in range(1, len(f))]
    chain = [p0, p1]
    while True:
        r = poly_rem(chain[-2], chain[-1])
        if not r:
            break
        chain.append([-c for c in r])

    def changes(signs):
        s = [x for x in signs if x != 0]
        return sum(1 for i in range(len(s) - 1) if s[i] * s[i + 1] < 0)
    at_minus = [(1 if p[-1] > 0 else -1) * (1 if (len(p) - 1) % 2 == 0 else -1) for p in chain]
    at_plus = [1 if p[-1] > 0 else -1 for p in chain]
    return changes(at_minus) - changes(at_plus)


def ptrim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def pmod(a, f, p):
    a = [c % p for c in a]
    ptrim(a)
    inv = pow(f[-1], p - 2, p)
    while len(a) >= len(f):
        q = a[-1] * inv % p
        off = len(a) - len(f)
        for i in range(len(f)):
            a[off + i] = (a[off + i] - q * f[i]) % p
        ptrim(a)
    return a


def pmulmod(a, b, f, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return pmod(out, f, p)


def ppow_x(e, f, p):
    result, base = [1], pmod([0, 1], f, p)
    while e:
        if e & 1:
            result = pmulmod(result, base, f, p)
        base = pmulmod(base, base, f, p)
        e >>= 1
    return result


def pgcd(a, b, p):
    a, b = ptrim([c % p for c in a]), ptrim([c % p for c in b])
    while b:
        a, b = b, pmod(a, b, p)
    if a:
        inv = pow(a[-1], p - 2, p)
        a = [c * inv % p for c in a]
    return a


def pdiv_exact(a, b, p):
    a = [c % p for c in a]
    inv = pow(b[-1], p - 2, p)
    q = [0] * (len(a) - len(b) + 1)
    for k in range(len(q) - 1, -1, -1):
        q[k] = a[k + len(b) - 1] * inv % p
        for i in range(len(b)):
            a[k + i] = (a[k + i] - q[k] * b[i]) % p
    return ptrim(q)


def cycle_type(f, p):
    g = ptrim([c % p for c in f])
    out, d = [], 0
    h = [0, 1]
    while len(g) - 1 >= 2 * (d + 1):
        d += 1
        h = pmod(h, g, p)
        acc, base, e = [1], h, p
        while e:
            if e & 1:
                acc = pmulmod(acc, base, g, p)
            base = pmulmod(base, base, g, p)
            e >>= 1
        h = acc
        diff = h[:] + [0] * max(0, 2 - len(h))
        diff[1] = (diff[1] - 1) % p
        w = pgcd(g, ptrim(diff), p)
        k = (len(w) - 1) // d if w else 0
        out += [d] * k
        if k:
            g = pdiv_exact(g, w, p)
    if len(g) - 1 > 0:
        out.append(len(g) - 1)
    return tuple(sorted(out, reverse=True))


def quintic_report(f):
    disc = discriminant(f)
    root = math.isqrt(abs(disc))
    square = disc > 0 and root * root == disc
    types = {}
    for p in range(2, 400):
        if is_prime(p) and disc % p != 0:
            t = cycle_type(f, p)
            types[t] = types.get(t, 0) + 1
    return disc, square, root, sturm_real_roots(f), types


def stage_quintic(state):
    disc, square, root, real_roots, types = quintic_report(QUINTIC)
    state["quintic"] = (disc, root, real_roots, {str(k): v for k, v in sorted(types.items())})
    check("D", "41959 is prime", is_prime(41959))
    check("D", "discriminant of the quintic is 41959^2", square and root == 41959, disc)
    check("D", "the quintic has five real roots (Sturm)", real_roots == 5, real_roots)
    allowed = {(1, 1, 1, 1, 1), (2, 2, 1), (3, 1, 1), (5,)}
    check("D", "Frobenius cycle types at good p < 400 are even", set(types) <= allowed, types)
    check("D", "a 3-cycle and a 5-cycle occur, so the Galois group is A_5",
          (3, 1, 1) in types and (5,) in types, types)
    check("D", "chi_4(Frob) = fixed points - 1 takes the values 4, 0, 1, -1 only",
          {sum(1 for c in t if c == 1) - 1 for t in types} <= {4, 0, 1, -1})


# ----------------------------------------------------------------------------
# E. combinatorics behind the shifted crossing theorem
# ----------------------------------------------------------------------------
def binom(n, k):
    """Generalised binomial coefficient for integer n (possibly negative), k >= 0."""
    num = 1
    for i in range(k):
        num *= (n - i)
    return num // math.factorial(k)


def pascal_ok(N, bump=0):
    B = [[math.comb(i + j, i) for j in range(N)] for i in range(N)]
    B[1][1] += bump
    P = [[math.comb(i, k) for k in range(N)] for i in range(N)]
    PPt = [[sum(P[i][k] * P[j][k] for k in range(N)) for j in range(N)] for i in range(N)]
    return B == PPt


def compound_det(N, m, bump=0):
    B = [[math.comb(i + j, i) for j in range(N)] for i in range(N)]
    B[N - 1][N - 1] += bump
    subsets = list(itertools.combinations(range(N), m))
    C = [[det_bareiss([[B[i][j] for j in J] for i in I]) for J in subsets] for I in subsets]
    return det_bareiss(C)


def delta_shift(n, s, sign=-1):
    """Coefficient of z^(-s-1) w^s in (z - w)^n d_w^(n) delta(z, w); equals 1."""
    return sum((sign ** j) * math.comb(n, j) * binom(s + n - j, n) for j in range(n + 1))


_FERMION_CACHE = {}


def fermion_counts(H):
    """D(h) = number of finite sets I of nonnegative integers with sum (i + 1/2) <= h."""
    if H in _FERMION_CACHE:
        return _FERMION_CACHE[H]
    N = 2 * H
    ways = [0] * (N + 1)
    ways[0] = 1
    for part in range(1, N + 1, 2):
        for t in range(N, part - 1, -1):
            ways[t] += ways[t - part]
    cum, out = 0, {}
    for t in range(N + 1):
        cum += ways[t]
        if t % 2 == 0:
            out[t // 2] = cum
    _FERMION_CACHE[H] = out
    return out


def state_count_ok(const):
    D = fermion_counts(2000)
    r = [math.log(D[h]) / math.sqrt(h) for h in (500, 1000, 2000)]
    return r[0] < r[1] < r[2] < const and r[2] > 0.93 * const, r


def stage_crossing(state):
    check("E", "[binom(i+j,i)] = P P^T for the Pascal matrix, N <= 10", all(pascal_ok(N) for N in range(2, 11)))
    dets = {(N, m): compound_det(N, m) for N in range(2, 7) for m in range(1, N)}
    check("E", "all compound matrices of [binom(i+j,i)] have determinant 1 (N <= 6)",
          all(v == 1 for v in dets.values()), sorted(set(dets.values())))
    check("E", "delta-shift identity for 0 <= n <= 12 and -30 <= s <= 30",
          all(delta_shift(n, s) == 1 for n in range(13) for s in range(-30, 31)))
    ok, ratios = state_count_ok(math.pi / math.sqrt(3))
    state["fermion_ratios"] = ratios
    check("E", "ln D(H)/sqrt(H) increases towards pi/sqrt(3) = 2 sqrt(pi^2/12) (float)", ok, ratios)
    small = fermion_counts(6)
    check("E", "D(0..6) = 1, 2, 4, 6, 9, 13, 18 (hand count of sets of distinct odd parts)",
          [small[h] for h in range(0, 7)] == [1, 2, 4, 6, 9, 13, 18], [small[h] for h in range(0, 7)])


# ----------------------------------------------------------------------------
# F. Dwork's splitting function exp(pi (Z - Z^p)), pi^(p-1) = -p
# ----------------------------------------------------------------------------
def vp(x, p):
    if x == 0:
        return None
    x = Fr(x)
    num, den, v = x.numerator, x.denominator, 0
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v


def pi_power(e, p, sign=-1):
    """pi^e in the basis 1, pi, ..., pi^(p-2), using pi^(p-1) = sign * p."""
    vec = [Fr(0)] * (p - 1)
    vec[e % (p - 1)] = Fr(sign * p) ** (e // (p - 1))
    return vec


def dwork_coeff(n, p, sign=-1):
    acc = [Fr(0)] * (p - 1)
    for k in range(n // p + 1):
        j = n - p * k
        term = pi_power(j + k, p, sign)
        scale = Fr((-1) ** k, math.factorial(j) * math.factorial(k))
        acc = [a + scale * t for a, t in zip(acc, term)]
    return acc


def val_vec(vec, p):
    vals = [Fr(vp(c, p)) + Fr(i, p - 1) for i, c in enumerate(vec) if c != 0]
    return min(vals) if vals else None


def dwork_bound_ok(p, N, slope, sign=-1):
    worst = None
    for n in range(1, N + 1):
        v = val_vec(dwork_coeff(n, p, sign), p)
        if v is None:
            continue
        gap = v - slope * n
        if worst is None or gap < worst:
            worst = gap
    return worst is not None and worst >= 0, worst


def dwork_unit_root(p, N, target):
    acc = [Fr(0)] * (p - 1)
    for n in range(N + 1):
        acc = [a + c for a, c in zip(acc, dwork_coeff(n, p))]
    diff = [a - t for a, t in zip(acc, target)]
    v = val_vec(diff, p)
    return v is None or v >= Fr((N + 1) * (p - 1), p * p) - 1, v


def bose(y, power=1):
    return sum((n ** power) * math.exp(-n * y) for n in range(1, 4000))


def stage_dwork(state):
    worst = {}
    for p, N in ((2, 120), (3, 90), (5, 60), (7, 49)):
        ok, w = dwork_bound_ok(p, N, Fr(p - 1, p * p))
        worst[p] = str(w)
        check("F", "p=%d: valuation of the n-th coefficient >= n (p-1)/p^2 for n <= %d" % (p, N), ok, w)
    state["dwork_worst_gap"] = worst
    ok2, v2 = dwork_unit_root(2, 120, [Fr(-1)])
    check("F", "p=2: E(1) = -1 to 2-adic precision (N+1)/4 - 1", ok2, v2)
    eps3 = [Fr(-1, 2), Fr(-1, 2)]
    ok3, v3 = dwork_unit_root(3, 90, eps3)
    check("F", "p=3: E(1) = (-1 - pi)/2, a primitive cube root of unity congruent to 1 + pi mod pi^2", ok3, v3)
    cube = [Fr(1), Fr(0)]
    for _ in range(3):
        a, b = cube
        c, d = eps3
        cube = [a * c - 3 * b * d, a * d + b * c]
    check("F", "((-1 - pi)/2)^3 = 1 with pi^2 = -3", cube == [Fr(1), Fr(0)], cube)
    check("F", "(-1 - pi)/2 - (1 + pi) has valuation 1 = v(pi^2)", val_vec([Fr(-3, 2), Fr(-3, 2)], 3) == 1)
    leg = True
    for p in (2, 3, 5, 7):
        for j in range(1, 300):
            digits, t = 0, j
            while t:
                digits += t % p
                t //= p
            if Fr(j, p - 1) - vp(math.factorial(j), p) != Fr(digits, p - 1):
                leg = False
    check("F", "Legendre: v(pi^j / j!) = s_p(j)/(p-1) for j < 300, p in {2,3,5,7}", leg)
    check("F", "Bose density: sum n e^(-n y) = 1/(4 sinh^2(y/2)) (float)",
          all(abs(bose(y) - 1 / (4 * math.sinh(y / 2) ** 2)) < 1e-10 * bose(y) for y in (0.3, 1.0, 2.5)))
    fermi = sum((-1) ** (k + 1) / (k * k) for k in range(1, 2000001))
    check("F", "Fermi constant: int_0^inf ln(1 + e^(-x)) dx = sum (-1)^(k+1)/k^2 = pi^2/12 (float)",
          abs(fermi - math.pi ** 2 / 12) < 1e-11, fermi)


# ----------------------------------------------------------------------------
# G. prices: the soft direct-sum law and what flattening ranks cannot do
# ----------------------------------------------------------------------------
def soft(w, cs):
    if w == 0:
        return max(cs)
    top = max(cs)
    return top + w * math.log(sum(math.exp((c - top) / w) for c in cs))


def rank_fr(M):
    M = [[Fr(x) for x in row] for row in M]
    r = 0
    cols = len(M[0]) if M else 0
    for c in range(cols):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                q = M[i][c] / M[r][c]
                M[i] = [a - q * b for a, b in zip(M[i], M[r])]
        r += 1
    return r


def flattening_rank(tensor, dims, party):
    """tensor: dict (i, j, k) -> value; rank of the flattening party | rest."""
    others = [q for q in range(3) if q != party]
    col_index = {}
    rows = [[0] * (dims[others[0]] * dims[others[1]]) for _ in range(dims[party])]
    for key, val in tensor.items():
        c = key[others[0]] * dims[others[1]] + key[others[1]]
        col_index[c] = True
        rows[key[party]][c] += val
    return rank_fr(rows)


def direct_sum(t1, d1, t2, d2):
    out = dict(t1)
    for (a, b, c), v in t2.items():
        out[(a + d1[0], b + d1[1], c + d1[2])] = v
    return out, tuple(x + y for x, y in zip(d1, d2))


def geometric_mean_gap(first, second):
    """G = sqrt(rank_1 * rank_3).  Returns the three products rank_1 * rank_3 and whether
    G(first + second) > G(first) + G(second) (exact comparison of squares)."""
    (t1, d1), (t2, d2) = first, second
    ts, ds = direct_sum(t1, d1, t2, d2)
    prod = [flattening_rank(t, d, 0) * flattening_rank(t, d, 2) for t, d in ((t1, d1), (t2, d2), (ts, ds))]
    g1, g2 = math.isqrt(prod[0]), math.isqrt(prod[1])
    return prod, g1 * g1 == prod[0] and g2 * g2 == prod[1] and prod[2] > (g1 + g2) ** 2


def epr12(q):
    return {(i, i, 0): 1 for i in range(q)}, (q, q, 1)


def epr23(q):
    return {(0, i, i): 1 for i in range(q)}, (1, q, q)


def schoenhage_vertices(k, n, m=None):
    m = (k - 1) * (n - 1) if m is None else m
    vals = [k * n + 1, k + m, n + m]
    return max(vals) == k * n + 1, vals


def schoenhage_grid(k, n, steps=24):
    m = (k - 1) * (n - 1)
    worst = 0.0
    for a in range(steps + 1):
        for b in range(steps + 1):
            x, y = a / steps, b / steps
            z = 2 - x - y
            if 0 <= z <= 1:
                worst = max(worst, k ** x * n ** y + m ** z - (k * n + 1))
    return worst <= 1e-9, worst


def stage_prices(state):
    check("G", "soft law on a unit tensor: soft_W(0,...,0) = W log q (float)",
          all(abs(soft(w, [0.0] * q) - w * math.log(q)) < 1e-12 for w in (0.5, 1.0, 1.5) for q in (2, 7, 64)))
    cs = [0.3, 1.7, -0.4, 2.2]
    check("G", "soft law: translation, nesting and monotonicity in the width (float)",
          abs(soft(1.3, [c + 0.9 for c in cs]) - soft(1.3, cs) - 0.9) < 1e-12
          and abs(soft(0.8, [soft(0.8, cs[:2]), soft(0.8, cs[2:])]) - soft(0.8, cs)) < 1e-12
          and all(soft(w1, cs) <= soft(w2, cs) + 1e-12 for w1, w2 in ((0, 0.2), (0.2, 0.7), (0.7, 1.5), (1.5, 4.0))))
    check("G", "segment and wire: soft_{|AB|}(q blocks of value |BC| log q) = (|AB| + |BC|) log q (float)",
          abs(soft(0.6, [0.9 * math.log(5)] * 5) - (0.6 + 0.9) * math.log(5)) < 1e-12)
    prod, strict = geometric_mean_gap(epr12(4), epr23(4))
    state["flattening_products"] = prod
    check("G", "geometric mean of two flattening ranks is strictly superadditive on EPR_12(4) + EPR_23(4): 5 > 2 + 2",
          strict and prod == [4, 4, 25], prod)
    check("G", "Jensen on that example: log 5 exceeds the soft law of the averages, log 4 (float)",
          abs(soft(1.0, [math.log(2), math.log(2)]) - math.log(4)) < 1e-12 and math.log(5) > math.log(4) + 0.2)
    ok_v = all(schoenhage_vertices(k, n)[0] for k in range(2, 9) for n in range(2, 9))
    check("G", "Schoenhage test, vertices: kn + 1, k + m, n + m <= kn + 1 with m = (k-1)(n-1), 2 <= k, n <= 8", ok_v)
    ok_g = all(schoenhage_grid(k, n)[0] for k in (2, 3, 4, 6) for n in (2, 3, 4, 6))
    check("G", "Schoenhage test, grid: k^x n^y + m^z <= kn + 1 on x + y + z = 2, 0 <= x, y, z <= 1 (float)", ok_g)
    check("G", "known bound omega < 2.3714 excludes a pair weight above 0.7905 but not 3/4 or 2/3 (float)",
          16 ** 0.75 + 9 ** 0.75 < 17 < 16 ** 0.86 + 9 ** 0.86)
    gauge = True
    for ab, bc, ca in ((3, 4, 5), (1, 1, 1), (2, 3, 4), (5, 5, 9)):
        per = ab + bc + ca
        th_a, th_b, th_c = Fr(ab + ca - bc, per), Fr(ab + bc - ca, per), Fr(bc + ca - ab, per)
        gauge = gauge and min(th_a, th_b, th_c) >= 0 and th_a + th_b + th_c == 1
        gauge = gauge and (th_a + th_b, th_b + th_c, th_c + th_a) == (Fr(2 * ab, per), Fr(2 * bc, per), Fr(2 * ca, per))
    check("G", "three sites: pair length over half-perimeter equals theta_i + theta_j for a gauge mixture theta, sum 2",
          gauge)
    a, b = 3.0, 4.0
    best = max(2 * a * math.cos(k * math.pi / 40000) + 2 * b * math.sin(k * math.pi / 40000) for k in range(20001))
    check("G", "perpendicular crossing wires 2a, 2b: max over unit (t,u) of 2at + 2bu is the sum of the two diagonals (float)",
          abs(best - 2 * math.hypot(a, b)) < 1e-6, best)


# ----------------------------------------------------------------------------
# H. analytic front end of Family 384 against decoys
# ----------------------------------------------------------------------------
ZETA_ORDINATES = [14.134725, 21.022040, 25.010858, 30.424876, 32.935062, 37.586178, 40.918719,
                  43.327073, 48.005151, 49.773832, 52.970321, 56.446248, 59.347044, 60.831779,
                  65.112544, 67.079811, 69.546402, 72.067158, 75.704691, 77.144840]


def gaussian_transform(rho, w, c, steps=40001):
    """E[exp((rho - 1) U)] for U normal with mean w and variance c, by the trapezoid rule."""
    sd = math.sqrt(c)
    lo, hi = w - 12 * sd, w + 12 * sd
    h = (hi - lo) / (steps - 1)
    acc = 0j
    for i in range(steps):
        u = lo + i * h
        wt = 0.5 if i in (0, steps - 1) else 1.0
        acc += wt * cmath.exp((rho - 1) * u - (u - w) ** 2 / (2 * c))
    return acc * h / math.sqrt(2 * math.pi * c)


def closed_form(rho, w, c, sign=1):
    return cmath.exp((rho - 1) * w + sign * c * (rho - 1) ** 2 / 2)


def model_excess(zeros, w, c):
    """Normalised model excess e^(w/2) |sum over zeros and conjugates of the Gaussian transform|."""
    acc = 0j
    for rho in zeros:
        acc += closed_form(rho, w, c) + closed_form(rho.conjugate(), w, c)
    return math.exp(w / 2) * abs(acc)


def exponents_ok(delta):
    xi = delta / 1000
    low_cost = (2 + 60 * xi) * (Fr(1, 2) - delta)       # exponent of X in the low-sensor cost m^(2+60 xi)
    online = (1 + xi) * (Fr(1, 2) - delta) - Fr(1, 2)    # exponent of X in the on-line averaged excess
    return low_cost < 1 and online < 0, (low_cost, online)


def prime_band(X, q):
    N = int(q * X) + 1
    sieve = bytearray([1]) * (N + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(N ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    dw = sum((p - 1) / (p * p) * math.log(p) for p in range(X + 1, int(q * X) + 1) if sieve[p])
    return dw - math.log(q)


def stage_frontend(state):
    rho = complex(0.6, 30.0)
    w, c = 9.0, 0.02
    num, cf = gaussian_transform(rho, w, c), closed_form(rho, w, c)
    check("H", "Gaussian transform of x^(rho-1): closed form exp((rho-1)w + c(rho-1)^2/2) (float)",
          abs(num - cf) < 1e-9 * abs(cf), (num, cf))
    beta, gamma = rho.real, rho.imag
    check("H", "real exponent f_rho(w) = (beta-1)w + (c/2)((1-beta)^2 - gamma^2) (float)",
          abs(math.log(abs(cf)) - ((beta - 1) * w + c / 2 * ((1 - beta) ** 2 - gamma ** 2))) < 1e-12)
    online = [complex(0.5, g) for g in ZETA_ORDINATES]
    c2 = 0.01
    bound = 2 * sum(math.exp(c2 * (0.25 - g * g) / 2) for g in ZETA_ORDINATES)
    flat = [model_excess(online, ww, c2) for ww in (40.0, 80.0, 120.0)]
    check("H", "on-line model spectrum: normalised excess stays below the absolute bound at w = 40, 80, 120 (float)",
          all(v <= bound + 1e-9 for v in flat), (flat, bound))
    decoy = online + [complex(0.6, 30.0), complex(0.4, 30.0)]
    grown = [model_excess(decoy, ww, c2) for ww in (40.0, 80.0, 120.0)]
    state["decoy_growth"] = grown
    check("H", "off-line decoy quadruple at 0.6 + 30i: excess grows like e^(0.1 w) and passes the on-line bound (float)",
          grown[1] > 20 * bound and grown[2] > 20 * grown[1], (grown, bound))
    ok, ex = exponents_ok(Fr(1, 100))
    check("H", "exponents at delta = 1/100, xi = delta/1000: low-sensor cost below X, on-line excess o(1)", ok, ex)
    check("H", "exponents hold for delta = 1/10, 1/50, 1/1000",
          all(exponents_ok(Fr(1, d))[0] for d in (10, 50, 1000)))
    dev = prime_band(100000, 2.0)
    state["prime_band_dev"] = dev
    check("H", "rational primes in (10^5, 2*10^5]: sum (p-1) log p / p^2 - log 2 is below 5e-3 in size (float)",
          abs(dev) < 5e-3, dev)


# ----------------------------------------------------------------------------
# I. Lean import-closure receipts
# ----------------------------------------------------------------------------
FORBIDDEN = ("axiom", "sorry", "admit", "native_decide", "implemented_by", "extern", "unsafe",
             "skipKernelTC", "ofReduceBool", "run_cmd", "addDecl")
RECEIPTS = {
    "closure_erh.json": 1081,
    "closure_OAI_NumberTheory_ExtendedRiemannHypothesis_Main.json": 1080,
    "closure_OAI_NumberTheory_Transcendence_Schanuel.json": 5984,
    "closure_OAI_NumberTheory_Transcendence_PadicSchanuel_Theorem.json": 6305,
    "closure_OAI_NumberTheory_Transcendence_MixedTate_RiemannZetaValues.json": 706,
    "closure_OAI_NumberTheory_Transcendence_MixedTate_ZagierMZV.json": 706,
    "closure_OAI_NumberTheory_Transcendence_PadicLogarithms_AlgebraicIndependence.json": 293,
}


def receipt_ok(data, want):
    ext = data.get("external", [])
    counts = data.get("counts", {})
    return (len(data.get("internal", [])) == want
            and all(m == "Lean" or m.startswith("Lean.") or m == "Mathlib" or m.startswith("Mathlib.") for m in ext)
            and all(counts.get(k, 0) == 0 for k in FORBIDDEN))


def stage_receipts(closures):
    if not closures or not os.path.isdir(closures):
        return False
    for name, want in sorted(RECEIPTS.items()):
        path = os.path.join(closures, name)
        if not os.path.isfile(path):
            check("I", "receipt present: " + name, False, path)
            continue
        data = json.load(open(path))
        check("I", "closure %s: %d modules, external imports only Mathlib and Lean, no escape hatch" % (name, want),
              receipt_ok(data, want), (len(data.get("internal", [])), len(data.get("external", []))))
    return True


# ----------------------------------------------------------------------------
# M. mutations: each returns True when the altered input is rejected
# ----------------------------------------------------------------------------
# ----------------------------------------------------------------------------
# J. archive bridges: exact geometry of the Heilbronn cone.  Under the trusted
#    Dedekind ERH every off-line order vanishes, so the Artin and Dedekind
#    archive statements reduce to sign conditions on on-line orders; this stage
#    computes which of those conditions character theory already settles.
def _eliminate(vectors, dim):
    M = [list(v) for v in vectors]
    piv, r = [], 0
    for c in range(dim):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                a, b = M[r][c], M[i][c]
                M[i] = [a * x - b * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    return M, piv


def int_rank(vectors, dim):
    return len(_eliminate(vectors, dim)[1])


def nullvector(vectors, dim):
    """Primitive integer vector spanning the common kernel of the given integer
    vectors when that kernel is a line, else None (exact)."""
    M, piv = _eliminate(vectors, dim)
    if len(piv) != dim - 1:
        return None
    free = next(c for c in range(dim) if c not in piv)
    v = [Fr(0)] * dim
    v[free] = Fr(1)
    for k, c in enumerate(piv):
        v[c] = Fr(-M[k][free], M[k][c])
    den = 1
    for x in v:
        den = den * x.denominator // math.gcd(den, x.denominator)
    w = [int(x * den) for x in v]
    g = 0
    for x in w:
        g = math.gcd(g, abs(x))
    return tuple(x // g for x in w)


def extreme_rays(rows, dim):
    """Extreme rays of {n : <n,row> >= 0 for all rows} as primitive integer vectors,
    by exhaustion over (dim-1)-subsets of the rows.  Second value: the cone is pointed."""
    rows = sorted(set(rows))
    rays, pointed = set(), True
    for sub in itertools.combinations(rows, dim - 1):
        v = nullvector(sub, dim)
        if v is None:
            continue
        neg = tuple(-x for x in v)
        ok_pos = all(dot(v, row) >= 0 for row in rows)
        ok_neg = all(dot(neg, row) >= 0 for row in rows)
        if ok_pos and ok_neg:
            pointed = False
        if ok_pos:
            rays.add(v)
        if ok_neg:
            rays.add(neg)
    return rays, pointed


def is_extreme(v, rows, dim):
    if not in_cone(v, rows):
        return False
    tight = [row for row in set(rows) if dot(v, row) == 0]
    return int_rank(tight, dim) == dim - 1


def perm_vector(G, table, colof, sub):
    """Multiplicities of the irreducible characters in Ind_U^G 1 (exact in Z[phi])."""
    vec = []
    for row in table:
        acc = (0, 0)
        for u in sub:
            acc = zadd(acc, row[colof[G.cls[u]]])
        if acc[1] != 0 or acc[0] % len(sub) != 0:
            return None
        vec.append(acc[0] // len(sub))
    return tuple(vec)


def join_meet(G, table, colof, subs):
    """Characters pi_{H cap K} + pi_{<H,K>} - pi_H - pi_K over all ordered pairs and
    pi_{H'} - pi_H over all proper inclusions, each with one example of subgroup orders."""
    subs = sorted(subs, key=lambda s: (len(s), sorted(s)))
    perm = {s: perm_vector(G, table, colof, s) for s in subs}
    gens = {s: G.generators(s) for s in subs}
    jm, quo, pairs, cnt = {}, {}, 0, {}
    for H in subs:
        for K in subs:
            pairs += 1
            meet = H & K
            join = G.closure(gens[H] + gens[K])
            c = tuple(a + b - x - y for a, b, x, y in zip(perm[meet], perm[join], perm[H], perm[K]))
            jm.setdefault(c, (len(H), len(K), len(meet), len(join)))
            cnt[c] = cnt.get(c, 0) + 1
            if H < K:
                q = tuple(a - b for a, b in zip(perm[H], perm[K]))
                quo.setdefault(q, (len(H), len(K)))
    return perm, jm, quo, pairs, cnt


def exceptional(vectors, rays, degs):
    """Vectors that are negative on some extreme ray, i.e. (Farkas) not nonnegative
    rational combinations of monomial characters; with the least Theta(1) of a
    violating ray and the value there."""
    out = {}
    for c in vectors:
        bad = [(dot(r, degs), dot(c, r), r) for r in rays if dot(c, r) < 0]
        if bad:
            out[c] = min(bad)
    return out


def ball_points(dim, r2):
    if dim == 0:
        yield ()
        return
    k = 0
    while k * k <= r2:
        for rest in ball_points(dim - 1, r2 - k * k):
            yield (k,) + rest
            if k:
                yield (-k,) + rest
        k += 1


def low_negative(rows, degs, bound, r2=None):
    """All cone points with a negative coordinate and Theta(1) <= bound.  Complete
    because sum n^2 <= Theta(1)^2 on the cone (restriction to cyclic subgroups)."""
    r2 = bound * bound if r2 is None else r2
    found = []
    for n in ball_points(len(degs), r2):
        if min(n) < 0 and dot(n, degs) <= bound and in_cone(n, rows):
            found.append((dot(n, degs), n))
    return sorted(found)


def split_rows(rows, k):
    even = {r for r in rows if not any(r[k:])}
    odd = {r for r in rows if not any(r[:k])}
    mixed = set(rows) - even - odd
    return even, odd, mixed


def product_structure_ok(rows, k):
    """Every mixed row is the sum of an even-only row and an odd-only row of the set."""
    even, odd, mixed = split_rows(rows, k)
    zero_e, zero_o = (0,) * k, (0,) * (len(next(iter(rows))) - k)
    return all((r[:k] + zero_o) in even and (zero_e + r[k:]) in odd for r in mixed), len(mixed)


def ev_exponent(l, d):
    """Ellenberg-Venkatesh exponent for l-torsion in degree d under GRH (without the epsilon)."""
    return Fr(1, 2) - Fr(1, 2 * l * (d - 1))


FOUR_WORDS = {2: ("12345", "13254", "24531", "25413"), 3: ("12345", "12453", "23514", "24531")}
FOUR_COEFFS = ((7, 5, -7, -5), (5, 7, -7, -5))


def four_point_vector(G, table, colof, words):
    """8 q(chi) with q(chi) = (1/8) sum over both coefficient vectors c of
    sum_{r,s} c_r c_s chi(g_r^{-1} g_s); entries in Z[phi] (exact)."""
    idx = [G.idx[tuple(int(ch) - 1 for ch in w)] for w in words]
    out = []
    for row in table:
        acc = (0, 0)
        for coeffs in FOUR_COEFFS:
            for r in range(4):
                for s in range(4):
                    g = G.mul[G.inv[idx[r]]][idx[s]]
                    acc = zadd(acc, zscale(coeffs[r] * coeffs[s], row[colof[G.cls[g]]]))
        out.append(acc)
    return out


def zform(q, n):
    acc = (0, 0)
    for x, k in zip(q, n):
        acc = zadd(acc, zscale(k, x))
    return acc


def zsign(x):
    """Sign of a + b*phi = (u + v*sqrt(5))/2 with u = 2a + b, v = b (exact)."""
    u, v = 2 * x[0] + x[1], x[1]
    su, sv = (u > 0) - (u < 0), (v > 0) - (v < 0)
    if sv == 0 or su == sv:
        return su
    if su == 0:
        return sv
    return su if u * u > 5 * v * v else sv


A5_JM_EXCEPTIONS = {(0, 1, 1, 2, 1), (0, 1, 1, 4, 3), (0, 2, 2, 4, 3)}
SL25_FAITHFUL_WITNESS = (-1, 0, 1, 0)
EXPECT = {
    "a5_rays": 9,
    "a5_negrays": [(0, -1, 1, 0, 1), (0, -1, 1, 1, 0), (0, 1, -1, 0, 1), (0, 1, -1, 1, 0),
                   (1, 1, 1, -1, 0), (2, 1, 1, -2, 1)],
    "a5_jm": 28,
    "a5_quo_exc": [(0, 0, 0, 1, 0), (0, 0, 0, 1, 1), (0, 0, 0, 1, 2), (0, 1, 1, 2, 1)],
    "a5_q_signs": [((0, -1, 1, 0, 1), 1, 1), ((0, -1, 1, 1, 0), 1, 1), ((0, 1, -1, 0, 1), 1, 1),
                   ((0, 1, -1, 1, 0), 1, 1), ((1, 1, 1, -1, 0), -1, -1), ((2, 1, 1, -2, 1), -1, -1)],
    "sl25_frays": [(-1, -1, 0, 1), (-1, 0, 1, 0), (0, -1, 1, 0), (0, 0, -1, 1), (0, 1, 0, 0), (1, 0, 0, 0)],
    "sl25_low2": [(2, (0, 0, 0, 0, 0, -1, -1, 0, 1)), (2, (0, 0, 0, 0, 0, -1, 0, 1, 0)),
                  (2, (0, 0, 0, 0, 0, 0, -1, 1, 0)), (2, (0, 0, 0, 0, 0, 0, 0, -1, 1))],
    "sl25_jm": 53,
    "sl25_jm_exc": 10,
    "sl25_new_exc": [(0, 1, 1, 0, 3, 2, 2, 0, 2), (0, 1, 1, 1, 3, 2, 2, 0, 2), (0, 1, 1, 2, 3, 2, 2, 2, 2),
                     (0, 1, 1, 4, 3, 2, 2, 4, 2)],
    "sl25_quo_exc": 5,
    "sl25_jm_pairs": (720, 240),
}


def stage_bridge(state):
    G, colof = state["a5"]
    rows = state["a5_rows"]
    degs = [row[0][0] for row in A5_TABLE]
    rays, pointed = extreme_rays(rows, 5)
    state["a5_rays"] = sorted(rays)
    negrays = sorted(r for r in rays if min(r) < 0)
    check("J", "A_5 cone is pointed; extreme rays found by exhaustion over 4-subsets of the rows",
          pointed and len(rays) == EXPECT["a5_rays"], (len(rays), sorted(rays)))
    check("J", "(1,1,1,-1,0) is an extreme ray of the A_5 cone", A5_WITNESS in rays and is_extreme(A5_WITNESS, rows, 5))
    check("J", "A_5 extreme rays with a negative coordinate", negrays == EXPECT["a5_negrays"], negrays)
    check("J", "every A_5 extreme ray satisfies sum n^2 <= Theta(1)^2 and Theta(1) > 0",
          all(sum(k * k for k in r) <= dot(r, degs) ** 2 and dot(r, degs) > 0 for r in rays))
    facets = {r for r in rows if extreme_rays(set(rows) - {r}, 5)[0] != rays}
    check("J", "the A_5 cone has exactly seven facets: m, m+z, x+y, x+y+z, w, x+z+w, y+z+w >= 0",
          facets == {(1, 0, 0, 0, 0), (1, 0, 0, 1, 0), (0, 1, 1, 0, 0), (0, 1, 1, 1, 0), (0, 0, 0, 0, 1),
                     (0, 1, 0, 1, 1), (0, 0, 1, 1, 1)}, sorted(facets))
    low2 = low_negative(rows, degs, 2)
    low3 = low_negative(rows, degs, 3)
    check("J", "A_5 threshold: no cone point with a negative coordinate has Theta(1) <= 2 (complete)", low2 == [], low2)
    check("J", "A_5 threshold: at Theta(1) = 3 the only such point is (1,1,1,-1,0) (complete)",
          low3 == [(3, A5_WITNESS)], low3)
    subs = G.subgroups()
    state["a5_subs"] = subs
    perm, jm, quo, pairs, cnt = join_meet(G, A5_TABLE, colof, subs)
    c5 = next(s for s in subs if len(s) == 5)
    full = next(s for s in subs if len(s) == 60)
    triv = next(s for s in subs if len(s) == 1)
    r37 = tuple(a + b - 2 * c for a, b, c in zip(perm[triv], perm[full], perm[c5]))
    state["a5_perm_c5"] = perm[c5]
    check("J", "permutation characters: pi_1 = (1,3,3,4,5), pi_{C5} = (1,1,1,0,1), pi_G = (1,0,0,0,0)",
          perm[triv] == (1, 3, 3, 4, 5) and perm[c5] == (1, 1, 1, 0, 1) and perm[full] == (1, 0, 0, 0, 0))
    check("J", "degree-37 join-meet character of two C_5: (0,1,1,4,3), i.e. order x+y+4z+3w",
          r37 == (0, 1, 1, 4, 3) and r37 in jm and dot(r37, degs) == 37, r37)
    check("J", "order of the degree-37 quotient: -2 at (1,1,1,-1,0) and -1 at (3,2,2,-2,1)",
          dot(r37, A5_WITNESS) == -2 and dot(r37, (3, 2, 2, -2, 1)) == -1 and in_cone((3, 2, 2, -2, 1), rows))
    exc = exceptional(jm, rays, degs)
    state["a5_jm"] = (pairs, len(jm), sorted(exc.items()))
    check("J", "A_5 join-meet characters: 3481 ordered pairs, all genuine (no negative multiplicity)",
          pairs == 3481 and all(min(c) >= 0 for c in jm), (pairs, len(jm)))
    check("J", "A_5 join-meet exceptions are exactly the characters of degree 19, 37, 43",
          set(exc) == A5_JM_EXCEPTIONS and len(jm) == EXPECT["a5_jm"], (len(jm), sorted(exc.items())))
    check("J", "A_5: 240 ordered pairs (150 + 30 + 60) carry the exceptional characters, 3241 are monomial-positive",
          {c: cnt[c] for c in exc} == {(0, 1, 1, 2, 1): 150, (0, 1, 1, 4, 3): 30, (0, 2, 2, 4, 3): 60}
          and sum(cnt.values()) == 3481, {c: cnt[c] for c in exc})
    qexc = exceptional(quo, rays, degs)
    state["a5_quo"] = (len(quo), sorted(qexc.items()))
    check("J", "A_5 quotient characters pi_{H'} - pi_H: all genuine; exceptions as recorded",
          all(min(q) >= 0 for q in quo) and sorted(qexc) == EXPECT["a5_quo_exc"] and (0, 0, 0, 1, 0) in qexc,
          (len(quo), sorted(qexc.items())))
    both = list(jm) + list(quo)
    check("J", "A_5 reduction: every join-meet and quotient character is (0,c,c,c_z,c_w) >= 0 and p, w >= 0 are "
               "monomial rows, so all these clauses follow from z >= 0; every exception has c_z > 0",
          all(c[0] == 0 and c[1] == c[2] and min(c) >= 0 for c in both)
          and (0, 1, 1, 0, 0) in rows and (0, 0, 0, 0, 1) in rows
          and all(c[3] > 0 for c in list(exc) + list(qexc)))
    q2 = four_point_vector(G, A5_TABLE, colof, FOUR_WORDS[2])
    q3 = four_point_vector(G, A5_TABLE, colof, FOUR_WORDS[3])
    state["a5_q"] = (q2, q3)
    check("J", "four-point forms: 3 Q_2 + 4 Q_3 = 420 R_37 as linear forms on R^5 (exact in Z[phi])",
          all(zadd(zscale(3, a), zscale(4, b)) == (3360 * c, 0) for a, b, c in zip(q2, q3, r37)), (q2, q3))
    check("J", "four-point forms: Q_2 = 20(2p + 11z + 11w) and Q_3 = 15(5p + 17z + 10w), p = x + y",
          q2 == [(0, 0), (320, 0), (320, 0), (1760, 0), (1760, 0)]
          and q3 == [(0, 0), (600, 0), (600, 0), (2040, 0), (1200, 0)])
    check("J", "four-point forms: Q_2 = Q_3 = -60 at (3,2,2,-2,1)",
          zform(q2, (3, 2, 2, -2, 1)) == (-480, 0) and zform(q3, (3, 2, 2, -2, 1)) == (-480, 0))
    signs = [(r, zsign(zform(q2, r)), zsign(zform(q3, r))) for r in negrays]
    state["a5_q_signs"] = signs
    check("J", "signs of Q_2 and Q_3 on the six signed extreme rays as recorded",
          signs == EXPECT["a5_q_signs"], signs)
    check("J", "neither Q_2 nor Q_3 is nonnegative on the Heilbronn cone",
          any(s2 < 0 for _, s2, _ in signs) and any(s3 < 0 for _, _, s3 in signs))
    # 2.A_5
    G2, col2 = state["sl25"]
    rows2 = state["sl25_rows"]
    degs2 = [row[0][0] for row in SL25_TABLE]
    ok, nmixed = product_structure_ok(rows2, 5)
    even, odd, _ = split_rows(rows2, 5)
    check("J", "2.A_5 cone is a product: every mixed row is an even row plus a faithful row", ok and nmixed > 0, nmixed)
    check("J", "2.A_5 even rows are exactly the A_5 rows", {r[:5] for r in even} == set(rows), len(even))
    frows = {r[5:] for r in odd}
    frays, fpointed = extreme_rays(frows, 4)
    state["sl25_frays"] = sorted(frays)
    check("J", "faithful cone of 2.A_5 (coordinates 2, 2', 4', 6) is pointed; extreme rays as recorded",
          fpointed and sorted(frays) == EXPECT["sl25_frays"], sorted(frays))
    check("J", "chi_4' - chi_2 and chi_4' - chi_2' are extreme rays of the faithful cone",
          SL25_FAITHFUL_WITNESS in frays and (0, -1, 1, 0) in frays)
    rays2 = {r + (0, 0, 0, 0) for r in rays} | {(0, 0, 0, 0, 0) + f for f in frays}
    check("J", "all product rays lie in the 9-dimensional cone", all(in_cone(r, rows2) for r in rays2), len(rays2))
    low1 = low_negative(rows2, degs2, 1)
    low2b = low_negative(rows2, degs2, 2)
    state["sl25_low2"] = low2b
    check("J", "2.A_5 threshold: no cone point with a negative coordinate has Theta(1) <= 1 (complete)", low1 == [], low1)
    check("J", "2.A_5 threshold: the cone points with a negative coordinate and Theta(1) = 2 (complete)",
          low2b == EXPECT["sl25_low2"], low2b)
    subs2 = G2.subgroups()
    perm2, jm2, quo2, pairs2, cnt2 = join_meet(G2, SL25_TABLE, col2, subs2)
    exc2 = exceptional(jm2, rays2, degs2)
    qexc2 = exceptional(quo2, rays2, degs2)
    new_exc = sorted(c for c in exc2 if any(dot(c, (0, 0, 0, 0, 0) + f) < 0 for f in frays))
    state["sl25_jm"] = (pairs2, len(jm2), len(exc2), new_exc)
    state["sl25_quo"] = (len(quo2), sorted(qexc2))
    check("J", "2.A_5 join-meet characters: 5776 ordered pairs, all genuine",
          pairs2 == 5776 and all(min(c) >= 0 for c in jm2), (pairs2, len(jm2)))
    check("J", "2.A_5 join-meet exceptions; those violated on a faithful ray as recorded",
          len(jm2) == EXPECT["sl25_jm"] and len(exc2) == EXPECT["sl25_jm_exc"] and new_exc == EXPECT["sl25_new_exc"],
          (len(jm2), len(exc2), new_exc))
    npairs_exc = sum(cnt2[c] for c in exc2)
    npairs_new = sum(cnt2[c] for c in new_exc)
    state["sl25_jm_pairs"] = (npairs_exc, npairs_new, [(c, cnt2[c]) for c in new_exc])
    check("J", "2.A_5: ordered pairs carrying an exceptional character, and those violated on a faithful ray",
          (npairs_exc, npairs_new) == EXPECT["sl25_jm_pairs"], state["sl25_jm_pairs"])
    c3 = sorted((s for s in subs2 if len(s) == 3), key=sorted)
    triv2 = next(s for s in subs2 if len(s) == 1)
    pair = None
    for a, b in itertools.combinations(c3, 2):
        join = G2.closure(G2.generators(a) + G2.generators(b))
        if len(join) == 24:
            pair = (a, b, join)
            break
    c33 = tuple(x + y - 2 * z for x, y, z in zip(perm2[triv2], perm2[pair[2]], perm2[c3[0]]))
    witness9 = (0, 0, 0, 0, 0) + SL25_FAITHFUL_WITNESS
    state["sl25_c33"] = (c33, dot(c33, degs2), dot(c33, witness9))
    check("J", "two C_3 in 2.A_5 with join SL(2,3): join-meet character (0,1,1,1,3 | 2,2,0,2) of degree 45",
          c33 == (0, 1, 1, 1, 3, 2, 2, 0, 2) and dot(c33, degs2) == 45 and c33 in jm2, c33)
    check("J", "its order at the double-zero pattern chi_4' - chi_2 is -2 (Theta(1) = 2)",
          dot(c33, witness9) == -2 and dot(witness9, degs2) == 2 and in_cone(witness9, rows2))
    both2 = list(jm2) + list(quo2)
    dual_ok = all((c[5] >= 0 and c[7] >= c[5] and c[8] >= c[7] and c[8] >= 2 * c[5])
                  == all(dot(c, (0, 0, 0, 0, 0) + f) >= 0 for f in frays) for c in both2)
    check("J", "2.A_5 reduction: every such character is (0,c,c,c_z,c_w | c_2,c_2,c_4',c_6) >= 0 and n_6 >= 0 is a "
               "monomial row, so all clauses follow from z >= 0, n_4' >= 0 and n_2 + n_2' >= 0",
          all(c[0] == 0 and c[1] == c[2] and c[5] == c[6] and min(c) >= 0 for c in both2)
          and (0, 0, 0, 0, 0, 0, 0, 0, 1) in rows2 and dual_ok)
    check("J", "2.A_5 quotient characters: no exception is violated on a faithful ray",
          all(not any(q[5:]) or all(dot(q, (0, 0, 0, 0, 0) + f) >= 0 for f in frays) for q in qexc2)
          and sorted(q[:5] for q in qexc2 if not any(q[5:])) == EXPECT["a5_quo_exc"]
          and len(qexc2) == EXPECT["sl25_quo_exc"], (len(quo2), sorted(qexc2)))
    # class groups: where ERH plus Ellenberg-Venkatesh meets the archive exponent 1/(g+1)
    reach = sorted((l, d, g) for l in range(2, 13) for d in range(2, 13) for g in range(1, 13)
                   if ev_exponent(l, d) < Fr(1, g + 1))
    state["ev_reach"] = (len(reach), sorted({(l, d) for l, d, g in reach if g >= 2}))
    check("J", "ERH + Ellenberg-Venkatesh exponent 1/2 - 1/(2l(d-1)) is below 1/(g+1) only for g = 1, "
               "and for g = 2 only when l = d = 2 (grid 2..12)",
          all(g == 1 or (g == 2 and (l, d) == (2, 2)) for l, d, g in reach)
          and all((l, d, 1) in reach for l in range(2, 13) for d in range(2, 13)) and (2, 2, 2) in reach,
          state["ev_reach"])


# ----------------------------------------------------------------------------
# K. ERH bridge receipts: the declarations of the pinned upstream tree that an
#    adapter to the archive statement consumes, and what the comparator covers
ERH_DIR = "lean/OAI/NumberTheory/ExtendedRiemannHypothesis/"
ADAPTER_NEEDS = {
    ERH_DIR + "Main.lean": [
        "theorem dedekindZeta_criticalLine :",
        "∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧",
        "(∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧",
        "(∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)",
    ],
    ERH_DIR + "DedekindZeta.lean": [
        "structure IsContinuation (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ) : Prop where",
        "one_ne_zero : g 1 ≠ 0",
        "def meromorphicZeta (g : ℂ → ℂ) (s : ℂ) : ℂ := g s / (s - 1)",
        "namespace IsContinuation",
        "theorem order_ne_top (s : ℂ) : meromorphicOrderAt (meromorphicZeta g) s ≠ ⊤",
        "theorem order_pos_iff : 0 < meromorphicOrderAt (meromorphicZeta g) s ↔ g s = 0",
    ],
    ERH_DIR + "Zeta/Trivial.lean": [
        "theorem exists_of_trivialL : ∃ g, IsContinuation K g",
        "theorem IsContinuation.meromorphicZeta_eq_L {g : ℂ → ℂ} (hg : IsContinuation K g) :",
        "meromorphicZeta g = (1 : Hecke K).L ∅",
    ],
    ERH_DIR + "Primes/Hecke.lean": [
        "variable {K : Type} [Field K] [NumberField K] (χ : CFT.Hecke K)",
        "public theorem hecke_residue {s : ℂ} (hs : 1 ≤ s.re) :",
        "-((meromorphicOrderAt (χ.L ∅) s).untop₀ : ℂ) =",
        "if s = 1 ∧ χ = 1 then 1 else 0",
    ],
    "lean/OAI/NumberTheory/Transcendence/Arith/Thesis/LTheory.lean": [
        "theorem Thesis.assemblyStepLTheory : Thesis.LTheory where",
    ],
}
ADAPTER_IDENTIFIERS = ["dedekindZeta_criticalLine", "Primes.hecke_residue", "meromorphicZeta_eq_L",
                       "order_ne_top", "order_pos_iff", "one_ne_zero", "assemblyStepLTheory", "meromorphicZeta"]
COMPARATOR = {
    "lean/ComparatorChallenges/ExtendedRiemannHypothesis.json": [
        "OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis",
        "OAI.NumberTheory.GRH.generalized_riemann_hypothesis",
        "OAI.NumberTheory.ERH.extended_riemann_hypothesis"],
    "lean/ComparatorChallenges/HeckeArtin.json": [
        "OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction",
        "OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction"],
}
STANDARD_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
ARCHIVE_ERH_LINES = [
    "∀ (F : Type) [Field F] [NumberField F],",
    "∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧",
    "(∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧",
    "(∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)",
]
TRUSTED_FILES = ["ExtendedRiemannHypothesis.lean", "ExtendedRiemannHypothesis.json", "HeckeArtin.lean",
                 "HeckeArtin.json", "PadicSchanuel.lean"]


def needles_missing(text, needles):
    return [n for n in needles if n not in text]


def comparator_covers(names, short):
    return any(n.split(".")[-1] == short for n in names)


def git_show(repo, path):
    import subprocess
    res = subprocess.run(["git", "-C", repo, "show", "%s:%s" % (PIN, path)], capture_output=True)
    return res.stdout.decode("utf-8", "replace") if res.returncode == 0 else None


def stage_erh_bridge(repo, trusted, adapter, tar_path):
    done = {"repo": False, "trusted": False, "adapter": False}
    names = None
    if os.path.isdir(os.path.join(repo, ".git")) or os.path.isfile(os.path.join(repo, ".git")):
        done["repo"] = True
        for path, needles in sorted(ADAPTER_NEEDS.items()):
            text = git_show(repo, path)
            miss = needles if text is None else needles_missing(text, needles)
            check("K", "pinned %s declares what the adapter consumes" % path[len("lean/OAI/NumberTheory/"):],
                  not miss, miss)
        names = []
        for path, want in sorted(COMPARATOR.items()):
            text = git_show(repo, path)
            data = json.loads(text) if text else {}
            names += data.get("theorem_names", [])
            check("K", "comparator %s: theorem names and the three standard axioms" % path.split("/")[-1],
                  data.get("theorem_names") == want and data.get("permitted_axioms") == STANDARD_AXIOMS,
                  data.get("theorem_names"))
        check("K", "dedekindZeta_criticalLine is not a comparator theorem name (the adapter consumes an unlisted theorem)",
              not comparator_covers(names, "dedekindZeta_criticalLine") and comparator_covers(names, "exists_artinLFunction"))
    man = os.path.join(trusted, "MANIFEST.json")
    if os.path.isfile(man):
        done["trusted"] = True
        with open(man) as fh:
            files = json.load(fh)["files"]
        base = "openai_math_0a7d702b/ComparatorChallenges/"
        bad = []
        texts = {}
        for name in TRUSTED_FILES:
            p = os.path.join(trusted, base + name)
            data = open(p, "rb").read() if os.path.isfile(p) else b""
            texts[name] = data.decode("utf-8", "replace")
            if not digest_matches(data, files.get(base + name, {}).get("sha256", "")):
                bad.append(name)
        check("K", "frozen interfaces match the manifest digests (5 files)", not bad, bad)
        erh = texts["ExtendedRiemannHypothesis.lean"]
        check("K", "frozen ERH interface: for every continuation on the complement of 1, strip zeros lie on the line",
              not needles_missing(erh, [
                  "DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s",
                  "∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2"]))
        ha = texts["HeckeArtin.lean"]
        halves = [ln.strip() for ln in ha.splitlines() if "1 / 2" in ln]
        check("K", "frozen Artin interface: the only clause mentioning the line excludes it (s.re ≠ 1/2)",
              halves == ["∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → AnalyticAt ℂ L s ∧ L s ≠ 0"]
              and "RegularOffCriticalLine L := by" in ha, halves)
        check("K", "frozen p-adic Schanuel interface is a transcendence-degree statement without any explicit bound",
              "Algebra.trdeg ℚ" in texts["PadicSchanuel.lean"] and "tower" not in texts["PadicSchanuel.lean"])
    if os.path.isfile(adapter):
        done["adapter"] = True
        text = open(adapter, encoding="utf-8").read()
        known = "\n".join(n for needles in ADAPTER_NEEDS.values() for n in needles)
        check("K", "draft adapter states the archive ERH statement verbatim", not needles_missing(text, ARCHIVE_ERH_LINES))
        check("K", "every upstream identifier used by the draft adapter is among the resolved declarations",
              all(i in text and i.split(".")[-1] in known for i in ADAPTER_IDENTIFIERS),
              [i for i in ADAPTER_IDENTIFIERS if i not in text or i.split(".")[-1] not in known])
        check("K", "draft adapter is marked uncompiled", text.lstrip().startswith("/- UNCOMPILED"))
        if os.path.isfile(tar_path):
            with tarfile.open(tar_path) as tf:
                member = tf.extractfile("statements_only/ExtendedRiemannHypothesis.lean").read().decode("utf-8")
            check("K", "archive member carries the same four statement lines", not needles_missing(member, ARCHIVE_ERH_LINES))
    return done


def mutations(state):
    G5, col5 = state["a5"]
    rows5 = state["a5_rows"]
    G25, col25 = state["sl25"]
    rows25 = state["sl25_rows"]
    out = []

    def add(name, detected):
        out.append((name, bool(detected)))

    bad = [row[:] for row in A5_TABLE]
    bad[3][2] = zint(-1)
    add("M01 A_5 table with chi_4(3-cycle) = -1", not class_algebra_ok(G5, bad, col5))
    bad = [row[:] for row in A5_TABLE]
    bad[1][3], bad[1][4] = PHI, PHI
    add("M02 A_5 table with phi on both 5-classes", not class_algebra_ok(G5, bad, col5))
    add("M03 witness with a double pole (1,1,1,-2,0)", not in_cone((1, 1, 1, -2, 0), rows5))
    add("M04 witness without chi_3' (1,1,0,-1,0)", not in_cone((1, 1, 0, -1, 0), rows5))
    add("M05 pole without a base zero (0,1,1,-1,0)", not in_cone((0, 1, 1, -1, 0), rows5))
    thin = {r for r in rows5 if r[0] == 1 and sum(r) == 1}
    _, _, fm_ok, pointed, _ = cone_stats(thin, A5_TABLE, range(-2, 3), 5)
    add("M06 cone from the trivial row only loses the Heilbronn bound", (not fm_ok) or (not pointed))
    add("M07 chi_5 - chi_3 (a character on every cyclic subgroup) is rejected by a dihedral row",
        not in_cone((0, -1, 0, 0, 1), rows5))
    bad = [row[:] for row in SL25_TABLE]
    bad[5][7], bad[5][8] = PM1, MPHI
    add("M08 SL(2,5) doublet with the 10-classes carrying the 5-class values", not class_algebra_ok(G25, bad, col25))
    bad = [row[:] for row in SL25_TABLE]
    bad[8][5] = zint(-1)
    add("M09 SL(2,5) sextet with value -1 on 5A", not orthonormal_ok(G25, bad, col25))
    add("M10 bare doublet pole (0,0,0,0,0,-1,0,0,0)", not in_cone((0, 0, 0, 0, 0, -1, 0, 0, 0), rows25))
    f = QUINTIC[:]
    f[1] += 1
    disc, square, root, real_roots, types = quintic_report(f)
    add("M11 quintic with linear coefficient 14", not (square and root == 41959))
    f = QUINTIC[:]
    f[0] = -3
    disc, square, root, real_roots, types = quintic_report(f)
    add("M12 quintic with constant term -3", not (square and root == 41959 and real_roots == 5))
    add("M13 Pascal matrix with one entry raised", not pascal_ok(6, bump=1))
    add("M14 compound determinant after raising one binomial", compound_det(5, 2, bump=1) != 1)
    add("M15 delta-shift identity without the alternating sign",
        not all(delta_shift(n, s, sign=1) == 1 for n in range(1, 6) for s in range(-5, 6)))
    add("M16 state count against pi/sqrt(2) instead of pi/sqrt(3)", not state_count_ok(math.pi / math.sqrt(2))[0])
    add("M17 Dwork slope (p-1)/p instead of (p-1)/p^2",
        not all(dwork_bound_ok(p, 40, Fr(p - 1, p))[0] for p in (2, 3, 5)))
    add("M18 uniformiser with pi^(p-1) = +p", not all(dwork_bound_ok(p, 40, Fr(p - 1, p * p), sign=1)[0] for p in (3, 5)))
    add("M19 the other cube root (-1 + pi)/2 as E(1)", not dwork_unit_root(3, 60, [Fr(-1, 2), Fr(1, 2)])[0])
    add("M20 E(1) = +1 at p = 2", not dwork_unit_root(2, 60, [Fr(1)])[0])
    add("M21 Bose series without the factor n",
        not abs(bose(1.0, power=0) - 1 / (4 * math.sinh(0.5) ** 2)) < 1e-10)
    add("M22 two copies of the same block show no superadditivity gap",
        not geometric_mean_gap(epr12(4), epr12(4))[1])
    add("M23 Schoenhage test with m = kn", not schoenhage_vertices(4, 4, m=16)[0])
    add("M24 pair weight 0.86 against Schoenhage's identity", not (16 ** 0.86 + 9 ** 0.86 < 17))
    rho = complex(0.6, 30.0)
    add("M25 Gaussian closed form with the wrong sign of the variance term",
        not abs(gaussian_transform(rho, 9.0, 0.02, steps=8001) - closed_form(rho, 9.0, 0.02, sign=-1))
        < 1e-6 * abs(closed_form(rho, 9.0, 0.02)))
    online = [complex(0.5, g) for g in ZETA_ORDINATES]
    bound = 2 * sum(math.exp(0.01 * (0.25 - g * g) / 2) for g in ZETA_ORDINATES)
    add("M26 decoy moved onto the line no longer passes the bound",
        not model_excess(online + [complex(0.5, 30.0)], 80.0, 0.01) > bound + 2.5)
    add("M27 delta = 0 removes the room below the square-root barrier", not exponents_ok(Fr(0))[0])
    good = sha256_bytes(b"probe")
    add("M28 manuscript digest with one hex digit changed",
        digest_matches(b"probe", good) and not digest_matches(b"probe", good[:-1] + ("0" if good[-1] != "0" else "1")))
    add("M29 receipt with one custom axiom",
        not receipt_ok({"internal": ["x"], "external": ["Mathlib.Data.Nat.Basic"], "counts": {"axiom": 1}}, 1))
    add("M30 receipt importing a foreign package",
        not receipt_ok({"internal": ["x"], "external": ["Mathlib", "Aesop"], "counts": {}}, 1))
    rays5 = set(state["a5_rays"])
    degs5 = [row[0][0] for row in A5_TABLE]
    add("M31 chi_4 alone accepted as an extreme ray of the A_5 cone", not is_extreme((0, 0, 0, 1, 0), rows5, 5))
    add("M32 dropping the quintic-field row (1,0,0,1,0) changes the extreme rays",
        extreme_rays(set(rows5) - {(1, 0, 0, 1, 0)}, 5)[0] != rays5)
    bad = [row[:] for row in A5_TABLE]
    bad[3][2] = zint(-1)
    c3 = next(s for s in state["a5_subs"] if len(s) == 3)
    add("M33 corrupted table gives a non-integral permutation multiplicity", perm_vector(G5, bad, col5, c3) is None)
    w9 = (0, 0, 0, 0, 0) + SL25_FAITHFUL_WITNESS
    add("M34 the degree-45 join-meet character claimed nonnegative on chi_4' - chi_2",
        not dot(state["sl25_c33"][0], w9) >= 0)
    mixed = sorted(split_rows(rows25, 5)[2])[0]
    tampered = (set(rows25) - {mixed}) | {mixed[:8] + (mixed[8] + 7,)}
    add("M35 a tampered mixed row breaks the product structure of the 2.A_5 cone",
        not product_structure_ok(tampered, 5)[0])
    add("M36 an adapter needing an undeclared lemma is reported",
        needles_missing("theorem order_ne_top (s : C)", ["theorem order_ne_top (s : C)", "theorem order_zero_edge"])
        == ["theorem order_zero_edge"])
    add("M37 a comparator list naming dedekindZeta_criticalLine would cover the adapter input",
        comparator_covers(["OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine"],
                          "dedekindZeta_criticalLine")
        and not comparator_covers(sum(COMPARATOR.values(), []), "dedekindZeta_criticalLine"))
    add("M38 enumeration radius below the Foote-Murty radius misses the Theta(1) = 3 pattern",
        low_negative(rows5, degs5, 3, r2=3) != [(3, A5_WITNESS)])
    add("M39 a doublet pole without a compensating zero lies outside the 2.A_5 cone",
        not in_cone((0, 0, 0, 0, 0, -1, 0, 0, 0), rows25))
    q2, q3 = state["a5_q"]
    add("M40 four-point identity with weights 3 and 3 instead of 3 and 4",
        not all(zadd(zscale(3, a), zscale(3, b)) == (3360 * c, 0) for a, b, c in zip(q2, q3, (0, 1, 1, 4, 3))))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    here = os.path.dirname(os.path.abspath(__file__))
    ap.add_argument("--staged", default="/home/ubuntu/ext_openai_math_0a7d702/src/preprints")
    ap.add_argument("--tar", default=os.path.join(here, "..", "wave-15r", "statements_only.tar"))
    ap.add_argument("--closures", default="/home/ubuntu/w20_fable_openai_384_transcendence_audit")
    ap.add_argument("--repo", default="/home/ubuntu/ext_openai_math_0a7d702/src")
    ap.add_argument("--trusted", default=os.path.join(here, "..", "..", "trusted_imports"))
    ap.add_argument("--adapter", default=os.path.join(here, "..", "..", "history", "external-mining-20261212",
                                                      "openai-20261212", "check", "ERHBridge.lean"))
    ap.add_argument("--json", default="")
    args = ap.parse_args()
    state = {}
    info = stage_custody(args.staged, args.tar)
    stage_a5(state)
    stage_sl25(state)
    stage_quintic(state)
    stage_crossing(state)
    stage_dwork(state)
    stage_prices(state)
    stage_frontend(state)
    info["receipts"] = stage_receipts(args.closures)
    stage_bridge(state)
    info["bridge"] = stage_erh_bridge(args.repo, args.trusted, args.adapter, args.tar)
    muts = mutations(state)
    failed = [c for c in CHECKS if not c[2]]
    missed = [m for m in muts if not m[1]]
    per_stage = {}
    for stage, _, ok, _ in CHECKS:
        a, b = per_stage.get(stage, (0, 0))
        per_stage[stage] = (a + (1 if ok else 0), b + 1)
    for stage in sorted(per_stage):
        print("stage %s: %d/%d" % (stage, per_stage[stage][0], per_stage[stage][1]))
    for c in failed:
        print("FAIL [%s] %s :: %s" % (c[0], c[1], c[3][:300]))
    for m in missed:
        print("MISSED MUTATION %s" % m[0])
    print("custody: staged manuscripts %s, statements TAR %s, Lean receipts %s"
          % tuple("checked" if info[k] else "not present (skipped)" for k in ("staged", "tar", "receipts")))
    print("A_5: cone points %d, with a negative coordinate %d, minimal %s, distinct monomial rows %d"
          % state["a5_cone"])
    print("2.A_5: doublet-pole witnesses %d, minimal %s; box cone %d, negative %d, rows %d"
          % (state["sl25_doublet"] + (state["sl25_cone"][0], state["sl25_cone"][1], state["sl25_cone"][3])))
    print("quintic: disc %d, sqrt %d, real roots %d, cycle types %s" % state["quintic"])
    print("bridge: pinned repo %s, frozen interfaces %s, draft adapter %s"
          % tuple("checked" if info["bridge"][k] else "not present (skipped)" for k in ("repo", "trusted", "adapter")))
    print("A_5 extreme rays: %s" % (state["a5_rays"],))
    print("A_5 join-meet: pairs %d, characters %d, exceptions %s" % state["a5_jm"])
    print("A_5 quotients: characters %d, exceptions %s" % state["a5_quo"])
    print("2.A_5 faithful rays: %s" % (state["sl25_frays"],))
    print("2.A_5 join-meet: pairs %d, characters %d, exceptions %d, violated on a faithful ray %s" % state["sl25_jm"])
    print("checks passed: %d/%d; mutations detected: %d/%d"
          % (len(CHECKS) - len(failed), len(CHECKS), len(muts) - len(missed), len(muts)))
    if args.json:
        with open(args.json, "w") as fh:
            json.dump({"pin": PIN, "checks": CHECKS, "mutations": muts, "info": info,
                       "state": {k: v for k, v in state.items()
                                 if k in ("a5_cone", "sl25_doublet", "sl25_cone", "quintic", "fermion_ratios",
                                          "dwork_worst_gap", "flattening_products", "decoy_growth",
                                          "prime_band_dev", "a5_rays", "a5_jm", "a5_quo", "a5_q_signs",
                                          "sl25_frays", "sl25_low2", "sl25_jm", "sl25_jm_pairs", "sl25_quo", "sl25_c33",
                                          "ev_reach")}},
                      fh, indent=1, default=str)
    return 0 if not failed and not missed else 1


if __name__ == "__main__":
    sys.exit(main())
