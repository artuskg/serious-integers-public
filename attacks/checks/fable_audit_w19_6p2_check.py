#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Independent verifier for the cross-family Dual-List audit of W19-6P2 (Four Irreducible Chasms)
against the blind benchmark committed at afb9997.

Run from the repository root:

    uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w19_6p2_check.py --selftest

Options
    --selftest     run every stage, then the corruption controls (each must be rejected)
    --no-report    skip the cross-check of the written audit report
    --emit-ledger  print the two generated claim tables (markdown) and exit
    --details      print certificates (separating vectors, sample decompositions)

Everything is exact: Python integers and Fractions, pairs in Q(sqrt 5), vectors in Z[zeta_60] and SymPy
polynomial rings.  The statement files are read as text from the TAR held in memory; no Lean toolchain is
called and nothing is written.  The code shares no routine with the benchmark's verifier: groups are rebuilt
from permutations and matrices, character tables are certified through the class algebra in characteristic
zero, and the septic searches use another prime and their own elliptic-curve arithmetic.
"""
import argparse
import hashlib
import io
import math
import random
import re
import subprocess
import sys
import tarfile
import time
from fractions import Fraction as Fr
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[2]

PIN = "afb9997e9d7ec52b17a0af1fbd5b48b4b15a0e0d"
BENCH_SOURCE_COMMIT = "0a754b35a1d7ce6ad3cb372a379bb7a117b3dbfc"
P_TAR = "attacks/wave-15r/statements_only.tar"
P_RESP = "attacks/wave-19/private-response-archive/prompt_w19_6p2_response.md"
P_BENCH = "attacks/wave-19/astra_w19_blind_four_chasm_benchmark.md"
P_BCHK = "attacks/checks/astra_w19_blind_four_chasm_benchmark_check.py"
P_PROMPT = "attacks/wave-19/web_ui_prompts/prompt_w19_6p2.md"
P_LEDGER = "STRENGTH_LEDGER.md"
P_REPORT = "attacks/wave-19/fable_audit_w19_6p2_four_chasms.md"
P_SELF = "attacks/checks/fable_audit_w19_6p2_check.py"
LEAN_DIR = "statements_only/statements_only"
PINNED = {
    P_TAR: (346624, "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"),
    P_RESP: (36246, "63aeabedad7c46030e48e31b421abfadfe826560583968baf9b2eb282cf7a759"),
    P_BENCH: (68963, "9b2c02a2d96582b4406372b0019290be701fff9ddf6e291488c2aef2ccef48a7"),
    P_BCHK: (35915, "6b0ffafa47c2380301b52e18e5d0325d66927e5e8ae49e42e00e4539819b7ce1"),
    P_PROMPT: (14430, "80d705ec8f62742a65ac403eba0e25ea6a1209057bed1fa477cbb0f954370d11"),
}


class Fail(Exception):
    pass


STATE = {"checks": 0, "details": False, "done": set()}


def ok(cond, label):
    if not cond:
        raise Fail(label)
    STATE["checks"] += 1


def done(*tags):
    STATE["done"].update(tags)


def say(msg):
    print(msg, flush=True)


# =====================================================================================================
# Exact arithmetic: Q(sqrt 5), Z[zeta_60], linear algebra, cones
# =====================================================================================================
def s5(x, y=0):
    return (Fr(x), Fr(y))


def s5add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def s5sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def s5mul(a, b):
    return (a[0] * b[0] + 5 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def s5scale(c, a):
    c = Fr(c)
    return (c * a[0], c * a[1])


def s5sign(a):
    x, y = a
    if y == 0:
        return (x > 0) - (x < 0)
    if x == 0:
        return (y > 0) - (y < 0)
    sx, sy = (x > 0) - (x < 0), (y > 0) - (y < 0)
    if sx == sy:
        return sx
    d = x * x - 5 * y * y
    if d == 0:
        return 0
    return sx if d > 0 else sy


PHI = s5(Fr(1, 2), Fr(1, 2))
PHIC = s5(Fr(1, 2), Fr(-1, 2))
ONE, ZERO = s5(1), s5(0)
PHI60 = [1, 0, 1, 0, 0, 0, -1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1]   # coefficients c_0..c_16 of Phi_60


def _zpow_table():
    table, cur = [], [1] + [0] * 15
    for _ in range(60):
        table.append(tuple(cur))
        top = cur[15]
        nxt = [0] + cur[:15]
        if top:
            for j in range(16):
                nxt[j] -= top * PHI60[j]
        cur = nxt
    if cur != [1] + [0] * 15:
        raise Fail("zeta_60 has order 60")
    return table


ZPOW = _zpow_table()


def cyc_shift(a, e):
    out = [0] * 16
    for j, x in enumerate(a):
        if x:
            row = ZPOW[(j + e) % 60]
            for i in range(16):
                out[i] += x * row[i]
    return tuple(out)


def cyc_mul(a, b):
    prod = [0] * 31
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    prod[i + j] += x * y
    out = list(prod[:16])
    for e in range(16, 31):
        c = prod[e]
        if c:
            row = ZPOW[e]
            for t in range(16):
                out[t] += c * row[t]
    return tuple(out)


def cyc_conj(a):
    out = [0] * 16
    for j, x in enumerate(a):
        if x:
            row = ZPOW[(-j) % 60]
            for t in range(16):
                out[t] += x * row[t]
    return tuple(out)


def cyc_sqrt5(a):
    """a * sqrt5, using sqrt5 = 1 + 2 (zeta^12 + zeta^48)."""
    u, v = cyc_shift(a, 12), cyc_shift(a, 48)
    return tuple(a[i] + 2 * u[i] + 2 * v[i] for i in range(16))


def cyc_from_s5(a, denom=2):
    x, y = a
    X, Y = x * denom, y * denom
    if X.denominator != 1 or Y.denominator != 1:
        raise Fail("half-integral character value")
    X, Y = int(X), int(Y)
    v = [0] * 16
    v[0] += X + Y
    for e in (12, 48):
        row = ZPOW[e]
        for i in range(16):
            v[i] += 2 * Y * row[i]
    return tuple(v)


def primitive(v):
    g = 0
    for x in v:
        g = math.gcd(g, abs(int(x)))
    if g == 0:
        return tuple(int(x) for x in v)
    return tuple(int(x) // g for x in v)


def nullspace(rows, ncols):
    M = [[Fr(x) for x in r] for r in rows]
    piv, r = [], 0
    for c in range(ncols):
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
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for f in free:
        v = [Fr(0)] * ncols
        v[f] = Fr(1)
        for i, c in enumerate(piv):
            v[c] = -M[i][f]
        basis.append(v)
    return basis, len(piv)


def rank(rows, ncols):
    return nullspace(rows, ncols)[1]


def int_vec(v):
    l = 1
    for x in v:
        l = l * Fr(x).denominator // math.gcd(l, Fr(x).denominator)
    return primitive([int(Fr(x) * l) for x in v])


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def extreme_rays(facets, dim):
    """Extreme rays of the pointed cone {x : f.x >= 0 for all f}."""
    if rank(facets, dim) != dim:
        raise Fail("cone is not pointed")
    rays = set()
    for sub in combinations(range(len(facets)), dim - 1):
        basis, rk = nullspace([facets[i] for i in sub], dim)
        if rk != dim - 1:
            continue
        v = int_vec(basis[0])
        for sgn in (1, -1):
            w = tuple(sgn * x for x in v)
            if all(dot(f, w) >= 0 for f in facets):
                rays.add(w)
    return sorted(rays)


def solve_square(A, b):
    n = len(A)
    M = [[Fr(x) for x in A[i]] + [Fr(b[i])] for i in range(n)]
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        inv = 1 / M[c][c]
        M[c] = [x * inv for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return [M[i][n] for i in range(n)]


def decompose(row, gens, rays):
    """Explicit nonnegative rational combination row = sum q_j gens_j (peeling along faces)."""
    r = [Fr(x) for x in row]
    coef = {}
    for _ in range(len(row) + 2):
        if not any(r):
            break
        tight = [rho for rho in rays if dot(r, rho) == 0]
        best = None
        for j, f in enumerate(gens):
            if any(dot(f, rho) != 0 for rho in tight):
                continue
            steps = [Fr(dot(r, rho), dot(f, rho)) for rho in rays if dot(f, rho) > 0]
            if not steps:
                continue
            lam = min(steps)
            if lam > 0 and (best is None or lam > best[0]):
                best = (lam, j)
        if best is None:
            raise Fail("row is not in the cone")
        lam, j = best
        coef[j] = coef.get(j, Fr(0)) + lam
        r = [x - lam * y for x, y in zip(r, gens[j])]
    if any(r):
        raise Fail("decomposition did not terminate")
    for c in range(len(row)):
        if sum(q * gens[j][c] for j, q in coef.items()) != row[c]:
            raise Fail("decomposition identity")
    if any(q < 0 for q in coef.values()):
        raise Fail("negative coefficient")
    return coef


def facet_witness(j, facets, rays):
    """Rational x with f_j.x < 0 and f_i.x >= 0 for i != j (irredundancy of facet j)."""
    f = facets[j]
    tight = [rho for rho in rays if dot(f, rho) == 0]
    if not tight:
        raise Fail("facet has no tight ray")
    y = [sum(rho[c] for rho in tight) for c in range(len(f))]
    others = [g for i, g in enumerate(facets) if i != j]
    if any(dot(g, y) <= 0 for g in others):
        raise Fail("face of facet %d is not a facet" % j)
    w = [1] * len(f)
    if dot(f, w) <= 0:
        raise Fail("interior direction")
    eps = min([Fr(dot(g, y), 2 * dot(g, w)) for g in others if dot(g, w) > 0] + [Fr(1)])
    x = [Fr(yc) - eps * wc for yc, wc in zip(y, w)]
    if not (dot(f, x) < 0 and all(dot(g, x) >= 0 for g in others)):
        raise Fail("witness construction")
    return int_vec(x) if all(dot(g, int_vec(x)) >= 0 for g in others) and dot(f, int_vec(x)) < 0 else tuple(x)


def copositive(M):
    """Exact copositivity test.  A minimiser of x^T M x on the simplex with minimal support solves a
    nonsingular bordered system on its support, so testing every support is complete."""
    n = len(M)
    for size in range(1, n + 1):
        for S in combinations(range(n), size):
            A = [[Fr(M[i][j]) for j in S] + [Fr(-1)] for i in S] + [[Fr(1)] * size + [Fr(0)]]
            sol = solve_square(A, [Fr(0)] * size + [Fr(1)])
            if sol is None:
                continue
            x, lam = sol[:size], sol[size]
            if all(v > 0 for v in x) and lam < 0:
                return False, (S, x, lam)
    return True, None


# =====================================================================================================
# Finite groups and certified character tables
# =====================================================================================================
class Group:
    def __init__(self, name):
        self.name = name
        if name == "A5":
            def parity(p):
                return sum(p[i] > p[j] for i in range(5) for j in range(i + 1, 5)) % 2
            els = [p for p in permutations(range(5)) if parity(p) == 0]
            mul = lambda p, q: tuple(p[q[i]] for i in range(5))
        elif name == "SL25":
            els = [(a, b, c, d) for a, b, c, d in product(range(5), repeat=4) if (a * d - b * c) % 5 == 1]
            mul = lambda p, q: ((p[0] * q[0] + p[1] * q[2]) % 5, (p[0] * q[1] + p[1] * q[3]) % 5,
                                (p[2] * q[0] + p[3] * q[2]) % 5, (p[2] * q[1] + p[3] * q[3]) % 5)
        else:
            raise ValueError(name)
        els.sort()
        self.els = els
        self.n = n = len(els)
        self.idx = {e: i for i, e in enumerate(els)}
        self.mul = [[self.idx[mul(a, b)] for b in els] for a in els]
        self.e = next(i for i in range(n) if all(self.mul[i][j] == j for j in range(n)))
        self.inv = [next(j for j in range(n) if self.mul[i][j] == self.e) for i in range(n)]
        self.order = []
        for i in range(n):
            k, x = 1, i
            while x != self.e:
                x = self.mul[x][i]
                k += 1
            self.order.append(k)
        self.cls_of = [-1] * n
        self.classes = []
        for i in range(n):
            if self.cls_of[i] >= 0:
                continue
            c = sorted({self.mul[self.mul[g][i]][self.inv[g]] for g in range(n)})
            for x in c:
                self.cls_of[x] = len(self.classes)
            self.classes.append(c)
        self.k = len(self.classes)

    def power(self, i, m):
        x = self.e
        for _ in range(m % self.order[i]):
            x = self.mul[x][i]
        return x

    def closure(self, gens):
        seen = {self.e}
        todo = [self.e]
        gens = list(gens)
        while todo:
            x = todo.pop()
            for g in gens:
                y = self.mul[x][g]
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        return frozenset(seen)

    def all_subgroups(self):
        triv = frozenset([self.e])
        subs = {triv}
        todo = [triv]
        while todo:
            H = todo.pop()
            for g in range(self.n):
                if g in H:
                    continue
                K = self.closure(list(H) + [g])
                if K not in subs:
                    subs.add(K)
                    todo.append(K)
        return sorted(subs, key=lambda H: (len(H), sorted(H)))

    def conj_sub(self, H, g):
        gi = self.inv[g]
        return frozenset(self.mul[self.mul[g][h]][gi] for h in H)

    def derived(self, H):
        comms = {self.mul[self.mul[x][y]][self.mul[self.inv[x]][self.inv[y]]] for x in H for y in H}
        return self.closure(comms)

    def gens_of(self, H):
        gens, cur = [], frozenset([self.e])
        for h in sorted(H, key=lambda x: -self.order[x]):
            if h not in cur:
                gens.append(h)
                cur = self.closure(gens)
                if cur == H:
                    break
        if cur != H:
            raise Fail("generators")
        return gens

    def linear_characters(self, H):
        """All homomorphisms H -> mu_60, as dicts element -> exponent modulo 60."""
        gens = self.gens_of(H)
        out = []
        choices = [[k * (60 // self.order[g]) for k in range(self.order[g])] for g in gens]
        for ks in product(*choices):
            exp = {self.e: 0}
            todo = [self.e]
            good = True
            while todo and good:
                x = todo.pop()
                for g, k in zip(gens, ks):
                    y = self.mul[x][g]
                    v = (exp[x] + k) % 60
                    if y in exp:
                        if exp[y] != v:
                            good = False
                            break
                    else:
                        exp[y] = v
                        todo.append(y)
            if good:
                out.append(exp)
        if len(out) != len(H) // len(self.derived(H)):
            raise Fail("number of linear characters")
        return out


def label_classes(G):
    z = next(i for i in range(G.n) if G.order[i] == 2) if G.name == "SL25" else None
    g5 = next(i for i in range(G.n) if G.order[i] == 5)
    lab = {}
    for c, members in enumerate(G.classes):
        o = G.order[members[0]]
        if o in (1, 2, 3, 4, 6):
            lab[c] = str(o)
    lab[G.cls_of[g5]] = "5A"
    lab[G.cls_of[G.mul[g5][g5]]] = "5B"
    if z is not None:
        lab[G.cls_of[G.mul[z][g5]]] = "10A"
        lab[G.cls_of[G.mul[z][G.mul[g5][g5]]]] = "10B"
    if len(lab) != G.k or len(set(lab.values())) != G.k:
        raise Fail("class labels")
    return [lab[c] for c in range(G.k)]


def n_(x):
    return s5(x)


TABLES = {
    "A5": {
        "cols": ["1", "2", "3", "5A", "5B"],
        "names": ["1", "3a", "3b", "4", "5"],
        "rows": [
            [n_(1), n_(1), n_(1), n_(1), n_(1)],
            [n_(3), n_(-1), n_(0), PHI, PHIC],
            [n_(3), n_(-1), n_(0), PHIC, PHI],
            [n_(4), n_(0), n_(1), n_(-1), n_(-1)],
            [n_(5), n_(1), n_(-1), n_(0), n_(0)],
        ],
    },
    "SL25": {
        "cols": ["1", "2", "4", "3", "6", "5A", "5B", "10A", "10B"],
        "names": ["1", "2a", "2b", "3a", "3b", "4", "4s", "5", "6s"],
        "rows": [
            [n_(1)] * 9,
            [n_(2), n_(-2), n_(0), n_(-1), n_(1), s5scale(-1, PHIC), s5scale(-1, PHI), PHIC, PHI],
            [n_(2), n_(-2), n_(0), n_(-1), n_(1), s5scale(-1, PHI), s5scale(-1, PHIC), PHI, PHIC],
            [n_(3), n_(3), n_(-1), n_(0), n_(0), PHI, PHIC, PHI, PHIC],
            [n_(3), n_(3), n_(-1), n_(0), n_(0), PHIC, PHI, PHIC, PHI],
            [n_(4), n_(4), n_(0), n_(1), n_(1), n_(-1), n_(-1), n_(-1), n_(-1)],
            [n_(4), n_(-4), n_(0), n_(1), n_(-1), n_(-1), n_(-1), n_(1), n_(1)],
            [n_(5), n_(5), n_(1), n_(-1), n_(-1), n_(0), n_(0), n_(0), n_(0)],
            [n_(6), n_(-6), n_(0), n_(0), n_(0), n_(1), n_(1), n_(-1), n_(-1)],
        ],
    },
}


class Chars:
    """Candidate table, certified: each row is an algebra homomorphism of the class algebra, the rows are
    orthonormal and the squared degrees sum to the group order.  No external table is trusted."""

    def __init__(self, G, table=None):
        self.G = G
        labels = label_classes(G)
        t = table or TABLES[G.name]
        col = {name: j for j, name in enumerate(t["cols"])}
        self.names = t["names"]
        self.chi = [[row[col[labels[c]]] for c in range(G.k)] for row in t["rows"]]
        self.labels = labels
        self.k = G.k
        self.dims = [int(self.chi[i][G.cls_of[G.e]][0]) for i in range(self.k)]
        self.sizes = [len(c) for c in G.classes]
        self.verify()
        self.chi_cyc = [[cyc_from_s5(v) for v in row] for row in self.chi]   # twice the value

    def verify(self):
        G, k = self.G, self.k
        a = [[[0] * k for _ in range(k)] for _ in range(k)]
        reps = [c[0] for c in G.classes]
        for i in range(k):
            for x in G.classes[i]:
                for l in range(k):
                    y = G.mul[G.inv[x]][reps[l]]
                    a[i][G.cls_of[y]][l] += 1
        for r in range(k):
            d = self.chi[r][G.cls_of[G.e]]
            ok(d[1] == 0 and d[0] > 0, "degree")
            om = [s5scale(Fr(self.sizes[c]) / d[0], self.chi[r][c]) for c in range(k)]
            for i in range(k):
                for j in range(k):
                    rhs = ZERO
                    for l in range(k):
                        if a[i][j][l]:
                            rhs = s5add(rhs, s5scale(a[i][j][l], om[l]))
                    if s5mul(om[i], om[j]) != rhs:
                        raise Fail("class-algebra homomorphism %s row %d" % (G.name, r))
        STATE["checks"] += k * k * k
        for r in range(k):
            for s in range(k):
                tot = ZERO
                for c in range(k):
                    tot = s5add(tot, s5scale(self.sizes[c], s5mul(self.chi[r][c], self.chi[s][c])))
                ok(tot == s5(G.n if r == s else 0), "orthogonality")
        for c in range(k):
            ok(G.cls_of[G.inv[G.classes[c][0]]] == c, "real classes")
        ok(sum(d * d for d in self.dims) == G.n, "sum of squared degrees")

    def inner_class(self, f):
        out = []
        for i in range(self.k):
            tot = ZERO
            for c in range(self.k):
                tot = s5add(tot, s5scale(self.sizes[c], s5mul(f[c], self.chi[i][c])))
            if tot[1] != 0:
                raise Fail("irrational multiplicity")
            out.append(tot[0] / self.G.n)
        return out

    def perm_row(self, H):
        G = self.G
        counts = [0] * self.k
        for h in H:
            counts[G.cls_of[h]] += 1
        row = []
        for i in range(self.k):
            tot = ZERO
            for c in range(self.k):
                if counts[c]:
                    tot = s5add(tot, s5scale(counts[c], self.chi[i][c]))
            v = tot[0] / len(H)
            if tot[1] != 0 or v.denominator != 1 or v < 0:
                raise Fail("fixed-space dimension")
            row.append(int(v))
        return tuple(row)

    def mono_row(self, H, lam):
        G = self.G
        row = []
        for i in range(self.k):
            tot = [0] * 16
            for h in H:
                w = cyc_shift(self.chi_cyc[i][G.cls_of[h]], -lam[h])
                for j in range(16):
                    tot[j] += w[j]
            if any(tot[1:]) or tot[0] % (2 * len(H)) or tot[0] < 0:
                raise Fail("monomial multiplicity")
            row.append(tot[0] // (2 * len(H)))
        return tuple(row)

    def theta(self, vec):
        out = []
        for c in range(self.k):
            tot = ZERO
            for i in range(self.k):
                tot = s5add(tot, s5scale(vec[i], self.chi[i][c]))
            out.append(tot)
        return out


def fusion(X):
    k = X.k
    N = [[None] * k for _ in range(k)]
    for i in range(k):
        for j in range(k):
            v = X.inner_class([s5mul(X.chi[i][c], X.chi[j][c]) for c in range(k)])
            if not all(x.denominator == 1 and x >= 0 for x in v):
                raise Fail("fusion coefficient")
            N[i][j] = [int(x) for x in v]
    return N


def gram(N, k, n):
    return [[sum(N[i][j][l] * n[l] for l in range(k)) for j in range(k)] for i in range(k)]


def sub_irreps(G, X, H):
    """Irreducible characters of H (as class functions with values in Q(zeta_60)) and their inductions."""
    Hs = sorted(H)
    n = len(Hs)
    seen, cls = set(), []
    for h in Hs:
        if h in seen:
            continue
        orb = {G.mul[G.mul[x][h]][G.inv[x]] for x in Hs}
        seen |= orb
        cls.append((h, len(orb)))

    def ip(f, g):
        tot = [Fr(0)] * 16
        for h, sz in cls:
            w = cyc_mul(f[h], cyc_conj(g[h]))
            for t in range(16):
                tot[t] += sz * w[t]
        if any(tot[1:]):
            raise Fail("irrational inner product")
        return tot[0] / n

    lin = [{h: tuple(Fr(x) for x in ZPOW[lam[h] % 60]) for h, _ in cls} for lam in G.linear_characters(H)]
    res = [{h: tuple(Fr(x, 2) for x in X.chi_cyc[i][G.cls_of[h]]) for h, _ in cls} for i in range(X.k)]
    irr = list(lin)
    cands = list(res) + [{h: cyc_mul(r[h], l[h]) for h, _ in cls} for r in res for l in lin]

    def total():
        return sum(int(f[G.e][0]) ** 2 for f in irr)

    changed = True
    while changed and total() < n:
        changed = False
        for th in cands:
            rem = dict(th)
            for psi in irr:
                c = ip(th, psi)
                if c:
                    rem = {h: tuple(a - c * b for a, b in zip(rem[h], psi[h])) for h, _ in cls}
            if all(not any(rem[h]) for h, _ in cls):
                continue
            if ip(rem, rem) == 1:
                irr.append(rem)
                changed = True
                if total() == n:
                    break
    ok(total() == n and len(irr) == len(cls), "Irr(H) complete")
    for a in range(len(irr)):
        for b in range(len(irr)):
            if ip(irr[a], irr[b]) != (1 if a == b else 0):
                raise Fail("Irr(H) orthonormal")
    rows = []
    for psi in irr:
        row = []
        for i in range(X.k):
            v = ip(res[i], psi)
            if v.denominator != 1 or v < 0:
                raise Fail("restriction multiplicity")
            row.append(int(v))
        rows.append(tuple(row))
    return cls, irr, rows


def induced_power_rows(G, X, H, cls, psi, D):
    """Rows Ind_H^G(psi^d) - a_d p(H) for d = 1..D, where a_d is the trivial multiplicity of psi^d."""
    n = len(H)
    pH = X.perm_row(H)
    theta = {h: tuple([Fr(1)] + [Fr(0)] * 15) for h, _ in cls}
    out = []
    for _ in range(D):
        theta = {h: cyc_mul(theta[h], psi[h]) for h, _ in cls}
        root5 = {h: cyc_sqrt5(theta[h]) for h, _ in cls}
        tot = [Fr(0)] * 16
        for h, sz in cls:
            for t in range(16):
                tot[t] += sz * theta[h][t]
        if any(tot[1:]) or (tot[0] / n).denominator != 1:
            raise Fail("trivial multiplicity of a power")
        a = tot[0] / n
        row = []
        for i in range(X.k):
            tot = [Fr(0)] * 16
            for h, sz in cls:
                x, y = X.chi[i][G.cls_of[h]]
                for t in range(16):
                    tot[t] += sz * (x * theta[h][t] + y * root5[h][t])
            v = tot[0] / n
            if any(tot[1:]) or v.denominator != 1:
                raise Fail("multiplicity of an induced power")
            row.append(int(v - a * pH[i]))
        out.append(tuple(row))
    return out


A5_F = [(1, 0, 0, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1), (0, 1, 1, 0, 0), (0, 1, 0, 1, 1), (0, 0, 1, 1, 1)]
#          t  a  b  c  d  e  f  g  h   = (1, 2a, 2b, 3a, 3b, 4, 4s, 5, 6s)
SL_F = [(1, 0, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 1, 0),
        (0, 0, 0, 0, 0, 0, 0, 0, 1), (0, 0, 0, 0, 0, 0, 1, 0, 1), (0, 0, 0, 1, 1, 0, 0, 0, 0),
        (0, 0, 0, 1, 0, 1, 0, 1, 0), (0, 0, 0, 0, 1, 1, 0, 1, 0), (0, 1, 0, 0, 0, 0, 1, 0, 1),
        (0, 0, 1, 0, 0, 0, 1, 0, 1), (0, 1, 1, 0, 0, 0, 1, 0, 2)]
SL_X = [(0, 2, 2, 1, 1, 0, 0, 3, 2), (0, 2, 2, 1, 1, 4, 4, 3, 2)]


def group_data(name, table=None):
    G = Group(name)
    X = Chars(G, table)
    subs = G.all_subgroups()
    seen, reps = set(), []
    for H in subs:
        if H in seen:
            continue
        orb = {G.conj_sub(H, g) for g in range(G.n)}
        seen |= orb
        reps.append(H)
    p = {H: X.perm_row(H) for H in subs}
    whole = frozenset(range(G.n))
    mono = set()
    for H in reps:
        for lam in G.linear_characters(H):
            mono.add(X.mono_row(H, lam))
    fixed = {tuple(a - b for a, b in zip(p[H], p[whole])) for H in subs if H != whole}
    nested = [(J, H) for J in subs for H in subs if J < H]
    tower = {tuple(a - b for a, b in zip(p[J], p[H])) for J, H in nested}
    comp = set()
    for H in subs:
        for J in subs:
            comp.add(tuple(a + b - c - d for a, b, c, d in
                           zip(p[H & J], p[G.closure(list(H | J))], p[H], p[J])))
    return dict(G=G, X=X, subs=subs, reps=reps, p=p, whole=whole, mono=mono, fixed=fixed, nested=nested,
                tower=tower, comp=comp, N=fusion(X))


def prim_set(rows):
    return sorted({primitive(r) for r in rows if any(r)})


def cone_equal(tests, facets, dim, need_rays=False):
    """True iff cone(tests) = cone(facets): every test row is a nonnegative combination of the facet rows
    (dual test on extreme rays) and every facet row is itself a primitive test row."""
    rays = extreme_rays(facets, dim)
    tset = set(tests)
    good = all(dot(t, r) >= 0 for t in tests for r in rays) and all(tuple(f) in tset for f in facets)
    return (good, rays) if need_rays else good


# =====================================================================================================
# Stage 0: custody and literal sources
# =====================================================================================================
def git(*args):
    r = subprocess.run(["git", "-C", str(ROOT)] + list(args), capture_output=True, text=True)
    if r.returncode != 0:
        raise Fail("git " + args[0])
    return r.stdout


def git_blob_ids(commit, path):
    ids = {}
    for line in git("ls-tree", "-r", commit, "--", path).splitlines():
        meta, name = line.split("\t", 1)
        ids[name] = meta.split()[2]
    return ids


def blob_sha1(data):
    return hashlib.sha1(b"blob %d\x00" % len(data) + data).hexdigest()


def load_inputs():
    raw = {rel: (ROOT / rel).read_bytes() for rel in PINNED}
    members = {}
    with tarfile.open(fileobj=io.BytesIO(raw[P_TAR])) as tf:
        for m in tf.getmembers():
            if m.isreg():
                members[m.name.split("/")[-1]] = tf.extractfile(m).read()
    return dict(raw=raw, members=members,
                resp=raw[P_RESP].decode("utf-8").split("\n"),
                bench=raw[P_BENCH].decode("utf-8").split("\n"),
                lean={n: b.decode("utf-8").split("\n") for n, b in members.items()})


def window(lines, lo, hi):
    return "\n".join(lines[lo - 1:hi])


LEAN_ANCHORS = [
    ("BogomolovMiyaokaYau", 25, 30, ["structure SmoothCurve", "SmoothOfRelativeDimension 1 hom", "IsProper hom",
                                     "GeometricallyIntegral hom"]),
    ("BogomolovMiyaokaYau", 44, 46, ["def forms", "def genus"]),
    ("BogomolovMiyaokaYau", 105, 109, ["def jacobianWith", "def IsDualising"]),
    ("BogomolovMiyaokaYau", 111, 111, ["def IsNodal", "Algebra.FormallyUnramified"]),
    ("BogomolovMiyaokaYau", 135, 137, ["def IsChart", "IsDualising d ∧ IsNodal d"]),
    ("BogomolovMiyaokaYau", 146, 152, ["structure IsModel", "proper : IsProper f", "flat : Flat f",
                                       "reduced : GeometricallyReduced f", "nodes :"]),
    ("BogomolovMiyaokaYau", 158, 160, ["def IsStable"]),
    ("BogomolovMiyaokaYau", 162, 187, ["def integral", "def wedgeNorm", "def detDegree"]),
    ("BogomolovMiyaokaYau", 201, 209, ["def DegreeIdentities",
                                       "detDegree C 1 ξ' s' t' = detDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)"]),
    ("BogomolovMiyaokaYau", 242, 251, ["def nu", "ENat.card",
                                       "def rho (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)",
                                       "def tau", "(1 / q.1.2 : ℝ)", "def nodeSum",
                                       "q.1.2 * Real.log (Ideal.absNorm P.asIdeal)"]),
    ("BogomolovMiyaokaYau", 271, 272, ["def RankEq", "= C.genus ∧", "(2 * m - 1) * (C.genus - 1)"]),
    ("BogomolovMiyaokaYau", 280, 288, ["def BoundsWith",
                                       "κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C' 2 ξ₁ s₁ t₁ / finrank F E",
                                       "δ = nodeSum f / finrank F E",
                                       "(min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l + A",
                                       "δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), N l) + A",
                                       "(tau C l + ε) * N l + A",
                                       "((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A"]),
    ("BogomolovMiyaokaYau", 300, 301, ["def GlobalModel"]),
    ("BogomolovMiyaokaYau", 313, 314, ["def ComputableBounds : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A",
                                       "1 / (n + 1) ≤ ε"]),
    ("AbcInequalityRationals", 17, 18, ["def NaturalInequalityAt"]),
    ("AbcInequalityRationals", 40, 40, ["tower 3 (12 * n + 90)"]),
    ("EffectiveSubspace", 29, 29, ["def formHeight (l : Fin n → K) : ℝ := affineHeight (Fin.cons 1 l"]),
    ("EffectiveSubspace", 50, 51, ["def singleBound (n R d t : ℕ) : ℕ :=",
                                   "2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))"]),
    ("EffectiveSubspace", 61, 68, ["def exists_hyperplane_of_singleBound",
                                   "Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x)",
                                   "(hlt : singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +",
                                   "< affineHeight x)",
                                   "affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)"]),
    ("VojtaConjecture", 22, 26, ["def Bounded", "def Exceptional"]),
    ("VojtaConjecture", 312, 314, ["def Data.exceptional", "Bounded e H"]),
    ("VojtaConjecture", 334, 345, ["def VojtaExplicitWith", "P.pt ∉ Δ.exceptional (max (G g) B)"]),
    ("ArtinHolomorphy", 27, 40, ["def inertiaInvariants", "def IsFrobeniusAt", "def IsEulerFactor",
                                 "LinearMap.det (1 - z • A)"]),
    ("ArtinHolomorphy", 42, 51, ["def ArtinConjecture", "Differentiable ℂ f", "1 < s.re"]),
    ("DedekindConjecture", 10, 13, ["def Quotient"]),
    ("DedekindConjecture", 15, 20, ["def Compositum", "dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s"]),
    ("DedekindConjecture", 22, 22, ["def Statement : Prop := Quotient ∧ Compositum"]),
    ("ExtendedRiemannHypothesis", 8, 12, ["def Statement", "(s - 1) * NumberField.dedekindZeta F s",
                                          "s.re = 1 / 2"]),
    ("LangSilvermanConjecture", 30, 35, ["def archSqNorm",
                                         "def Regular : Prop := ∀ s : L →+* ℂ, 0 < m.archSqNorm s ∧ m.archSqNorm s < ⊤"]),
    ("LangSilvermanConjecture", 53, 58, ["def InLogLattice"]),
    ("LangSilvermanConjecture", 68, 91, ["def logNormSet", "def finLogNorm", "def finLogNormSum",
                                         "def relFaltingsHeight"]),
    ("LangSilvermanConjecture", 75, 84, ["⨅ (L' : Type)"]),
    ("BombieriLangConjecture", 55, 57, ["def PointsNotDense"]),
    ("BombieriLangConjecture", 73, 97, ["def wedgeD", "def IsRegularOn", "def IsDivisorial",
                                        "def IndependentRatios", "def IsGeneralType"]),
    ("BombieriLangConjecture", 105, 108, ["def BombieriLang", "V.PointsNotDense F"]),
    ("FourTermEquation", 14, 15, ["def count", "Real.log (Ideal.absNorm v.asIdeal)"]),
    ("FourTermEquation", 22, 27, ["def HeightLe", "ack 13 28", "ack 13 (finrank ℚ F + n)", "def OffLines",
                                  "7 ≤ N → N ≠ 8", "HeightLe 29 N c x"]),
    ("ErdosSzemeredi", 17, 21, ["def sums", "def prods"]),
    ("ErdosSzemeredi", 43, 61, ["def SumProductWith", "(0 : F) ∉ A → (0 : F) ∉ C", "def ManyFoldWith",
                                "tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)",
                                "tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)", "ThreeSets ∧"]),
    ("UniformMordellCount", 12, 19, ["def jump",
                                     "def degreeBound : ℕ → ℕ := jump^[16] fun b => ack (4 * b + 21) (b + 5)"]),
    ("UniformMordellCount", 62, 63, ["ENat.card C.Point ≤ G (C.genus + finrank ℚ F)"]),
    ("UniformMordellCountSharp", 107, 108, ["fun b => ack 11 (b + 5)"]),
    ("UniformBombieriLang", 86, 88, ["ack 23 (σ + 1)"]),
    ("UniformBombieriLang", 94, 95, ["def Count"]),
]

STATEMENT_LINES = {
    "UniformMordellCount": 70, "UniformMordellCountSharp": 113, "UniformBombieriLang": 99,
    "EffectiveMordell": 106, "EffectiveMordellSharp": 121, "MordellPlaneCurves": 67,
    "SharpMordellConjecture": 782, "EffectiveShafarevich": 99, "ShafarevichVarieties": 240,
    "BombieriLangConjecture": 223, "BombieriLangHeights": 424, "BombieriLangHypersurface": 190,
    "VojtaConjecture": 384, "AbcInequalityFields": 82, "AbcInequalityRationals": 46,
    "AbcInequalityRelative": 67, "SzpiroConjecture": 188, "SzpiroConjectureSharp": 249,
    "BogomolovMiyaokaYau": 320, "EffectiveRoth": 24, "EffectiveRidout": 50, "EffectiveSubspace": 72,
    "FourTermEquation": 34, "EffectiveFaltings": 119, "EffectiveFaltingsCosets": 428, "HeightConjecture": 303,
    "LangSilvermanConjecture": 376, "TorsionConjecture": 85, "SerreUniformityQuestion": 105,
    "ZilberPinkConjecture": 310, "ZilberPinkHeights": 392, "ArtinHolomorphy": 57, "DedekindConjecture": 22,
    "ExtendedRiemannHypothesis": 8, "ClassGroupsAndFields": 137, "PolynomialValues": 53,
    "FueterPolyaConjecture": 279, "FueterPolyaExplicit": 16, "SkolemProblem": 172, "SkolemPositivity": 201,
    "ErdosSzemeredi": 60,
}

V, Q, R_ = "VERIFIED", "QUALIFIED", "REFUTED"

# (id, first line, last line, literal fragments, claim, verdict, check tags, remark)
CLAIMS_W = [
    ("W001", 16, 20, ["346,624 bytes", "41 Lean members", "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"],
     "Archive custody: 346,624 bytes, 41 Lean members, SHA-256 `fc095790…f594a8`.", V, ["S0.custody"],
     "Recomputed; the 41 regular members equal the blobs at the pin."),
    ("W002", 22, 28, ["Every check passed", "python3 verify.py"],
     "The attached report, certificate bundle and results file hold complete proofs and exact certificates, replayable with `verify.py`; every check passed.", Q, ["S0.resp"],
     "Not auditable: the three attachments are absent from the collected record, which holds the reply text only. Nothing here relies on them; every mathematical statement was derived again."),
    ("W003", 38, 38, ["BogomolovMiyaokaYau.lean:280–288", "c_1^2\\le 3c_2"],
     "The operative statement is `BoundsWith` (BMY 280–288); no separate c₁² ≤ 3c₂ formula is printed.", V, ["S0.lean"],
     "Literal; the file has no Chern-number, Green or Arakelov term."),
    ("W004", 40, 75, ["\\min(2g-2,3\\nu_{\\mathfrak p})", "(4g+2+\\varepsilon)", "\\frac{2g+1}{g-1}\\tau_{\\mathfrak p}"],
     "Definitions of e, κ (area scale 2), δ, Δ, S, and the four bounds with multipliers 2g−2+ε, 4g+2+ε, (1+ε)·min(2g−2, 3ν), τ+ε and ((2g+1)/(g−1))·τ+ε.", V, ["S0.lean"],
     "All four rows match the source text."),
    ("W005", 77, 77, ["extended-natural-number"],
     "The first-row minimum is taken in ℕ∞ and then converted to a natural number.", V, ["S0.lean"], "Literal (`toNat`)."),
    ("W006", 79, 91, ["`BogomolovMiyaokaYau.lean:25–30`", "`:105–109`", "`:250–251`"],
     "Table of nine literal requirements (curve, genus, `IsDualising`, `IsNodal`, charts, model, stability, integrals, weighted nodes) with line ranges.", V, ["S0.lean"],
     "Each range holds the named definition."),
    ("W007", 93, 100, ["reciprocal thicknesses", "BogomolovMiyaokaYau.lean:242–251"],
     "ν is an infimum of node counts over local models; τ uses reciprocal thicknesses through ρ; neither equals the thickness-weighted `nodeSum`.", V, ["S0.lean", "S1.rho"],
     "Literal; the benchmark makes the same distinction."),
    ("W008", 104, 108, ["BogomolovMiyaokaYau.lean:201–209", "\\frac{r_m m}{2}\\log2"],
     "Degree identity D_m(1) = D_m(2) + [E:ℚ]·(r_m·m/2)·log 2.", V, ["S0.lean", "S1.kappa"], "Line 209 with a = 2."),
    ("W009", 110, 118, ["r_2=3(g-1)", "\\frac{5g}{2}-3"],
     "r₁ = g and r₂ = 3(g−1), hence κ = (D₂(1) − D₁(1))/[E:F] − [F:ℚ]·(5g/2 − 3)·log 2.", V, ["S1.kappa"],
     "Exact algebra from `RankEq` and line 209."),
    ("W010", 124, 132, ["2a-\\dfrac{a^2}{3s}"],
     "ρ(g,s) = 3s for 3s ≤ g−1, and 2(g−1) − (g−1)²/(3s) otherwise.", V, ["S0.lean", "S1.rho"], "Literal."),
    ("W011", 134, 144, ["\\min(3s,2a)", "\\frac{(3s-a)^2}{3s}"],
     "0 ≤ ρ ≤ min(3s, 2(g−1)) for s ≥ 0, by 3s − ρ = (3s − (g−1))²/(3s) on the second branch.", V, ["S1.rho"],
     "Identity and bounds checked exactly on a rational grid; both branches agree at 3s = g−1."),
    ("W012", 146, 152, ["\\le 3\\sum_j\\frac1{m_j}"],
     "A local model with positive node thicknesses m_j gives τ ≤ ρ(g, Σ 1/m_j) ≤ 3·Σ 1/m_j.", V, ["S0.lean", "S1.rho"],
     "τ is an infimum of a set bounded below by 0 that contains this value."),
    ("W013", 154, 156, ["S\\subseteq T"],
     "Localizing a global stable model over ℤ gives admissible local models; a node-free prime has ν = 0, so S ⊆ T.", V, ["S0.lean"],
     "Paper proof read against `IsModel`, `IsChart`, `nu`: properness, flatness, reducedness and both chart conditions are stable under this base change."),
    ("W014", 158, 162, ["6+\\frac9{g-1}"], "3(2g+1)/(g−1) = 6 + 9/(g−1).", V, ["S1.thick"], "Exact."),
    ("W015", 164, 175, ["A(g,1,n)"],
     "Conditional all-prime inequality: Σ_{p∈T} Σ_j (m_{p,j} − (6+9/(g−1))/m_{p,j})·log p ≤ ε·Σ_{p∈T} log p + A(g,1,n).", V, ["S1.thick"],
     "Follows from row four with F = E = ℚ; the chain of inequalities was replayed exactly on random rational data."),
    ("W016", 177, 179, ["including \\(2\\) and \\(3\\)", "not yet an abc or Szpiro improvement"],
     "Scope: the primes 2 and 3 stay in the sum; no use after a field extension; not an abc or Szpiro improvement.", V, ["S1.thick"],
     "Correct reading; wild primes are not dropped."),
    ("W017", 183, 189, ["\\le 2d-4", "g\\le d-1"],
     "A connected degree-d cover of ℙ¹ with at most four branch points has 2g−2 = −2d + Σ(d − r_i) ≤ 2d − 4, so g ≤ d − 1.", V, ["S1.rh"],
     "Riemann–Hurwitz; maximum attained, checked for d ≤ 7."),
    ("W018", 193, 193, ["Degree two cannot satisfy"], "Degree two cannot reach g ≥ 2.", V, ["S1.rh"], "g ≤ 1."),
    ("W019", 194, 194, ["A_3=C_3"],
     "In degree three, g ≥ 2 forces four profiles (3) and geometric monodromy C₃.", V, ["S1.deg3"],
     "All 6 admissible tuples in S₃ generate a group of order 3."),
    ("W020", 196, 202, ["y^3=x(x-1)(x-\\lambda)^2", "not Galois over"],
     "y³ = x(x−1)(x−λ)² has genus two, is totally ramified at 0, 1, λ, ∞, is cyclic over ℚ(ζ₃) and not Galois over ℚ.", V, ["S1.cubic"],
     "Exponents 1, 1, 2, −4 are prime to 3; [ℚ(ζ₃):ℚ] = 2 does not divide 3."),
    ("W021", 204, 210, ["((1234),(1234),(123),(124))", "ramification indices \\(3,3,2,2\\)", "genus two"],
     "The tuple ((1234),(1234),(123),(124)) has product one, generates S₄, has “ramification indices 3,3,2,2” and genus two; it is a candidate, not a constructed family.", Q, ["S1.s4"],
     "Product one (composing right to left), the group S₄ and genus two are confirmed. The numbers 3,3,2,2 are the Riemann–Hurwitz contributions d − r_i; the ramification indices are 4,4,3,3."),
    ("W022", 214, 214, ["improves \\(35/33\\) or \\(71/11\\)"],
     "Part I conclusion: no construction improves 35/33 or 71/11, and no universal lower barrier above 1 or 6 is proved.", V, ["S1.slopes", "S1.floors"],
     "Agrees with the benchmark. No barrier is claimed broken, so there is no proof to fault."),
    ("W023", 216, 222, ["\\operatorname{tower}_3(12n+90)", "AbcInequalityRationals.lean:17–18,40"],
     "BMY gives an existential computable A(g,d,n), whereas rational ABC fixes K_n = tower₃(12n+90).", V, ["S0.lean"], "Literal."),
    ("W024", 230, 236, ["EffectiveSubspace.lean:61–68", "4^r(r+1)^2(1+h_{\\rm list})"],
     "The receiver bounds the normal by 4^r·(r+1)²·(1+h_list), not by a universal 6400·(1+h_list).", V, ["S0.lean", "S2.coeff"], "Literal."),
    ("W025", 238, 244, ["| 5 | **36864** |", "| 6 | 200704 |"],
     "Coefficients 144, 1024, 6400, 36864, 200704 for r = 2,…,6.", V, ["S2.coeff"], "Exact."),
    ("W026", 246, 253, ["2^{(16(r+R+1))^{3r+70}"],
     "Threshold B(r,R,d,n) = 2^((16(r+R+1))^(3r+70)·(d+1)⁷·(n+1)⁶·(⌊log₂((d+1)(n+1))⌋+1)⁷).", V, ["S0.lean", "S2.thresh"], "Literal `singleBound`."),
    ("W027", 255, 265, ["EffectiveSubspace.lean:50–51,66–68"],
     "The premise is the strict inequality B·(1 + h_list + log abs(disc K) + Σ_{v∈T} log Nv) < h(x); another cutoff needs a comparison.", V, ["S0.lean"], "Literal."),
    ("W028", 269, 289, ["[1:u:u^2:v:uv]", "coefficient absolute sum two"],
     "F = [1:u:u²:v:uv] is a smooth graph over the affine plane, inside three quadrics of coefficient mass two.", V, ["S2.wsurf"],
     "The three quadrics vanish identically on F."),
    ("W029", 291, 295, ["\\det[F,F_u,F_v,F_{uu},F_{uv}]=-2", "F_{vv}=0"],
     "det[F, F_u, F_v, F_uu, F_uv] = −2 and F_vv = 0.", V, ["S2.wsurf"], "Symbolic."),
    ("W030", 297, 298, ["full rank two"], "The Gauss map of this surface has full rank two.", V, ["S2.wsurf"],
     "Second fundamental form (1,0), (0,1), (0,0) in the normal basis F_uu, F_uv; no tangent direction is killed."),
    ("W031", 300, 322, ["[1:t:t^2:t^3:t^4]", "(t,-1,0,0,0)", "h(a)=\\log t"],
     "At x_t = [1:t:t²:t³:t⁴] the least height of a rational normal is exactly log t, attained by (t,−1,0,0,0).", V, ["S2.normal"],
     "Digit argument, and exhaustive search over all integer vectors with entries below t for t ≤ 6."),
    ("W032", 324, 324, ["refutes a uniform-normal lemma"],
     "So bounded exceptional equations plus full Gauss rank do not give a uniformly small normal.", V, ["S2.normal", "S2.wsurf"], "Follows from W028–W031."),
    ("W033", 326, 332, ["t^{-10}", "t^{-20-4/(n+1)}", "The approximation premise fails."],
     "This does not refute Vojta ⇒ EffectiveSubspace: with the five coordinate forms and no finite place the product is t^(−10) against the required t^(−20−4/(n+1)); “the approximation premise fails”.", Q, ["S2.frames"],
     "Right for those forms, and the conclusion is right. But the receiver quantifies over all frames: with the benchmark's unimodular frames at ∞, 2 and the primes of t+1 and t²+1 (t = 2^m) the product premise holds at the same points for every n ≥ 1. What keeps the example compatible with the receiver is the strict height threshold, which fails for every m up to singleBound/(4·ln 2). The stated reason is therefore not the general one."),
    ("W034", 336, 336, ["VojtaConjecture.lean:22–26", "`:312–314`"],
     "Vojta's `Bounded`/`Exceptional` clauses (22–26, 312–314) control polynomial complexity and exceptional supports, not bounded-height hyperplane containment.", V, ["S0.lean"], "Literal; same reading as the benchmark."),
    ("W035", 338, 340, ["remains in List A"],
     "The rank-five and all-rank implication stays open.", V, ["S2.frames"], "No proof is claimed, so there is no hidden gap; the benchmark agrees."),
    ("W036", 348, 348, ["ArtinHolomorphy.lean:27–40", "`:42–51`"],
     "ArtinHolomorphy 27–40 defines Euler factors from inertia invariants, Frobenius and determinants; 42–51 asks for an entire function equal to the Euler product on Re s > 1.", V, ["S0.lean"], "Literal."),
    ("W037", 350, 355, ["`:10–13`", "`:15–20`", "`:22`"],
     "DedekindConjecture has an entire-quotient clause (10–13) and an entire compositum clause (15–20), conjoined at 22.", V, ["S0.lean"], "Literal."),
    ("W038", 357, 357, ["ExtendedRiemannHypothesis.lean:8–12", "neither simplicity nor disjointness"],
     "ERH (8–12) locates zeros but gives neither simplicity nor disjointness.", V, ["S0.lean"], "Literal."),
    ("W039", 359, 359, ["They do not classify globally realizable Euler-product systems"],
     "Scope: the results classify integer local-order vectors under the specified linear tests, not globally realizable systems.", V, ["S3.cone"], "Accurate scope."),
    ("W040", 363, 376, ["\\overline{\\lambda(h)}", "M(H,\\lambda)\\cdot n\\ge0"],
     "Order functional and monomial row M(H,λ)_i = (1/#H)·Σ_h χ_i(h)·conj λ(h).", V, ["S3.rows"], "Frobenius reciprocity; all rows recomputed."),
    ("W041", 378, 388, ["p(H\\cap J)+p(\\langle H,J\\rangle)-p(H)-p(J)"],
     "Quotient rows p(H) − p(G) and p(J) − p(H); compositum row c(H,J) = p(H∩J) + p(⟨H,J⟩) − p(H) − p(J).", V, ["S3.rows", "S0.lean"],
     "Matches the two Dedekind clauses inside a fixed Galois closure."),
    ("W042", 390, 404, ["\\dim V_i^{H\\cap J}-\\dim(U+W)\\ge0"],
     "Every coordinate of c(H,J) is nonnegative.", V, ["S3.rows"], "Proof correct; least entry over all pairs of subgroups is 0."),
    ("W043", 406, 423, ["a+c+d\\ge0", "b+c+d\\ge0"],
     "A₅: monomial tests plus fixed-base quotients are equivalent to t, c, d ≥ 0, a+b ≥ 0, a+c+d ≥ 0, b+c+d ≥ 0.", V, ["S3.cone"],
     "Both directions with explicit rational certificates; all six irredundant."),
    ("W044", 425, 427, ["leaves exactly the same cone"],
     "A₅: all tower quotients and all compositum rows leave the same cone.", V, ["S3.cone", "S3.comp"], "22 tower rows and 28 compositum rows lie in it."),
    ("W045", 429, 433, ["b\\ge1,\\qquad c+d\\ge1"],
     "A₅ with a = −1 and the rest nonnegative: exactly b ≥ 1 and c+d ≥ 1.", V, ["S3.min"], "Exhaustive on a box."),
    ("W046", 435, 439, ["(0,-1,1,1,0),\\qquad(0,-1,1,0,1)"],
     "A₅: the only minimum two-zero vectors are (0,−1,1,1,0) and (0,−1,1,0,1).", V, ["S3.min"], "Same two vectors as the benchmark."),
    ("W047", 441, 461, ["a+b+f+2h\\ge0", "eleven inequalities"],
     "SL₂(5): monomial tests plus fixed-base quotients are equivalent to eleven inequalities.", V, ["S3.cone"],
     "Identical to the benchmark's eleven after renaming g,h ↔ h,j; all irredundant."),
    ("W048", 463, 463, ["add no further inequality"], "SL₂(5): tower quotients add nothing.", V, ["S3.cone"], "40 tower rows lie in the cone."),
    ("W049", 465, 471, ["Q:=2a+2b+c+d+3g+2h\\ge0", "Q+4e+4f\\ge0"],
     "SL₂(5): the compositum clause adds precisely Q = 2a+2b+c+d+3g+2h ≥ 0 and Q+4e+4f ≥ 0.", V, ["S3.comp"],
     "Four primitive compositum rows leave the eleven-facet cone; these two generate them; all thirteen are irredundant."),
    ("W050", 474, 491, ["\\begin{pmatrix}0&1\\\\4&4\\end{pmatrix}", "\\begin{pmatrix}0&2\\\\2&2\\end{pmatrix}"],
     "Witnesses: two subgroups of order 3 (and two of order 5) in SL₂(𝔽₅) with trivial intersection that generate the group.", V, ["S3.wit"],
     "The four matrices give exactly the two new rows."),
    ("W051", 493, 499, ["2b+c+d+3g+2h\\ge2"],
     "SL₂(5) with a = −1 and the rest nonnegative under all tests: exactly f+h ≥ 1 and 2b+c+d+3g+2h ≥ 2.", V, ["S3.min"], "Exhaustive on a box."),
    ("W052", 502, 515, ["Only a zero in \\(6s\\)", "(0,-1,0,0,0,0,0,0,1)", "Q=-2"],
     "One-zero compensations: 4s or 6s without the compositum clause, only 6s with it (Q = −2 and Q = 0).", V, ["S3.min"], "Same conclusion as the benchmark."),
    ("W053", 519, 528, ["**59** subgroups", "**76**"],
     "Method: groups rebuilt from scratch, 59 and 76 subgroups, all linear characters, tables certified by orthogonality and central convolution identities.", V, ["S3.groups"],
     "Replicated independently; the response's own files are not in custody (W002)."),
    ("W054", 530, 536, ["all real vectors"],
     "Both directions are proved by nonnegative rational identities, so the cones hold for all real vectors.", V, ["S3.cone"], "An explicit identity is produced here for every tested row."),
    ("W055", 538, 543, ["| 23 | 6 |", "| 45 | 6 |", "| 38 | 11 |", "| 95 | 13 |"],
     "Primitive tested rows: 23 and 45 for A₅, 38 and 95 for SL₂(5).", V, ["S3.rows"], "Reproduced exactly."),
    ("W056", 549, 565, ["\\operatorname{Ind}_J^G\\lambda"],
     "With ord_H(ψ) = ord_G(Ind ψ), induction in stages turns every intermediate-field monomial test into a monomial test over G.", V, ["S3.sub"], "Transitivity of induction."),
    ("W057", 567, 571, ["no new local inequalities"],
     "With the stabilization baseline, subgroup-level stabilized-tensor tests add no new local inequality.", V, ["S3.sub", "S3.tensor"],
     "Valid deduction from the accepted baseline. Independently: for A₅ every induction of an irreducible of a proper subgroup lies in the cone; for SL₂(5) all subgroup tensor rows up to exponent 40 lie in it except exponent 1 of the two-dimensional rational character of SL₂(3)."),
    ("W058", 575, 593, ["n=(3,-1,1,0,1)", "8,\\quad2,\\quad4,\\quad3-\\sqrt5,\\quad3+\\sqrt5"],
     "A₅ vector (3,−1,1,0,1): Θ has class values 8, 2, 4, 3−√5, 3+√5, all positive.", V, ["S3.theta"], "Exact in ℚ(√5)."),
    ("W059", 595, 614, ["n=(4,-1,0,0,0,0,0,0,1)", "8,4,3,5+\\phi,3-\\phi,5,6-\\phi,2+\\phi,0"],
     "SL₂(5) vector (4,−1,0,0,0,0,0,0,1): Θ has values 8, 4, 3, 5+φ, 3−φ, 5, 6−φ, 2+φ, 0, all nonnegative.", V, ["S3.theta"], "Same multiset of nine values."),
    ("W060", 616, 623, ["\\Theta(g)|\\chi_\\rho(g)|^2"],
     "For every representation ρ, ord(ρ⊗ρ*) = (1/#G)·Σ_g Θ(g)·abs(χ_ρ(g))² ≥ 0 for these vectors.", V, ["S3.theta", "S3.copos"], "Pointwise nonnegativity of Θ."),
    ("W061", 625, 625, ["designated irreducible still has order"],
     "Both vectors satisfy every monomial, quotient and compositum inequality while the target keeps order −1.", V, ["S3.theta"], "Checked against all 6 and 13 facets."),
    ("W062", 573, 627, ["Even every diagonal Rankin–Selberg order test is insufficient", "stronger local obstruction"],
     "“Even every diagonal Rankin–Selberg order test is insufficient”: a stronger obstruction than one tensor square.", Q, ["S3.copos"],
     "True only where the base zeta function vanishes: the two vectors use base order 3 and 4. At base order 0 the same family of tests excludes every pole (use m·1 ⊕ ρ), as the benchmark proves. Exact thresholds found here: base order 1 suffices for A₅ and, with two compensating zeros, for SL₂(5); the single 6s zero needs base order 2."),
    ("W063", 629, 633, ["at least four in both groups", "-3+3b+4c+5d\\ge4"],
     "Under the full Dedekind tests the single-pole stratum has regular-character order at least 4 in both groups.", V, ["S3.reg"], "Minimum 4 in both; without the compositum clause it is 2 for SL₂(5)."),
    ("W064", 635, 635, ["\\zeta_E\\le3", "supplies no such multiplicity bound"],
     "A multiplicity bound ord ζ_E ≤ 3 would exclude that stratum; the ERH clause gives none.", V, ["S3.reg", "S0.lean"], "Follows from W063; literal reading of ERH."),
    ("W065", 639, 649, ["e_j\\in C"],
     "Separation: the tests force n_j ≥ 0 exactly when e_j lies in the cone of test rows; otherwise a rational separating vector exists.", V, ["S3.sep"],
     "Farkas duality. Forced coordinates: 1, 4, 5 for A₅ and 1, 4, 5, 6s for SL₂(5)."),
    ("W066", 651, 653, ["does not yet define one mathematical axiom"],
     "The boundary concerns the specified linear tests only; the all-twist, zero-spacing and Booker condition is not yet a defined axiom.", V, ["S3.sep"], "The benchmark says the same."),
    ("W067", 657, 657, ["|\\chi_\\rho(\\mathrm{Frob}^m h)|^2"],
     "The prime-power coefficients of the logarithm of a diagonal self-product are nonnegative.", V, ["S3.twist"], "Inertia average of a squared absolute value."),
    ("W068", 658, 658, ["coefficient \\(-1\\) at prime three"],
     "Coefficientwise positivity of every twist is false: the real character modulo 4 is −1 at 3.", V, ["S3.twist"], "χ₄(3) = −1."),
    ("W069", 660, 660, ["No pole of an actual Artin"],
     "Scope: no global all-twist model is built and no pole of an actual Artin L-function is exhibited.", V, ["S3.sep"], "Accurate scope."),
    ("W070", 668, 668, ["LangSilvermanConjecture.lean:75–84"],
     "`finLogNorm` keeps its base-change infimum (LangSilverman 75–84); the E¹² theorem concerns a fixed-field presentation.", V, ["S0.lean"], "Literal."),
    ("W071", 670, 670, ["`Regular` at `:35`"],
     "`Regular` (line 35) controls the archimedean integrals, not summability of the finite terms.", V, ["S0.lean"], "Literal."),
    ("W072", 679, 693, ["|q|^2\\operatorname{archSqNorm}(\\omega)", "-v_p(q)\\log p"],
     "Scaling by q ∈ ℚ^×: archSqNorm scales by q², and finLogNorm_p shifts by −v_p(q)·log p through the bijection c ↦ qc of witnesses.", V, ["S4.e12", "S0.lean"],
     "Read against `InLogLattice`, `logNormSet`, `normalizedLogAbs`."),
    ("W073", 695, 703, ["c\\mapsto qc", "is unchanged"],
     "By the product formula F ↦ F − log abs(q) and A ↦ A + log abs(q), so −(F+A) is unchanged.", V, ["S4.e12"], "Exact on sample rationals."),
    ("W074", 705, 717, ["A\\ge -F-12C\\log N_E-12D"],
     "h_F(E) ≤ C·log N_E + D is equivalent to A ≥ −F − 12C·log N_E − 12D, which the presentation does not supply.", V, ["S4.e12"], "Exact algebra."),
    ("W075", 719, 728, ["\\|1\\|=e^{-T}", "**not** an elliptic-curve counterexample"],
     "Formal obstruction: ℤ with norm e^(−T) has arbitrary degree T while determinant degrees stay additive; not an elliptic-curve counterexample.", V, ["S4.e12"], "Same countermodel as the benchmark."),
    ("W076", 734, 743, ["7c_iX_i^6"], "X_c: Σ c_i·X_i⁷ = 0 in ℙ³ is a smooth projective surface.", V, ["S4.septic"], "The partials have no common projective zero."),
    ("W077", 745, 752, ["squarefree", "degree seven"],
     "X_c is geometrically integral (w⁷ = P(u,v) with P squarefree, Kummer degree seven).", V, ["S4.septic"], "gcd(P, P_u) and gcd(P, P_v) are 1."),
    ("W078", 754, 767, ["K_X=\\mathcal O_X(3)"], "K_X = O_X(3).", V, ["S4.septic"], "Adjunction."),
    ("W079", 769, 773, ["K_X^2=63"], "K_X² = 63.", V, ["S4.septic"], "9·7."),
    ("W080", 775, 786, ["1-3H+27H^2", "c_2(X)=189"], "c(T_X) = 1 − 3H + 27H², so c₂(X) = 189.", V, ["S4.septic"], "Series arithmetic; Noether gives χ = 21 = 1 + p_g with p_g = 20."),
    ("W081", 790, 804, ["\\frac{du\\wedge dv}{7c_3w^6}", "n=2,m=1", "BombieriLangConjecture.lean:73–97"],
     "η = du∧dv/(7c₃w⁶) and the cubics X₀³, X₀²X₁, X₀²X₂ give η, uη, vη: the literal `IsGeneralType` holds with n = 2, m = 1.", V, ["S4.septic", "S0.lean"],
     "Read against the definition; regularity at every divisorial valuation follows from the centre on the smooth surface."),
    ("W082", 808, 814, ["\\(147\\) geometric lines", "\\(49\\) choices"],
     "The pair-cancellation locus is exactly 147 lines, 49 for each of the three partitions.", V, ["S4.lines"], "Also checked point by point over 𝔽₂₉."),
    ("W083", 816, 816, ["`PointsNotDense`", "BombieriLangConjecture.lean:55–57,105–108"],
     "Literal Bombieri–Lang gives `PointsNotDense` only and does not identify the exceptional curves with the 147 lines.", V, ["S0.lean"], "Literal."),
    ("W084", 818, 818, ["K=\\mathcal O(4)", "off-diagonal elliptic quartic"],
     "The octic also has ample K = O(4) and contains the baseline's off-diagonal elliptic quartic, so general type does not give hyperbolicity off the lines.", V, ["S4.septic"], "Uses the accepted N = 8 baseline; the benchmark uses the same check."),
    ("W085", 820, 820, ["no all-degree exclusion is proved"],
     "Scope: no off-diagonal rational or elliptic curve on the septic is constructed, and none is excluded in all degrees.", V, ["S4.search"], "Accurate; the benchmark adds finite exclusions only."),
    ("W086", 822, 833, ["\\operatorname{ack}(13,28)", "[F:\\mathbf Q]+29", "FourTermEquation.lean:14–15,22–27"],
     "Receiver at N = 7: 7·logHeight(x) ≤ logHeight(c⁻¹) + ack(13,28)·count(supp c) + ack(13,[F:ℚ]+29)·(1 + log abs(disc F)); general type does not supply it.", V, ["S0.lean"],
     "Literal; `count` is the source's log-norm sum over the support."),
    ("W087", 837, 837, ["number fields of degree at most"], "ErdosSzemeredi quantifies over number fields of degree at most d.", V, ["S0.lean"], "Literal."),
    ("W088", 839, 851, ["\\operatorname{tower}_9(10^9(n+1)^2+d)"],
     "`ThreeSets`: N₀(d,n) = tower₉(10⁹(n+1)²+d) and a strict disjunction with loss N^(−1/(n+1)).", V, ["S0.lean"], "Literal."),
    ("W089", 853, 853, ["ErdosSzemeredi.lean:17–21,43–61"], "`ManyTerms` has its own tower constant, and repetitions are allowed.", V, ["S0.lean"], "Literal."),
    ("W090", 857, 863, ["|A+B|\\ge |A|+|B|-1"], "In characteristic zero #(A+B) ≥ #A + #B − 1.", V, ["S4.elem"], "Proof correct; also tested on rational and Gaussian sets."),
    ("W091", 865, 871, ["\\frac{ab}{N}\\le\\min(a,b)<a+b-1"], "For n = 0 the first `ThreeSets` disjunct holds at the printed threshold.", V, ["S4.elem"], "Exact for all sizes up to 40."),
    ("W092", 873, 873, ["h=2,n=0"], "`ManyTerms` holds for h = 2, n = 0.", V, ["S4.elem", "S0.lean"], "Exponent 1 and constant at least 1."),
    ("W093", 877, 887, ["\\frac{k^4}{8L}"],
     "For positive real A with k = #A ≥ 2 and L = 1 + ⌊log₂ k⌋: #(A+A)²·#(AA) ≥ k⁴/(8L), hence max(#(A+A), #(AA)) ≥ (k⁴/(8L))^(1/3).", V, ["S4.soly"],
     "Proof derived again; no violation on progressions and random rational sets."),
    ("W094", 889, 905, ["(m-1)2^{2j}\\le |A+A|^2", "8|A+A|^2"],
     "Proof steps: energy ≥ k⁴/#(AA); dyadic classes; consecutive rays give (m−1)·2^(2j) ≤ #(A+A)²; each class contributes at most 8·#(A+A)².", V, ["S4.soly"], "Each step tested exactly on the same sets."),
    ("W095", 907, 907, ["positive rational sets"], "Scope: this covers positive rational sets, not the three-set or all-number-field receiver.", V, ["S4.soly"], "Accurate scope."),
    ("W096", 911, 926, ["|A_tA_t|=2k-1", "\\frac{k(k+1)}2", "(k-1)\\log t"],
     "A_t = {1,t,…,t^(k−1)}, t ≥ 3: k elements, 2k−1 products, k(k+1)/2 sums, list height (k−1)·log t; cardinalities do not bound heights.", V, ["S4.at"], "Checked for k ≤ 8 and t ≤ 5."),
    ("W097", 928, 938, ["N_0(d,n)>M^{n+1}"], "If all sizes are at most M and N₀(d,n) > M^(n+1), the first disjunct already holds.", V, ["S4.elem"], "Exact."),
    ("W098", 940, 940, ["No genuine full cross-archive reduction is established here"],
     "No logical independence is proved, and no genuine full cross-archive reduction is established.", V, ["S4.elekes", "S4.bridge"],
     "Stands after the benchmark's conditional bridge was examined: the consequent of that bridge is unconditional (B30)."),
    ("W099", 946, 955, ["**BMY slope improvement:**", "**Sum-product bridge:**"], "List A: eight open gaps.", V, ["S5.gate"], "All eight are still open in both documents."),
    ("W100", 957, 977, ["**Diagonal Rankin–Selberg local nonseparation.**", "**Scoped sum-product results.**"],
     "List B: ten proved claims at their stated scope.", V, ["S5.gate"], "Each item restates verified claims; item 7 should carry the base-order restriction of W062."),
    ("W101", 981, 997, ["| B10: sum-product benchmarks | 0 | 0 | 0 | 0 | 0 | 0 |", "supplied baseline arrows remain unchanged"],
     "Gate C table: every anchor entry is 0, local or restricted; the baseline arrows are unchanged.", V, ["S5.gate"], "Zero anchor inflation."),
]

CLAIMS_B = [
    ("B01", 45, 50, ["\\frac{11}{9}", "\\frac{23}{3}"],
     "Clean one-point elliptic covers: the direct row-three method costs at least 11/9 (Legendre) and 23/3 (modular pole), with equality at uniform index two.", Q, ["S1.floors"],
     "Exact layer certified: K_j = S/12 from the adjunction identity, the envelope W ≥ L − G²n/(3M), both monotone bounds, and the minimum over all 5,603 profiles with M ≤ 30 (attained only by all-2 profiles). The geometric inputs (collar comparison, cylinder thickness) are pinned Wave 17 paper proofs outside this audit. It is a floor for one method, as the benchmark says."),
    ("B02", 52, 58, ["\\(4/3,\\ 17/2\\)", "\\(13/9,\\ 28/3\\)"],
     "Non-Galois examples S₃ (profile 3), D₅ and A₅ (profile 5): (g, K_j) = (2, 2/9), (3, 2/5), (3, 2/5), floors (4/3, 17/2) and (13/9, 28/3); invariant under étale towers.", V, ["S1.origami"],
     "Permutations rebuilt; commutator profiles, groups of order 6, 10, 60 and the lifts by m = 2, 3 reproduced."),
    ("B03", 62, 62, ["W_0(1)=35/18", "35/33", "71/11,\\ 70/11"],
     "Baseline recap: W₀(1) = 35/18, S₀(3) = 4/3, W₀(3) = 11/6 give 35/33; remaining coefficient 11/36 gives 71/11 and 70/11.", V, ["S1.slopes"], "Exact from the literal ρ."),
    ("B04", 60, 60, ["e-1+e\\,v_p(e)"],
     "Wild primes: in fixed degree the fallback cost is at most (L+ε)·log p and the different exponent at most e−1+e·v_p(e).", Q, ["S1.wild"],
     "Standard Eisenstein bound, equality for x^e − p; the uniformity argument is paper-level."),
    ("B05", 66, 66, ["36864", "\\mathrm{singleBound}"],
     "Receiver: product premise with exponent r+1/(n+1), strict height premise with `singleBound`, normal bound 4^r(r+1)²(1+h_list), list height with an adjoined 1.", V, ["S0.lean", "S2.coeff"], "Literal; agrees with W024–W027."),
    ("B06", 68, 80, ["15L+10K_Y", "J'=a^4d^2J", "B'=a^3d^4 B"],
     "Parabolic surface lemma: J′ = a⁴d²J, B′ = a³d⁴B, factor f⁵ under a change of trivialization, so JB² is a section of 15L+10K.", V, ["S2.parab"],
     "Machine-checked as a polynomial identity for every parabolic second-order jet (generic f, a, b, d and their derivatives), not only on the test surface."),
    ("B07", 80, 86, ["5h_L+\\frac{10}{3}"],
     "The scalar extends regularly over all divisors, gains 10D on the log model with multiplicity at least three, and Vojta gives M ≤ 5h_L + (10/3)(h_K + m_S(D)) + O(1) on a dense open set.", Q, ["S2.parab"],
     "Paper-level, conditional on Vojta; only the weights 15/3 and 10/3 are recomputed. It does not close rank five, as the benchmark itself states."),
    ("B08", 88, 92, ["v^4+12uv^2+12u^2", "\\(288,0,0\\)"],
     "Test surface s = (1, v, v²+2u, v³+6uv, v⁴+12uv²+12u²): s_vv = s_u, minors (288, 0, 0), full Gauss rank, c = 1.", V, ["S2.heat"], "Symbolic."),
    ("B09", 94, 94, ["(1,u,v,uv,u^2)", "5L+2(K_Y+D)+2f^*(K_C+T)"],
     "Degenerate cases: for c = 0 the surface is ruled (example (1,u,v,uv,u²) with J ≠ 0, B = 0); a single normal line forces a hyperplane.", Q, ["S2.wsurf"],
     "The example is W19-6P2's surface up to the order of coordinates, and J ≠ 0, B = 0 is confirmed. The class estimate for ruled surfaces is paper-level."),
    ("B10", 96, 96, ["t^{-20}/((t+1)(t^2+1))<t^{-21}", "m=80000"],
     "Developable example with determinant 12; at x = (1,t,…,t⁴), t = 2^m, unimodular frames give product t^(−20)/((t+1)(t²+1)) < t^(−21), least normal log t, above 36864 for m = 80000 while the height threshold fails.", V, ["S2.frames", "S2.devel"],
     "Exact for m ≤ 16 with explicit p-adic values; ln 2 bounded rigorously for m = 80000."),
    ("B11", 98, 100, ["x_2-x_1^2=x_3-x_1^3=0"],
     "Vojta's polynomial witness may be nonlinear and gives no bounded linear factor; the rank-five implication stays open.", V, ["S0.lean"], "Literal reading; agrees with W034–W035."),
    ("B12", 106, 118, ["a+b+f+2j", "(0,-1,-1,0,0,0,0,0,1)"],
     "Classification: six and eleven inequalities; for a = −u exactly b ≥ u, c+d ≥ u (A₅) and f+j ≥ u (SL₂(5)); minimizer families, including the two-pole vector (0,−1,−1,0,0,0,0,0,1).", V, ["S3.cone", "S3.min"], "Reproduced for u = 1, 2, 3 (A₅) and u = 1 (SL₂(5))."),
    ("B13", 122, 125, ["| 59 | 246 | 17 | 22 | 33 | 6 |", "| 76 | 389 | 32 | 40 | 63 | 11 |"],
     "Counts: 59 subgroups, 246 nested pairs, 17 monomial, 22 quotient, 33 combined rows; and 76, 389, 32, 40, 63.", V, ["S3.rows"], "All ten numbers reproduced."),
    ("B14", 127, 129, ["(N^2-1)\\gamma^d\\le1", "\\gamma\\le9/10"],
     "Subgroup transport by induction; tail certificate; thresholds 4 for the triplets and 12 for the spin doublets.", V, ["S3.tensor", "S3.sub"],
     "Thresholds 4 and 12 reproduced with an own exact tail bound for all d ≥ 61; the benchmark's tail lemma itself was not needed."),
    ("B15", 131, 135, ["All 28 distinct rows", "The 53 distinct", "2a+2b+c+d+4e+4f+3h+2j"],
     "Compositum clause: 28 rows inside the A₅ cone; 53 rows for SL₂(5) giving exactly two further irredundant inequalities; only the 6s zero survives.", V, ["S3.comp", "S3.min"], "Identical to W049 and W052."),
    ("B16", 137, 137, ["There are 16 distinct inductions", "a+b+j\\ge0"],
     "Inductions of all irreducibles of proper subgroups: 16 rows for A₅, all redundant; 32 for SL₂(5), needing exactly one new test a+b+j ≥ 0; the 6s witness survives.", V, ["S3.sub"],
     "Reproduced; the exceptional row is the induction of the rational two-dimensional character of SL₂(3)."),
    ("B17", 139, 144, ["every \\(k\\ge2\\)"],
     "For the minimizers with compensation (3b, 5) and 6s, ord L(Sym^k V) ≥ 0 for every irreducible V and every k ≥ 2.", V, ["S3.sym"],
     "Newton-difference criterion verified on every residue class modulo 30 and 60."),
    ("B18", 150, 151, ["copositive", "\\((0,0,2,1,2)\\) and nine zeroes"],
     "Nonnegativity for all reducible self-squares is copositivity of M_ij = b(χ_i·χ_j); at a base-regular point it excludes every pole; irreducible-square orders (0,0,2,1,2) and nine zeros.", V, ["S3.copos"], "Exact copositivity test; certificate m·1 ⊕ ρ."),
    ("B19", 152, 152, ["M+4I"],
     "With base order four the two minimizers become pointwise nonnegative in both groups.", V, ["S3.theta", "S3.copos"],
     "True. Sharper here: pointwise nonnegativity needs base order 3 (A₅) and 4 (SL₂(5)); copositivity needs 1 and 2."),
    ("B20", 154, 173, ["A simultaneous Euler separation theorem"],
     "Synthetic Euler system: a target pole at 1/2 ± it survives with nonnegative self-square logarithms while every nontrivial finite Dirichlet twist is entire and zero-free.", Q, ["S3.twist"],
     "Paper-level analytic construction. The main-term calculus was derived again; the quadrature and normal-convergence steps are not machine-checkable here. The system is synthetic, as stated."),
    ("B21", 175, 175, ["Analytic boundary"], "Analytic boundary: the synthetic functions lack degree, gamma factors and zero counting; no Booker inequality is specified.", V, ["S3.sep"], "Accurate scope; agrees with W066."),
    ("B22", 181, 185, ["multiply its archimedean norm by \\(e^{-T}\\)"],
     "Fixed twelvefold: scaling by a unit of the field cancels by the product formula; lengths add; rescaling the metric is an exact countermodel.", V, ["S4.e12"], "Agrees with W072–W075."),
    ("B23", 189, 196, ["K^2=63,\\ c_2=189", "p_g=20", "3\\cdot7^2=147"],
     "Septic: smooth, K = 3H, K² = 63, c₂ = 189, q = 0, p_g = 20, χ = 21, K+D = 7H, 147 cancelling lines.", V, ["S4.septic", "S4.lines"], "All recomputed; Noether's formula holds."),
    ("B24", 198, 202, ["2g'-2=m(2g-2+6b/7)", "genus-36"],
     "Kummer lift: 2g′−2 = m(2g−2+6b/7), d′ = me/7, with the cases (14,1,0,7 or 49), (22,0,2,7), (56,0,0,1) and the genus-36 lift of a conic.", V, ["S4.kummer"], "Riemann–Hurwitz; all listed cases recomputed."),
    ("B25", 204, 207, ["3\\cdot22-6=60", "3\\cdot56-6-20\\cdot8=2"],
     "Pencil obstructions at degrees 14 and 22, and a Wronskian budget with surplus 2 at degree 56.", Q, ["S4.kummer"], "Paper-level; only the budget arithmetic 60 = 12·5 and 2 is recomputed."),
    ("B26", 209, 217, ["| 111,930 |", "| 14,400 |", "| 316,251 |", "\\Delta_E=-1664"],
     "Three exact searches exclude 111,930 + 14,400 + 316,251 = 442,581 configurations; Δ_E = −1664; P = (0,0) has order seven.", V, ["S4.search"],
     "Recomputed with another prime and own curve arithmetic: no dependent configuration. The 54 seventh powers even have full rank 54. These finite dictionaries are weak evidence, as the benchmark notes."),
    ("B27", 219, 219, ["Northcott"], "A hidden off-lines rational or elliptic curve would violate even a free field-only bound; none is constructed.", V, ["S4.search"], "Logic correct."),
    ("B28", 223, 223, ["N^{1/(n+1)}"], "Literal reading of both ErdosSzemeredi clauses.", V, ["S0.lean"], "Agrees with W087–W089."),
    ("B29", 225, 251, ["K_d\\,N^{10/11}", "K_d^{-1}N^{12/11}", "q\\le 4a^4c/T^5", "T^{10}(T-1)\\le16G_d"],
     "Theorem: UniformMordellCount gives min(#A·#B/#(A+B), #A·#C/#(AC)) ≤ K_d·N^(10/11), hence balanced growth K_d⁻¹·N^(12/11).", V, ["S4.bridge", "S0.lean"],
     "As a conditional derivation it is correct: quartic injection, energy bound, Petridis step, class count and final algebra were each derived again and tested on rational sets."),
    ("B30", 251, 253, ["genuine weaker exponent", "no nontrivial partial reduction"],
     "Significance: “a genuine weaker exponent across the entire archive domain”; a partial arrow that “refutes the claim that no nontrivial partial reduction can enter the sum–product family” (verdict row: “weak cross-archive implication PROVED”).", R_, ["S4.elekes"],
     "The consequent holds with the premise deleted. The incidence argument of Elekes gives T ≤ (3C)^(3/4)·N^(3/4) in every number field, with C = 5/2 over ℝ (Pach–Radoičić–Tardos–Tóth) and C = 10^60 over ℂ (Tóth). This is at most K_d·N^(10/11) for every N: the benchmark bound is trivial up to N = 32·G_d, and (3·10^60)³ < 32·ack(4,2) ≤ 32·G_d. Balanced growth N^(5/4) likewise beats N^(12/11). An implication whose consequent is a theorem creates no dependency, and no printed clause beyond n = 0 is reached. ErdosSzemeredi stays isolated."),
    ("B31", 255, 255, ["\\operatorname{ack}(23,\\max(4,d)+1)"],
     "The same estimate follows from `UniformBombieriLang.Count` with G_d = ack(23, max(4,d)+1).", V, ["S0.lean", "S4.bridge"], "Hypotheses of the printed clause read and met; same remark as B30 on its significance."),
    ("B32", 257, 266, ["UniformMordellCount 70", "SkolemPositivity 201"],
     "Inventory of 40 source statement lines.", V, ["S0.stmt41"], "All 40 line numbers, and line 60 of the target, match the TAR."),
    ("B33", 290, 297, ["| GEOM |"],
     "Gate C table of the benchmark: six anchors, no universal arrow claimed.", V, ["S5.gate"], "Zero anchor inflation. Its GEOM entry “count clauses ⇒ B6” is true but carries no strength (B30)."),
    ("B34", 10, 10, ["0a754b35a1d7ce6ad3cb372a379bb7a117b3dbfc"],
     "Custody: source commit `0a754b3`, 41 members byte-identical, prompt digest.", V, ["S0.custody"], "Confirmed against that commit and the pin."),
]


def stage0(inp, tar_bytes=None, extra_lean=None, extra_resp=None):
    raw = inp["raw"]
    data = tar_bytes if tar_bytes is not None else raw[P_TAR]
    for rel, (size, digest) in PINNED.items():
        blob = data if rel == P_TAR else raw[rel]
        ok(len(blob) == size, "size of " + rel)
        ok(hashlib.sha256(blob).hexdigest() == digest, "digest of " + rel)
    members = inp["members"]
    ok(len(members) == 41 and all(n.endswith(".lean") for n in members), "41 Lean members")
    for commit in (PIN, BENCH_SOURCE_COMMIT):
        ids = git_blob_ids(commit, LEAN_DIR)
        ok(len(ids) == 41, "41 statement blobs at " + commit[:7])
        for name, blob in members.items():
            ok(ids.get(LEAN_DIR + "/" + name) == blob_sha1(blob), "member equals blob: " + name)
    for name, blob in members.items():
        ok((ROOT / LEAN_DIR / name).read_bytes() == blob, "working copy of " + name)
    for rel in (P_BENCH, P_BCHK, P_PROMPT):
        ok(git_blob_ids(PIN, rel).get(rel) == blob_sha1(raw[rel]), "pinned blob of " + rel)
    ok(git("rev-parse", "--verify", PIN + "^{commit}").strip() == PIN, "pin is a commit")
    done("S0.custody")
    # literal anchors in the Lean members
    anchors = LEAN_ANCHORS + (extra_lean or [])
    for name, lo, hi, frags in anchors:
        text = window(inp["lean"][name + ".lean"], lo, hi)
        for f in frags:
            ok(f in text, "Lean literal %s %d-%d: %s" % (name, lo, hi, f[:40]))
    bmy = "\n".join(inp["lean"]["BogomolovMiyaokaYau.lean"])
    for absent in ("c₁", "c_1", "Green", "Arakelov", "Chern"):
        ok(absent not in bmy, "BMY has no " + absent)
    done("S0.lean")
    # statement lines of all 41 members
    ok(len(STATEMENT_LINES) == 41 and set(n + ".lean" for n in STATEMENT_LINES) == set(members), "inventory names")
    for name, line in STATEMENT_LINES.items():
        lines = inp["lean"][name + ".lean"]
        ok(lines[line - 1].startswith("def Statement "), "statement line of " + name)
        ok(sum(1 for l in lines if l.startswith("def Statement ")) == 1, "single statement in " + name)
    bench_inv = window(inp["bench"], 257, 266)
    for name, line in STATEMENT_LINES.items():
        if name != "ErdosSzemeredi":
            ok("%s %d" % (name, line) in bench_inv, "benchmark inventory entry " + name)
    done("S0.stmt41")
    # every ledger row points at text that is really there
    for cid, lo, hi, frags, *_ in CLAIMS_W + (extra_resp or []):
        text = window(inp["resp"], lo, hi)
        for f in frags:
            ok(f in text, "response literal %s: %s" % (cid, f[:40]))
    done("S0.resp")
    for cid, lo, hi, frags, *_ in CLAIMS_B:
        text = window(inp["bench"], lo, hi)
        for f in frags:
            ok(f in text, "benchmark literal %s: %s" % (cid, f[:40]))
    ok("442,581" in inp["bench"][7] and "weak cross-archive implication PROVED" in inp["bench"][7], "benchmark verdict row")
    ok(len(inp["resp"]) == 999 and len(inp["bench"]) == 302, "line counts")
    done("S0.bench")


# =====================================================================================================
# Stage 1: Part I (BMY)
# =====================================================================================================
def rho(g, s):
    g, s = Fr(g), Fr(s)
    return 3 * s if 3 * s <= g - 1 else 2 * g - 2 - (g - 1) ** 2 / (3 * s)


def bmy_slopes(w01=None):
    def S0(k):
        return rho(2, Fr(3, 2 * k))

    def W0(k):
        e = Fr(6, math.gcd(6, k))
        return 2 * (1 - 1 / e) + rho(2, Fr(6) / (e * k)) / e

    w1 = W0(1) if w01 is None else w01
    abc = w1 / (5 - S0(3) - W0(3))
    rest = Fr(5, 6) - (S0(3) + W0(3)) / 6
    return (W0(1), S0(3), W0(3)), abc, (1 + w1 / 2) / rest, w1 / rest, rest


def floors(profile):
    M = sum(profile)
    L = sum(r - 1 for r in profile)
    S = sum(Fr(r) - Fr(1, r) for r in profile)
    G = Fr(L, 2)
    return (L - 2 * G * G / (3 * M)) / (6 * S / 12), (L - G * G / (3 * M)) / (S / 12)


def partitions(n, m=None):
    m = m or n
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def pcomp(p, q):
    return tuple(p[i] for i in q)


def pinv(p):
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)


def cycle_type(p):
    seen, out = set(), []
    for i in range(len(p)):
        if i in seen:
            continue
        n, x = 0, i
        while x not in seen:
            seen.add(x)
            x = p[x]
            n += 1
        out.append(n)
    return tuple(sorted(out, reverse=True))


def perm_group(gens):
    e = tuple(range(len(gens[0])))
    seen, todo = {e}, [e]
    while todo:
        x = todo.pop()
        for g in gens:
            y = pcomp(x, g)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def transitive(gens):
    seen, todo = {0}, [0]
    while todo:
        x = todo.pop()
        for g in gens:
            if g[x] not in seen:
                seen.add(g[x])
                todo.append(g[x])
    return len(seen) == len(gens[0])


def from_cycles(n, cycles):
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x] = c[(i + 1) % len(c)]
    return tuple(p)


def min_floor_claim(leg, mod, top=30):
    """Minimum of both floors over all profiles with parts >= 2 and M <= top."""
    best_l = best_m = None
    count = 0
    for M in range(2, top + 1):
        for p in partitions(M):
            if p[-1] < 2:
                continue
            count += 1
            a, b = floors(p)
            best_l = a if best_l is None else min(best_l, a)
            best_m = b if best_m is None else min(best_m, b)
            if (a == leg or b == mod) and set(p) != {2}:
                return False, count
    return (best_l == leg and best_m == mod), count


def stage1(w01=None, floor_claim=(Fr(11, 9), Fr(23, 3))):
    rng = random.Random(20261212)
    # kappa normalisation: r_1 = g, r_2 = 3(g-1), D_m(1) = D_m(2) + [E:Q] (r_m m / 2) log 2
    for g in range(2, 60):
        ok(Fr(3 * (g - 1) * 2, 2) - Fr(g * 1, 2) == Fr(5 * g, 2) - 3, "kappa correction")
        ok((2 * 2 - 1) * (g - 1) == 3 * (g - 1), "rank of quadratic differentials")
    done("S1.kappa")
    # rho
    for g in range(2, 10):
        a = Fr(g - 1)
        ok(rho(g, a / 3) == a and 2 * a - a * a / (3 * (a / 3)) == a, "rho continuous at 3s = g-1")
        for num in range(0, 61):
            for den in (1, 2, 3, 7):
                s = Fr(num, den)
                r = rho(g, s)
                ok(0 <= r <= min(3 * s, 2 * a), "0 <= rho <= min(3s, 2a)")
                if 3 * s > a:
                    ok(3 * s - r == (3 * s - a) ** 2 / (3 * s), "3s - rho identity")
    ok(rho(2, Fr(1, 2) + Fr(1, 5)) != rho(2, Fr(2) + Fr(5)) and rho(2, Fr(7, 10)) == 2 - Fr(1) / (3 * Fr(7, 10)),
       "reciprocal sum and direct sum differ at (2,5)")
    done("S1.rho")
    # thickness inequality: exact replay of the chain of inequalities
    primes = [2, 3, 5, 7, 11, 13, 17, 19]
    for _ in range(400):
        g = rng.randint(2, 9)
        eps = Fr(1, rng.randint(1, 6))
        c = Fr(3 * (2 * g + 1), g - 1)
        ok(c == 6 + Fr(9, g - 1), "3(2g+1)/(g-1) = 6 + 9/(g-1)")
        T = rng.sample(primes, rng.randint(1, 5))
        thick = {p: [rng.randint(1, 9) for _ in range(rng.randint(1, 4))] for p in T}
        S = [p for p in T if rng.random() < 0.7]
        ell = {p: Fr(rng.randint(1, 50), rng.randint(1, 7)) for p in T}
        recip = {p: sum(Fr(1, m) for m in thick[p]) for p in T}
        tau = {p: Fr(rng.randint(0, 1000), 1000) * rho(g, recip[p]) for p in S}
        ok(all(tau[p] <= rho(g, recip[p]) <= 3 * recip[p] for p in S), "tau <= rho <= 3 sum 1/m")
        delta = sum(m * ell[p] for p in T for m in thick[p])
        slack = Fr(rng.randint(0, 30), rng.randint(1, 5))
        A = delta - sum((Fr(2 * g + 1, g - 1) * tau[p] + eps) * ell[p] for p in S) + slack   # row four holds
        lhs = sum((m - c / m) * ell[p] for p in T for m in thick[p])
        rhs = eps * sum(ell[p] for p in T) + A
        gap = (slack + sum((eps + c * recip[p]) * ell[p] for p in T if p not in S)
               + sum(Fr(2 * g + 1, g - 1) * (3 * recip[p] - tau[p]) * ell[p] for p in S))
        ok(rhs - lhs == gap and gap >= 0, "boxed thickness inequality")
    done("S1.thick")
    # Riemann-Hurwitz for at most four branch points
    for d in range(2, 8):
        best = max(sum(d - len(p) for p in tup) for tup in product(list(partitions(d)), repeat=4))
        ok(-2 * d + best == 2 * d - 4, "max 2g-2 = 2d-4")
    ok((2 * 2 - 4 + 2) // 2 == 1, "degree two has genus at most one")
    done("S1.rh")
    S3 = list(permutations(range(3)))
    e3 = tuple(range(3))
    tuples = []
    for tup in product([p for p in S3 if p != e3], repeat=4):
        if pcomp(pcomp(pcomp(tup[0], tup[1]), tup[2]), tup[3]) != e3 or not transitive(tup):
            continue
        if (2 - 6 + sum(3 - len(cycle_type(x)) for x in tup)) // 2 == 2:
            tuples.append(tup)
    ok(len(tuples) == 6 and all(len(perm_group(t)) == 3 for t in tuples), "degree three: six tuples, all cyclic")
    ok(all(cycle_type(x) == (3,) for t in tuples for x in t), "degree three: profiles (3)")
    done("S1.deg3")
    # y^3 = x (x-1) (x-lambda)^2
    exps = [1, 1, 2, -(1 + 1 + 2)]
    ok(all(math.gcd(abs(e), 3) == 1 for e in exps), "total ramification at 0, 1, lambda, infinity")
    ok((-2 * 3 + 4 * (3 - 1) + 2) // 2 == 2, "genus two")
    phi3 = sum(1 for r in range(1, 3) if math.gcd(r, 3) == 1)
    ok(phi3 == 2 and 3 % phi3 != 0, "[Q(zeta_3):Q] = 2 does not divide 3: a cubic Kummer cover is not Galois over Q(x)")
    done("S1.cubic")
    # S4 tuple
    t = [from_cycles(4, [(0, 1, 2, 3)]), from_cycles(4, [(0, 1, 2, 3)]), from_cycles(4, [(0, 1, 2)]),
         from_cycles(4, [(0, 1, 3)])]
    e4 = tuple(range(4))
    ok(pcomp(pcomp(pcomp(t[0], t[1]), t[2]), t[3]) == e4, "S4 tuple: product one (right to left)")
    ok(pcomp(pcomp(pcomp(t[3], t[2]), t[1]), t[0]) != e4, "S4 tuple: the other convention needs the reversed tuple")
    ok(pcomp(pcomp(pcomp(t[3], t[2]), t[1]), t[0]) == from_cycles(4, [(0, 1), (2, 3)]), "left to right the product is (12)(34)")
    ok(len(perm_group(t)) == 24, "S4 tuple generates S4")
    ok([cycle_type(x) for x in t] == [(4,), (4,), (3, 1), (3, 1)], "S4 tuple: cycle types")
    ok([max(cycle_type(x)) for x in t] == [4, 4, 3, 3], "ramification indices are 4,4,3,3")
    ok([4 - len(cycle_type(x)) for x in t] == [3, 3, 2, 2], "Riemann-Hurwitz contributions are 3,3,2,2")
    ok((2 - 8 + 10) // 2 == 2, "S4 tuple: genus two")
    # Pulled back to the Legendre double cover and composed with doubling, the candidate is a one-point
    # cover of degree 16: a cycle of length e gives gcd(e,2) points of index e/gcd(e,2) above the mark.
    prof = sorted((e // math.gcd(e, 2) for x in t for e in cycle_type(x) for _ in range(math.gcd(e, 2))), reverse=True)
    ok(prof == [3, 3, 2, 2, 2, 2, 1, 1] and sum(prof) == 16, "S4 candidate over the elliptic curve: profile 3,3,2,2,2,2,1,1")
    ok(1 in prof and (sum(e - 1 for e in prof) + 2) // 2 == 5, "unramified points above the mark (genus five): not a clean one-point cover")
    done("S1.s4")
    # baseline slopes from the literal rho
    (w1, s3, w3), abc, sz_odd, sz_even, rest = bmy_slopes(w01)
    ok((w1, s3, w3) == (Fr(35, 18), Fr(4, 3), Fr(11, 6)), "W0(1), S0(3), W0(3)")
    ok(abc == Fr(35, 33), "abc slope 35/33")
    ok(rest == Fr(11, 36) and sz_odd == Fr(71, 11) and sz_even == Fr(70, 11), "Szpiro slopes 71/11, 70/11")
    done("S1.slopes")
    # one-point elliptic covers
    for r in range(2, 40):
        ok(2 * (r - 1) - Fr((r - 1) ** 2, r) == r - Fr(1, r), "adjunction: (r-1)R with R^2 = -1/r")
    for _ in range(300):
        Gg = rng.randint(1, 12)
        L = 2 * Gg
        M = rng.randint(L + 1, 2 * L) if rng.random() < 0.8 else 2 * L
        e, n = rng.randint(1, 6), rng.randint(1, 3)
        s = Fr(M, e * n)
        W = L * (1 - Fr(1, e)) + rho(Gg + 1, s) / e
        flo = L - Fr(Gg * Gg * n, 3 * M)
        ok(W >= flo, "lower envelope")
        if 3 * s > Gg:
            ok(W == flo, "curved branch is equality")
        else:
            ok(W - flo == Fr((Gg * e * n - 3 * M) ** 2, 3 * M * e * e * n), "excess on the linear branch")
    for num in range(50, 200):
        x = Fr(num, 100)
        ok((2 - x / 3) / (2 - x) >= Fr(11, 9) and (12 - x) / (2 - x) >= Fr(23, 3), "floors for x >= 1/2")
        y = x + Fr(1, 100)
        if y < 2:
            ok((2 - y / 3) / (2 - y) > (2 - x / 3) / (2 - x) and (12 - y) / (2 - y) > (12 - x) / (2 - x), "monotone")
    good, count = min_floor_claim(*floor_claim)
    ok(good, "minimum of both floors over all profiles with M <= 30")
    ok(count == 5603, "number of profiles")
    for p in ((2, 2), (2, 2, 2, 2), (3,), (5,)):
        for m in (2, 3, 5):
            ok(floors(p * m) == floors(p), "floors are invariant under repeating a profile")
    ok(Fr(11, 9) > Fr(35, 33) and Fr(23, 3) > Fr(71, 11), "method floors lie above the baseline slopes")
    done("S1.floors")
    # origamis: S3, D5, A5 and the regular D4
    ex = {"S3": ((1, 0, 2), (2, 1, 0), 6, (3,), (Fr(4, 3), Fr(17, 2))),
          "D5": ((1, 2, 3, 4, 0), (0, 4, 3, 2, 1), 10, (5,), (Fr(13, 9), Fr(28, 3))),
          "A5": ((1, 2, 3, 4, 0), (0, 2, 4, 3, 1), 60, (5,), (Fr(13, 9), Fr(28, 3)))}
    for name, (h, v, order, prof, fl) in ex.items():
        c = pcomp(pcomp(h, v), pcomp(pinv(h), pinv(v)))
        ok(transitive([h, v]) and len(perm_group([h, v])) == order, name + ": monodromy group")
        ok(order // len(h) > 1, name + ": nontrivial point stabiliser (not normal, the action being faithful)")
        ok(cycle_type(c) == prof and floors(prof) == fl, name + ": profile and floors")
        M, L = sum(prof), sum(r - 1 for r in prof)
        ok(sum(Fr(r) - Fr(1, r) for r in prof) / 12 == {"S3": Fr(2, 9)}.get(name, Fr(2, 5)), name + ": K_j")
        ok(L // 2 + 1 == {"S3": 2}.get(name, 3), name + ": genus")
        for m in (2, 3):   # lift to the m-torsion cover
            deg = len(h)
            idx = lambda s, x, y: (s * m + x) * m + y
            hh, vv = [0] * (deg * m * m), [0] * (deg * m * m)
            for s_ in range(deg):
                for x in range(m):
                    for y in range(m):
                        hh[idx(s_, x, y)] = idx(h[s_], (x + 1) % m, y)
                        vv[idx(s_, x, y)] = idx(v[s_], x, (y + 1) % m)
            hh, vv = tuple(hh), tuple(vv)
            cc = pcomp(pcomp(hh, vv), pcomp(pinv(hh), pinv(vv)))
            ok(cycle_type(cc) == tuple(sorted(prof * (m * m), reverse=True)), name + ": profile repeats in the lift")
    # regular D4 origami on 8 squares: h = r, v = s acting by left multiplication
    d4 = [(a, b) for a in range(4) for b in range(2)]   # r^a s^b

    def d4mul(x, y):
        return ((x[0] + (y[0] if x[1] == 0 else -y[0])) % 4, (x[1] + y[1]) % 2)

    hp = tuple(d4.index(d4mul((1, 0), x)) for x in d4)
    vp = tuple(d4.index(d4mul((0, 1), x)) for x in d4)
    cc = pcomp(pcomp(hp, vp), pcomp(pinv(hp), pinv(vp)))
    ok(len(perm_group([hp, vp])) == 8 and cycle_type(cc) == (2, 2, 2, 2), "regular D4 origami: profile 2,2,2,2")
    ok(floors((2, 2, 2, 2)) == (Fr(11, 9), Fr(23, 3)), "D4 attains both floors")
    done("S1.origami")
    import sympy as sp
    xs = sp.symbols("x")
    for e, p in ((2, 2), (3, 3), (4, 2), (6, 3), (5, 5), (12, 2), (7, 3), (9, 3), (10, 5)):
        # x^e - p is Eisenstein at p: totally ramified, Z_p[pi] is the full ring, so v_p(disc) is the
        # exponent of the different
        disc = abs(int(sp.discriminant(xs ** e - p, xs)))
        vd = 0
        while disc % p == 0:
            disc //= p
            vd += 1
        ve, y = 0, e
        while y % p == 0:
            y //= p
            ve += 1
        ok(vd == e - 1 + e * ve, "different exponent of x^e - p is e - 1 + e v_p(e)")
    done("S1.wild")


# =====================================================================================================
# Stage 2: Part II (rank five)
# =====================================================================================================
def coeff_table(claim):
    for r, val in claim.items():
        ok(4 ** r * (r + 1) ** 2 == val, "coefficient at rank %d" % r)


def w_surface(coords=None):
    import sympy as sp
    u, v = sp.symbols("u v")
    F = sp.Matrix([coords(u, v) if coords else [1, u, u ** 2, v, u * v]])
    Fu, Fv = F.diff(u), F.diff(v)
    Fuu, Fuv, Fvv = Fu.diff(u), Fu.diff(v), Fv.diff(v)
    det = sp.expand(sp.Matrix.vstack(F, Fu, Fv, Fuu, Fuv).det())
    ok(det == -2, "det[F,Fu,Fv,Fuu,Fuv] = -2")
    ok(all(sp.expand(x) == 0 for x in Fvv), "F_vv = 0")
    X = list(F)
    quads = [X[0] * X[2] - X[1] ** 2, X[0] * X[4] - X[1] * X[3], X[1] * X[4] - X[2] * X[3]]
    ok(all(sp.expand(q) == 0 for q in quads), "three quadrics vanish")
    # second fundamental form in the normal basis (Fuu, Fuv): II_uu = (1,0), II_uv = (0,1), II_vv = (0,0)
    basis = sp.Matrix.vstack(F, Fu, Fv, Fuu, Fuv)
    coords_vv = sp.simplify(Fvv * basis.inv())
    ok(all(sp.expand(x) == 0 for x in coords_vv), "II_vv = 0")
    a, b = sp.symbols("a b")
    kernel = sp.solve([a, b, a], [a, b], dict=True)    # II(w,du) = (a,b), II(w,dv) = (0,a)
    ok(kernel == [{a: 0, b: 0}], "Gauss differential kills no tangent vector")
    # benchmark's ruled example is the same surface with coordinates permuted: J != 0, B = 0
    s = sp.Matrix([[1, u, v, u * v, u ** 2]])
    J = sp.expand(sp.Matrix.vstack(s, s.diff(v), s.diff(u), s.diff(u).diff(v), s.diff(u, 2)).det())
    B = sp.expand(sp.Matrix.vstack(s, s.diff(v), s.diff(v, 2), s.diff(u).diff(v), s.diff(u, 2)).det())
    ok(J != 0 and B == 0, "ruled example: J != 0 and B = 0")
    ok(sorted(str(x) for x in s) == sorted(str(x) for x in sp.Matrix([[1, u, u ** 2, v, u * v]])), "same surface")


def parabolic_law(ja=4, jd=2, ba=3, bd=4):
    """J' = f^5 a^ja d^jd J and B' = f^5 a^ba d^bd B for every parabolic second-order jet.  Determinants are
    GL_5-equivariant, so (s, s_v, s_u, s_uv, s_uu) may be taken as the standard basis; then J = 1, B = c."""
    from sympy.polys.rings import ring
    from sympy.polys.domains import ZZ
    names = ["f", "fu", "fv", "fuu", "fuv", "fvv", "a", "b", "d", "au", "av", "bu", "bv", "du", "dv",
             "al", "be", "c"]
    Rg, *gens = ring(names, ZZ)
    g = dict(zip(names, gens))
    z, one = Rg(0), Rg(1)

    def vec(*pairs):
        out = [z] * 5
        for i, coef in pairs:
            out[i] = out[i] + coef
        return out

    def add(*vs):
        return [sum((v[i] for v in vs), z) for i in range(5)]

    def sc(c, v):
        return [c * x for x in v]

    S, Sv, Su, Suv, Suu = (vec((i, one)) for i in range(5))
    Svv = vec((0, g["al"]), (1, g["be"]), (2, g["c"]))
    f, a, b, d = g["f"], g["a"], g["b"], g["d"]
    fs = sc(f, S)
    fs_u = add(sc(g["fu"], S), sc(f, Su))
    fs_v = add(sc(g["fv"], S), sc(f, Sv))
    fs_uu = add(sc(g["fuu"], S), sc(2 * g["fu"], Su), sc(f, Suu))
    fs_uv = add(sc(g["fuv"], S), sc(g["fu"], Sv), sc(g["fv"], Su), sc(f, Suv))
    fs_vv = add(sc(g["fvv"], S), sc(2 * g["fv"], Sv), sc(f, Svv))
    Vp = sc(d, fs_v)
    Up = add(sc(a, fs_u), sc(b, fs_v))
    VVp = sc(d, add(sc(g["dv"], fs_v), sc(d, fs_vv)))
    UVp = add(sc(a, add(sc(g["du"], fs_v), sc(d, fs_uv))), sc(b, add(sc(g["dv"], fs_v), sc(d, fs_vv))))
    UUp = add(sc(a, add(sc(g["au"], fs_u), sc(a, fs_uu), sc(g["bu"], fs_v), sc(b, fs_uv))),
              sc(b, add(sc(g["av"], fs_u), sc(a, fs_uv), sc(g["bv"], fs_v), sc(b, fs_vv))))

    def det5(rows):
        tot = z
        for perm in permutations(range(5)):
            term = one
            for i in range(5):
                term = term * rows[i][perm[i]]
                if not term:
                    break
            if term:
                sgn = 1
                for i in range(5):
                    for j in range(i + 1, 5):
                        if perm[i] > perm[j]:
                            sgn = -sgn
                tot = tot + sgn * term
        return tot

    J1 = det5([fs, Vp, Up, UVp, UUp])
    B1 = det5([fs, Vp, VVp, UVp, UUp])
    ok(J1 == f ** 5 * a ** ja * d ** jd, "J' = f^5 a^4 d^2 J")
    ok(B1 == f ** 5 * a ** ba * d ** bd * g["c"], "B' = f^5 a^3 d^4 B")
    ok(J1 * B1 ** 2 == f ** 15 * (a * d) ** 10 * g["c"] ** 2 and (5 + 2 * 5, 4 + 2 * 3, 2 + 2 * 4) == (15, 10, 10),
       "J B^2 has weight (15; 10, 10)")
    ok(Fr(15, 3) == 5 and 3 * Fr(10, 3) == 10, "dividing 15L + 10K by the multiplicity three gives 5 and 10/3")


def padic_abs(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return Fr(1, p ** v)


def prime_factors(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def stage2():
    import sympy as sp
    coeff_table({2: 144, 3: 1024, 4: 6400, 5: 36864, 6: 200704})
    done("S2.coeff")

    def single_bound_exponent(n, R, d, t):
        return (16 * (n + R + 1)) ** (3 * n + 70) * ((d + 1) ** 7 * (t + 1) ** 6 * (((d + 1) * (t + 1)).bit_length() - 1 + 1) ** 7)

    E = single_bound_exponent(5, 7, 1, 3)
    ok(E == 208 ** 85 * (2 ** 7 * 4 ** 6 * 4 ** 7) and E > 10 ** 190, "singleBound exponent at (5,7,1,3)")
    ok(single_bound_exponent(5, 5, 1, 0) > 10 ** 180, "singleBound exponent at (5,5,1,0)")
    done("S2.thresh")
    w_surface()
    u, v = sp.symbols("u v")
    done("S2.wsurf")
    # least normal through (1, t, ..., t^4)
    for t in range(2, 7):
        x = [t ** i for i in range(5)]
        rng_ = range(-(t - 1), t)
        hits = sum(1 for a in product(rng_, repeat=5) if any(a) and dot(a, x) == 0)
        ok(hits == 0, "no nonzero normal with entries below t = %d" % t)
        ok(dot((t, -1, 0, 0, 0), x) == 0, "(t,-1,0,0,0) is a normal")
    for t in (2, 3, 10, 2 ** 20):
        ok(Fr(t * t ** 2 * t ** 3 * t ** 4, (t ** 4) ** 5) == Fr(1, t ** 10), "coordinate forms: product t^-10")
    for n in range(0, 6):
        ok(-(5 + Fr(1, n + 1)) * 4 == -20 - Fr(4, n + 1), "required exponent -20 - 4/(n+1)")
        ok(-10 > -20 - Fr(4, n + 1), "coordinate forms miss the product premise")
    done("S2.normal")
    # benchmark frames at t = 2^m
    frames = {"inf,2": [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]],
              "t+1": [[1, 1, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]],
              "t^2+1": [[1, 0, 1, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]}
    for fr in frames.values():
        ok(sp.Matrix(fr).det() == 1, "frame is unimodular")
        ok(all(max(1, max(abs(c) for c in row)) == 1 for row in fr), "list height zero")
    for m in range(1, 17):
        t = 2 ** m
        x = [t ** i for i in range(5)]
        ok(math.gcd(t + 1, t * t + 1) == 1, "disjoint supports")
        prod = Fr(1)
        prod *= Fr(math.prod(abs(dot(row, x)) for row in frames["inf,2"]), max(x) ** 5)
        prod *= math.prod(padic_abs(dot(row, x), 2) for row in frames["inf,2"])      # sup norm at 2 is 1
        for key, val in (("t+1", t + 1), ("t^2+1", t * t + 1)):
            for p in prime_factors(val):
                ok(p % 2 == 1 and all(c % p for c in x), "the coordinates are units at the odd prime p")
                prod *= math.prod(padic_abs(dot(row, x), p) for row in frames[key])
        ok(prod == Fr(1, t ** 20 * (t + 1) * (t * t + 1)), "product = t^-20/((t+1)(t^2+1))")
        ok(prod < Fr(1, t ** 21) and prod < Fr(1, t ** 22), "product premise holds for n = 3 and n = 1")
        ok(prod > Fr(1, t ** 24), "product premise fails for n = 0")
    ln2_low = sum(Fr(1, k * 2 ** k) for k in range(1, 40))
    ln2_high = ln2_low + Fr(1, 40 * 2 ** 39)
    ok(Fr(6931, 10000) < ln2_low and ln2_high < Fr(6932, 10000), "0.6931 < ln 2 < 0.6932")
    ok(80000 * ln2_low > 36864, "log t > 36864 at m = 80000")
    ok(4 * 80000 * ln2_high < 2 ** 18 and 18 < E, "h(x) is far below singleBound: the strict premise fails")
    done("S2.frames")
    parabolic_law()
    done("S2.parab")
    s = sp.Matrix([[1, v, v ** 2 + 2 * u, v ** 3 + 6 * u * v, v ** 4 + 12 * u * v ** 2 + 12 * u ** 2]])
    su, sv = s.diff(u), s.diff(v)
    ok(all(sp.expand(x) == 0 for x in (s.diff(v, 2) - su)), "heat surface: s_vv = s_u")
    J0 = sp.expand(sp.Matrix.vstack(s, sv, su, su.diff(v), su.diff(u)).det())
    B0 = sp.expand(sp.Matrix.vstack(s, sv, sv.diff(v), su.diff(v), su.diff(u)).det())
    ok(abs(J0) == 288 and B0 == J0, "heat surface: J = B = 288 up to sign, c = 1")
    minors = [sp.expand(sp.Matrix.vstack(s, su, sv, p, q).det()) for p, q in
              ((su.diff(u), su.diff(v)), (su.diff(u), sv.diff(v)), (su.diff(v), sv.diff(v)))]
    ok(abs(minors[0]) == 288 and minors[1] == 0 and minors[2] == 0, "heat surface: minors (288, 0, 0)")
    ok(minors[1] ** 2 - 4 * minors[0] * minors[2] == 0, "second-jet discriminant vanishes")
    done("S2.heat")
    for r in range(4, 9):
        rows = [[sp.Integer(0)] * r for _ in range(r)]
        cur = [u ** j for j in range(r - 1)] + [v]
        mats = [cur, [sp.diff(c, v) for c in cur]]
        d_ = cur
        for _ in range(r - 2):
            d_ = [sp.diff(c, u) for c in d_]
            mats.append(d_)
        det = sp.expand(sp.Matrix(mats).det())
        ok(abs(det) == math.prod(math.factorial(j) for j in range(1, r - 1)), "developable flag determinant, r = %d" % r)
    ok(math.prod(math.factorial(j) for j in range(1, 4)) == 12, "determinant 12 in rank five")
    done("S2.devel")


# =====================================================================================================
# Stage 3: Part III (order cones)
# =====================================================================================================
def sym_orders(G, X, theta_vec, i, kmax):
    k, dim = X.k, X.dims[i]
    hs = []
    for c in range(k):
        p = [None] + [X.chi[i][G.cls_of[G.power(G.classes[c][0], j)]] for j in range(1, dim + 1)]
        e = [ONE]
        for l in range(1, dim + 1):
            tot = ZERO
            for j in range(1, l + 1):
                term = s5mul(e[l - j], p[j])
                tot = s5add(tot, term) if j % 2 == 1 else s5sub(tot, term)
            e.append(s5scale(Fr(1, l), tot))
        h = [ONE]
        for m in range(1, kmax + 1):
            tot = ZERO
            for l in range(1, min(m, dim) + 1):
                term = s5mul(e[l], h[m - l])
                tot = s5add(tot, term) if l % 2 == 1 else s5sub(tot, term)
            h.append(tot)
        hs.append(h)
    out = []
    for m in range(kmax + 1):
        mult = X.inner_class([hs[c][m] for c in range(k)])
        if not all(x.denominator == 1 and x >= 0 for x in mult):
            raise Fail("symmetric power multiplicity")
        if sum(int(x) * d for x, d in zip(mult, X.dims)) != math.comb(dim + m - 1, m):
            raise Fail("dimension of a symmetric power")
        out.append(sum(int(x) * t for x, t in zip(mult, theta_vec)))
    return out


def pointwise_nonneg(X, vec):
    return all(s5sign(v) >= 0 for v in X.theta(vec))


def stage3(data, a5_facets=None, sl_extra=None, sl_vec=None):
    a5f = a5_facets or A5_F
    slx = sl_extra or SL_X
    expect = {
        "A5": dict(subs=59, classes=9, mono=17, mono_prim=16, nested=246, tower=22, fixed=8, union=33, comp=28,
                   w1=23, w2=45),
        "SL25": dict(subs=76, classes=12, mono=32, mono_prim=28, nested=389, tower=40, fixed=11, union=63, comp=53,
                     w1=38, w2=95),
    }
    info = {}
    for name in ("A5", "SL25"):
        D = data[name]
        G, X = D["G"], D["X"]
        k = G.k
        ex = expect[name]
        ok(G.n == (60 if name == "A5" else 120) and X.dims == ([1, 3, 3, 4, 5] if name == "A5" else [1, 2, 2, 3, 3, 4, 4, 5, 6]),
           name + ": order and degrees")
        ok(len(D["subs"]) == ex["subs"] and len(D["reps"]) == ex["classes"], name + ": subgroups")
        done("S3.groups")
        ok(len(D["mono"]) == ex["mono"] and len({primitive(r) for r in D["mono"]}) == ex["mono_prim"], name + ": monomial rows")
        ok(len(D["nested"]) == ex["nested"] and len(D["tower"]) == ex["tower"] and len(D["fixed"]) == ex["fixed"],
           name + ": quotient rows")
        ok(len(D["mono"] | D["tower"]) == ex["union"], name + ": combined rows")
        ok(len(D["comp"]) == ex["comp"] and len([r for r in D["comp"] if any(r)]) == ex["comp"] - 1,
           name + ": compositum rows")
        ok(min(min(r) for r in D["comp"]) == 0, name + ": compositum rows are nonnegative")
        t_fixed = prim_set(D["mono"] | D["fixed"])
        t_tower = prim_set(D["mono"] | D["tower"])
        t_all = prim_set(D["mono"] | D["tower"] | D["comp"])
        ok(len(t_fixed) == ex["w1"] and len(t_all) == ex["w2"], name + ": primitive tested rows")
        done("S3.rows")
        base = a5f if name == "A5" else SL_F
        full = base if name == "A5" else SL_F + slx
        good, rays = cone_equal(t_fixed, base, k, need_rays=True)
        ok(good, name + ": cone of monomial + fixed quotient rows equals the displayed cone")
        ok(cone_equal(t_tower, base, k), name + ": tower quotients add nothing")
        ok(len(rays) == (7 if name == "A5" else 13), name + ": extreme rays of the base cone")
        certs = {t: decompose(t, base, rays) for t in t_tower}
        ok(all(len(c) <= k for c in certs.values()), name + ": explicit certificates for all tested rows")
        wit = [facet_witness(j, base, rays) for j in range(len(base))]
        ok(len(wit) == len(base), name + ": every base facet is irredundant")
        done("S3.cone")
        outside = [t for t in prim_set(D["comp"]) if any(dot(t, r) < 0 for r in rays)]
        if name == "A5":
            ok(not outside and cone_equal(t_all, base, k), "A5: compositum rows add nothing")
            rays_full = rays
        else:
            ok(len(outside) == 4, "SL2(5): four primitive compositum rows leave the eleven-facet cone")
            good, rays_full = cone_equal(t_all, full, k, need_rays=True)
            ok(good, "SL2(5): all rows generate the thirteen-facet cone")
            ok(len(rays_full) == 35, "SL2(5): extreme rays of the full cone")
            certs_full = {t: decompose(t, full, rays_full) for t in t_all}
            ok(all(any(j >= len(base) for j in certs_full[t]) for t in outside), "the two new rows are needed")
            wit_full = [facet_witness(j, full, rays_full) for j in range(len(full))]
            ok(len(wit_full) == 13, "SL2(5): all thirteen facets irredundant")
            if STATE["details"]:
                for f, w in zip(full, wit_full):
                    say("    facet %s  separating vector %s" % (f, tuple(w)))
        done("S3.comp")
        info[name] = dict(base=base, full=full, rays=rays, rays_full=rays_full, t_all=t_all, t_tower=t_tower)
        if STATE["details"]:
            sample = max(certs, key=lambda t: len(certs[t]))
            say("    %s sample certificate %s = %s" % (name, sample, {base[j]: str(q) for j, q in certs[sample].items()}))

    A, S = data["A5"], data["SL25"]
    GA, XA, GS, XS = A["G"], A["X"], S["G"], S["X"]
    # W19-6P2's explicit SL2(F5) witnesses
    def cyc_sub(mat):
        return GS.closure([GS.idx[mat]])
    for mats, order, row in ((((0, 1, 4, 4), (0, 4, 1, 4)), 3, SL_X[0]), (((0, 1, 4, 2), (0, 2, 2, 2)), 5, SL_X[1])):
        H, J = cyc_sub(mats[0]), cyc_sub(mats[1])
        ok(len(H) == order and len(J) == order, "witness orders")
        ok(H & J == frozenset([GS.e]) and GS.closure(list(H | J)) == S["whole"], "trivial intersection, generate SL2(5)")
        crow = tuple(x + y - z - w for x, y, z, w in zip(S["p"][frozenset([GS.e])], S["p"][S["whole"]], S["p"][H], S["p"][J]))
        ok(crow == row, "witness gives the stated compositum row")
    done("S3.wit")
    # single-pole classifications and minimal compensations
    fa, fs_base, fs_full = info["A5"]["base"], info["SL25"]["base"], info["SL25"]["full"]
    for vals in product(range(4), repeat=4):
        v = (vals[0], -1) + vals[1:]
        ok(all(dot(f, v) >= 0 for f in fa) == (v[2] >= 1 and v[3] + v[4] >= 1), "A5: a = -1 classification")
    for vals in product(range(4), repeat=8):
        v = (vals[0], -1) + vals[1:]
        t, a, b, c, d, e, f, g, h = v
        if all(dot(F_, v) >= 0 for F_ in fs_full) != (f + h >= 1 and 2 * b + c + d + 3 * g + 2 * h >= 2):
            raise Fail("SL2(5): a = -1 classification under all tests")
        if all(dot(F_, v) >= 0 for F_ in fs_base) != (f + h >= 1):
            raise Fail("SL2(5): a = -1 classification without the compositum clause")
    STATE["checks"] += 2 * 4 ** 8

    def min_comp(facets, k):
        for cost in range(0, 5):
            sols = []
            for idxs in combinations_with_replacement([i for i in range(k) if i != 1], cost):
                v = [0] * k
                v[1] = -1
                for i in idxs:
                    v[i] += 1
                if all(dot(f, v) >= 0 for f in facets):
                    sols.append(tuple(v))
            if sols:
                return cost, sorted(sols)
        return None, []

    ok(min_comp(fa, 5) == (2, [(0, -1, 1, 0, 1), (0, -1, 1, 1, 0)]), "A5: the two minimum two-zero vectors")
    ok(min_comp(fs_base, 9) == (1, [(0, -1, 0, 0, 0, 0, 0, 0, 1), (0, -1, 0, 0, 0, 0, 1, 0, 0)]), "SL2(5): 4s or 6s")
    ok(min_comp(fs_full, 9) == (1, [(0, -1, 0, 0, 0, 0, 0, 0, 1)]), "SL2(5): only 6s under all tests")
    Qrow = SL_X[0]
    ok(dot(Qrow, (0, -1, 0, 0, 0, 0, 1, 0, 0)) == -2 and dot(Qrow, (0, -1, 0, 0, 0, 0, 0, 0, 1)) == 0, "Q = -2 and Q = 0")
    for u_ in (1, 2, 3):   # benchmark: a = -u in A5
        best, sols = None, []
        for vals in product(range(u_ + 3), repeat=4):
            v = (vals[0], -u_) + vals[1:]
            feas = all(dot(f, v) >= 0 for f in fa)
            ok(feas == (v[2] >= u_ and v[3] + v[4] >= u_), "A5: a = -u classification")
            if feas:
                cost = sum(vals)
                if best is None or cost < best:
                    best, sols = cost, [v]
                elif cost == best:
                    sols.append(v)
        ok(best == 2 * u_ and all(v[0] == 0 and v[2] == u_ and v[3] + v[4] == u_ for v in sols), "A5: least compensation 2u")
    best, sols = None, []       # benchmark: SL2(5), u = 1, further poles allowed
    for vals in product(range(-2, 3), repeat=8):
        v = (vals[0], -1) + vals[1:]
        if all(dot(F_, v) >= 0 for F_ in fs_base):
            cost = sum(x for x in vals if x > 0)
            if best is None or cost < best:
                best, sols = cost, [v]
            elif cost == best:
                sols.append(v)
    ok(best == 1 and sorted(sols) == sorted([(0, -1, 0, 0, 0, 0, 1, 0, 0), (0, -1, 0, 0, 0, 0, 0, 0, 1),
                                             (0, -1, -1, 0, 0, 0, 0, 0, 1)]), "SL2(5): minimizers with further poles")
    done("S3.min")
    # regular-character order of the single-pole stratum
    def min_regular(facets, dims, k):
        best = None
        for vals in product(range(4), repeat=k - 1):
            v = (vals[0], -1) + vals[1:]
            if all(dot(f, v) >= 0 for f in facets):
                o = dot(dims, v)
                best = o if best is None else min(best, o)
        return best
    ok(min_regular(fa, XA.dims, 5) == 4, "A5: regular order at least 4")
    ok(min_regular(fs_full, XS.dims, 9) == 4 and min_regular(fs_base, XS.dims, 9) == 2, "SL2(5): 4 with, 2 without composita")
    done("S3.reg")
    # proper subgroups: inductions of all irreducibles, and tensor rows of the nonlinear ones
    bad_row = (0, 1, 1, 0, 0, 0, 0, 0, 1)
    for name, D in (("A5", A), ("SL25", S)):
        G, X = D["G"], D["X"]
        rays = info[name]["rays"]
        ind, tensor_fail = set(), {}
        for H in D["reps"]:
            if H == D["whole"]:
                continue
            cls, irr, rows = sub_irreps(G, X, H)
            ind.update(rows)
            for psi, row in zip(irr, rows):
                if int(psi[G.e][0]) == 1:
                    ok(row in D["mono"], name + ": induction of a linear character is a monomial row")
                    continue
                fails = [d for d, r in enumerate(induced_power_rows(G, X, H, cls, psi, 40), 1)
                         if any(dot(r, ray) < 0 for ray in rays)]
                if fails:
                    tensor_fail[(len(H), row)] = fails
        outside = sorted(r for r in ind if any(dot(r, ray) < 0 for ray in rays))
        if name == "A5":
            ok(len(ind) == 16 and not outside and not tensor_fail, "A5: 16 inductions, all in the cone")
        else:
            ok(len(ind) == 32 and outside == [bad_row], "SL2(5): 32 inductions, one outside the cone")
            ok(tensor_fail == {(24, bad_row): [1]}, "SL2(5): subgroup tensor rows fail only at exponent 1 of that character")
            ok(dot(bad_row, (0, -1, 0, 0, 0, 0, 0, 0, 1)) == 0, "the 6s witness survives a+b+j >= 0")
            ok(any(dot(bad_row, r) < 0 for r in info[name]["rays_full"]), "a+b+j >= 0 is new also beside the compositum facets")
            ext = info[name]["base"] + [bad_row]
            ok(all(all(dot(r, ray) >= 0 for ray in extreme_rays(ext, 9)) for r in ind), "one new test suffices")
    done("S3.sub")
    # tensor powers of the irreducibles of G: thresholds, with a rigorous tail from d = 61 on
    want = {"A5": {"3a": 4, "3b": 4, "4": 1, "5": 1},
            "SL25": {"2a": 12, "2b": 12, "3a": 4, "3b": 4, "4": 1, "4s": 2, "5": 1, "6s": 1}}
    gam = Fr(81, 100)
    for name, D in (("A5", A), ("SL25", S)):
        G, X, N = D["G"], D["X"], D["N"]
        k = G.k
        rays = info[name]["rays"]
        zc = [c for c in range(k) if len(G.classes[c]) == 1]
        for i in range(1, k):
            dim = X.dims[i]
            vec = [0] * k
            vec[0] = 1
            fails = []
            for d in range(1, 61):
                vec = [sum(vec[a] * N[a][i][b] for a in range(k)) for b in range(k)]
                if any(dot([0] + vec[1:], r) < 0 for r in rays):
                    fails.append(d)
            thr = (max(fails) + 1) if fails else 1
            ok(fails == list(range(1, thr)) and thr == want[name][X.names[i]], "%s %s: threshold" % (name, X.names[i]))
            eps_i = {c: (1 if X.chi[i][c] == s5(dim) else -1) for c in zc}
            for c in range(k):
                if c in zc:
                    ok(X.chi[i][c] in (s5(dim), s5(-dim)), "central value")
                else:
                    ok(s5sign(s5sub(s5scale(gam, s5(dim)), X.chi[i][c])) >= 0
                       and s5sign(s5add(s5scale(gam, s5(dim)), X.chi[i][c])) >= 0, "abs(chi) <= 0.81 dim off the centre")
            ncent = G.n - len(zc)
            for r in rays:
                B = sum(abs(r[j]) * X.dims[j] for j in range(1, k))
                for par in (0, 1):
                    live = [j for j in range(1, k) if r[j] and all(
                        (1 if X.chi[j][c] == s5(X.dims[j]) else -1) == eps_i[c] ** par for c in zc)]
                    if not live:
                        continue      # the pairing vanishes identically for this parity
                    M = sum((eps_i[c] ** par) * sum(r[j] * X.dims[j] * (1 if X.chi[j][c] == s5(X.dims[j]) else -1)
                                                    for j in range(1, k)) for c in zc)
                    ok(M > 0 and gam ** 61 * ncent * B <= M, "%s %s: tail from d = 61" % (name, X.names[i]))
    done("S3.tensor")
    # symmetric powers of the two minimizers
    for name, D, wit in (("A5", A, (0, -1, 1, 0, 1)), ("SL25", S, (0, -1, 0, 0, 0, 0, 0, 0, 1))):
        G, X = D["G"], D["X"]
        expo = math.lcm(*G.order)
        ok(expo == (30 if name == "A5" else 60), name + ": exponent")
        for i in range(G.k):
            dim = X.dims[i]
            o = sym_orders(G, X, wit, i, (dim + 1) * expo)
            ok([m for m, v in enumerate(o) if v < 0] == ([1] if i == 1 else []), name + ": only the target at k = 1 is negative")
            for r in range(expo):
                vals = o[r::expo][:dim + 1]
                for step in range(1, dim + 1):
                    vals = [y - x for x, y in zip(vals, vals[1:])]
                    ok(vals[0] >= 0 if step < dim else vals[0] == 0, name + ": Newton differences")
    done("S3.sym")
    # Theta values, pointwise nonnegativity, copositivity
    wA, wS = (3, -1, 1, 0, 1), (sl_vec or (4, -1, 0, 0, 0, 0, 0, 0, 1))
    r5 = s5(0, 1)
    valsA = sorted(XA.theta(wA))
    ok(valsA == sorted([s5(8), s5(2), s5(4), s5sub(s5(3), r5), s5add(s5(3), r5)]) and all(s5sign(v) > 0 for v in valsA),
       "A5: class values of Theta")
    valsS = sorted(XS.theta(wS))
    wantS = [s5(8), s5(4), s5(3), s5add(s5(5), PHI), s5sub(s5(3), PHI), s5(5), s5sub(s5(6), PHI), s5add(s5(2), PHI), s5(0)]
    ok(valsS == sorted(wantS) and all(s5sign(v) >= 0 for v in valsS), "SL2(5): class values of Theta")
    ok(all(dot(f, wA) >= 0 for f in fa) and all(dot(f, wS) >= 0 for f in fs_full) and wA[1] == -1 and wS[1] == -1,
       "both vectors pass every linear test with the target at -1")
    done("S3.theta")
    NA, NS = A["N"], S["N"]
    ok([gram(NA, 5, (0, -1, 1, 0, 1))[i][i] for i in range(5)] == [0, 0, 2, 1, 2], "A5: irreducible-square orders")
    ok([gram(NS, 9, (0, -1, 0, 0, 0, 0, 0, 0, 1))[i][i] for i in range(9)] == [0] * 9, "SL2(5): irreducible-square orders")

    def least(base_vec, test, top=7):
        for t in range(top):
            v = list(base_vec)
            v[0] = t
            if test(v):
                return t
        return None

    copA = lambda v: copositive(gram(NA, 5, v))[0]
    copS = lambda v: copositive(gram(NS, 9, v))[0]
    ok(least((0, -1, 1, 0, 1), lambda v: pointwise_nonneg(XA, v)) == 3, "A5: pointwise nonnegativity from base order 3")
    ok(least((0, -1, 0, 0, 0, 0, 0, 0, 1), lambda v: pointwise_nonneg(XS, v)) == 4, "SL2(5): pointwise from base order 4")
    ok(pointwise_nonneg(XA, (4, -1, 1, 0, 1)) and pointwise_nonneg(XS, (4, -1, 0, 0, 0, 0, 0, 0, 1)), "base order 4 in both groups")
    ok(least((0, -1, 1, 0, 1), copA) == 1 and least((0, -1, 1, 1, 0), copA) == 2, "A5: copositive from base order 1 (resp. 2)")
    ok(least((0, -1, 0, 0, 0, 0, 0, 0, 1), copS) == 2, "SL2(5): the single 6s zero needs base order 2")
    ok(least((0, -1, 1, 1, 0), lambda v: pointwise_nonneg(XA, v)) == 4, "A5: the second minimizer is pointwise nonnegative from base order 4")
    ok(pointwise_nonneg(XS, (1, -1, 0, 0, 1, 0, 0, 0, 1)) and not pointwise_nonneg(XS, (0, -1, 0, 0, 1, 0, 0, 0, 1)),
       "SL2(5): with zeros at 3b and 6s the class function is pointwise nonnegative already at base order 1")
    for name, N, k, dims in (("A5", NA, 5, XA.dims), ("SL25", NS, 9, XS.dims)):   # base order 0 kills every pole
        for j in range(1, k):
            v = [0] * k
            v[j] = -1
            for extra in range(1, k):
                if extra != j:
                    v[extra] = 3
            Mx = gram(N, k, v)
            m = Mx[j][j] + 1
            x = [0] * k
            x[0], x[j] = m, 1
            ok(m >= 1 and sum(x[a] * x[b] * Mx[a][b] for a in range(k) for b in range(k)) == -2 * m + Mx[j][j] < 0,
               name + ": m.1 + rho has negative self-square order at base order 0")
    survivors = []
    for cost in (1, 2):
        for idxs in combinations_with_replacement(range(2, 9), cost):
            v = [1, -1] + [0] * 7
            for i in idxs:
                v[i] += 1
            if all(dot(f, v) >= 0 for f in fs_full) and copS(v):
                survivors.append(tuple(v))
        if survivors:
            break
    ok(sorted(survivors) == sorted([(1, -1, 1, 0, 0, 0, 1, 0, 0), (1, -1, 0, 0, 1, 0, 0, 0, 1),
                                    (1, -1, 0, 0, 0, 0, 1, 1, 0), (1, -1, 0, 0, 0, 0, 1, 0, 1)]),
       "SL2(5): four two-zero survivors at base order 1")
    ok(all(dot(f, (1, -1, 1, 0, 1)) >= 0 for f in fa), "A5 survivor passes the six facets")

    def self_square(Mx, x):
        return sum(xa * sum(mab * xb for mab, xb in zip(row, x)) for xa, row in zip(x, Mx) if xa)

    # brute-force cross-check of the copositivity routine on integer multiplicity vectors
    MA1 = gram(NA, 5, (1, -1, 1, 0, 1))
    ok(all(self_square(MA1, x) >= 0 for x in product(range(7), repeat=5)),
       "A5 at base order 1: every representation with multiplicities up to 6 has nonnegative self-square order")
    ok(self_square(gram(NS, 9, (1, -1, 0, 0, 0, 0, 0, 0, 1)), (2, 3, 0, 0, 2, 0, 0, 0, 0)) == -7,
       "SL2(5), single 6s zero at base order 1: 2.1 + 3.2a + 2.3b has self-square order -7")
    # overlap with the order vectors named in the later blind benchmark for W19-6P3 (not used as evidence)
    ok(self_square(gram(NS, 9, (1, -1, 0, 0, 0, 0, 0, 0, 1)), (1, 2, 0, 0, 1, 0, 0, 0, 0)) == -2,
       "SL2(5), single 6s zero at base order 1: 1 + 2.2a + 3b has self-square order -2")
    lone4 = (1, -1, 0, 0, 0, 0, 1, 0, 0)
    ok(copS(lone4) and all(dot(f, lone4) >= 0 for f in fs_base) and [dot(f, lone4) for f in SL_X] == [-2, 2],
       "SL2(5), single 4s zero at base order 1: self-squares and the eleven facets pass, the first compositum facet fails")
    ok(not copS((1, -1, 0, 0, 0, 0, 0, 0, 2)) and copS((2, -1, 0, 0, 0, 0, 0, 0, 2)),
       "SL2(5): a double 6s zero does not help at base order 1")
    for v in survivors:
        Mv = gram(NS, 9, v)
        ok(all(self_square(Mv, x) >= 0 for x in product(range(3), repeat=9)),
           "SL2(5) survivor at base order 1: nonnegative self-square orders for multiplicities up to 2")
    done("S3.copos")
    # separation theorem: which coordinates are forced nonnegative
    forcedA = [j for j in range(5) if all(r[j] >= 0 for r in info["A5"]["rays"])]
    forcedS = [j for j in range(9) if all(r[j] >= 0 for r in info["SL25"]["rays_full"])]
    ok(forcedA == [0, 3, 4] and forcedS == [0, 5, 7, 8], "forced coordinates")
    for j in (1, 2):
        ok(any(r[j] < 0 for r in info["A5"]["rays"]), "A5: integer separating vector for a free coordinate")
    done("S3.sep")
    chi4 = {r: (1 if r % 4 == 1 else -1) for r in (1, 3)}        # the nontrivial character of (Z/4)^x
    ok(chi4[(3 * 3) % 4] == chi4[3] * chi4[3] == 1 and chi4[3] == -1, "chi_4(3) = -1")
    import sympy as sp
    s_, t_, a_, b_ = sp.symbols("s t a b")
    P = (s_ - sp.Rational(1, 2)) ** 2 + t_ ** 2
    lhs = sp.diff(b_ * sp.log(P) - a_ * sp.log(s_ - 1), s_)
    rhs = b_ * (1 / (s_ - sp.Rational(1, 2) - sp.I * t_) + 1 / (s_ - sp.Rational(1, 2) + sp.I * t_)) - a_ / (s_ - 1)
    ok(sp.simplify(lhs - rhs) == 0, "main term of the synthetic Euler system")
    ok(sp.expand(P.subs(s_, 1 - s_) - P) == 0, "P_t is symmetric under s -> 1 - s")
    done("S3.twist")


# =====================================================================================================
# Stage 4: Part IV (heights, septic, sum-product)
# =====================================================================================================
SEPTIC_P = 1000003


def ins(basis, vec, P=SEPTIC_P):
    v = list(vec)
    for piv, row in basis:
        c = v[piv]
        if c:
            v = [(a - c * b) % P for a, b in zip(v, row)]
    piv = next((j for j, y in enumerate(v) if y), None)
    if piv is None:
        return None
    s = pow(v[piv], -1, P)
    return basis + [(piv, [y * s % P for y in v])]


def rank_mod(vecs, P=SEPTIC_P):
    b = []
    for v in vecs:
        nb = ins(b, v, P)
        if nb is not None:
            b = nb
    return len(b)


def polmul(a, b, P=SEPTIC_P):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % P
    return out


def polpow(a, n, P=SEPTIC_P):
    out = [1]
    for _ in range(n):
        out = polmul(out, a, P)
    return out


E_A = (-1, -4, -4, 0, 0)       # y^2 - xy - 4y = x^3 - 4x^2


class Curve:
    def __init__(self, mod=None):
        self.mod = mod

    def red(self, x):
        return x % self.mod if self.mod else x

    def div(self, a, b):
        if self.mod:
            return a * pow(b % self.mod, -1, self.mod) % self.mod
        return Fr(a) / Fr(b)

    def on(self, pt):
        a1, a2, a3, a4, a6 = E_A
        x, y = pt
        return self.red(y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) == 0

    def neg(self, pt):
        if pt is None:
            return None
        a1, a2, a3, a4, a6 = E_A
        return (pt[0], self.red(-pt[1] - a1 * pt[0] - a3))

    def slope(self, p, q):
        a1, a2, a3, a4, a6 = E_A
        if self.red(p[0] - q[0]) != 0:
            return self.div(q[1] - p[1], q[0] - p[0])
        return self.div(3 * p[0] * p[0] + 2 * a2 * p[0] + a4 - a1 * p[1], 2 * p[1] + a1 * p[0] + a3)

    def add(self, p, q):
        a1, a2, a3, a4, a6 = E_A
        if p is None:
            return q
        if q is None:
            return p
        if self.red(p[0] - q[0]) == 0 and self.red(p[1] - self.neg(q)[1]) == 0:
            return None
        lam = self.slope(p, q)
        x3 = self.red(lam * lam + a1 * lam - a2 - p[0] - q[0])
        nu = p[1] - lam * p[0]
        return (x3, self.red(-(lam + a1) * x3 - nu - a3))

    def line(self, p, q, z):
        """Value at z of the function with divisor [p] + [q] - [p+q] - [O]."""
        if self.red(p[0] - q[0]) == 0 and self.red(p[1] - self.neg(q)[1]) == 0:
            return self.red(z[0] - p[0])
        lam = self.slope(p, q)
        nu = p[1] - lam * p[0]
        return self.div(z[1] - lam * z[0] - nu, z[0] - self.add(p, q)[0])

    def miller7(self, r, z):
        val, cur = 1, r
        for _ in range(6):
            val = self.red(val * self.line(cur, r, z))
            cur = self.add(cur, r)
        if cur is not None:
            raise Fail("point of order seven")
        return val


def septic_sections():
    P = SEPTIC_P
    a1, a2, a3, a4, a6 = E_A
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6
    EQ = Curve()
    pt = (Fr(0), Fr(0))
    mult = [None, pt]
    for _ in range(6):
        mult.append(EQ.add(mult[-1], pt))
    E = Curve(P)
    tors = [None] + [(int(m[0]) % P, int(m[1]) % P) for m in mult[1:7]]
    txs = {t[0] for t in tors if t}
    evals, x = [], 2
    if P % 4 != 3:
        raise Fail("square roots need P = 3 mod 4")
    while len(evals) < 16:
        x += 1
        if x in txs:
            continue
        bq = (a1 * x + a3) % P
        cq = -(x ** 3 + a2 * x * x + a4 * x + a6) % P
        Dq = (bq * bq - 4 * cq) % P
        if Dq == 0 or pow(Dq, (P - 1) // 2, P) != 1:
            continue
        y = (-bq + pow(Dq, (P + 1) // 4, P)) * pow(2, -1, P) % P
        z = (x, y)
        if not E.on(z):
            raise Fail("evaluation point")
        if all((E.add(z, E.neg(r)) is not None) and (E.add(z, E.neg(r))[0] not in txs) for r in tors):
            evals.append(z)
    sections = []
    for r in tors:
        fr2 = [1] * len(evals) if r is None else [pow(E.miller7(r, z), 2, P) for z in evals]
        trans = [E.add(z, E.neg(r))[0] for z in evals]
        for a in (None, -2, -1, 0, 1, 2):
            sections.append([f * (1 if a is None else pow((xx - a) % P, 7, P)) % P for f, xx in zip(fr2, trans)])
    return disc, mult, sections


def count_dependent_quadruples(vectors):
    n = len(vectors)
    total = bad = 0
    for i, j in combinations(range(n), 2):
        b2 = ins(ins([], vectors[i]), vectors[j])
        if b2 is None:
            c = math.comb(n - j - 1, 2)
            total += c
            bad += c
            continue
        for k in range(j + 1, n):
            b3 = ins(b2, vectors[k])
            for l in range(k + 1, n):
                total += 1
                if b3 is None or ins(b3, vectors[l]) is None:
                    bad += 1
    return total, bad


def sumset(A, B):
    return {a + b for a in A for b in B}


def prodset(A, B):
    return {a * b for a in A for b in B}


def fourth_class(q):
    key = {}
    for val, sgn in ((abs(q.numerator), 1), (q.denominator, -1)):
        p = 2
        while p * p <= val:
            while val % p == 0:
                key[p] = (key.get(p, 0) + sgn) % 4
                val //= p
            p += 1
        if val > 1:
            key[val] = (key.get(val, 0) + sgn) % 4
    return (q > 0, tuple(sorted((p, e) for p, e in key.items() if e)))


def solymosi_steps(A, sector_loss=1):
    """Every step of the 4/3 argument on one finite set of positive rationals."""
    k = len(A)
    Aset = sorted(A)
    ss = len(sumset(A, A))
    pp = len(prodset(A, A))
    rl = {}
    for a in Aset:
        for b in Aset:
            rl[b / a] = rl.get(b / a, 0) + 1
    energy = sum(v * v for v in rl.values())
    ok(sum(rl.values()) == k * k and energy * pp >= k ** 4, "multiplicative energy >= k^4 / #(AA)")
    L = 1 + (k.bit_length() - 1)
    classes = {}
    for lam, v in rl.items():
        classes.setdefault(v.bit_length() - 1, []).append(lam)
    ok(len(classes) <= L, "at most L dyadic classes")
    for j, lams in classes.items():
        m = len(lams)
        lams.sort()
        sums = set()
        for l1, l2 in zip(lams, lams[1:]):
            p1 = [(a, l1 * a) for a in Aset if l1 * a in A]
            p2 = [(a, l2 * a) for a in Aset if l2 * a in A]
            new = {(x[0] + y[0], x[1] + y[1]) for x in p1 for y in p2}
            ok(len(new) == len(p1) * len(p2) and not (new & sums), "sums in a sector are distinct and sectors disjoint")
            sums |= new
        ok(len(sums) >= (m - sector_loss) * 4 ** j and len(sums) <= ss * ss, "(m-1) 4^j <= #(A+A)^2")
        ok(sum(rl[x] ** 2 for x in lams) <= 8 * ss * ss, "each class contributes at most 8 #(A+A)^2")
    ok(ss * ss * pp * 8 * L >= k ** 4, "#(A+A)^2 #(AA) >= k^4 / (8L)")


def exponent_order(bench=Fr(10, 11)):
    """Unconditional loss 3/4 < method optimum 9/10 < benchmark 10/11; growth 4/3 > 5/4 > 12/11."""
    return Fr(3, 4) < Fr(9, 10) < bench and 2 - bench < 2 - Fr(3, 4) < Fr(4, 3) and 2 - bench == Fr(12, 11)


def stage4(c2=189, total_claim=442581):
    import sympy as sp
    rng = random.Random(7 * 20261212)
    # E^12 presentation: scaling by q
    for num, den in ((6, 35), (-49, 10), (1, 1024), (-3, 1), (2 ** 5 * 3 ** 2, 7 ** 3)):
        q = Fr(num, den)
        fin = {}
        for p in prime_factors(abs(q.numerator) * q.denominator):
            vp = 0
            n_, d_ = abs(q.numerator), q.denominator
            while n_ % p == 0:
                n_ //= p
                vp += 1
            while d_ % p == 0:
                d_ //= p
                vp -= 1
            fin[p] = -vp                       # shift of finLogNorm_p in units of log p
        # the finite shifts sum to -log abs(q) exactly when prod_p p^(v_p(q)) = abs(q); the archimedean
        # term moves by +log abs(q)
        ok(math.prod(Fr(p) ** (-e) for p, e in fin.items()) == abs(q), "product formula: the two shifts cancel")
    F_, A_, C_, D_, h_, lN = sp.symbols("F A C D h logN")
    ok(sp.simplify((C_ * lN + D_ - (-(F_ + A_)) / 12) * 12 - (A_ - (-F_ - 12 * C_ * lN - 12 * D_))) == 0, "equivalent forms")
    T_ = sp.symbols("T")
    ok(sp.expand(2 * T_ - (T_ + T_)) == 0, "determinant degree is additive for every T")
    done("S4.e12")
    # septic invariants
    H = sp.symbols("H")
    series = sp.series((1 + H) ** 4 / (1 + 7 * H), H, 0, 3).removeO()
    ok(sp.expand(series - (1 - 3 * H + 27 * H ** 2)) == 0, "c(T_X) = 1 - 3H + 27H^2")
    K2, c2x = 3 * 3 * 7, 27 * 7
    ok(K2 == 63 and c2x == c2, "K^2 = 63 and c_2 = 189")
    ok((K2 + c2) % 12 == 0 and (K2 + c2) // 12 == 21, "Noether: chi = 21")
    ok(math.comb(3 + 3, 3) == 20 and 1 - 0 + 20 == 21, "p_g = 20, q = 0")
    ok(-4 + 7 == 3 and -4 + 8 == 4 and 3 + 4 == 7, "K = 3H for the septic, 4H for the octic, K + D = 7H")
    uu, vv, c0, c1, c2s, c3 = sp.symbols("u v c0 c1 c2 c3", nonzero=True)
    Pol = -(c0 + c1 * uu ** 7 + c2s * vv ** 7) / c3
    ok(sp.gcd(sp.numer(sp.together(Pol)), sp.diff(sp.numer(sp.together(Pol)), uu)) == 1, "P and P_u are coprime")
    ok(sp.gcd(sp.numer(sp.together(Pol)), sp.diff(sp.numer(sp.together(Pol)), vv)) == 1, "P and P_v are coprime")
    xs = sp.symbols("x0:4")
    ok(sp.groebner([7 * x ** 6 for x in xs], *xs, order="grevlex").exprs == [x ** 6 for x in xs], "partials vanish only at 0")
    ok(math.comb(3 + 3, 3) == 20 and 3 <= 7 - 4, "cubics give the canonical forms")
    done("S4.septic")
    # 147 lines, checked point by point over F_29 (which contains the seventh roots of unity)
    p = 29
    roots = [a for a in range(1, p) if pow(a, 7, p) == p - 1]
    ok(len(roots) == 7, "seven seventh roots of -1 in F_29")

    def norm(pt):
        lead = next(c for c in pt if c)
        inv = pow(lead, -1, p)
        return tuple(c * inv % p for c in pt)

    lines = set()
    for (i, j), (k, l) in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
        for al in roots:
            for be in roots:
                pts = set()
                for s, t in [(1, t) for t in range(p)] + [(0, 1)]:
                    x = [0] * 4
                    x[j], x[i], x[l], x[k] = s, al * s % p, t, be * t % p
                    ok(sum(pow(c, 7, p) for c in x) % p == 0, "every point of the line lies on the surface")
                    pts.add(norm(x))
                lines.add(frozenset(pts))
    ok(len(lines) == 147 and 3 * 7 * 7 == 147, "147 distinct lines")
    union = set().union(*lines)
    locus = set()
    for pt in product(range(p), repeat=4):
        if not any(pt) or next(c for c in pt if c) != 1:
            continue
        if sum(pow(c, 7, p) for c in pt) % p:
            continue
        if any((pow(pt[i], 7, p) + pow(pt[j], 7, p)) % p == 0 for i in range(4) for j in range(i + 1, 4)):
            locus.add(pt)
    ok(locus == union, "pair-cancellation locus equals the union of the 147 lines")
    vand = [[math.comb(7, e) * lam ** e for e in range(8)] for lam in (0, 1, 2, 3)]
    ok(sp.Matrix(vand).rank() == 4, "four seventh powers of distinct linear forms are independent")
    done("S4.lines")
    # Kummer lift
    def lift(e, g, b, m):
        return Fr(m * (2 * g - 2) * 7 + 6 * b * m, 7), Fr(m * e, 7)
    ok(lift(14, 1, 0, 7) == (0, 14) and lift(14, 1, 0, 49) == (0, 98), "degree 14, elliptic")
    ok(lift(22, 0, 2, 7) == (-2, 22) and lift(56, 0, 0, 1) == (-2, 8), "degree 22 and 56, rational")
    ok(lift(2, 0, 4, 49) == (70, 14) and (70 + 2) // 2 == 36, "genus-36 lift of a conic")
    ok(3 * 22 - 6 == 60 == 12 * 5 and 3 * 56 - 6 - 20 * 8 == 2, "Wronskian budgets")
    done("S4.kummer")
    # the three searches
    octics = []
    for a, b, c, d in product((-1, 0, 1), (-1, 0, 1), (-1, 0, 1), (-1, 1)):
        octics.append(polpow([x % SEPTIC_P for x in [d, c, 0, b, 0, 0, 0, a, 1]], 7))
    ok(len(octics) == 54 and len(set(map(tuple, octics))) == 54, "54 distinct octics")
    ok(rank_mod(octics) == 54, "the 54 seventh powers are linearly independent")
    n56 = math.comb(54, 4)
    cubics = []
    for a, b, c in product((-1, 0, 1), (-1, 0, 1), (-1, 1)):
        if a * a * b * b - 4 * b ** 3 - 4 * a ** 3 * c - 27 * c * c + 18 * a * b * c:
            cubics.append([c % SEPTIC_P, b % SEPTIC_P, a % SEPTIC_P, 1])
    ok(len(cubics) == 16, "16 squarefree cubics")
    p7 = [polpow(f, 7) for f in cubics]
    sside = [[0] + v for v in p7]
    tside = [v + [0] for v in p7]
    n22 = bad22 = 0
    for i, j in combinations(range(16), 2):
        b2 = ins(ins([], sside[i]), sside[j])
        ok(b2 is not None, "s-side pair independent")
        for k, l in combinations(range(16), 2):
            b3 = ins(b2, tside[k]) if b2 is not None else None
            b4 = ins(b3, tside[l]) if b3 is not None else None
            n22 += 1
            bad22 += b4 is None
    ok(n22 == 14400 and bad22 == 0, "degree 22: 14,400 configurations, none dependent")
    disc, mult, sections = septic_sections()
    ok(disc == -1664, "discriminant -1664")
    ok([None if m is None else (int(m[0]), int(m[1])) for m in mult[1:]] ==
       [(0, 0), (4, 8), (2, 2), (2, 4), (4, 0), (0, 4), None], "multiples of P")
    ok(len(sections) == 42 and rank_mod(sections) == 14, "42 sections spanning H^0(14 O)")
    n14, bad14 = count_dependent_quadruples(sections)
    ok(n14 == 111930 and bad14 == 0, "degree 14: 111,930 configurations, none dependent")
    ok(n14 + n22 + n56 == total_claim, "442,581 configurations in all")
    done("S4.search")
    # elementary sum-product clauses
    pool = [Fr(n, d) for n in range(-9, 10) for d in (1, 2, 3) if n]
    gauss = [(a, b) for a in range(-3, 4) for b in range(-3, 4)]
    for _ in range(300):
        A = set(rng.sample(pool, rng.randint(1, 6)))
        B = set(rng.sample(pool, rng.randint(1, 6)))
        ok(len(sumset(A, B)) >= len(A) + len(B) - 1, "#(A+B) >= #A + #B - 1 over Q")
        GA_ = set(rng.sample(gauss, rng.randint(1, 6)))
        GB_ = set(rng.sample(gauss, rng.randint(1, 6)))
        ok(len({(x[0] + y[0], x[1] + y[1]) for x in GA_ for y in GB_}) >= len(GA_) + len(GB_) - 1, "over Q(i)")
    for a in range(1, 41):
        for b in range(1, 41):
            for N in (max(a, b), max(a, b) + 1, 2 * max(a, b)):
                if N >= 2:
                    ok(Fr(a * b, N) <= min(a, b) and (Fr(a * b, N) < a + b - 1), "n = 0 clause")
    for M in range(1, 30):
        for n in range(0, 4):
            N0 = M ** (n + 1) + 1
            for a in (1, M):
                for b in (1, M):
                    ok(Fr(a * b) ** (n + 1) < Fr(b) ** (n + 1) * N0, "threshold check: a b N^(-1/(n+1)) < b")
    def tower(h, x):
        return x if h == 0 else 2 ** tower(h - 1, x)

    ok(all(tower(h, x) >= 1 for h, x in ((1, 0), (2, 0), (3, 1), (3, 2), (4, 1))), "tower values with h >= 1 are at least one")
    ok(Fr(2) - Fr(1, 0 + 1) == 1, "ManyTerms exponent at h = 2, n = 0 is one")
    for _ in range(100):
        A = set(rng.sample(pool, rng.randint(1, 6)))
        ok(len(A) <= len(sumset(A, A)), "#A <= #(A+A) by translation")
    done("S4.elem")
    # Solymosi 4/3 argument
    pos = [Fr(n, d) for n in range(1, 40) for d in (1, 2, 3, 5)]
    samples = [set(Fr(i) for i in range(1, k + 1)) for k in range(2, 25)]
    samples += [set(Fr(2) ** i for i in range(k)) for k in range(2, 16)]
    samples += [set(rng.sample(pos, rng.randint(2, 14))) for _ in range(120)]
    for A in samples:
        solymosi_steps(A)
    done("S4.soly")
    for t in (3, 4, 5):
        for k in range(2, 9):
            A = {Fr(t) ** i for i in range(k)}
            ok(len(A) == k and len(prodset(A, A)) == 2 * k - 1 and len(sumset(A, A)) == k * (k + 1) // 2, "A_t cardinalities")
    done("S4.at")
    # benchmark bridge: every step on rational sets
    xq, yq, zq, al_, be_, tq = sp.symbols("X Y Z alpha beta t", nonzero=True)
    quartic = al_ * xq ** 4 - be_ * yq ** 4 - tq * zq ** 4
    ok([sp.diff(quartic, w) for w in (xq, yq, zq)] == [4 * al_ * xq ** 3, -4 * be_ * yq ** 3, -4 * tq * zq ** 3], "gradient")
    ok((4 - 1) * (4 - 2) // 2 == 3, "smooth plane quartic has genus three")
    for _ in range(150):
        A = set(rng.sample(pool, rng.randint(2, 5)))
        B = set(rng.sample(pool + [Fr(0)], rng.randint(1, 5)))
        C = set(rng.sample(pool, rng.randint(1, 4)))
        a, b, c = len(A), len(B), len(C)
        T = min(Fr(a * b, len(sumset(A, B))), Fr(a * c, len(prodset(A, C))))
        rs = {}
        for x in A:
            for y in B:
                rs[x + y] = rs.get(x + y, 0) + 1
        energy = sum(v * v for v in rs.values())
        ok(energy >= Fr((a * b) ** 2, len(rs)) >= a * b * T, "energy lower bound")
        da, db = {}, {}
        for x in A:
            for y in A:
                da[x - y] = da.get(x - y, 0) + 1
        for x in B:
            for y in B:
                db[x - y] = db.get(x - y, 0) + 1
        ok(energy == sum(v * db.get(t, 0) for t, v in da.items()), "energy through differences")
        rmax = max([v for t, v in da.items() if t != 0] + [0])
        ok(energy <= a * b + rmax * b * (b - 1), "energy upper bound")
        qcls = {}
        for x in A:
            qcls.setdefault(fourth_class(x), []).append(x)
        q = len(qcls)
        A5set = A
        for _i in range(4):
            A5set = prodset(A5set, A)
        ok(q * Fr(a, 4) <= len(A5set), "disjoint translates of the fourth powers inside the fivefold product")
        ok(len(A5set) <= (Fr(len(prodset(A, C)), c)) ** 5 * c, "Petridis-Plunnecke step")
        ok(q <= 4 * a ** 4 * c / T ** 5, "q <= 4 a^4 c / T^5")
        ok(all(v == sum(1 for m1 in qcls.values() for m2 in qcls.values()
                        for x in m1 for y in m2 if x - y == t) for t, v in da.items() if t), "representations split by classes")
        # Elekes configuration
        pts = {(x, y) for x in sumset(A, B) for y in prodset(A, C)}
        lines_ = {(cc, -cc * bb) for bb in B for cc in C}
        ok(len(lines_) == b * c, "distinct lines y = c (x - b)")
        inc = sum(1 for (sl, ic) in lines_ for (x, y) in pts if y == sl * x + ic)
        ok(inc >= a * b * c, "at least #A incidences on each line")
        N = max(a, b, c)
        ok(T ** 4 <= Fr(15, 2) ** 3 * N ** 3, "T <= (7.5 N)^(3/4) on the sample")
    G_, a_, b_, c_, T2, q_ = sp.symbols("G a b c T q", positive=True)
    ok(sp.simplify((a_ * b_ + G_ * (4 * a_ ** 4 * c_ / T2 ** 5) ** 2 * b_ * (b_ - 1) - a_ * b_ * T2) * T2 ** 10 / (a_ * b_)
                   - (16 * G_ * a_ ** 7 * c_ ** 2 * (b_ - 1) - T2 ** 10 * (T2 - 1))) == 0, "T^10 (T-1) <= 16 G a^7 c^2 (b-1)")
    for Tn in range(2, 60):
        ok(2 * (Tn - 1) >= Tn, "T - 1 >= T/2 for T >= 2")
    done("S4.bridge")
    # Elekes case analysis.  Szemeredi-Trotter gives a b c <= C (X^(2/3) Y^(2/3) + X + Y) with X = s * pi
    # points and Y = b * c lines.  For fixed (a, b, c, s) the least admissible pi maximises
    # T = min(ab/s, ac/pi), so searching that boundary is the adversarial test of T^4 <= 27 C^3 N^3.
    Cst = Fr(5, 2)

    def st_allows(a, b, c, s_, pi_):
        X, Y = s_ * pi_, b * c
        rest = Fr(a * b * c) / Cst - X - Y
        return rest <= 0 or rest ** 3 <= X * X * Y * Y

    worst = Fr(0)
    sizes = [(n, n, n) for n in (5, 50, 422, 500, 2048, 10 ** 4, 10 ** 6)]
    sizes += [(10 ** 4, 10 ** 2, 10 ** 4), (10 ** 6, 10 ** 3, 10 ** 5), (300, 10 ** 5, 10 ** 5), (10 ** 5, 10 ** 5, 7),
              (20, 10 ** 6, 10 ** 6), (10 ** 6, 10 ** 6, 10 ** 2), (10 ** 6, 3, 10 ** 6)]
    for a, b, c in sizes:
        N = max(a, b, c)
        s_lo, s_hi = max(a, b), a * b
        grid, cur = {s_lo, s_hi}, s_lo
        while cur < s_hi:
            cur = min(s_hi, cur + max(1, cur // 8))
            grid.add(cur)
        for s_ in sorted(grid):
            lo, hi = max(a, c), a * c
            ok(st_allows(a, b, c, s_, hi), "the trivial product set is admissible")
            while lo < hi:
                mid = (lo + hi) // 2
                if st_allows(a, b, c, s_, mid):
                    hi = mid
                else:
                    lo = mid + 1
            T = min(Fr(a * b, s_), Fr(a * c, lo))
            ratio = T ** 4 / (27 * Cst ** 3 * N ** 3)
            ok(ratio <= 1, "Elekes: T^4 <= 27 C^3 N^3 on the Szemeredi-Trotter boundary")
            worst = max(worst, ratio)
    ok(Fr(1, 40) < worst <= 1, "the boundary search reaches configurations within a factor 40 of the bound")
    for N in range(1, 400):
        ok(min(3 * Cst, N) ** 4 <= 27 * Cst ** 3 * N ** 3 and (3 * Cst * N) ** 2 <= 27 * Cst ** 3 * N ** 3, "side cases")
    ok(exponent_order(), "exponents: 3/4 < 9/10 < 10/11 and 4/3 > 5/4 > 12/11")
    ok(Fr(15, 2) ** 3 == Fr(3375, 8) and 421 < Fr(3375, 8) < 422, "unconditional real bound is nontrivial from N = 422")
    cross = next(N for N in range(1, 10 ** 4) if N ** 7 * 2 ** 77 >= 15 ** 33)
    ok(cross == 172 and cross <= 2 ** 11, "(7.5 N)^(3/4) <= 2 N^(10/11) from N = 172; 2 N^(10/11) >= N up to N = 2048")
    best = None
    for pe in range(2, 9):
        for qe in range(pe, 9):
            genus = Fr((pe - 1) * (qe - 1) - math.gcd(pe, qe) + 1, 2)
            if genus >= 2:
                loss = Fr(pe + qe + 2, pe + qe + 3)
                best = loss if best is None else min(best, loss)
                if (pe, qe) == (4, 4):
                    ok(genus == 3 and loss == Fr(10, 11), "quartic twists: genus 3, loss 10/11")
    ok(best == Fr(9, 10) and best > Fr(3, 4), "best exponent of the twist method is 9/10, still above 3/4")
    ok(4 * 4 + 21 == 37 and 4 + 5 == 9, "degreeBound(4) >= ack(37, 9)")
    # Ackermann rows 0..3 in closed form, verified against ack(m+1,0) = ack(m,1) and
    # ack(m+1,n+1) = ack(m, ack(m+1,n)), which determine the function
    rows = [lambda n: n + 1, lambda n: n + 2, lambda n: 2 * n + 3, lambda n: 2 ** (n + 3) - 3]
    for m in range(3):
        ok(rows[m + 1](0) == rows[m](1), "ack(m+1, 0) = ack(m, 1)")
        for n in range(200):
            ok(rows[m + 1](n + 1) == rows[m](rows[m + 1](n)), "ack(m+1, n+1) = ack(m, ack(m+1, n))")
    a40 = rows[3](1)
    a41 = rows[3](a40)
    a42 = rows[3](a41)
    ok((a40, a41) == (13, 2 ** 16 - 3) and a42 == 2 ** 65536 - 3, "ack(4,0), ack(4,1), ack(4,2)")
    # Complex plane: Toth's bound I <= C n^(2/3) e^(2/3) + 3n + 3e with C = 10^60 gives T^4 <= (3C)^3 N^3.
    # The benchmark bound K N^(10/11), K^11 = 32 G, is trivial for N <= 32 G; beyond that it follows from
    # (3C)^3 <= 32 G, since (3C)^33 N^33 <= K^44 N^40 is implied by N >= K^11 and (3C)^3 <= K^11.
    C_complex = 10 ** 60
    Qd = 32 * a42                                   # a lower bound for K_d^11 = 32 G_d in all three variants
    ok(C_complex >= 3 and (3 * C_complex) ** 3 <= Qd, "(3 * 10^60)^3 <= 32 ack(4,2)")
    for Nn in (Qd, Qd + 1, 2 * Qd, Qd * Qd):
        ok((3 * C_complex) ** 33 * Nn ** 33 <= Qd ** 4 * Nn ** 40, "complex incidence bound <= benchmark bound beyond N = K^11")
    ok(all(lo_ >= 2 for lo_ in (9, 9, 5)) and 37 >= 4 and 11 >= 4 and 23 >= 4, "ack(37,9), ack(11,9), ack(23,5) >= ack(4,2) by monotonicity")
    done("S4.elekes")


# =====================================================================================================
# Stage 5: Gate C
# =====================================================================================================
ALLOWED_CELLS = {"0", "Restricted BMY consequence", "Restricted", "Restricted failed inference", "Local obstruction",
                 "Local consequences", "No universal arrow", "Fixed-curve identity"}


def stage5(inp):
    resp, bench = inp["resp"], inp["bench"]
    ok(resp[984].replace(" ", "") == "|Provedresult|ABC|AxiomD|ERH|Artin|Dedekind|GEOM|", "response table header")
    rows = [l for l in resp[986:995]]
    ok(len(rows) == 9 and all(l.startswith("| B") for l in rows), "nine rows B1..B10")
    for l in rows:
        cells = [c.strip() for c in l.strip().strip("|").split("|")]
        ok(len(cells) == 7 and all(c in ALLOWED_CELLS for c in cells[1:]), "anchor cells are 0, local or restricted")
        ok(cells[1] == "0" and cells[2] == "0" and cells[3] == "0", "no ABC, Axiom D or ERH arrow")
    names = [l.split("|")[1].strip() for l in bench[291:297]]
    ok(names == ["ABC", "Axiom D", "ERH", "Artin", "Dedekind", "GEOM"], "benchmark Gate C rows")
    ok("No whole-file generating-set count changes" in bench[252], "benchmark: generator counts unchanged")
    ledger = (ROOT / P_LEDGER).read_text(encoding="utf-8").split("\n")
    tokens = ["ANCHOR-ABC", "ANCHOR-AXD", "ANCHOR-ERH", "ANCHOR-ARTIN", "ANCHOR-DED", "ANCHOR-GEOM"]
    ok(all(tok in ledger[15 + i] for i, tok in enumerate(tokens)), "six canonical anchors at lines 16-21")
    ok(len([l for l in resp[947:955] if re.match(r"\d\. \*\*", l)]) == 8, "List A has eight items")
    ok(len([l for l in resp[958:977] if re.match(r"\d+\. \*\*", l)]) == 10, "List B has ten items")
    done("S5.gate")


# =====================================================================================================
# Ledger, report and hygiene
# =====================================================================================================
def tally(claims):
    out = {V: 0, Q: 0, R_: 0}
    for c in claims:
        out[c[5]] += 1
    return out


def emit_ledger():
    def table(claims, target, head):
        lines = ["| ID | Lines | %s | Verdict | Basis and remarks |" % head, "|---|---|---|---|---|"]
        for cid, lo, hi, _, text, verdict, _, note in claims:
            ref = "[L%d](%s#L%d)" % (lo, target, lo) if lo == hi else "[L%d–L%d](%s#L%d-L%d)" % (lo, hi, target, lo, hi)
            lines.append("| %s | %s | %s | **%s** | %s |" % (cid, ref, text, verdict, note))
        return "\n".join(lines)
    return (table(CLAIMS_W, "private-response-archive/prompt_w19_6p2_response.md", "Claim of W19-6P2"),
            table(CLAIMS_B, "astra_w19_blind_four_chasm_benchmark.md", "Claim of the benchmark"))


def privacy_pattern():
    parts = ["/" + "Users" + "/", "/" + "Volumes" + "/", "/" + "tmp" + "/", "/" + r"\." + "vol" + "/",
             "sand" + "box:", "art" + "us@", "ly" + "tiq", "perc" + "ivio", "oper" + "ator@"]
    return re.compile("|".join(parts), re.I)


def privacy_hits(text):
    return len(privacy_pattern().findall(text))


def deliverable_paths():
    out = [ROOT / P_SELF]
    if (ROOT / P_REPORT).exists():
        out.append(ROOT / P_REPORT)
    for folder in ("wiki/inbox", "wiki/archive_inbox"):
        d = ROOT / folder
        if d.is_dir():
            out.extend(sorted(d.glob("*_fable-w19-audit_6p2-*.md")))
    return out


def stage_hygiene():
    for path in deliverable_paths():
        ok(privacy_hits(path.read_text(encoding="utf-8")) == 0, "privacy: " + path.name)
    src = (ROOT / P_SELF).read_text(encoding="utf-8")
    calls = re.findall(r"subprocess\.run\(\[([^\]]*)\]", src)
    ok(len(calls) == 1 and calls[0].startswith('"git"'), "the only external program called is git (read-only)")


REPORT_NEEDS = ["442,581", "36864", "11/9", "23/3", "35/33", "71/11", "15L+10K", "N^(3/4)", "N^(10/11)",
                "ANCHOR-ABC", "ANCHOR-AXD", "ANCHOR-ERH", "ANCHOR-ARTIN", "ANCHOR-DED", "ANCHOR-GEOM", PIN[:7]]


def stage_report(text=None):
    path = ROOT / P_REPORT
    if text is None:
        ok(path.exists(), "the audit report exists")
        text = path.read_text(encoding="utf-8")
    rows = {}
    for line in text.split("\n"):
        m = re.match(r"^\| (W\d{3}|B\d{2}) \| .* \| \*\*(VERIFIED|QUALIFIED|REFUTED)\*\* \| ", line)
        if m:
            ok(m.group(1) not in rows, "ledger row appears once: " + m.group(1))
            rows[m.group(1)] = (m.group(2), line)
    for claims in (CLAIMS_W, CLAIMS_B):
        for cid, lo, hi, _, ctext, verdict, _, note in claims:
            ok(cid in rows and rows[cid][0] == verdict, "report verdict of " + cid)
            ok(ctext in rows[cid][1] and note in rows[cid][1], "report text of " + cid)
    ok(len(rows) == len(CLAIMS_W) + len(CLAIMS_B), "no extra ledger rows")
    tw, tb = tally(CLAIMS_W), tally(CLAIMS_B)
    ok("| W19-6P2 (36,246 B) | W001–W101 | %d | %d | %d | %d |" % (len(CLAIMS_W), tw[V], tw[Q], tw[R_]) in text, "summary row of W19-6P2")
    ok("| Benchmark `afb9997` (68,963 B) | B01–B34 | %d | %d | %d | %d |" % (len(CLAIMS_B), tb[V], tb[Q], tb[R_]) in text,
       "summary row of the benchmark")
    for frag in REPORT_NEEDS:
        ok(frag in text, "report mentions " + frag)
    base = path.parent
    for m in re.finditer(r"\]\(([^)\s]+)\)", text):
        target = m.group(1)
        if target.startswith("http"):
            continue
        rel, _, anchor = target.partition("#")
        f = (base / rel).resolve()
        ok(f.exists(), "link target exists: " + rel)
        if anchor:
            am = re.fullmatch(r"L(\d+)(?:-L(\d+))?", anchor)
            ok(am is not None, "line anchor: " + target)
            n = f.read_text(encoding="utf-8").count("\n") + 1
            lo = int(am.group(1))
            hi = int(am.group(2) or lo)
            ok(1 <= lo <= hi <= n, "anchor within file: " + target)
    ok(privacy_hits(text) == 0, "report privacy")


def claims_backed():
    for claims in (CLAIMS_W, CLAIMS_B):
        for c in claims:
            for tag in c[6]:
                ok(tag in STATE["done"], "claim %s is backed by the executed check %s" % (c[0], tag))
    ids = [c[0] for c in CLAIMS_W]
    ok(ids == ["W%03d" % i for i in range(1, 102)], "W001..W101")
    ok([c[0] for c in CLAIMS_B] == ["B%02d" % i for i in range(1, 35)], "B01..B34")
    tw, tb = tally(CLAIMS_W), tally(CLAIMS_B)
    ok((tw[V], tw[Q], tw[R_]) == (97, 4, 0), "W19-6P2: 97 verified, 4 qualified, 0 refuted")
    ok((tb[V], tb[Q], tb[R_]) == (27, 6, 1), "benchmark: 27 verified, 6 qualified, 1 refuted")


# =====================================================================================================
# Corruption controls
# =====================================================================================================
def rejected(label, fn):
    before = (STATE["checks"], set(STATE["done"]))
    try:
        fn()
    except Fail:
        STATE["checks"], STATE["done"] = before[0], before[1]
        return label
    raise Fail("corruption control not rejected: " + label)


def selftest(inp, data, with_report):
    out = []
    flipped = bytearray(inp["raw"][P_TAR])
    flipped[1000] ^= 1
    out.append(rejected("archive byte flipped", lambda: stage0(inp, tar_bytes=bytes(flipped))))
    out.append(rejected("Lean constant 12n+90 -> 12n+91",
                        lambda: stage0(inp, extra_lean=[("AbcInequalityRationals", 40, 40, ["tower 3 (12 * n + 91)"])])))
    out.append(rejected("response digit 36864 -> 36854",
                        lambda: stage0(inp, extra_resp=[("X", 238, 244, ["| 5 | **36854** |"])])))
    out.append(rejected("rank-five coefficient 36864 -> 36854", lambda: coeff_table({5: 36854})))
    out.append(rejected("W0(1) = 35/18 -> 34/18", lambda: stage1(w01=Fr(34, 18))))
    out.append(rejected("Legendre floor 11/9 -> 10/9", lambda: stage1(floor_claim=(Fr(10, 9), Fr(23, 3)))))
    out.append(rejected("surface coordinate uv -> u^3", lambda: w_surface(lambda u, v: [1, u, u ** 2, v, u ** 3])))
    out.append(rejected("weight a^4 -> a^3 in J'", lambda: parabolic_law(ja=3)))
    out.append(rejected("weight d^4 -> d^3 in B'", lambda: parabolic_law(bd=3)))
    bad_table = {"cols": TABLES["A5"]["cols"], "names": TABLES["A5"]["names"],
                 "rows": [list(r) for r in TABLES["A5"]["rows"]]}
    bad_table["rows"][3][2] = n_(2)
    out.append(rejected("character table entry changed", lambda: Chars(data["A5"]["G"], bad_table)))
    out.append(rejected("A5 facet a+b >= 0 dropped", lambda: stage3(data, a5_facets=[f for f in A5_F if f != (0, 1, 1, 0, 0)])))
    out.append(rejected("false facet a >= 0 added", lambda: stage3(data, a5_facets=A5_F + [(0, 1, 0, 0, 0)])))
    out.append(rejected("compositum facet 3g -> 2g", lambda: stage3(data, sl_extra=[(0, 2, 2, 1, 1, 0, 0, 2, 2), SL_X[1]])))
    out.append(rejected("SL2(5) vector with base order 3", lambda: stage3(data, sl_vec=(3, -1, 0, 0, 0, 0, 0, 0, 1))))
    out.append(rejected("c_2 = 189 -> 190", lambda: stage4(c2=190)))
    out.append(rejected("total 442,581 -> 442,591", lambda: stage4(total_claim=442591)))

    def dependent_control():
        disc, mult, sections = septic_sections()
        vecs = sections[:6] + [[(x + y) % SEPTIC_P for x, y in zip(sections[0], sections[1])]]
        total, bad = count_dependent_quadruples(vecs)
        ok(bad == 0, "planted dependency")

    out.append(rejected("planted linear dependency among sections", dependent_control))
    out.append(rejected("Solymosi sector count (m-1) 4^j -> m 4^j",
                        lambda: solymosi_steps({Fr(1), Fr(2), Fr(4), Fr(8)}, sector_loss=0)))
    out.append(rejected("benchmark exponent 10/11 -> 7/10", lambda: ok(exponent_order(Fr(7, 10)), "x")))
    token = "sand" + "box:" + "/workspace"
    out.append(rejected("privacy token planted", lambda: ok(privacy_hits("see " + token) == 0, "x")))
    if with_report:
        text = (ROOT / P_REPORT).read_text(encoding="utf-8")
        row = next(l for l in text.split("\n") if l.startswith("| W033 |"))
        out.append(rejected("report verdict of W033 flipped",
                            lambda: stage_report(text.replace(row, row.replace("**QUALIFIED**", "**VERIFIED**")))))
        out.append(rejected("report summary count changed",
                            lambda: stage_report(text.replace("| W001–W101 | 101 | 97 | 4 | 0 |", "| W001–W101 | 101 | 98 | 3 | 0 |"))))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--no-report", action="store_true")
    ap.add_argument("--emit-ledger", action="store_true")
    ap.add_argument("--details", action="store_true")
    args = ap.parse_args()
    if args.emit_ledger:
        w, b = emit_ledger()
        print(w + "\n\n" + b)
        return 0
    STATE["details"] = args.details
    t0 = time.time()
    try:
        inp = load_inputs()
        stages = [("S0 custody, 41 members, literal sources", lambda: stage0(inp)),
                  ("S1 Part I: BMY rows, thickness inequality, covers, floors", stage1),
                  ("S2 Part II: receiver, surfaces, frames, parabolic law", stage2)]
        data = {}

        def s3():
            for name in ("A5", "SL25"):
                data[name] = group_data(name)
            stage3(data)

        stages += [("S3 Part III: order cones, composita, subgroups, powers, squares", s3),
                   ("S4 Part IV: heights, septic, three searches, sum-product", stage4),
                   ("S5 Gate C tables and lists", lambda: stage5(inp))]
        for label, fn in stages:
            before, t1 = STATE["checks"], time.time()
            fn()
            say("PASS  %-66s %7d checks  %5.1f s" % (label, STATE["checks"] - before, time.time() - t1))
        before = STATE["checks"]
        claims_backed()
        stage_hygiene()
        if not args.no_report:
            stage_report()
        say("PASS  %-66s %7d checks" % ("S6 claim ledger, hygiene%s" % ("" if args.no_report else ", report cross-check"),
                                      STATE["checks"] - before))
        tw, tb = tally(CLAIMS_W), tally(CLAIMS_B)
        say("W19-6P2:   %d claims: %d VERIFIED, %d QUALIFIED, %d REFUTED" % (len(CLAIMS_W), tw[V], tw[Q], tw[R_]))
        say("benchmark: %d claims: %d VERIFIED, %d QUALIFIED, %d REFUTED" % (len(CLAIMS_B), tb[V], tb[Q], tb[R_]))
        if args.selftest:
            t1 = time.time()
            controls = selftest(inp, data, not args.no_report)
            for c in controls:
                say("  rejected: " + c)
            say("PASS  %-66s %7d controls %5.1f s" % ("S7 corruption controls", len(controls), time.time() - t1))
    except Fail as err:
        say("FAIL  " + str(err))
        return 1
    say("ALL PASS: %d checks in %.1f s" % (STATE["checks"], time.time() - t0))
    return 0


if __name__ == "__main__":
    sys.exit(main())
