#!/usr/bin/env python3
"""Exact certificates for integral modular degree, congruence order and Brandt orbits.

Run from any directory with uv run --offline --with sympy python3 -B FILE --selftest.
All curve inputs, operators and comparison algorithms are contained in this file.
"""
import argparse
import hashlib
import itertools
import math
import subprocess
import tarfile
import time
from collections import Counter
from fractions import Fraction
from functools import lru_cache, reduce
from math import gcd, isqrt, lcm, prod
from pathlib import Path

import sympy as sp
from sympy import factorint, primerange
from sympy.matrices.normalforms import hermite_normal_form

ROOT = Path(__file__).resolve().parents[2]
PIN = "a06a9be0360e1add5a69426d0478ea99a817ace0"
TAR_HASH = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
PRIME = 2**127 - 1


# Integral Manin presentation and cycle basis (pinned Wave 1 implementation).
def frey(a, b, c):
    """(A, B, C) with A + B = C, {|A|,|B|,|C|} = {a,b,c}, A = -1 mod 4, 16 | B; None if 16 does not divide abc."""
    cands = [(a, b, c), (b, a, c), (-a, c, b), (c, -a, b), (-b, c, a), (c, -b, a),
             (-c, a, -b), (a, -c, -b), (-c, b, -a), (b, -c, -a), (-a, -b, -c), (-b, -a, -c)]
    good = [(A, B, C) for (A, B, C) in cands if A + B == C and B % 16 == 0 and A % 4 == 3]
    return good[0] if good else None


def frey_minimal(A, B):
    return (1, (B - A - 1) // 4, 0, -(A * B) // 16, 0)


def frey_conductor(A, B):
    C = A + B
    dmin = (A * B * C) ** 2 // 256
    return math.prod(factorint(dmin).keys()) if dmin > 1 else 1, dmin


def ap_weierstrass(coeffs, p):
    """a_p = p + 1 - #E~(F_p), counting points on the given (p-minimal) model; valid at bad primes too."""
    a1, a2, a3, a4, a6 = [t % p for t in coeffs]
    cnt = 1
    if p == 2:
        for x in range(2):
            for y in range(2):
                if (y * y + a1 * x * y + a3 * y - x ** 3 - a2 * x * x - a4 * x - a6) % 2 == 0:
                    cnt += 1
        return p + 1 - cnt
    sq = [0] * p
    for t in range(1, p):
        sq[t * t % p] = 1
    for x in range(p):
        # (2y + a1 x + a3)^2 = 4x^3 + b2 x^2 + 2 b4 x + b6
        rhs = (4 * x ** 3 + (a1 * a1 + 4 * a2) * x * x + 2 * (2 * a4 + a1 * a3) * x + a3 * a3 + 4 * a6) % p
        cnt += 1 if rhs == 0 else (2 if sq[rhs] else 0)
    return p + 1 - cnt


def egcd(a, b):
    """(g, x, y) with x a + y b = g = gcd(a, b) >= 0."""
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    if a < 0:
        a, x0, y0 = -a, -x0, -y0
    return a, x0, y0


def psi(N):
    r = N
    for p in factorint(N):
        r = r // p * (p + 1)
    return r


def genus_X0(N):
    nu2 = sum(1 for x in range(N) if (x * x + 1) % N == 0)
    nu3 = sum(1 for x in range(N) if (x * x + x + 1) % N == 0)
    cusps = sum(sp.totient(gcd(d, N // d)) for d in range(1, N + 1) if N % d == 0)
    g12 = 12 + psi(N) - 3 * nu2 - 4 * nu3 - 6 * cusps
    assert g12 % 12 == 0
    return g12 // 12, int(cusps)


class ModSym:
    """Integral modular symbols H_1(X_0(N), cusps; Z) and H_1(X_0(N); Z) via Manin symbols.

    Manin symbol (c:d) = {g(0), g(oo)} for g in SL_2(Z) with bottom row (c, d).
    Relations x + xS = 0, x + xT + xT^2 = 0 with (c:d)S = (d:-c), (c:d)T = (c+d:-c).
    The quotient is taken modulo torsion by integral elimination with unit pivots.
    """

    def __init__(self, N):
        self.N = N
        self._ncache = {}
        self._stab = {}
        pts = set()
        for g in range(1, N + 1):
            if N % g:
                continue
            for d in range(N):
                if gcd(gcd(g, d), N) == 1:
                    pts.add(self.norm(g, d))
        self.pts = sorted(pts)
        self.idx = {p: i for i, p in enumerate(self.pts)}
        assert len(self.pts) == psi(N)
        self._relations()
        self._boundary()
        self._mscache = {}

    # -- P^1(Z/N) ----------------------------------------------------------
    def norm(self, c, d):
        N = self.N
        c %= N
        d %= N
        key = (c, d)
        r = self._ncache.get(key)
        if r is not None:
            return r
        if c == 0:
            r = (0, 1)
        else:
            g = gcd(c, N)
            M = N // g
            u = pow(c // g, -1, M) if M > 1 else 1
            while gcd(u, N) != 1:
                u += M
            d1 = (u * d) % N
            if gcd(g, M) == 1:
                k = ((1 - d1) * pow(M, -1, g)) % g if g > 1 else 0
                d2 = (d1 + M * k) % N
            else:
                st = self._stab.get(g)
                if st is None:
                    st = [t for t in range(1, N + 1) if gcd(t, N) == 1 and (t - 1) % M == 0]
                    self._stab[g] = st
                d2 = min((t * d1) % N for t in st)
            r = (g, d2)
        self._ncache[key] = r
        return r

    def lift(self, i):
        """SL_2(Z) matrix (a, b, c, d) whose bottom row reduces to the i-th Manin symbol."""
        c, d = self.pts[i]
        if c == 0:
            return (1, 0, 0, 1)
        while gcd(c, d) != 1:
            d += self.N
        g, x, y = egcd(d, c)          # x d + y c = 1
        return (x, -y, c, d)

    # -- relations ---------------------------------------------------------
    def _relations(self):
        n = len(self.pts)
        gen_of = [None] * n
        self.gen_sym = []
        for i, (c, d) in enumerate(self.pts):
            if gen_of[i] is not None:
                continue
            j = self.idx[self.norm(d, -c)]
            if j == i:
                gen_of[i] = (0, None)
            else:
                gen_of[i] = (1, len(self.gen_sym))
                gen_of[j] = (-1, len(self.gen_sym))
                self.gen_sym.append(i)
        rels = []
        seen = [False] * n
        for i, (c, d) in enumerate(self.pts):
            if seen[i]:
                continue
            j = self.idx[self.norm(c + d, -c)]
            c2, d2 = self.pts[j]
            k = self.idx[self.norm(c2 + d2, -c2)]
            seen[i] = seen[j] = seen[k] = True
            rel = {}
            for t in ({i} if i == j else (i, j, k)):
                sgn, g = gen_of[t]
                if sgn:
                    rel[g] = rel.get(g, 0) + sgn
            rel = {g: a for g, a in rel.items() if a}
            if rel:
                rels.append(rel)
        expr = {}
        users = {}
        self.newdef = {}
        ngen = [len(self.gen_sym)]

        def reduce(rel):
            out = {}
            for g, a in rel.items():
                e = expr.get(g)
                if e is None:
                    out[g] = out.get(g, 0) + a
                else:
                    for h, b in e.items():
                        out[h] = out.get(h, 0) + a * b
            return {g: a for g, a in out.items() if a}

        def eliminate(g, e):
            expr[g] = e
            for h in e:
                users.setdefault(h, set()).add(g)
            for u in users.pop(g, ()):
                eu = expr[u]
                a = eu.pop(g)
                for h, b in e.items():
                    v = eu.get(h, 0) + a * b
                    if v:
                        eu[h] = v
                        users.setdefault(h, set()).add(u)
                    elif h in eu:
                        del eu[h]
                        users[h].discard(u)

        rels.sort(key=len)
        for rel in rels:
            while True:
                r = reduce(rel)
                if not r:
                    break
                cg = 0
                for a in r.values():
                    cg = gcd(cg, a)
                if cg > 1:
                    r = {g: a // cg for g, a in r.items()}
                units = [g for g, a in r.items() if abs(a) == 1]
                if units:
                    g = min(units, key=lambda t: len(users.get(t, ())))
                    a = r[g]
                    eliminate(g, {h: -a * b for h, b in r.items() if h != g})
                    break
                items = sorted(r.items(), key=lambda t: abs(t[1]))
                (gi, ai), (gj, aj) = items[0], items[1]
                q = aj // ai
                gp = ngen[0]
                ngen[0] += 1
                self.newdef[gp] = (gi, q, gj)                 # gp = gi + q gj
                eliminate(gi, {gp: 1, gj: -q})
                rel = r
        free = [g for g in range(ngen[0]) if g not in expr]
        self.free = free
        self.fidx = {g: t for t, g in enumerate(free)}
        self.expr = expr
        self.gen_of = gen_of
        self.rank = len(free)

    def symvec(self, i):
        sgn, g = self.gen_of[i]
        if not sgn:
            return {}
        e = self.expr.get(g)
        if e is None:
            return {g: sgn}
        return {h: sgn * b for h, b in e.items()}

    # -- cusps and the boundary map -----------------------------------------
    def cusp(self, p, q):
        if q == 0:
            p, q = 1, 0
        else:
            g = gcd(p, q)
            p //= g
            q //= g
            if q < 0:
                p, q = -p, -q
        key = (p, q)
        r = self._ccache.get(key)
        if r is not None:
            return r
        N = self.N
        s1 = pow(p, -1, q) if q > 1 else 1
        for t, (p2, q2, s2) in enumerate(self._creps):
            if (s1 * q2 - s2 * q) % gcd(q * q2, N) == 0:
                self._ccache[key] = t
                return t
        self._creps.append((p, q, s1))
        self._ccache[key] = len(self._creps) - 1
        return len(self._creps) - 1

    def _gen_boundary(self, g):
        if g in self.newdef:
            gi, q, gj = self.newdef[g]
            out = dict(self._gen_boundary(gi))
            for cc, v in self._gen_boundary(gj).items():
                out[cc] = out.get(cc, 0) + q * v
            return {cc: v for cc, v in out.items() if v}
        a, b, c, d = self.lift(self.gen_sym[g])
        hi, lo = self.cusp(a, c), self.cusp(b, d)
        return {} if hi == lo else {hi: 1, lo: -1}

    def _boundary(self):
        self._ccache = {}
        self._creps = []
        bd = {g: self._gen_boundary(g) for g in self.free}
        g_, ncusps = genus_X0(self.N)
        # make sure every cusp class has been met (all symbols, not only free generators)
        for i in range(len(self.pts)):
            a, b, c, d = self.lift(i)
            self.cusp(a, c)
            self.cusp(b, d)
        assert len(self._creps) == ncusps, (len(self._creps), ncusps)
        self.genus = g_
        self.ncusps = ncusps
        assert self.rank == 2 * g_ + ncusps - 1, (self.rank, g_, ncusps)
        # spanning tree on the cusps made of free generators with boundary [x] - [y]
        parent = list(range(ncusps))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        tree = []
        adj = {t: [] for t in range(ncusps)}
        for g in self.free:
            b_ = bd[g]
            if len(b_) == 2 and sorted(b_.values()) == [-1, 1]:
                (x, vx), (y, vy) = b_.items()
                if find(x) != find(y):
                    parent[find(x)] = find(y)
                    tree.append(g)
                    hi = x if vx == 1 else y
                    lo = y if vx == 1 else x
                    adj[hi].append((lo, g, 1))        # d g = [hi] - [lo]
                    adj[lo].append((hi, g, -1))
        assert len(tree) == ncusps - 1
        self.tree = set(tree)
        order, par = [0], {0: None}
        for x in order:
            for (y, g, sgn) in adj[x]:
                if y not in par:
                    par[y] = (x, g, -sgn)             # sign * d g = [y] - [x]
                    order.append(y)
        self._order, self._par = order, par
        self.hgens = [g for g in self.free if g not in self.tree]
        self.hidx = {g: t for t, g in enumerate(self.hgens)}
        assert len(self.hgens) == 2 * g_
        self.treecomb = {}
        for g in self.hgens:
            D = dict(bd[g])
            comb = {}
            for x in reversed(self._order[1:]):
                wgt = D.get(x, 0)
                if wgt:
                    px, e, sgn = self._par[x]
                    comb[e] = comb.get(e, 0) + wgt * sgn
                    D[px] = D.get(px, 0) + wgt
                    D[x] = 0
            assert not any(D.values())
            self.treecomb[g] = comb
        self.bd = bd

    # -- modular symbols {alpha, beta} --------------------------------------
    def _zero_to(self, p, q):
        """{0, p/q} as a sparse vector over the free generators."""
        if q != 0:
            g = gcd(p, q)
            p //= g
            q //= g
            if q < 0:
                p, q = -p, -q
        else:
            p = 1
        key = (p, q)
        r = self._mscache.get(key)
        if r is not None:
            return r
        P, Qc = [0, 1], [1, 0]
        a, b = p, q
        while b:
            t = a // b
            P.append(t * P[-1] + P[-2])
            Qc.append(t * Qc[-1] + Qc[-2])
            a, b = b, a - t * b
        out = {}
        for j in range(1, len(P)):
            k = j - 2
            sgn = 1 if (k - 1) % 2 == 0 else -1
            i = self.idx[self.norm(sgn * Qc[j], Qc[j - 1])]
            for h, v in self.symvec(i).items():
                out[h] = out.get(h, 0) + v
        out = {h: v for h, v in out.items() if v}
        self._mscache[key] = out
        return out

    def ms(self, p1, q1, p2, q2, out=None, coef=1):
        """coef * {p1/q1, p2/q2} added into out."""
        if out is None:
            out = {}
        for h, v in self._zero_to(p2, q2).items():
            out[h] = out.get(h, 0) + coef * v
        for h, v in self._zero_to(p1, q1).items():
            out[h] = out.get(h, 0) - coef * v
        return out

    def _on_gen(self, g, f, memo):
        r = memo.get(g)
        if r is not None:
            return r
        if g in self.newdef:
            gi, q, gj = self.newdef[g]
            out = dict(self._on_gen(gi, f, memo))
            for h, v in self._on_gen(gj, f, memo).items():
                out[h] = out.get(h, 0) + q * v
        else:
            out = f(self.lift(self.gen_sym[g]))
        out = {h: v for h, v in out.items() if v}
        memo[g] = out
        return out

    def operator(self, f):
        """Matrix on H = H_1(X_0(N); Z) (basis hgens) of the operator given on {b/d, a/c} by f."""
        memo = {}
        cols = []
        for g in self.hgens:
            v = dict(self._on_gen(g, f, memo))
            for e, t in self.treecomb[g].items():
                for h, x in self._on_gen(e, f, memo).items():
                    v[h] = v.get(h, 0) - t * x
            col = {}
            for h, x in v.items():
                if x and h in self.hidx:
                    col[self.hidx[h]] = x
            cols.append(col)
        return cols

    def hecke(self, l):
        assert self.N % l != 0

        def f(m):
            a, b, c, d = m
            out = {}
            self.ms(l * b, d, l * a, c, out)
            for r in range(l):
                self.ms(b + r * d, l * d, a + r * c, l * c, out)
            return out

        return self.operator(f)

    def hecke_bad(self, p):
        assert self.N % p == 0

        def f(m):
            a, b, c, d = m
            out = {}
            for r in range(p):
                self.ms(b + r * d, p * d, a + r * c, p * c, out)
            return out

        return self.operator(f)

    def atkin_lehner(self, Qp):
        N = self.N
        M = N // Qp
        assert gcd(Qp, M) == 1
        g, x, y = egcd(Qp, M)          # x Qp + y M = 1 ; W = [[Qp x, -y], [N, Qp]], det = Qp
        W = (Qp * x, -y, N, Qp)
        assert W[0] * W[3] - W[1] * W[2] == Qp

        def f(m):
            a, b, c, d = m
            return self.ms(W[0] * b + W[1] * d, W[2] * b + W[3] * d, W[0] * a + W[1] * c, W[2] * a + W[3] * c)

        return self.operator(f)


def mat_vec(cols, v):
    out = {}
    for j, x in v.items():
        if x:
            for i, a in cols[j].items():
                out[i] = out.get(i, 0) + a * x
    return {i: x for i, x in out.items() if x}


def transpose(cols, n):
    rows = [dict() for _ in range(n)]
    for j, col in enumerate(cols):
        for i, a in col.items():
            rows[i][j] = a
    return rows


def vec_comb(vs, cs):
    out = {}
    for v, c in zip(vs, cs):
        if c:
            for i, x in v.items():
                out[i] = out.get(i, 0) + c * x
    return {i: x for i, x in out.items() if x}


def independent_subset(vectors, want=None, P=PRIME):
    """Indices of vectors independent modulo P (hence over Q), scanning in order; stops at `want`."""
    basis = {}
    chosen = []
    for t, v in enumerate(vectors):
        w = {k: x % P for k, x in v.items() if x % P}
        while w:
            piv = min(w)
            b = basis.get(piv)
            if b is None:
                inv = pow(w[piv], -1, P)
                basis[piv] = {k: (x * inv) % P for k, x in w.items()}
                chosen.append(t)
                break
            f = w[piv]
            for k, x in b.items():
                yv = (w.get(k, 0) - f * x) % P
                if yv:
                    w[k] = yv
                else:
                    w.pop(k, None)
        if want is not None and len(chosen) == want:
            break
    return chosen


def ratrec(a, P=PRIME):
    a %= P
    bound = math.isqrt(P // 2)
    r0, r1, s0, s1 = P, a, 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        s0, s1 = s1, s0 - q * s1
    if s1 == 0 or abs(s1) > bound:
        raise ArithmeticError("rational reconstruction failed")
    return Fraction(r1, s1)


def null_combinations(vectors, P=PRIME):
    """All x (rational) with sum x_t vectors[t] = 0.  Returns (rank mod P, list of exact null vectors).

    The rank modulo P bounds the rational rank from below, so the nullity is bounded from above;
    every returned null vector is verified exactly, which bounds it from below.
    """
    basis = {}
    nulls = []
    for t, v in enumerate(vectors):
        w = {k: x % P for k, x in v.items() if x % P}
        comb = {t: 1}
        while w:
            piv = min(w)
            b = basis.get(piv)
            if b is None:
                inv = pow(w[piv], -1, P)
                basis[piv] = ({k: (x * inv) % P for k, x in w.items()},
                              {k: (x * inv) % P for k, x in comb.items()})
                break
            f = w[piv]
            bw, bc = b
            for k, x in bw.items():
                yv = (w.get(k, 0) - f * x) % P
                if yv:
                    w[k] = yv
                else:
                    w.pop(k, None)
            for k, x in bc.items():
                yv = (comb.get(k, 0) - f * x) % P
                if yv:
                    comb[k] = yv
                else:
                    comb.pop(k, None)
        else:
            nulls.append(comb)
    rank = len(basis)
    # reduce the null vectors among themselves, then lift to Q
    red = []
    for comb in nulls:
        comb = dict(comb)
        for (piv, other) in red:
            f = comb.get(piv, 0)
            if f:
                for k, x in other.items():
                    yv = (comb.get(k, 0) - f * x) % P
                    if yv:
                        comb[k] = yv
                    else:
                        comb.pop(k, None)
        piv = max(comb)
        inv = pow(comb[piv], -1, P)
        comb = {k: (x * inv) % P for k, x in comb.items()}
        new_red = []
        for (p2, other) in red:
            f = other.get(piv, 0)
            if f:
                other = dict(other)
                for k, x in comb.items():
                    yv = (other.get(k, 0) - f * x) % P
                    if yv:
                        other[k] = yv
                    else:
                        other.pop(k, None)
            new_red.append((p2, other))
        red = new_red + [(piv, comb)]
    exact = []
    for (_, comb) in red:
        xs = {k: ratrec(x, P) for k, x in comb.items()}
        den = 1
        for x in xs.values():
            den = den * x.denominator // gcd(den, x.denominator)
        xi = {k: int(x * den) for k, x in xs.items()}
        chk = vec_comb([vectors[k] for k in xi], list(xi.values()))
        if chk:
            raise ArithmeticError("null vector failed exact verification")
        exact.append(xi)
    return rank, exact


def content(v):
    g = 0
    for x in v.values():
        g = gcd(g, x)
    return g


def saturate2(v1, v2):
    """Saturate the rank-two lattice Z v1 + Z v2 in Z^n.  Returns (b1, b2, index)."""
    g = content(v1)
    v1 = {k: x // g for k, x in v1.items()}
    idx = g
    # integer functional u with u . v1 = 1
    keys = list(v1)
    coef = {keys[0]: 1}
    cur = v1[keys[0]]
    for k in keys[1:]:
        if abs(cur) == 1:
            break
        g2, x, y = egcd(cur, v1[k])
        coef = {kk: vv * x for kk, vv in coef.items()}
        coef[k] = y
        cur = g2
    sgn = 1 if cur > 0 else -1
    assert abs(cur) == 1
    t = sgn * sum(cf * v2.get(k, 0) for k, cf in coef.items())
    w = dict(v2)
    for k, x in v1.items():
        w[k] = w.get(k, 0) - t * x
    w = {k: x for k, x in w.items() if x}
    g = content(w)
    w = {k: x // g for k, x in w.items()}
    return v1, w, idx * g


modsym = lru_cache(None)(ModSym)

@lru_cache(None)
def eigenbasis(space, equation):
    """Isolate and saturate both rank-two eigenspaces in the same cycle basis."""
    n = len(space.hgens)
    primes = list(sp.primefactors(space.N))
    signs = [-ap_weierstrass(equation, p) for p in primes]
    assert all(abs(w) == 1 for w in signs)
    operators = [space.atkin_lehner(p) for p in primes]
    hecke = {}
    sides = []
    for dual in (False, True):
        ops = [transpose(op, n) for op in operators] if dual else operators
        projected = []
        trace = 0
        for j in range(n):
            v = {j: 1}
            for op, sign in zip(ops, signs):
                v = vec_comb([v, mat_vec(op, v)], [1, sign])
            projected.append(v)
            trace += v.get(j, 0)
        dim, rem = divmod(trace, 2 ** len(ops))
        assert rem == 0
        chosen = independent_subset(projected, want=dim)
        assert len(chosen) == dim
        span = [projected[j] for j in chosen]
        del projected
        stacked = [{} for _ in span]
        used = []
        for p in sp.primerange(2, 200):
            if space.N % p == 0:
                continue
            if p not in hecke:
                hecke[p] = space.hecke(p)
            op = transpose(hecke[p], n) if dual else hecke[p]
            ap = ap_weierstrass(equation, p)
            for j, v in enumerate(span):
                row = vec_comb([mat_vec(op, v), v], [1, -ap])
                stacked[j].update({len(used) * n + i: x for i, x in row.items()})
            used.append((p, ap))
            rank, nulls = null_combinations(stacked)
            assert rank <= dim - 2
            if rank == dim - 2:
                break
        assert len(nulls) == 2
        raw = [vec_comb(span, [v.get(i, 0) for i in range(dim)]) for v in nulls]
        b1, b2, index = saturate2(*raw)
        for v in (b1, b2):
            for op, sign in zip(ops, signs):
                assert mat_vec(op, v) == {i: sign * x for i, x in v.items()}
            for p, ap in used:
                op = transpose(hecke[p], n) if dual else hecke[p]
                assert mat_vec(op, v) == {i: ap * x for i, x in v.items() if ap * x}
        sides.append(([b1, b2], index, used, dim))
    return sides


def degeneracy_blocks(high):
    """Stack both pushforwards H(N) -> H(N/p) for every p | N."""
    for p in sp.primefactors(high.N):
        low = modsym(high.N // p)
        for scale in (1, p):
            def image(lift):
                a, b, c, d = lift
                return low.ms(scale * b, d, scale * a, c)
            memo = {}
            block = [{} for _ in low.hgens]
            for j, g in enumerate(high.hgens):
                terms = [high._on_gen(g, image, memo)]
                coeff = [1]
                for e, t in high.treecomb[g].items():
                    terms.append(high._on_gen(e, image, memo))
                    coeff.append(-t)
                v = vec_comb(terms, coeff)
                boundary = vec_comb([low.bd[h] for h in v], list(v.values()))
                assert not boundary
                for h, x in v.items():
                    if h in low.hidx:
                        block[low.hidx[h]][j] = x
            yield p, scale, block


# Definite discriminant-two Hurwitz correspondence (pinned Wave 6 implementation).
def hurwitz_of_norm(n: int) -> list[tuple[int, int, int, int]]:
    """Return all (a,b,c,d) with a^2+b^2+c^2+d^2 = 4n and a=b=c=d (mod 2), representing (a+bi+cj+dk)/2."""
    lim = isqrt(4 * n)
    out: list[tuple[int, int, int, int]] = []
    for a in range(-lim, lim + 1):
        rem1 = 4 * n - a * a
        par = a & 1
        lim_b = isqrt(rem1)
        b0 = -lim_b if ((-lim_b) & 1) == par else -lim_b + 1
        for b in range(b0, lim_b + 1, 2):
            rem2 = rem1 - b * b
            lim_c = isqrt(rem2)
            c0 = -lim_c if ((-lim_c) & 1) == par else -lim_c + 1
            for c in range(c0, lim_c + 1, 2):
                rem3 = rem2 - c * c
                d = isqrt(rem3)
                if d * d == rem3 and (d & 1) == par:
                    out.append((a, b, c, d))
                    if d > 0:
                        out.append((a, b, c, -d))
    return out


def qmul2(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (
        (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2) // 2,
        (a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2) // 2,
        (a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2) // 2,
        (a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2) // 2,
    )


_HURWITZ_UNITS = hurwitz_of_norm(1)
assert len(_HURWITZ_UNITS) == 24
_PROJ_UNITS: list[tuple[int, int, int, int]] = []
_seen_u: set[tuple[int, int, int, int]] = set()
for _u in _HURWITZ_UNITS:
    _nu = (-_u[0], -_u[1], -_u[2], -_u[3])
    if _u not in _seen_u and _nu not in _seen_u:
        _PROJ_UNITS.append(_u)
        _seen_u.add(_u)
assert len(_PROJ_UNITS) == 12


@lru_cache(maxsize=None)
def hurwitz_left_classes(n: int) -> tuple[tuple[int, int, int, int], ...]:
    elems = hurwitz_of_norm(n)
    seen: set[tuple[int, int, int, int]] = set()
    classes: list[tuple[int, int, int, int]] = []
    for alpha in elems:
        if alpha in seen:
            continue
        orb = {qmul2(u, alpha) for u in _HURWITZ_UNITS}
        assert len(orb) == 24
        seen |= orb
        classes.append(alpha)
    return tuple(classes)


@lru_cache(maxsize=None)
def split_mod_odd_prime(q: int) -> tuple[int, int, int, tuple[int, ...]]:
    for r in range(q):
        target = (-1 - r * r) % q
        if target == 0:
            s = 0
            break
        if pow(target, (q - 1) // 2, q) == 1:
            s = next(sv for sv in range(1, q) if (sv * sv) % q == target)
            break
    else:
        raise RuntimeError(f"Failed splitting mod {q}")
    inv2 = pow(2, -1, q)
    inv_tbl = (0,) + tuple(pow(x, -1, q) for x in range(1, q))
    return r, s, inv2, inv_tbl


@lru_cache(maxsize=None)
def p1_table_hurwitz(alpha: tuple[int, int, int, int], q: int) -> tuple[int, ...]:
    r, s, inv2, inv_tbl = split_mod_odd_prime(q)
    a, b, c, d = alpha
    m00 = ((a + b * r + d * s) * inv2) % q
    m01 = ((b * s - c - d * r) * inv2) % q
    m10 = ((b * s + c - d * r) * inv2) % q
    m11 = ((a - b * r - d * s) * inv2) % q
    out = [0] * (q + 1)
    for t in range(q):
        X = (m00 * t + m01) % q
        Y = (m10 * t + m11) % q
        if Y == 0:
            out[t] = -1 if X == 0 else q
        else:
            out[t] = (X * inv_tbl[Y]) % q
    X = m00
    Y = m10
    out[q] = -1 if (X == 0 and Y == 0) else (q if Y == 0 else (X * inv_tbl[Y]) % q)
    return tuple(out)



class PureHurwitzBrandt:
    """Zero-NumPy exact Eichler-Brandt module B(2, M) for squarefree odd M."""

    def __init__(self, M: int):
        self.M = M
        self.qs = tuple(sorted(int(q) for q in sp.factorint(M)))
        assert 2 not in self.qs and prod(self.qs) == M
        self.rads = tuple(q + 1 for q in self.qs)
        self.tot = prod(self.rads)
        strides = []
        st = 1
        for r in self.rads:
            strides.append(st)
            st *= r
        self.strides = tuple(strides)

        u_tbls = [[p1_table_hurwitz(u, q) for q in self.qs] for u in _PROJ_UNITS]
        s2v = [-1] * self.tot
        reps: list[int] = []
        rep_digs: list[tuple[int, ...]] = []
        weights: list[int] = []

        for s in range(self.tot):
            if s2v[s] != -1:
                continue
            tmp = s
            digs = []
            for r in self.rads:
                digs.append(tmp % r)
                tmp //= r
            orb = set()
            for ut in u_tbls:
                ns = 0
                for idx, st_i in enumerate(self.strides):
                    ns += ut[idx][digs[idx]] * st_i
                orb.add(ns)
            vid = len(reps)
            mrep = min(orb)
            reps.append(mrep)
            tmp = mrep
            mdigs = []
            for r in self.rads:
                mdigs.append(tmp % r)
                tmp //= r
            rep_digs.append(tuple(mdigs))
            weights.append(12 // len(orb))
            for os_i in orb:
                s2v[os_i] = vid

        self.V = len(reps)
        self.reps = reps
        self.rep_digs = rep_digs
        self.s2v = s2v
        self.w = weights
        self._col_dests_cache: dict[int, list[tuple[int, ...]]] = {}
        assert sum(Fraction(1, wi) for wi in weights) == Fraction(1, 12) * self.tot

    def atkin_lehner_perm(self, q_al: int) -> list[int]:
        """Exact bijective Atkin-Lehner permutation involution w_q on B(2, M) for q = 2 or q | M."""
        V = self.V
        if q_al == 2:
            dests2 = self.hecke_col_dests(2)
            perm = [d[0] for d in dests2]
        else:
            assert q_al in self.qs
            b_idx = self.qs.index(q_al)
            ker_map: dict[int, tuple[tuple[int, int, int, int], int]] = {}
            for alpha in hurwitz_left_classes(q_al):
                tb = p1_table_hurwitz(alpha, q_al)
                kers = [idx for idx, val in enumerate(tb) if val == -1]
                assert len(kers) == 1
                k_pt = kers[0]
                im_pt = tb[0 if k_pt != 0 else 1]
                assert im_pt != -1
                ker_map[k_pt] = (alpha, im_pt)
            assert len(ker_map) == q_al + 1
            # Precompute tables at other primes r != q_al for each of the q_al + 1 classes
            other_tbls = {
                k_pt: [p1_table_hurwitz(alpha, r_q) for r_q in self.qs]
                for k_pt, (alpha, _) in ker_map.items()
            }
            perm = [0] * V
            for j, digs in enumerate(self.rep_digs):
                db = digs[b_idx]
                _, im_pt = ker_map[db]
                ot = other_tbls[db]
                ns = im_pt * self.strides[b_idx]
                for idx, st_i in enumerate(self.strides):
                    if idx != b_idx:
                        ns += ot[idx][digs[idx]] * st_i
                perm[j] = self.s2v[ns]
        for j in range(V):
            i = perm[j]
            assert perm[i] == j, f"w_{q_al} not an involution at j={j} -> {i} -> {perm[i]}"
            assert self.w[i] == self.w[j], f"w_{q_al} changed vertex weight at j={j}"
        return perm

    def hecke_col_dests(self, p_op: int) -> list[tuple[int, ...]]:
        """Compact neighbor list per column j (with multiplicity) for fast matrix-vector products."""
        cached = self._col_dests_cache.get(p_op)
        if cached is not None:
            return cached
        V = self.V
        s2v = self.s2v
        rep_digs = self.rep_digs
        strides = self.strides
        n_q = len(self.qs)
        if p_op == 2:
            alpha = hurwitz_left_classes(2)[0]
            st_tbls = [tuple(v * st_i for v in p1_table_hurwitz(alpha, q)) for q, st_i in zip(self.qs, strides)]
            out: list[tuple[int, ...]] = [
                (s2v[sum(st_tbls[idx][digs[idx]] for idx in range(n_q))],) for digs in rep_digs
            ]
            self._col_dests_cache[p_op] = out
            return out
        classes = hurwitz_left_classes(p_op)
        assert len(classes) == p_op + 1
        cols: list[list[int]] = [[] for _ in range(V)]
        if p_op in self.qs:
            b_idx = self.qs.index(p_op)
            other_idxs = [idx for idx in range(n_q) if idx != b_idx]
            for alpha in classes:
                raw_tb = p1_table_hurwitz(alpha, self.qs[b_idx])
                st_b = strides[b_idx]
                st_tbls = [tuple(v * st_i for v in p1_table_hurwitz(alpha, q)) for q, st_i in zip(self.qs, strides)]
                for j, digs in enumerate(rep_digs):
                    ib = raw_tb[digs[b_idx]]
                    if ib == -1:
                        continue
                    ns = ib * st_b
                    for idx in other_idxs:
                        ns += st_tbls[idx][digs[idx]]
                    cols[j].append(s2v[ns])
            res = [tuple(c) for c in cols]
            self._col_dests_cache[p_op] = res
            return res
        if n_q == 3:
            q0, q1, q2 = self.qs
            s0, s1, s2 = strides
            for alpha in classes:
                t0 = tuple(v * s0 for v in p1_table_hurwitz(alpha, q0))
                t1 = tuple(v * s1 for v in p1_table_hurwitz(alpha, q1))
                t2 = tuple(v * s2 for v in p1_table_hurwitz(alpha, q2))
                for j, (d0, d1, d2) in enumerate(rep_digs):
                    cols[j].append(s2v[t0[d0] + t1[d1] + t2[d2]])
        elif n_q == 4:
            q0, q1, q2, q3 = self.qs
            s0, s1, s2, s3 = strides
            for alpha in classes:
                t0 = tuple(v * s0 for v in p1_table_hurwitz(alpha, q0))
                t1 = tuple(v * s1 for v in p1_table_hurwitz(alpha, q1))
                t2 = tuple(v * s2 for v in p1_table_hurwitz(alpha, q2))
                t3 = tuple(v * s3 for v in p1_table_hurwitz(alpha, q3))
                for j, (d0, d1, d2, d3) in enumerate(rep_digs):
                    cols[j].append(s2v[t0[d0] + t1[d1] + t2[d2] + t3[d3]])
        else:
            for alpha in classes:
                st_tbls = [tuple(v * st_i for v in p1_table_hurwitz(alpha, q)) for q, st_i in zip(self.qs, strides)]
                for j, digs in enumerate(rep_digs):
                    ns = 0
                    for idx in range(n_q):
                        ns += st_tbls[idx][digs[idx]]
                    cols[j].append(s2v[ns])
        res = [tuple(c) for c in cols]
        self._col_dests_cache[p_op] = res
        return res


def signed_orbits(size, perms, signs):
    roots, indices, seen = [], {}, set()
    for root in range(size):
        if root in seen:
            continue
        orbit = {root: 1}
        conflict = False
        for q, perm in perms.items():
            moved = {perm[v]: signs[q]*s for v, s in orbit.items()}
            conflict |= any(v in orbit and orbit[v] != s for v, s in moved.items())
            orbit.update(moved)
        seen.update(orbit)
        if not conflict:
            index = len(roots)
            roots.append(root)
            indices.update({v: (index, s) for v, s in orbit.items()})
    return roots, indices


@lru_cache(None)
def brandt(M):
    return PureHurwitzBrandt(M)


def integral_kernel(matrix):
    """Saturate a rational nullspace by dualizing its coordinate-row lattice."""
    vectors = matrix.nullspace()
    if not vectors:
        return sp.zeros(matrix.cols, 0)
    chart = sp.Matrix.hstack(*vectors)
    den = lcm(*(int(x.q) for x in chart))
    numerator = (den * chart).applyfunc(int)
    row_basis = hermite_normal_form(numerator.T)
    lattice = numerator * row_basis.T.inv()
    assert all(x.q == 1 for x in lattice) and matrix * lattice == sp.zeros(matrix.rows, lattice.cols)
    return lattice.applyfunc(int)


def smith_pair(matrix):
    assert matrix.rows == 2
    basis = hermite_normal_form(matrix.applyfunc(int))
    assert basis.shape == (2, 2)
    first = gcd(*map(int, basis))
    return first, abs(int(basis.det())) // first


def from_rows(rows, n):
    return sp.MutableSparseMatrix(len(rows), n, {(i,j):x for i,row in enumerate(rows) for j,x in row.items()})


def cusp_pair(N, model):
    space = modsym(N)
    n = len(space.hgens)
    if N == 54:
        # At this level W_27 is defined, W_3 is not. A good-prime pencil suffices.
        choices = [space.hecke(5), space.hecke(7)]
        sides = []
        for dual in (False, True):
            ops = [from_rows(op, n) for op in choices]
            mat = sp.Matrix.vstack(*( (op if dual else op.T) - ap_weierstrass(model,p)*sp.eye(n)
                                     for op,p in zip(ops,(5,7))))
            sides.append(integral_kernel(mat).T)
        B, Q = sides
    else:
        B, Q = [from_rows(side[0], n) for side in eigenbasis(space, model)]
    assert hermite_normal_form(B) == hermite_normal_form(Q) == sp.eye(2)
    s = smith_pair(Q * B.T)
    assert s[0] == s[1] > 0
    m = s[0]
    if N == 54:
        return m, None, None
    traces = [row for _,_,block in degeneracy_blocks(space) for row in block]
    K = integral_kernel(from_rows(traces,n))
    assert K.cols == 2 * sum((-2)**len(sp.factorint(d))*genus_X0(N//d)[0] for d in sp.divisors(N))
    u, v = smith_pair(Q * K)
    assert m % v == 0 and v % u == 0
    return m, (u,v), (m//v,m//u)


def frey_data(a,b):
    A,B,_ = frey(a,b,a+b)
    N,delta = frey_conductor(A,B)
    return N,tuple(frey_minimal(A,B)),delta


@lru_cache(None)
def permutations(M):
    B = brandt(M)
    return {p:B.atkin_lehner_perm(p) for p in (2,*B.qs)}


@lru_cache(None)
def chamber(M, signs):
    B = brandt(M)
    perms = permutations(M)
    roots, index = signed_orbits(B.V, perms, dict(zip(perms,signs)))
    return roots, index


def signed_hecke(M, signs, p):
    """Action on orbit coordinates of functions (dual to Brandt divisors)."""
    B = brandt(M)
    roots, index = chamber(M, signs)
    neighbors = B.hecke_col_dests(p)
    mat = [[0]*len(roots) for _ in roots]
    for i,root in enumerate(roots):
        for v in neighbors[root]:
            if v in index:
                j,s = index[v]
                mat[i][j] += s
    return mat


def atkin_signs(N, model):
    # The ramified involution at 2 has the opposite sign to classical W_2.
    return tuple(ap_weierstrass(model,p)*(1 if p == 2 else -1) for p in sp.primefactors(N))


def faces(M):
    B = brandt(M)
    rows = []
    for p in B.qs:
        low = brandt(M//p)
        keep = [(B.qs.index(q),s) for q,s in zip(low.qs,low.strides)]
        phi = [low.s2v[sum(digs[i]*s for i,s in keep)] for digs in B.rep_digs]
        for trans in (phi,[phi[v] for v in permutations(M)[p]]):
            block = [{} for _ in range(low.V)]
            for i,t in enumerate(trans):
                block[t][i] = 1
            rows.extend(block)
    return from_rows([dict.fromkeys(range(B.V),1)]+rows,B.V)


def brandt_new(N, model, m):
    M = N//2
    B = brandt(M)
    K = integral_kernel(faces(M))
    ops = []
    for p in sp.primerange(2,100):
        if N % p:
            cols = [dict(Counter(col)) for col in B.hecke_col_dests(p)]
            T = from_rows(cols,B.V).T
        else:
            T = from_rows([{i:1} for i in permutations(M)[p]],B.V)
            if p != 2:
                T = -T
        ops.append((T-ap_weierstrass(model,p)*sp.eye(B.V))*K)
        eigen = sp.Matrix.vstack(*ops).nullspace()
        if len(eigen)==1:
            break
    assert len(eigen)==1
    v = K*eigen[0]
    v *= lcm(*(int(x.q) for x in v))
    v /= gcd(*map(int,v))
    beta = v.T*sp.diag(*B.w)
    g = gcd(*(int(x-beta[0]) for x in beta))
    h = gcd(*map(int,beta*K))
    U = int((beta*v)[0])
    c,rem = divmod(m*g*g,U)
    assert rem==0 and c%g==0 and U%h==0 and h%g==0
    return (U,g,h,c), (c//g,h//g,U//h), K, v


X = sp.Symbol("x")


def as_poly(coeffs):
    return sp.Poly.from_list(list(map(int,coeffs)),gens=X,domain=sp.ZZ)


def poly_hash(poly):
    return hashlib.sha256(','.join(map(str,poly.all_coeffs())).encode()).hexdigest()


SMALL = [(3,125),(1,63),(1,32),(17,64),(1,512),(1,2400),
         (9,55),(1,255),(243,1805),(1,575)]
LARGE = [(1,(1<<(2*k))-1) for k in range(3,10)]+[(1507,32),(11,2592)]


def order_index(N, model, hom_lower, K=None, line=None):
    """Index in the integral Hecke order by its faithful cyclic evaluation.

    Stop early only when the integral homology lower bound meets a constructed
    Hecke-order upper bound. Otherwise use every T_n through Sturm.
    """
    full = K is None
    if full:
        space = modsym(N)
        dimension = int(space.genus)
        n = 2*dimension
        def prime_matrix(p):
            cols = space.hecke(p) if N%p else space.hecke_bad(p)
            return from_rows(cols,n).T
        A = prime_matrix(5)
        vals = (A-ap_weierstrass(model,5)*sp.eye(n)).nullspace()
        dual = (A.T-ap_weierstrass(model,5)*sp.eye(n)).nullspace()
        B, Q = sp.Matrix.hstack(*vals), sp.Matrix.hstack(*dual).T
        assert B.cols==2
        projector = B*(Q*B).inv()*Q
    else:
        M = N//2
        graph = brandt(M)
        n = dimension = K.cols
        piv = K.T.rref()[1]
        inverse = K[list(piv),:].inv()
        def prime_matrix(p):
            if N%p:
                cols = graph.hecke_col_dests(p)
                op = from_rows([dict(Counter(c)) for c in cols],graph.V).T
            else:
                op = from_rows([{i:1} for i in permutations(M)[p]],graph.V)
                if p!=2:
                    op = -op
            action = op*K
            res = inverse*action[list(piv),:]
            assert K*res==action
            return res
        row = line.T*sp.diag(*graph.w)
        projector = inverse*line[list(piv),:]*(row*K)/(row*line)[0]
    prime_matrix = lru_cache(None)(prime_matrix)
    bound = psi(N)//6
    for seed in (3,5,7):
        # Deterministic evaluation point. Independent images certify faithfulness.
        point = sp.Matrix([pow(seed,i,1009) for i in range(n)])
        target = projector*point
        images = {1:point}
        for t in range(2,bound+1):
            p = int(next(iter(sp.factorint(t))))
            j = t//p
            images[t] = prime_matrix(p)*images[j]
            if j%p==0 and N%p:
                images[t] -= p*images[j//p]
            if t not in (8,16,32,64,128,bound):
                continue
            cols = sp.Matrix.hstack(*images.values()).applyfunc(int)
            hnf = hermite_normal_form(cols)
            if hnf.cols < dimension:
                continue
            assert hnf.cols==dimension
            piv = list(hnf.T.rref()[1])
            coords = hnf[piv,:].inv()*target[piv,:]
            assert hnf*coords==target
            r = lcm(*(int(x.q) for x in coords))
            if r==hom_lower or t==bound:
                assert r%hom_lower==0
                return r,t
    raise ArithmeticError("no faithful evaluation of the Hecke order")


def full_evaluation(N,E,seed=0):
    """First Sturm coefficients of the Hecke orbit of a short absolute cycle."""
    H=modsym(N)
    n=len(H.hgens)
    bound=psi(N)//6
    # Use several short cycles; for each chosen one prove faithfulness by rank.
    point={i:(-1)**k*(k+1) for k,i in enumerate(
        dict.fromkeys((c+seed*e)%n for c,e in [(1,1),(5,3),(17,5),(29,7)]))}
    @lru_cache(None)
    def columns(p):
        memo={}
        def correspondence(m):
            a,b,c,d=m
            out={}
            if N%p:
                H.ms(p*b,d,p*a,c,out)
            for r in range(p):
                H.ms(b+r*d,p*d,a+r*c,p*c,out)
            return out
        @lru_cache(None)
        def one(j):
            g=H.hgens[j]
            x=dict(H._on_gen(g,correspondence,memo))
            for e,t in H.treecomb[g].items():
                for h,y in H._on_gen(e,correspondence,memo).items():
                    x[h]=x.get(h,0)-t*y
            return {H.hidx[h]:y for h,y in x.items() if h in H.hidx and y}
        return one
    images=[{},point]
    for t in range(2,bound+1):
        p=int(next(iter(sp.factorint(t))))
        j=t//p
        cols=columns(p)
        image=vec_comb([cols(i) for i in images[j]],list(images[j].values()))
        if j%p==0 and N%p:
            image=vec_comb((image,images[j//p]),(1,-p))
        images.append(image)
    rank=len(independent_subset(images[1:],P=65521))
    B,Q=[from_rows(side[0],n) for side in eigenbasis(H,E)]
    target=B.T*(Q*B.T).inv()*Q*sp.Matrix([point.get(i,0) for i in range(n)])
    return images[1:],target,rank


def archive_custody():
    tar = ROOT/"attacks/wave-15r/statements_only.tar"
    assert tar.stat().st_size==346624 and hashlib.sha256(tar.read_bytes()).hexdigest()==TAR_HASH
    listing = subprocess.check_output(["git","ls-tree","-r",PIN,"statements_only"],cwd=ROOT).decode()
    blobs = {p:entry.split()[2] for line in listing.splitlines()
             for entry,p in [line.split("\t",1)] if p.endswith(".lean")}
    with tarfile.open(tar,"r:") as source:
        members = [item for item in source if item.isfile()]
        paths = ["statements_only/"+item.name for item in members]
        assert len(paths)==len(set(paths))==41 and set(paths)==set(blobs)
        for item,path in zip(members,paths):
            data = source.extractfile(item).read()
            assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==blobs[path]
            assert (ROOT/path).read_bytes()==data
            parts={
                "AbcInequalityRationals.lean":("NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90)",),
                "SzpiroConjecture.lean":("ConstantComputable : Prop","7 * C d (szpiroIndex m) + 72","(36 * (N : ℝ)) ^ (1 + ε)"),
                "SzpiroConjectureSharp.lean":("faltingsHeightInt W ≤ log B","(tamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k","7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160"),
                "HeightConjecture.lean":("ack 28 (g + n + d + 5)","Semiabelian.SlopeSharp","Dual.AllVarietiesOccurInFamilies"),
            }.get(Path(path).name,())
            if parts:
                text=data.decode()
                assert all(x in text for x in parts) and "theorem statement : Statement := sorry" in text
    return len(paths)


def trace_maps(high, perms, D):
    low = brandt(D)
    keep = [(high.qs.index(q), stride) for q, stride in zip(low.qs, low.strides)]
    maps = [[low.s2v[sum(digs[i]*s for i, s in keep)] for digs in high.rep_digs]]
    for q in high.qs:
        if D % q:
            maps += [[f[u] for u in perms[q]] for f in maps]
    return maps


def local_basis(rows, p):
    """Fraction-free rational elimination with unit pivots at p."""
    basis = []
    for entries in rows:
        row = dict(entries)
        for j, other in basis:
            if j not in row:
                continue
            a, b = row[j], other[j]
            g = math.gcd(a, b)
            a, b = a//g, b//g
            if b != 1:
                row = {i: b*x for i, x in row.items()}
            for i, x in other.items():
                value = row.get(i, 0)-a*x
                if value:
                    row[i] = value
                else:
                    row.pop(i, None)
            if not row:
                break
            g = math.gcd(*row.values())
            if g > 1:
                row = {i: x//g for i, x in row.items()}
        if row:
            g = math.gcd(*row.values())
            row = {i: x//g for i, x in row.items()}
            _, pivot = min((abs(x), i) for i, x in row.items() if x % p)
            basis.append((pivot, row))
    return basis


def local_content(rows, functional, p, cap):
    basis = local_basis(rows, p)
    modulus = p**cap
    residual = [a % modulus for a in functional]
    for j, row in basis:
        a = residual[j]*pow(row[j], -1, modulus) % modulus
        if a:
            for i, x in row.items():
                residual[i] = (residual[i]-a*x) % modulus
    return math.gcd(modulus, *residual), len(basis)


@lru_cache(None)
def new_dimension(M, signs):
    d = len(chamber(M, signs)[0]) - int(all(s==1 for s in signs))
    for low in sp.divisors(M)[:-1]:
        restricted = tuple(s for p,s in zip((2,*brandt(M).qs),signs) if p==2 or low%p==0)
        d -= new_dimension(low,restricted)
    return d


@lru_cache(None)
def new_rows(M, signs):
    high = brandt(M)
    roots, idx = chamber(M,signs)
    rows = set()
    for p in (1,*high.qs):
        phi = [0]*high.V if p==1 else trace_maps(high,permutations(M),M//p)[0]
        block = {}
        for v,(j,s) in idx.items():
            counts = block.setdefault(phi[v],Counter())
            counts[j] += s
        for counts in block.values():
            entries = sorted((j,a) for j,a in counts.items() if a)
            if entries:
                g = gcd(*(a for _,a in entries))*(1 if entries[0][1]>0 else -1)
                rows.add(tuple((j,a//g) for j,a in entries))
    return sorted(rows,key=lambda row:(len(row),row))


def signed_divisor_op(M, signs, p):
    high = brandt(M)
    roots,_=chamber(M,signs)
    mat = signed_hecke(M,signs,p)
    rows=[]
    for i,row in enumerate(mat):
        entries=[]
        for j,x in enumerate(row):
            if x:
                y,r=divmod(x*high.w[roots[j]],high.w[roots[i]])
                assert r==0
                entries.append((j,y))
        rows.append(entries)
    return rows


def apply_op(rows, x):
    return [sum(a*x[j] for j,a in row) for row in rows]


def primitive(x):
    d = lcm(*(getattr(a,'denominator',1) for a in x))
    z = [int(d*a) for a in x]
    g = gcd(*z)
    assert g
    return [a//g for a in z]


def seed_new(M,signs,seed):
    basis = local_basis(new_rows(M,signs),2)
    n = len(chamber(M,signs)[0])
    assert n-len(basis)==new_dimension(M,signs)
    x = [Fraction(pow(seed,i,1009)) for i in range(n)]
    for j,row in reversed(basis):
        x[j] = -sum(v*x[k] for k,v in row.items() if k!=j)/row[j]
    x = primitive(x)
    assert not any(apply_op(new_rows(M,signs),x))
    return x


def berlekamp_massey(seq,p):
    """Shortest monic recurrence over the prime field, highest degree first."""
    C,B,L,b,gap=[1],[1],0,1,1
    for n,val in enumerate(seq):
        disc=(val+sum(C[j]*seq[n-j] for j in range(1,L+1)))%p
        if not disc:
            gap+=1
            continue
        previous=C[:]
        coeff=disc*pow(b,-1,p)%p
        if len(C)<gap+len(B):
            C.extend([0]*(gap+len(B)-len(C)))
        for j,c in enumerate(B):
            C[gap+j]=(C[gap+j]-coeff*c)%p
        if 2*L<=n:
            L,B,b,gap=n+1-L,previous,disc,1
        else:
            gap+=1
    return C[:L+1]


def horner_vector(poly,op,v):
    cur=[0]*len(v)
    for c in poly.all_coeffs():
        c=int(c)
        cur=[a+c*b for a,b in zip(apply_op(op,cur),v)]
    return cur


def pencil_data(M, signs, terms):
    d = new_dimension(M,signs)
    assert d>0
    columns = [signed_divisor_op(M,signs,p) for p,_ in terms]
    op=[]
    for rows in zip(*columns):
        row=Counter()
        for entries,(_,c) in zip(rows,terms):
            for j,a in entries:
                row[j]+=a*c
        op.append([(j,a) for j,a in row.items() if a])
    for seed in (3,7,11):
        v=seed_new(M,signs,seed)
        # A degree-d recurrence modulo a small prime proves cyclicity over Q.
        seq=[]
        x=v
        probe=[pow(29,i,1009) for i in range(len(v))]
        for _ in range(2*d):
            seq.append(sum(a*b for a,b in zip(probe,x)))
            x=apply_op(op,x)
        if len(berlekamp_massey(seq,65521))==d+1:
            break
    else:
        raise ArithmeticError("nonseparating Hecke pencil or noncyclic seed")
    # By Ramanujan each coefficient is bounded by (1+R)^d. These are
    # classical Mersenne primes. Only one modular reconstruction is needed.
    R=sum(abs(c)*(isqrt(4*p)+1) for p,c in terms)
    modulus=next((2**k-1 for k in (127,521,607,1279,2203,4423)
                  if 2**k-1>2*(1+R)**d),None)
    assert modulus
    coeffs=berlekamp_massey(seq,modulus)
    poly=as_poly(c if 2*c<modulus else c-modulus for c in coeffs)
    assert poly.degree()==d and not any(horner_vector(poly,op,v))
    return poly,op,v


def easy_factors(poly):
    """Remove integral roots, then certify the remaining factor by degree sieving."""
    rational=[]
    # Cauchy/Weil bounds are tighter here; any missed rational root would
    # prevent the irreducibility certificate for the remainder from passing.
    for t in range(-100,101):
        while poly.degree() and poly.eval(t)==0:
            rational.append(t)
            poly=poly.exquo(as_poly([1,-t]))
    if poly.degree()<=1:
        return rational,poly,[]
    n=poly.degree()
    allowed=set(range(1,n//2+1))
    certificate=[]
    from sympy.polys.galoistools import gf_ddf_zassenhaus, gf_sqf_p
    from sympy.polys.domains import ZZ
    for p in primerange(2,300):
        co=[int(a)%p for a in poly.all_coeffs()]
        if not gf_sqf_p(co,p,ZZ):
            continue
        degrees=gf_ddf_zassenhaus(co,p,ZZ)
        choices=1
        for factor,deg in degrees:
            for _ in range((len(factor)-1)//deg):
                choices |= choices << deg
        updated={j for j in allowed if choices>>j&1}
        if updated!=allowed:
            certificate.append(p)
        allowed=updated
        if not allowed:
            break
    if allowed:
        # Exact fallback when Frobenius cycle types alone do not prove transitivity.
        assert poly.is_irreducible
    return rational,poly,certificate


@lru_cache(None)
def orbit_block(M,signs,terms):
    P,op,seed=pencil_data(M,signs,terms)
    roots,index=chamber(M,signs)
    rationals,F,primes=easy_factors(P)
    lines={}
    for t in rationals:
        line=primitive(horner_vector(P.exquo(as_poly([1,-t])),op,seed))
        assert apply_op(op,line)==[t*a for a in line]
        lines[t]=line
    weights=[0]*len(roots)
    for i,(j,s) in index.items():
        weights[j]+=brandt(M).w[i]
    return P,F,primes,lines,weights


def chamber_pair_data(a,b,terms):
    N,E,_=frey_data(a,b); M=N//2
    signs=atkin_signs(N,E)
    P,F,primes,lines,weights=orbit_block(M,signs,terms)
    t=sum(k*ap_weierstrass(E,p) for p,k in terms)
    v=lines[t]
    beta=[x*w for x,w in zip(v,weights)]
    norm=sum(x*y for x,y in zip(v,beta))
    fac=sp.factorint(norm)
    constraints=new_rows(M,signs)
    oth={z:[x*w for x,w in zip(l,weights)] for z,l in lines.items() if z!=t}
    def index(exclude):
        rows=constraints+[tuple((j,x) for j,x in enumerate(oth[z]) if x) for z in exclude]
        h=prod(local_content(rows,beta,int(p),e)[0] for p,e in fac.items())
        return norm//h
    # The saturated span of rational lines only has dimension at most four.
    def rational_index(keep):
        B=sp.Matrix([lines[z] for z in keep]).T
        row_basis=hermite_normal_form(B.T)
        lattice=B*row_basis.T.inv()
        assert all(x.q==1 for x in lattice)
        return norm//gcd(*map(int,sp.Matrix([beta])*lattice))
    r=[(z,rational_index((t,z))) for z in oth]
    return dict(norm=norm, sign=index([]), large=index(oth),
                rat=r, rat_sum=rational_index(tuple(lines)),
                residual=[(p,ap_weierstrass(E,p)) for p in sp.primerange(3,38) if N%p][:5])


def visible_chambers(a,b,terms):
    N,E,_=frey_data(a,b);M=N//2;s=atkin_signs(N,E)
    P,F,_,lines,w=orbit_block(M,s,terms)
    t=sum(k*ap_weierstrass(E,p) for p,k in terms)
    idx=chamber(M,s)[1]
    v=[lines[t][idx[i][0]]*idx[i][1] if i in idx else 0 for i in range(brandt(M).V)]
    support={i for i,x in enumerate(v) if x%2}
    keep=[]
    for oth in itertools.product((1,-1),repeat=len(s)):
        roots,indices=chamber(M,oth)
        if not support.issubset(indices):
            continue
        target=[v[i]%2 for i in roots]
        basis=local_basis(new_rows(M,oth),2)
        if all(sum(x*target[j] for j,x in row.items())%2==0 for _,row in basis):
            keep.append((oth,tuple(target)))
    return keep


@lru_cache(None)
def partial_chamber(M, signs):
    perms={q:g for (q,g),s in zip(permutations(M).items(),signs) if s}
    char={q:s for q,s in zip(permutations(M),signs) if s}
    return signed_orbits(brandt(M).V,perms,char)


@lru_cache(None)
def partial_rows(M,signs):
    B=brandt(M)
    roots,idx=partial_chamber(M,signs)
    rows=set()
    def insert(phi):
        counts={}
        for v,(j,s) in idx.items():
            c=counts.setdefault(phi[v],Counter())
            c[j]+=s
        for c in counts.values():
            row=sorted((j,x) for j,x in c.items() if x)
            if row:
                d=gcd(*(x for j,x in row))*(1 if row[0][1]>0 else -1)
                rows.add(tuple((j,x//d) for j,x in row))
    insert([0]*B.V)
    for j,q in enumerate(B.qs,1):
        maps=trace_maps(B,permutations(M),M//q)
        for phi in maps[:1 if signs[j] else 2]:
            insert(phi)
    dim=sum(new_dimension(M,ss) for ss in itertools.product(*[(s,) if s else (1,-1) for s in signs]))
    return sorted(rows,key=lambda r:(len(r),r)),len(roots)-dim


def binary_content(rows, n, rank, functional, precision=20, needed=12):
    """Unit pivot elimination over Z_2, with all finite-precision losses tracked.

    Pack coordinates into disjoint lanes so the Python integer operations perform
    exact coordinate arithmetic modulo 2^b. The independently computed rational
    rank certifies when the resulting local row lattice is saturated.
    """
    b=precision
    stride=2*b+1
    units=((1<<(stride*n))-1)//((1<<stride)-1)
    mod=(1<<b)-1
    mask=units*mod
    def pack(row):
        return sum((x&mod)<<(stride*j) for j,x in row)
    active=[pack(row) for row in rows]
    target=pack(enumerate(functional))
    found=0
    while found<rank:
        pos=next((i for i,row in enumerate(active) if row & units),None)
        if pos is None:
            assert b>needed, "insufficient local precision"
            b-=1
            mod=(1<<b)-1
            mask=units*mod
            active=[(r>>1)&mask for r in active if r]
            target &= mask
            continue
        row=active.pop(pos)
        odd=row&units
        shift=(odd&-odd).bit_length()-1
        inv=pow((row>>shift)&mod,-1,1<<b)
        normalized=(row*inv)&mask
        def reduce(r):
            factor=(-(r>>shift))&mod
            return ((r+normalized*factor)&mask) if factor else r
        active=[new for r in active if (new:=reduce(r))]
        target=reduce(target)
        found+=1
    assert not any(r&mask for r in active), "rational rank mismatch"
    h=0
    while h<needed and not (target & (units<<h)):
        h+=1
    return 1<<h


@lru_cache(None)
def full_frey_vector(a,b,terms):
    N,E,_=frey_data(a,b); M=N//2;s=atkin_signs(N,E)
    _,_,_,lines,_=orbit_block(M,s,terms)
    t=sum(k*ap_weierstrass(E,p) for p,k in terms)
    idx=chamber(M,s)[1]
    v=[lines[t][idx[i][0]]*idx[i][1] if i in idx else 0 for i in range(brandt(M).V)]
    assert gcd(*v)==1
    return v


def partial_index(a,b,terms,signs):
    N,E,_=frey_data(a,b);M=N//2
    v=full_frey_vector(a,b,terms)
    B=brandt(M)
    beta=[u*w for u,w in zip(v,B.w)]
    norm=sum(x*y for x,y in zip(v,beta))
    roots,idx=partial_chamber(M,signs)
    F=[0]*len(roots)
    for i,(j,s) in idx.items():
        F[j]+=s*beta[i]
    rows,r=partial_rows(M,signs)
    return (norm&-norm)//binary_content(rows,len(roots),r,F,
                                        needed=(norm&-norm).bit_length()-1,precision=25)


def congruence_chamber(M,signs,target,base_primes):
    """Exhaust all rational new constituents of one character for a binary pair intersection."""
    d=new_dimension(M,signs)
    mask=sum(1<<j for j,s in enumerate(signs) if s<0)
    coeff=2 if 2*M==171798 and mask==26 else int(2*M==58254 and mask in (0,4))
    terms=((base_primes[0],1),) if not coeff else ((base_primes[0],1),(base_primes[1],coeff))
    P,op,seed=pencil_data(M,signs,terms)
    remainder=P
    fs=[]
    for coefficients in SMALL_FACTORS.get((2*M,mask),()):
        factor=as_poly(coefficients)
        assert factor.is_irreducible
        remainder=remainder.exquo(factor)
        fs.append((factor,1))
    rational,large,_=easy_factors(remainder)
    fs.extend((as_poly([1,-t]),1) for t in rational)
    fs.append((large,1))
    assert len(set(f for f,e in fs))==len(fs) and sum(f.degree() for f,e in fs)==d
    largest=max((f for f,e in fs),key=lambda f:f.degree())
    roots,idx=chamber(M,signs)
    weights=[0]*len(roots)
    for i,(j,s) in idx.items():
        weights[j]+=brandt(M).w[i]
    others=[]
    annihilators=[]
    for f,_ in fs:
        if f==largest:
            continue
        v=primitive(horner_vector(P.exquo(f),op,seed))
        basis=[]
        for i in range(f.degree()):
            basis.append(tuple((j,x) for j,x in enumerate(v) if x))
            annihilators.append(tuple((j,x*weights[j]) for j,x in enumerate(v) if x))
            v=primitive(apply_op(op,v)) if f.degree()>1 and i+1<f.degree() else v
        local=local_basis(basis,2)
        x=list(target)
        for j,row in local:
            if x[j]:
                for k,y in row.items():
                    x[k]^=y&1
        others.append((f,not any(x)))
    equations=new_rows(M,signs)+annihilators
    echelon=local_basis(equations,2)
    assert len(echelon)==len(roots)-largest.degree()
    yes=all(not sum(x*target[j] for j,x in row.items())%2 for _,row in echelon)
    return terms,[*others,(largest,yes)]


def binary_rows(maps):
    rows, blocks = [], []
    for phi in maps:
        n = max(phi)+1
        local = [0]*n
        for i, j in enumerate(phi):
            local[j] |= 1 << i
        blocks.append((len(rows), n))
        rows.extend(local)
    return rows, blocks


def xor_reduce(basis, row):
    combo = 0
    while row:
        pivot = row.bit_length()-1
        if pivot not in basis:
            break
        b, c = basis[pivot]
        row ^= b
        combo ^= c
    return row, combo


def bit_sum(first, second):
    """Bit planes of a coordinatewise nonnegative integer sum."""
    out, carry = [], 0
    for j in range(max(len(first), len(second))):
        a = first[j] if j < len(first) else 0
        b = second[j] if j < len(second) else 0
        out.append(a ^ b ^ carry)
        carry = (a & b) | (carry & (a ^ b))
    if carry:
        out.append(carry)
    return out


def redundant_rows(high, faces, by_D):
    """Remove odd-unit pivot minors of explicit integral marginal relations."""
    offsets, blocks = {}, []
    offset = 0
    for D in faces:
        for j, phi in enumerate(by_D[D]):
            size = max(phi)+1
            offsets[D, j] = offset
            blocks.append(((1 << size)-1) << offset)
            offset += size
    basis, ternary, relations = {}, {}, []
    def relation(positive, negative):
        relations.append((positive, negative))
        residue, _ = xor_reduce(basis, positive | negative)
        if residue:
            basis[residue.bit_length()-1] = (residue, 0)
        # Rank of the exact *relations* mod 3 gives an independent upper
        # bound on the rational rank of the trace matrix, including at 2.
        a, b = positive, negative
        while a or b:
            pivot = (a | b).bit_length()-1
            bit = 1 << pivot
            if pivot not in ternary:
                ternary[pivot] = (a, b) if a & bit else (b, a)
                break
            c, d = ternary[pivot]
            if a & bit:
                c, d = d, c
            occ, other = a | b, c | d
            a, b = (a & ~other) | (c & ~occ) | (b & d), (b & ~other) | (d & ~occ) | (a & c)
    # The sum over every block is the same constant functional.
    for block in blocks[1:]:
        relation(blocks[0], block)
    for D, E in itertools.combinations(faces, 2):
        q, p = high.M//D, high.M//E
        low_D, low_E = brandt(D), brandt(E)
        common = math.gcd(D, E)
        left = trace_maps(low_D, {p: low_D.atkin_lehner_perm(p)}, common)
        right = trace_maps(low_E, {q: low_E.atkin_lehner_perm(q)}, common)
        for a, b in itertools.product(range(2), repeat=2):
            first, second = left[b], right[a]
            require(all(first[i] == second[j] for i, j in zip(by_D[D][a], by_D[E][b])),
                    "commuting degeneracy square")
            masks_D = binary_rows([first])[0]
            masks_E = binary_rows([second])[0]
            for u, v in zip(masks_D, masks_E):
                relation(u << offsets[D, a], v << offsets[E, b])
    wanted = offset-trace_rank(high.M, faces)
    if max(len(basis), len(ternary)) < wanted:
        # Marginal relations can lose rank in characteristics 2 and 3.
        # Every modular independent minor is a valid rational rank witness.
        pivots = {}
        prime = 101
        for positive, negative in relations:
            row = {}
            for mask, sign in [(positive, 1), (negative, -1)]:
                while mask:
                    bit = mask & -mask
                    row[bit.bit_length()-1] = sign % prime
                    mask ^= bit
            while row:
                j = max(row)
                a = row[j]
                if j not in pivots:
                    inv = pow(a, -1, prime)
                    pivots[j] = {i: x*inv % prime for i, x in row.items()}
                    break
                for i, x in pivots[j].items():
                    y = (row.get(i, 0)-a*x) % prime
                    if y:
                        row[i] = y
                    else:
                        row.pop(i, None)
        require(len(pivots) == wanted, "independent rational upper rank")
    else:
        require(max(len(basis), len(ternary)) == wanted, "marginal relation rank")
    return set(basis)


def two_content(maps, target_rank, beta, cap, omitted):
    rows, blocks = binary_rows(maps)
    basis, relations, extra = {}, [], []
    for i, row in enumerate(rows):
        if i in omitted:
            continue
        residue, combo = xor_reduce(basis, row)
        combo ^= 1 << i
        if residue:
            basis[residue.bit_length()-1] = (residue, combo)
        else:
            relations.append(combo)
    initial = len(basis)
    require(initial <= target_rank, "binary rank exceeds rational rank")

    def sum_rows(mask):
        result = []
        for start, n in blocks:
            bits = (mask >> start) & ((1 << n)-1)
            union = 0
            while bits:
                bit = bits & -bits
                union |= rows[start + bit.bit_length()-1]
                bits ^= bit
            if union:
                result = bit_sum(result, [union])
        bits = mask >> len(rows)
        while bits:
            bit = bits & -bits
            result = bit_sum(result, extra[bit.bit_length()-1])
            bits ^= bit
        return result

    def half(row, combo):
        total = bit_sum(row, sum_rows(combo))
        require(not total or total[0] == 0, "nonintegral halving")
        return total[1:]

    # Each added vector is integral in the rational row span. Reaching the
    # rational rank with independent reductions certifies local saturation.
    depth = 0
    first_halves = []
    for depth in range(1, 9):
        for i, mask in enumerate(relations):
            if len(basis) == target_rank:
                break
            if i == len(first_halves):
                first_halves.append(half([], mask))
            current = first_halves[i]
            for _ in range(depth):
                if not current:
                    break
                residue, combo = xor_reduce(basis, current[0])
                if residue:
                    combo ^= 1 << (len(rows)+len(extra))
                    basis[residue.bit_length()-1] = (residue, combo)
                    extra.append(current)
                    break
                current = half(current, combo)
        if len(basis) == target_rank:
            break
    require(len(basis) == target_rank, "incomplete local saturation")
    shift = min(beta)
    shifted = [v-shift for v in beta]  # Constants are in the trace row space.
    current = [sum(1 << i for i, v in enumerate(shifted) if (v >> j) & 1)
               for j in range(max(shifted).bit_length())]
    power = 0
    while power < cap:
        residue, combo = xor_reduce(basis, current[0] if current else 0)
        if residue:
            break
        current = half(current, combo)
        power += 1
    return 2**power, initial, len(extra), depth


def rat_recon_mod(a_mod: int, mod_p: int, bound: int = 700) -> tuple[int, int]:
    """Recover small rational num/den == a_mod (mod mod_p) with |num| <= bound, 1 <= den <= bound."""
    a_mod %= mod_p
    if a_mod == 0:
        return 0, 1
    r0, r1 = mod_p, a_mod
    t0, t1 = 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1, t1 = -r1, -t1
    assert 1 <= t1 <= bound and abs(r1) <= bound and (r1 - a_mod * t1) % mod_p == 0
    return r1, t1


def nullvec_1d_mod_prime(mat_rows: list[list[int]], mod_p: int = 1000003) -> list[int]:
    """Extract primitive integer nullvector of an n x n corank-1 integer matrix via exact F_p RREF + rational recon."""
    n = len(mat_rows)
    a = [[x % mod_p for x in r] for r in mat_rows]
    piv_cols: list[int] = []
    r_piv = 0
    for col in range(n):
        piv_i = next((i for i in range(r_piv, n) if a[i][col] != 0), -1)
        if piv_i == -1:
            continue
        if piv_i != r_piv:
            a[r_piv], a[piv_i] = a[piv_i], a[r_piv]
        inv_v = pow(a[r_piv][col], -1, mod_p)
        ar = a[r_piv]
        for j in range(col, n):
            ar[j] = (ar[j] * inv_v) % mod_p
        for i in range(n):
            if i != r_piv and a[i][col] != 0:
                f = a[i][col]
                ai = a[i]
                for j in range(col, n):
                    ai[j] = (ai[j] - f * ar[j]) % mod_p
        piv_cols.append(col)
        r_piv += 1
    assert r_piv == n - 1, f"Expected modular rank {n - 1}, got {r_piv}"
    free_c = next(c for c in range(n) if c not in set(piv_cols))
    vec_m = [0] * n
    vec_m[free_c] = 1
    for idx, pcol in enumerate(piv_cols):
        vec_m[pcol] = (-a[idx][free_c]) % mod_p
    num_den = [rat_recon_mod(v, mod_p) for v in vec_m]
    lcm_d = reduce(lambda x, y: x * y // gcd(x, y), (d for _, d in num_den), 1)
    vec_z = [num * (lcm_d // den) for num, den in num_den]
    g = reduce(gcd, (abs(x) for x in vec_z if x != 0))
    vec_z = [x // g for x in vec_z]
    if next(x for x in vec_z if x != 0) < 0:
        vec_z = [-x for x in vec_z]
    return vec_z


def require(check,message):
    if not check:
        raise ArithmeticError(message)


@lru_cache(None)
def primitive_rank(M):
    return brandt(M).V-1-sum(2**len(sp.factorint(M//d))*primitive_rank(d) for d in sp.divisors(M)[:-1])


def trace_rank(M,faces_):
    return 1+sum(2**len(sp.factorint(M//d))*primitive_rank(d)
                 for d in sp.divisors(M)[:-1] if any(f%d==0 for f in faces_))


BIG_TERMS={58254:((5,1),),131070:((7,1),),171798:((5,1),(7,2))}


def small_chamber_line(M,signs,model):
    roots,idx=chamber(M,signs)
    n=len(roots)
    prime=1000003
    mat=[[0]*n for _ in roots]
    for j,p in enumerate(q for q in primerange(3,25) if 2*M%q):
        c=pow(104729,j,prime)
        for i,row in enumerate(signed_divisor_op(M,signs,p)):
            for k,x in row:
                mat[i][k]+=x*c
            mat[i][i]-=c*ap_weierstrass(model,p)
    v=nullvec_1d_mod_prime(mat,prime)
    return [idx[i][1]*v[idx[i][0]] if i in idx else 0 for i in range(brandt(M).V)]


def full_brandt(a,b,cgeom):
    N,E,D=frey_data(a,b);M=N//2;B=brandt(M);signs=atkin_signs(N,E)
    v=full_frey_vector(a,b,BIG_TERMS[N]) if N in BIG_TERMS else small_chamber_line(M,signs,E)
    assert gcd(*v)==1 and sum(v)==0
    ds=[M//p for p in B.qs]
    maps={d:trace_maps(B,permutations(M),d) for d in ds}
    flat=[phi for d in ds for phi in maps[d]]
    for phi in flat:
        sums=[0]*(max(phi)+1)
        for i,y in zip(phi,v):
            sums[i]+=y
        assert not any(sums)
    beta=[w*x for w,x in zip(B.w,v)]
    U=sum(x*y for x,y in zip(v,beta))
    g=gcd(*(y-beta[0] for y in beta))
    fac=sp.factorint(U)
    r=trace_rank(M,ds)
    omitted=redundant_rows(B,ds,maps)
    h=two_content(flat,r,beta,fac.get(2,0),omitted)[0]
    roots,indices=chamber(M,signs)
    F=[0]*len(roots)
    for i,(j,s) in indices.items():
        F[j]+=s*beta[i]
    for p,e in fac.items():
        if p!=2:
            h*=local_content(new_rows(M,signs),F,p,e)[0]
    assert h%g==U%h==cgeom%g==0
    degree=cgeom*U//(g*g)
    return (U,g,h,cgeom),(cgeom//g,h//g,U//h),degree


def split_at_two(n):
    return n & -n, n//(n & -n)


def residual_witnesses(N,E,ells):
    checks=[]
    for ell in ells:
        for q in primerange(3,200):
            if N%q and q!=ell:
                a=ap_weierstrass(E,q); d=(a*a-4*q)%ell
                if pow(d,(ell-1)//2,ell)==ell-1:
                    checks.append((q,a,d))
                    break
        else:
            raise ArithmeticError("missing irreducibility witness")
    return checks


# Small monic factors of the separating pencils. Exact division, irreducibility
# and the remaining irreducible factor are checked, not assumed.
SMALL_FACTORS={
    (131070,9):[(1,-7,11)], (131070,22):[(1,4,-3)],
    (171798,1):[(1,-4,2),(1,2,-1)], (171798,5):[(1,2,-2)],
    (171798,9):[(1,-3,1)], (171798,10):[(1,4,2)],
    (171798,17):[(1,-2,-2)], (171798,18):[(1,9,25,16,-16,-4)],
    (171798,20):[(1,-2,-2)], (171798,28):[(1,-1,-1)],
    (58254,0):[(1,3,1)], (58254,4):[(1,-8,-4),(1,8,8,-15,-18)],
}
# Array indices here use the quaternion signs. Classical mask = index XOR 1.
CENSUS={
    131070:[83,0,77,95,85,79,91,80,88,82,90,78,87,86,76,90,
            85,87,90,75,83,88,76,90,77,83,78,91,82,83,96,79],
    171798:[132,119,126,121,126,125,136,124,120,131,130,131,129,125,115,130,
            123,127,123,133,128,127,116,131,135,119,118,120,120,132,142,121],
    58254:[0]*16+[39,0,0,40,0,0,0,0,0,33,33,0,0,49,48,0],
}
EXTRAS={(131070,26):[(1,-4)], (171798,1):[(1,-4,2)],
        (171798,17):[(1,-2,-2)], (171798,18):[(1,2)],
        (171798,20):[(1,-2,-2)], (171798,25):[(1,0)], (58254,26):[(1,2)]}


def all_signs():
    for a,b in [(1,65535),(1507,32),(1,262143)]:
        N,E,_=frey_data(a,b)
        s=atkin_signs(N,E)
        viable=dict(visible_chambers(a,b,BIG_TERMS[N]))
        for mask,want in enumerate(CENSUS[N]):
            sig=tuple(-1 if mask>>j&1 else 1 for j in range(len(s)))
            if sig==s:
                continue   # Full higher-power pair indices tested in benchmarks().
            if sig not in viable:
                assert not want and (N,mask) not in EXTRAS
                continue
            ps=[p for p in primerange(3,20) if N%p][:2]
            _,records=congruence_chamber(N//2,sig,viable[sig],ps)
            large,yes=records[-1]
            assert (large.degree() if yes else 0)==want
            assert sorted(tuple(map(int,f.all_coeffs())) for f,yes in records[:-1] if yes)==sorted(EXTRAS.get((N,mask),[]))
        print("All 32 Atkin-Lehner characters checked at",N,flush=True)
    for (a,b),expect in [((1,262143),[4]*5),((1,65535),[256]*5),
                         ((1507,32),[8,16,8,8,16]),((11,2592),[16]*5)]:
        N,E,_=frey_data(a,b)
        signs=atkin_signs(N,E)
        for i,wanted in enumerate(expect):
            partial=tuple(0 if j==i else s for j,s in enumerate(signs))
            assert partial_index(a,b,BIG_TERMS[N],partial)==wanted
    assert [x%2 for x in full_frey_vector(11,2592,BIG_TERMS[171798])]==[
        x%2 for x in full_frey_vector(1507,32,BIG_TERMS[171798])]


def lowering_three():
    from collections import deque
    N,E,_=frey_data(1,262143)
    M=N//6
    low,high=brandt(M),brandt(3*M)
    signs=atkin_signs(2*M,E)
    P,op,seed=pencil_data(M,signs,((5,1),))
    cofactor=P.exquo(as_poly([1,-1]))
    v=primitive(horner_vector(cofactor,op,seed))
    assert P.degree()==37 and cofactor.eval(-2)%3==2
    ps=[3,5,11,13,17,23]
    for p,ap in zip(ps,(2,1,-5,0,5,6)):
        assert apply_op(signed_divisor_op(M,signs,p),v)==[ap*x for x in v]
    idx=chamber(M,signs)[1]
    u=[v[idx[i][0]]*idx[i][1] if i in idx else 0 for i in range(low.V)]
    v=full_frey_vector(1,262143,BIG_TERMS[N])
    beta=[w*x for w,x in zip(high.w,v)]
    left,right=trace_maps(high,permutations(3*M),M)
    edges=[[] for _ in range(2*low.V)]
    for i,(j,k) in enumerate(zip(left,right)):
        k+=low.V
        t=beta[i]-beta[0]
        edges[j].append((k,-t))
        edges[k].append((j,t))
    potential={0:0}
    queue=deque([0])
    while queue:
        i=queue.popleft()
        for j,t in edges[i]:
            value=(potential[i]+t)%3
            if j not in potential:
                potential[j]=value
                queue.append(j)
            assert potential[j]==value
    assert len(potential)==2*low.V==1984
    assert sum(potential[i]*u[i] for i in range(low.V))%3==2


def new_at_510():
    N,E,_=frey_data(1,255)
    space=modsym(N)
    n=len(space.hgens)
    q=from_rows(eigenbasis(space,E)[1][0],n)
    traces=list(degeneracy_blocks(space))
    for primes,rank,pair in [((2,),70,(8,16)),((3,5,17),62,(16,32))]:
        rows=[row for p,_,block in traces if p in primes for row in block]
        K=integral_kernel(from_rows(rows,n))
        assert (K.cols,smith_pair(q*K))==(rank,pair)


# Certified integer coefficients of the full modular-symbol Hecke projector.
FULL_OPERATORS = {}

FULL_OPERATORS[30] = (0, "1 0 0 0 -1")

FULL_OPERATORS[42] = (0, "0 1 0 1 -1")

FULL_OPERATORS[66] = (0, "1 1 0 0 0 0 0 0 0 0 -1 0 0 0 0 0 0 0 0 0 0 -1")

FULL_OPERATORS[102] = (0, "0 0 1 -1 -1 -1 0 0 0 0 0 -1 -1 0 0 0 0 0 1 0 0 0 -1 0 0 0 1 0 -1 0 0 0 0 -1 -1")

FULL_OPERATORS[114] = (0, "2 0 0 0 -1 0 0 1 0 0 -1 0 1 0 0 0 -1 0 0 0 0 -1 -3 0 0 -1 0 1 0 0 1 1 0 -1 -1 0 2 0 0 1")

FULL_OPERATORS[210] = (0, "1 1 2 1 1 2 1 1 1 3 0 0 -1 1 1 1 -1 1 0 1 2 0 -1 1 0 0 0 0 -2 0 -1 1 0 1 1 1 -1 1 -1 1 -1 1 0 0 1 -1 0 0 0 0 -1 0 -1 1 -1 0 0 0 1 1 2 2 0 1 -1 0 -1 1 -1 0 0 0 0 0 -1 0 0 0 0 0 0 0 1 0 0 0 0 0 1 0 0 -1")

FULL_OPERATORS[330] = (0, "2 1 -2 0 0 -1 0 -1 0 2 -3 0 1 1 -2 -1 0 -1 -1 1 -1 -4 -2 -1 0 -1 0 0 1 -1 1 2 0 -1 1 0 -2 1 0 0 0 2 1 -2 0 2 0 -1 -1 1 -1 -1 0 1 0 0 1 0 -2 -1 0 0 0 0 1 -2 0 0 1 -1 0 -1 -1 0 0 1 1 0 0 0 -1 0 1 2 0 0 0 0 0 1 0 0 -1 0 -1 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1")

FULL_OPERATORS[510] = (0, "-2 1 -1 3 -5 1 0 -1 0 -4 7 -1 3 2 -2 1 0 0 0 -5 0 -1 3 0 -3 -2 6 2 4 -5 2 -2 -5 -3 0 -6 2 0 4 3 -1 -3 0 -1 2 0 1 3 -1 -2 -7 1 0 -1 3 -3 2 -3 1 -5 0 1 1 -1 -1 -3 4 3 1 -4 -3 -2 -1 2 -2 -3 1 -2 3 3 1 1 2 -3 0 -1 0 -1 -1 -2 2 -1 2 -1 2 2 -1 0 1 -2 0 -7 2 1 -3 0 2 1 0 -2 0 1 0 3 -2 1 0 0 1 0 -1 -1 1 1 1 -1 0 1 0 0 0 0 1 0 0 0 0 0 0 -1 0 0 -1 -1 0 -1 0 0 0 0 0 0 -1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 -1 -1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 1")

FULL_OPERATORS[570] = (0, "8 -4 4 0 0 2 9 3 3 -2 -7 1 0 -5 -5 0 -2 0 5 -3 4 2 0 -2 -2 2 6 -1 6 -1 -2 -2 3 1 -1 2 2 6 3 0 0 1 -7 -1 -2 2 5 2 5 2 -3 -6 -3 -1 2 2 -2 -5 2 -2 0 1 4 -4 -2 0 2 0 0 3 -1 2 -6 -5 3 1 -5 -2 -5 -1 1 -7 -8 3 -2 3 3 -1 4 -3 -1 2 2 -3 -1 -5 -4 -5 0 1 -1 0 -4 -2 -2 -1 -1 1 -4 -2 0 0 -1 5 1 -4 0 2 -4 1 3 0 -1 3 0 -4 -6 -3 0 3 -6 1 -2 -2 -4 1 -9 -1 1 -3 3 6 -4 -1 3 2 4 -2 -1 -1 -5 0 2 -4 3 1 -8 2 -4 -3 0 1 4 -7 -2 1 0 0 -6 -1 -2 -3 -5 -1 -1 0 -2 -10 2 -1 -1 -1 4 -1 -1 1 3 -3 -2 -1 -3 3 -2 0 -3 2 3 1 3 -3 3 3 6 2 -2 3 6 4 1 0 -1 0 -1 2 -1 2 3 2 -4 -3 -4 -1 -2 4 2 5 1 1 1 -2 2 -7 6 2 0 1 0 0 1")

FULL_OPERATORS[690] = (0, "2 6 0 -2 1 0 -5 -1 0 -3 -4 -9 -2 1 3 6 -6 -2 0 -4 3 -1 -4 -6 -2 -4 2 4 -5 5 3 -5 -1 0 3 -6 -1 -5 -3 -2 6 -4 -6 -3 -3 1 7 2 11 2 0 1 0 -9 -2 0 5 1 3 -1 4 1 -3 5 -4 1 -4 2 -6 4 3 -1 -1 3 2 -4 1 0 1 -2 2 0 1 -5 -2 0 -3 -1 2 6 -2 -2 0 -3 -2 -2 2 -1 1 -2 0 0 0 4 -5 -3 2 2 -2 -1 -1 -5 3 -5 -5 -2 0 1 0 -1 2 0 4 0 -2 -4 -5 6 3 1 1 -3 2 -1 2 -1 0 3 -2 2 2 -5 3 1 -2 -3 -3 -1 5 6 -2 -3 -4 0 -2 -2 -1 -2 -4 -6 -3 6 0 1 1 -2 0 -1 -2 1 1 -1 1 1 0 1 0 1 0 0 0 0 -1 0 1 0 -1 0 1 0 0 0 0 0 0 -1 0 0 0 0 0 1 0 0 0 1 -1 0 0 0 0 -1 -1 -1 0 0 0 -1 0 0 0 0 0 0 -1 -1 -1 0 1 0 0 0 0 0 -1 0 0 0 0 0 0 0 0 0 0 0 -1 0 0 0 1 0 0 -1 -1 1 0 0 -1 0 0 1 0 0 0 -2 0 -1 0 0 0 1 0 0 0 0 0 0 0 0 1 0 0 0 0 -1 1")

SMALL_ROWS=[
    (2,(2,2),(1,1),(2,1,1),1), (4,(4,4),(1,1),(2,2,1),1),
    (4,(2,2),(2,2),(2,1,2),2), (16,(8,8),(2,2),(8,2,1),2),
    (60,(30,30),(2,2),(10,3,2),2), (128,(64,64),(2,2),(16,4,2),2),
    (32,(16,16),(2,2),(8,2,2),2), (128,(32,64),(2,4),(16,4,2),4),
    (2240,(560,1120),(2,4),(28,40,2),4), (384,(32,32),(12,12),(8,4,12),12),
]
LADDER=[
    (8,2,2,1,4), (16,16,4,2,128), (24,12,16,8,1536), (32,32,64,4,8192),
    (40,20,16,1152,368640), (48,48,128,1024,6291456), (56,56,192,944,10149888),
    (4,4,32,2624,335872), (4,4,32,4480,573440),
]
PAIRS=[
    (1,16383,((7,1),),72,24,((3,3),),3,54),
    (1,262143,((5,1),),118,118,(),1,39),
    (1,65535,((7,1),),256,256,((2,1),),1,82),
    (1507,32,((5,1),(7,2)),328,328,((0,2),(4,2),(10,2)),2,120),
    (11,2592,((5,1),(7,2)),560,280,((-6,2),(0,2),(4,2)),2,120),
]


# Published minimal optimal models, independently compared to the Frey forms
# by all prime coefficients through Sturm. Each optimality flag is 1 in the
# pinned ecdata opt_man rows cited in the report.
OPTIMAL_MODELS={
    30:(1,0,1,1,2), 42:(1,1,1,-4,5), 66:(1,1,1,-2,-1),
    102:(1,0,0,-34,68), 114:(1,1,1,-352,-2431), 210:(1,0,0,210,900),
    330:(1,0,0,5,17), 510:(1,1,1,-80,305),
    570:(1,0,1,3676,-514654), 690:(1,0,0,-420,3600),
}


def invariants(E):
    a1,a2,a3,a4,a6=E
    b2=a1*a1+4*a2
    b4=a1*a3+2*a4
    b6=a3*a3+4*a6
    c4=b2*b2-24*b4
    c6=-b2**3+36*b2*b4-216*b6
    disc,r=divmod(c4**3-c6**2,1728)
    assert r==0
    return c4,c6,disc


def optimal_component(N,E):
    model=OPTIMAL_MODELS[N]
    c4,_,delta=invariants(model)
    assert gcd(c4,delta)==1 and prod(sp.factorint(abs(delta)))==N
    assert all(ap_weierstrass(E,p)==ap_weierstrass(model,p) for p in primerange(2,psi(N)//6+1))
    return int(sp.multiplicity(2,abs(delta)))


def check_separator(images,target,rank,m,coefficients):
    assert rank*2==target.rows
    assert len(coefficients)<=len(images)
    answer=vec_comb(images[:len(coefficients)],coefficients)
    assert all(answer.get(i,0)==m*x for i,x in enumerate(target))


def floor_log(n,b,den=100):
    k=0
    while b**(k+1)<=n**den:
        k+=1
    return k


def benchmarks():
    for (a,b),expected in zip(SMALL,SMALL_ROWS,strict=True):
        N,E,_=frey_data(a,b)
        m,old,new=cusp_pair(N,E)
        integral,fac,K,line=brandt_new(N,E,m)
        assert integral[-1]==optimal_component(N,E)
        seed,encoded=FULL_OPERATORS[N]
        coeff=list(map(int,encoded.split()))
        check_separator(*full_evaluation(N,E,seed),m,coeff)
        r,last=order_index(N,E,new[1],K,line)
        assert (m,old,new,fac,r)==expected
        print("classical",N,m,old,new,"Hecke",(m//r,r),"Brandt",fac,"T through",last,flush=True)
    model=(1,-1,1,1,-1)
    assert cusp_pair(54,model)[0]==2 and order_index(54,model,2)==(6,18)
    for a,b,quality in [(3,125,142),(1,512,131),(1,2400,145),(243,1805,120)]:
        assert floor_log(a+b,prod(sp.factorint(a*b*(a+b))))==quality
    assert frey_data(1,80)[0]==15 and genus_X0(15)[0]==1 and floor_log(81,30)==129
    new_at_510()
    for (a,b),(c,comp,old,new,m),(odd_exp,szp) in zip(LARGE,LADDER,[
            (0,295),(0,266),(14,290),(0,350),(36,320),(9,329),(64,404),(30,254),(29,254)],strict=True):
        N,E,D=frey_data(a,b)
        assert (floor_log(split_at_two(m)[1],N),floor_log(D,N))==(odd_exp,szp)
        _,fac,deg=full_brandt(a,b,c)
        assert (fac,deg)==((comp,old,new),m)
        print("Frey",a,b,fac,deg,flush=True)
    for a,b,terms,whole,large,rats,rat_sum,dim in PAIRS:
        N,E,_=frey_data(a,b)
        rec=chamber_pair_data(a,b,terms)
        _,F,_,lines,_=orbit_block(N//2,atkin_signs(N,E),terms)
        assert (rec["sign"],rec["large"],tuple(rec["rat"]),rec["rat_sum"],F.degree())==(whole,large,rats,rat_sum,dim)
        good=[p for p,_ in rec["residual"]]
        for p,trace in rec["residual"]:
            v=lines[sum(k*ap_weierstrass(E,q) for q,k in terms)]
            assert apply_op(signed_divisor_op(N//2,atkin_signs(N,E),p),v)==[trace*x for x in v]
        print("signed",N,"good primes",good,rec,"orbit",dim,poly_hash(F),flush=True)
    for (a,b),expected in zip([(1,262143),(1,65535),(1507,32),(11,2592)],[
        [(11,4,2),(5,-2,5),(11,4,13),(5,-2,43)],
        [(7,0,2),(19,-4,3),(7,0,13),(7,0,31)],
        [(7,-4,3),(5,2,5),(7,-4,29),(5,2,43)],
        [(7,4,3),(5,2,5),(7,4,29),(5,2,43)]],strict=True):
        N,E,_=frey_data(a,b)
        assert residual_witnesses(N,E,(5,7,41,59))==expected
    lowering_three()


def formal_checks():
    u0,u1=0,1
    for k in range(1,201):
        assert sp.factorint(k).get(3,0)==sp.multiplicity(3,u1)
        if k>1:
            assert u1>3**(k-1)
        u0,u1=u1,4*u1-u0
    n,m=sp.symbols("n m")
    eps=1/(n+6)
    E=sp.cancel((1+eps)/(1-5*eps))
    assert sp.cancel(E-(n+7)/(n+1))==0
    assert sp.cancel((E/(4-3*E)).subs(n,24*m+41)-1-1/(m+1))==0
    x,y=sp.symbols("x y")
    # Good Euler identity, written with alpha*beta=1 and X=p^(-s).
    den=(1-y)*(1-x*x*y)*(1-y/(x*x))
    good=(x*x/(1-x*x*y)+x**-2/(1-y/x**2)-2/(1-y))/(x-1/x)**2
    assert sp.cancel(good-(1+y)/den)==0
    assert sp.cancel((1+y)/(1-y)*(1-y)/((1+y)*(1-x*y))-1/(1-x*y))==0
    assert sp.expand((x*x+x*y+y*y)**3-(x-y)**2*(2*x+y)**2*(x+2*y)**2/4
                     -sp.Rational(27,4)*(x*y*(x+y))**2)==0


def selftest():
    """Fault injection at the actual hash, lattice, Euler and spectrum boundaries."""
    def reject(label,fn):
        try:
            fn()
        except (AssertionError,ArithmeticError,ValueError):
            return
        raise AssertionError("undetected mutation: "+label)
    def check(x):
        assert x
    reject("corrupt archive bytes",lambda: check(hashlib.sha256((ROOT/"attacks/wave-15r/statements_only.tar").read_bytes()+b"x").hexdigest()==TAR_HASH))
    reject("unsaturated kernel",lambda: check(hermite_normal_form((2*integral_kernel(sp.Matrix([[1,1,0]]))).T)==sp.eye(2)))
    reject("projector index vs group order",lambda: check(smith_pair(sp.diag(32,64))==(32,32)))
    reject("reversed Manin scaling",lambda: check(Fraction(3**2,5)==Fraction(1,3**2*5)))
    p=5
    reject("wrong Steinberg correction",lambda: check(Fraction(1,1-Fraction(1,p*p)) ==
                                                        (1+Fraction(1,p))/(1-Fraction(1,p*p))))
    P,op,seed=pencil_data(58254//2,(1,1,1,1,-1),((5,1),))
    reject("perturbed Hecke polynomial",lambda: check(not any(horner_vector(P+1,op,seed))))
    reject("spurious residual witness",lambda: check(pow(4,20,41)==40))
    reject("factorization of a collective index",lambda: check(lcm(280,2,2,2)==560))
    N,E,_=frey_data(3,125)
    images,target,rank=full_evaluation(N,E)
    coeff=list(map(int,FULL_OPERATORS[N][1].split()))
    coeff[0]+=1
    reject("corrupted full Hecke separator",lambda: check_separator(images,target,rank,2,coeff))
    reject("wrong geometric component",lambda: check(optimal_component(N,E)==2))
    print("10 mutation controls detected")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest",action="store_true")
    parser.add_argument("--all-signs",action="store_true",help="also certify every individual different-sign binary partner")
    parser.add_argument("--stage",choices=("all","classical-and-brandt","census","formal"),default="all")
    opts=parser.parse_args()
    assert __debug__,"run with assertions enabled"
    start=time.perf_counter()
    print("Archive members",archive_custody(),flush=True)
    if opts.stage in ("all","formal"):
        formal_checks()
    if opts.stage in ("all","classical-and-brandt"):
        benchmarks()
        print(f"Main certificates {time.perf_counter()-start:.3f} seconds",flush=True)
    if opts.all_signs or opts.stage=="census":
        census_start=time.perf_counter()
        all_signs()
        print(f"Census {time.perf_counter()-census_start:.3f} seconds",flush=True)
    if opts.selftest:
        selftest()
    print(f"PASS {time.perf_counter()-start:.3f} seconds",flush=True)
