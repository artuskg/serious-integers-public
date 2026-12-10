"""Exact lattice classification of the integral curves of degree at most six on the Fermat septic.

X is the surface x0^7 + x1^7 + x2^7 + x3^7 = 0 in P^3 and S is the lattice spanned by its 147
lines.  With exact integer, cyclotomic and finite-field arithmetic the seven stages re-derive
every computational input of the following statement over the complex numbers.

    An integral curve of degree d <= 6 on X is one of
      d = 1   the 147 lines;
      d = 4   the 343 smooth plane quartics of genus three left by three coplanar lines;
      d = 6   a plane sextic left by one line in a plane through it; or
      d = 6   one of the 1,029 space sextics g.C_s, where g runs over the 343 diagonal
              automorphisms, 7 s^3 - 7 s^2 + 1 = 0 and
              C_s = {e2 = s e1^2, e3 = (2 s - 1) e1^3} in elementary symmetric functions.
              Each is a smooth canonical curve of genus four.
    There is no integral curve of degree 2, 3 or 5.  No integral nonplanar sextic has
    geometric genus 0, 1, 2 or 3; in particular none is rational.

The sextic statement also holds over the algebraic closure of F_p for p = 29, 71, 113.

Necessary conditions on the incidence vector m = (C.L) of an integral curve C of degree
d <= 6 that is not one of the 147 lines, with arithmetic genus p_a:
  N1  m >= 0;
  N2  the seven lines of each of the 42 special planes sum to the plane class H, so their
      entries of m sum to d;
  N3  the fourteen lines of each of the 21 special quadrics sum to 2H, so their entries
      sum to 2d;
  N4  m lies in G Z^147, hence m mod 7 lies in the column space of G mod 7.  This uses
      NS(X) = S, certified in stage `primitive`;
  N5  for each of the three pairings, T_i = sum of binom(m_L, 2) over its 49 lines is at
      most (d - 1)^2 - p_a <= (d - 1)^2.  The order-seven group fixing those lines moves C
      to six other curves, and the translate identity of stage `lattice` evaluates the sum
      of their intersection numbers with C as 2 (d - 1)^2 - 2 p_a - 2 T_i >= 0.

Stages
  lattice    exact incidence of the 147 lines in Z[zeta_7], spectrum, rank 91, local Smith
             form at 7, exponent 12348 of the discriminant group, the relations behind N2
             and N3, and the translate identity behind N5
  enumerate  d = 6: all 7 x 7 matrices with N1, N2, the single-pairing part of N4, T <= 25
  join       d = 6: all triples of such matrices with N3 and the joint part of N4, by two
             routes; 1,176 vectors, of which 147 are the planar classes H - L
  control    d = 1, ..., 5 by the same code: no vector except the 343 plane quartics, so
             in particular no line beyond the 147
  curves     the curves C_s lie on X, are smooth of genus four, have self-intersection -12
             and their 1,029 translates realize exactly the nonplanar classes of `join`
  primitive  supersingular certificate at p = 13 that S is saturated in NS(X) at 7
  finite     Picard number 91 at p = 29, 71, 113 from Jacobi sums, smooth reduction of
             C_s, the same 1,029 incidence vectors, the prime-field point tables, and the
             147 plane projections at 29, which contain the three noncollinear plane
             sextics found by an independent seventh-contact search over the prime field

A class with negative self-intersection contains at most one integral curve, which turns the
equality of incidence vectors in `curves` into equality of curves.
"""
import argparse
import hashlib
import io
import itertools
import json
import operator
import os
import random
import signal
import sys
import tempfile
import time
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from fractions import Fraction
from pathlib import Path

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES


PIN = "5622106ffc8353fa3b913cbc638afef71ab566a8"
STAGE_SECONDS = 15
PAIRS = {0: ((0, 1), (2, 3)), 1: ((0, 2), (1, 3)), 2: ((0, 3), (1, 2))}
LABELS = [(i, a, b) for i in range(3) for a in range(7) for b in range(7)]
INDEX = {label: n for n, label in enumerate(LABELS)}
MEMO = {}
MUL = operator.mul


def require(condition, message):
    if not condition:
        raise AssertionError(message)


# ---------------------------------------------------------------------------------------
# The 147 lines.  Label (i, a, b) is the line x_p = -zeta^a x_q, x_r = -zeta^b x_s for the
# pairing PAIRS[i] = ((p, q), (r, s)).

def meet_formula(left, right):
    (i, a, b), (j, c, d) = sorted((left, right))
    if i == j:
        return (a, b) != (c, d) and (a == c or b == d)
    linear = {(0, 1): b + c - a - d, (0, 2): a + b + d - c, (1, 2): a + b - c - d}
    return linear[i, j] % 7 == 0


def gram():
    if "gram" not in MEMO:
        MEMO["gram"] = [[-5 if i == j else int(meet_formula(left, right))
                         for j, right in enumerate(LABELS)] for i, left in enumerate(LABELS)]
    return MEMO["gram"]


def sparse_gram():
    if "sparse" not in MEMO:
        MEMO["sparse"] = [[(j, v) for j, v in enumerate(row) if v] for row in gram()]
    return MEMO["sparse"]


def matvec(vector):
    return [sum(v * vector[j] for j, v in row) for row in sparse_gram()]


def plucker(label):
    """Pluecker coordinates {(u, v): (sign, exponent)}, u < v; every entry is +-zeta^e."""
    i, a, b = label
    (p, q), (r, s) = PAIRS[i]
    first = {p: (-1, a), q: (1, 0)}
    second = {r: (-1, b), s: (1, 0)}
    out = {}
    for u, (su, eu) in first.items():
        for v, (sv, ev) in second.items():
            sign = su * sv
            out[(u, v) if u < v else (v, u)] = (sign if u < v else -sign, (eu + ev) % 7)
    return out


PLUCKER_TERMS = (((0, 1), (2, 3), 1), ((0, 2), (1, 3), -1), ((0, 3), (1, 2), 1),
                 ((1, 2), (0, 3), 1), ((1, 3), (0, 2), -1), ((2, 3), (0, 1), 1))


def lines_meet_exact(left, right):
    """Vanishing of the Pluecker pairing in Z[zeta_7]: all seven coefficients agree."""
    coefficient = [0] * 7
    for u, v, sign in PLUCKER_TERMS:
        if u in left and v in right:
            (s1, e1), (s2, e2) = left[u], right[v]
            coefficient[(e1 + e2) % 7] += sign * s1 * s2
    return len(set(coefficient)) == 1


def proportional(left, right):
    if set(left) != set(right):
        return False
    return len({(left[k][0] * right[k][0], (left[k][1] - right[k][1]) % 7) for k in left}) == 1


def act(label, g):
    """Image of a line under x_j -> zeta^(g_j) x_j."""
    i, a, b = label
    (p, q), (r, s) = PAIRS[i]
    return (i, (a + g[p] - g[q]) % 7, (b + g[r] - g[s]) % 7)


def translation(g):
    return [INDEX[act(label, g)] for label in LABELS]


def special_planes():
    planes = []
    for i in range(3):
        for fixed in range(7):
            planes.append([INDEX[i, fixed, b] for b in range(7)])
            planes.append([INDEX[i, a, fixed] for a in range(7)])
    return planes


def special_quadrics():
    """Line sets of x0 x3 = l x1 x2, x0 x2 = l x1 x3 and x0 x1 = l x2 x3 with l^7 = 1."""
    quadrics = []
    for k in range(7):
        diagonal = [(a, (a - k) % 7) for a in range(7)]
        anti = [(a, (k - a) % 7) for a in range(7)]
        quadrics.append([INDEX[0, a, b] for a, b in diagonal] + [INDEX[1, a, b] for a, b in diagonal])
        quadrics.append([INDEX[0, a, b] for a, b in anti] + [INDEX[2, a, b] for a, b in diagonal])
        quadrics.append([INDEX[1, a, b] for a, b in anti] + [INDEX[2, a, b] for a, b in anti])
    return quadrics


# ---------------------------------------------------------------------------------------
# Linear algebra over Z/p and Z/p^K.

def rref_mod(rows, p, order=None):
    rows = [[x % p for x in row] for row in rows]
    order = range(len(rows[0])) if order is None else order
    pivots = []
    rank = 0
    for c in order:
        k = next((i for i in range(rank, len(rows)) if rows[i][c]), None)
        if k is None:
            continue
        rows[rank], rows[k] = rows[k], rows[rank]
        inverse = pow(rows[rank][c], -1, p)
        pivot_row = rows[rank] = [x * inverse % p for x in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], pivot_row)]
        pivots.append(c)
        rank += 1
        if rank == len(rows):
            break
    return rows[:rank], pivots


def dual_basis(basis, pivots, width, p):
    """Parity checks of the code with reduced basis `basis` and pivot columns `pivots`."""
    checks = []
    for j in (j for j in range(width) if j not in pivots):
        row = [0] * width
        row[j] = 1
        for i, pivot in enumerate(pivots):
            row[pivot] = (-basis[i][j]) % p
        checks.append(row)
    return checks


def rank_mod(rows, p):
    rows = [[x % p for x in row] for row in rows]
    rank = 0
    for c in range(len(rows[0])):
        k = next((i for i in range(rank, len(rows)) if rows[i][c]), None)
        if k is None:
            continue
        rows[rank], rows[k] = rows[k], rows[rank]
        pivot_row = rows[rank]
        inverse = pow(pivot_row[c], -1, p)
        for i in range(rank + 1, len(rows)):
            f = rows[i][c]
            if f:
                f = f * inverse % p
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], pivot_row)]
        rank += 1
        if rank == len(rows):
            break
    return rank


def local_smith(matrix, p, precision):
    """Valuations below `precision` of the elementary divisors over the p-adic integers."""
    modulus = p ** precision
    A = [[x % modulus for x in row] for row in matrix]
    rows, cols = list(range(len(A))), list(range(len(A[0])))
    valuations = []
    while rows and cols:
        best = None
        for i in rows:
            row = A[i]
            for j in cols:
                x = row[j]
                if x:
                    v = 0
                    while x % p == 0:
                        x //= p
                        v += 1
                    if best is None or v < best[0]:
                        best = (v, i, j)
                        if v == 0:
                            break
            if best is not None and best[0] == 0:
                break
        if best is None:
            break
        v, i0, j0 = best
        valuations.append(v)
        scale = p ** v
        inverse = pow(A[i0][j0] // scale, -1, modulus)
        rows.remove(i0)
        cols.remove(j0)
        pivot_row = A[i0]
        for i in rows:
            f = A[i][j0]
            if f:
                q = (f // scale) * inverse % modulus
                A[i] = [(x - q * y) % modulus for x, y in zip(A[i], pivot_row)]
    return Counter(valuations)


def matmul(A, B):
    columns = list(zip(*B))
    return [[sum(map(MUL, row, column)) for column in columns] for row in A]


def solve_fractions(matrix, rhs):
    n = len(rhs)
    rows = [[Fraction(x) for x in row] + [Fraction(y)] for row, y in zip(matrix, rhs)]
    for c in range(n):
        k = next(i for i in range(c, n) if rows[i][c])
        rows[c], rows[k] = rows[k], rows[c]
        rows[c] = [x / rows[c][c] for x in rows[c]]
        for i in range(n):
            if i != c and rows[i][c]:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[c])]
    return [row[-1] for row in rows]


def pinv_polynomial():
    """Integers (c0, c1, c2), D with G^+ = G (c0 + c1 G + c2 G^2) / D."""
    eigenvalues = (21, -7, -14)
    coefficient = [Fraction(0)] * 3
    for value in eigenvalues:
        o1, o2 = (x for x in eigenvalues if x != value)
        weight = Fraction(1, value * value * (value - o1) * (value - o2))
        coefficient[2] += weight
        coefficient[1] -= weight * (o1 + o2)
        coefficient[0] += weight * o1 * o2
    for value in eigenvalues:
        q = coefficient[0] + coefficient[1] * value + coefficient[2] * value * value
        require(q * value * value == 1, "interpolation of the pseudo-inverse")
    denominator = 1
    for c in coefficient:
        denominator = denominator * c.denominator // sp.igcd(denominator, c.denominator)
    return [int(c * denominator) for c in coefficient], int(denominator)


def self_intersection(m):
    """c^2 for the class with incidence vector m, with the certificate G x = m."""
    (c0, c1, c2), denominator = pinv_polynomial()
    v1 = matvec(m)
    v2 = matvec(v1)
    v3 = matvec(v2)
    scaled = [c0 * a + c1 * b + c2 * c for a, b, c in zip(v1, v2, v3)]
    require(matvec(scaled) == [denominator * x for x in m], "the vector is not in the rational span")
    return Fraction(sum(map(MUL, scaled, m)), denominator)


# ---------------------------------------------------------------------------------------
# Stage `lattice`.

def stage_lattice():
    G = gram()
    coordinates = [plucker(label) for label in LABELS]
    for i in range(147):
        for j in range(i + 1, 147):
            require(lines_meet_exact(coordinates[i], coordinates[j]) == bool(G[i][j]),
                    "incidence formula disagrees with exact Pluecker incidence")
    require(all(G[i][i] == -5 for i in range(147)), "adjunction gives L^2 = -5")
    require(all(sum(row) == 21 and row.count(1) == 26 for row in G), "each line meets 26 others")
    for g in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)):
        perm = translation(g)
        for n, coords in enumerate(coordinates):
            moved = {k: (sign, (e + g[k[0]] + g[k[1]]) % 7) for k, (sign, e) in coords.items()}
            require(proportional(moved, coordinates[perm[n]]), "diagonal action on labels")
        require(all(G[perm[i]][perm[j]] == G[i][j] for i in range(147) for j in range(147)),
                "diagonal automorphisms are isometries")

    G2 = matmul(G, G)
    G4 = matmul(G2, G2)
    require(all(G4[i][j] == 343 * G2[i][j] + 2058 * G[i][j] for i in range(147) for j in range(147)),
            "minimal polynomial x (x - 21) (x + 7) (x + 14)")
    traces = [sum(G[i][i] for i in range(147)), sum(G2[i][i] for i in range(147)),
              sum(sum(map(MUL, G2[i], G[i])) for i in range(147))]
    multiplicity = solve_fractions([[21, -7, -14], [441, 49, 196], [9261, -343, -2744]], traces)
    require(multiplicity == [1, 72, 18], "spectrum")
    rank = int(sum(multiplicity))
    require(rank == 91, "rank of the line lattice")

    (c0, c1, c2), denominator = pinv_polynomial()
    require(denominator == 12348 and denominator == 2 ** 2 * 3 ** 2 * 7 ** 3, "pseudo-inverse denominator")
    require(rank_mod(G, 2) == 91 and rank_mod(G, 3) == 91, "no 2- or 3-torsion in the discriminant group")
    smith = local_smith(G, 7, 4)
    require(smith == Counter({0: 48, 1: 38, 2: 5}), "local Smith form at 7")

    planes, quadrics = special_planes(), special_quadrics()
    require(len(planes) == 42 and len(quadrics) == 21, "special planes and quadrics")
    for lines, degree in [(p, 1) for p in planes] + [(q, 2) for q in quadrics]:
        total = [sum(G[n][j] for n in lines) for j in range(147)]
        require(total == [degree] * 147, "plane or quadric section is not a sum of lines")
    relations = []
    for lines in planes[1:]:
        relations.append([int(j in lines) - int(j in planes[0]) for j in range(147)])
    for lines in quadrics:
        relations.append([int(j in lines) - 2 * int(j in planes[0]) for j in range(147)])
    require(rank_mod(relations, 29) == 56, "plane and quadric relations span the kernel")

    # sum over the order-seven group fixing the lines of pairing i:
    # sum_g g(L') = 2 H - sum_{L in pairing i} (L'.L) L, tested against every line.
    generators = ((1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1))
    for i, g in enumerate(generators):
        perm = translation(g)
        block = range(49 * i, 49 * i + 49)
        require(all(perm[n] == n for n in block), "the group fixes the lines of its pairing")
        for n in range(147):
            total = [0] * 147
            image = n
            for _ in range(7):
                total = [x + y for x, y in zip(total, G[image])]
                image = perm[image]
            require(image == n, "order seven")
            for k in block:
                if G[n][k]:
                    f = G[n][k]
                    total = [x + f * y for x, y in zip(total, G[k])]
            require(total == [2] * 147, "translate identity")
    return {
        "lines": 147, "rank": rank, "kernel": 147 - rank,
        "spectrum": {"21": 1, "-7": 72, "-14": 18, "0": 56},
        "traces": traces,
        "smith_valuations_at_7": {str(k): v for k, v in sorted(smith.items())},
        "discriminant": "7^48", "discriminant_exponent_divides": denominator,
        "plane_relations": len(planes), "quadric_relations": len(quadrics),
        "translate_identity_checks": 3 * 147 * 147,
    }


# ---------------------------------------------------------------------------------------
# Stage `enumerate`: single-pairing matrices.

def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for value in range(total + 1):
        for rest in compositions(total - value, parts - 1):
            yield (value,) + rest


def row_cost(row):
    return sum(v * (v - 1) // 2 for v in row)


def pairing_code():
    """Projection of the column space of G mod 7 to one pairing; the three agree."""
    if "code" not in MEMO:
        G = gram()
        code, pivots = rref_mod([row[:49] for row in G], 7)
        for i in (1, 2):
            require(rref_mod([row[49 * i:49 * i + 49] for row in G], 7) == (code, pivots),
                    "the three pairing projections differ")
        MEMO["code"] = (code, pivots)
    return MEMO["code"]


def pack4(values):
    return sum(v << (4 * i) for i, v in enumerate(values))


def cell_symmetries():
    """Cell permutations (a, b) -> (u a + v, u b + w); new[cell] = old[source[cell]]."""
    out = []
    for u in range(1, 7):
        for v in range(7):
            for w in range(7):
                source = [0] * 49
                for a in range(7):
                    for b in range(7):
                        source[7 * ((u * a + v) % 7) + (u * b + w) % 7] = 7 * a + b
                out.append(source)
    return out


def enumerate_candidates(degree=6):
    """Matrices with row and column sums `degree`, in the code, with T <= (degree - 1)^2."""
    t_max = (degree - 1) ** 2
    code, pivots = pairing_code()
    require(len(code) == 21, "single-pairing code dimension")
    checks = dual_basis(code, pivots, 49, 7)
    require(all(sum(map(MUL, h, c)) % 7 == 0 for h in checks for c in code), "parity checks")
    staircase, check_pivots = rref_mod(checks, 7, order=range(48, -1, -1))
    require(len(staircase) == 28, "28 parity checks")
    groups = defaultdict(list)
    for h, pivot in zip(staircase, check_pivots):
        require(max(i for i, x in enumerate(h) if x) == pivot, "staircase form")
        groups[pivot // 7].append(h)
    shape = [len(groups[k]) for k in range(7)]

    # the symmetries preserve the code, the rows, the columns and T
    symmetries = cell_symmetries()
    require(symmetries[1][1] == 0 and symmetries[7][7] == 0 and symmetries[98][3 * 7 + 3] == 8,
            "column shift, row shift and multiplication by the primitive root 3")
    for source in (symmetries[1], symmetries[7], symmetries[98]):
        for word in code:
            image = [word[c] for c in source]
            require(all(sum(map(MUL, h, image)) % 7 == 0 for h in checks), "code symmetry")
    require(len({tuple(s) for s in symmetries}) == 294, "294 symmetries")

    rows = sorted(compositions(degree, 7), key=lambda r: (row_cost(r), r))
    require(len(rows) == sp.binomial(degree + 6, 6), "compositions of the degree into 7 parts")
    cost = [row_cost(r) for r in rows]
    number = {r: n for n, r in enumerate(rows)}
    column = [pack4(r) for r in rows]
    ones = {k: pack4([1] * shape[k]) for k in range(7)}
    part = {}
    for k in range(7):
        for j in range(k + 1):
            part[k, j] = [pack4([sum(map(MUL, h[7 * j:7 * j + 7], r)) % 7 for h in groups[k]]) for r in rows]
    bucket = {}
    for k in range(7):
        table = defaultdict(list)
        for n, r in enumerate(rows):
            table[pack4([(-sum(map(MUL, h[7 * k:7 * k + 7], r))) % 7 for h in groups[k]])].append(n)
        bucket[k] = dict(table)

    def affine_images(r):
        for u in range(1, 7):
            for w in range(7):
                image = [0] * 7
                for b in range(7):
                    image[(u * b + w) % 7] = r[b]
                yield tuple(image)

    canonical_rows = sorted({min(affine_images(r)) for r in rows if row_cost(r) <= t_max // 7},
                            key=number.get)
    seven_ones, overflow = int("1" * 7, 16), int("8" * 7, 16)

    def reduce(z, mask):
        return z - 7 * (((z + mask) >> 3) & mask)

    found = []
    nodes = Counter()

    def deeper(k, chosen, total, columns, sums, floor):
        if k == 7:
            found.append(tuple(chosen))
            return
        for r in bucket[k].get(sums[k], ()):
            t = cost[r]
            if t < floor:
                continue
            if total + t + (6 - k) * floor > t_max:
                break
            c = columns + column[r]
            if (c + seven_ones) & overflow:
                continue
            nodes[k] += 1
            following = {kk: reduce(sums[kk] + part[kk, k][r], ones[kk]) for kk in range(k + 1, 7)}
            deeper(k + 1, chosen + [r], total + t, c, following, floor)

    p30, p31, p32 = part[3, 0], part[3, 1], part[3, 2]
    o3 = ones[3]
    lookup3 = bucket[3].get
    for first in canonical_rows:
        r0 = number[first]
        floor = cost[r0]
        for r1 in bucket[1].get(reduce(part[1, 0][r0], ones[1]), ()):
            t1 = cost[r1]
            if t1 < floor:
                continue
            if t1 + 6 * floor > t_max:
                break
            columns1 = column[r0] + column[r1]
            if (columns1 + seven_ones) & overflow:
                continue
            nodes[1] += 1
            s3 = reduce(p30[r0] + p31[r1], o3)
            base = {kk: reduce(part[kk, 0][r0] + part[kk, 1][r1], ones[kk]) for kk in range(4, 7)}
            for r2 in bucket[2].get(reduce(part[2, 0][r0] + part[2, 1][r1], ones[2]), ()):
                z = s3 + p32[r2]
                z -= 7 * (((z + o3) >> 3) & o3)
                if lookup3(z) is None:
                    continue
                t2 = cost[r2]
                if t2 < floor or floor + t1 + t2 + 4 * floor > t_max:
                    continue
                columns2 = columns1 + column[r2]
                if (columns2 + seven_ones) & overflow:
                    continue
                nodes[2] += 1
                sums = {kk: reduce(base[kk] + part[kk, 2][r2], ones[kk]) for kk in range(4, 7)}
                sums[3] = z
                deeper(3, [r0, r1, r2], floor + t1 + t2, columns2, sums, floor)
    canonical = sorted(tuple(v for r in solution for v in rows[r]) for solution in found)
    for m in canonical:
        require(all(sum(m[7 * a:7 * a + 7]) == degree and sum(m[a::7]) == degree for a in range(7)),
                "row and column sums")
        require(all(sum(map(MUL, h, m)) % 7 == 0 for h in checks), "candidate outside the code")
        require(row_cost(m) <= t_max, "T bound")
    return canonical, {"check_shape": shape, "canonical_first_rows": len(canonical_rows),
                       "nodes": {str(k): v for k, v in sorted(nodes.items())}}


def expand_candidates(canonical):
    out = set()
    for m in canonical:
        get = m.__getitem__
        for source in cell_symmetries():
            out.add(tuple(map(get, source)))
    return sorted(out)


def text(vector):
    return "".join(map(str, vector))


def digest_of(vectors):
    return hashlib.sha256("\n".join(text(v) for v in vectors).encode()).hexdigest()


def stage_enumerate():
    canonical, info = enumerate_candidates(6)
    candidates = expand_candidates(canonical)
    MEMO["candidates"] = candidates
    distribution = Counter(row_cost(m) for m in candidates)
    require(len(candidates) == 28483, "number of single-pairing matrices")
    # closure under two symmetries of the code that the reduction did not use
    transpose = [7 * (c % 7) + c // 7 for c in range(49)]
    reflect = [7 * (c // 7) + (-c) % 7 for c in range(49)]
    known = set(candidates)
    for source in (transpose, reflect):
        require({tuple(map(m.__getitem__, source)) for m in candidates} == known, "closure under a symmetry")
    info.update({"canonical_solutions": len(canonical), "matrices": len(candidates),
                 "T_distribution": {str(k): v for k, v in sorted(distribution.items())},
                 "matrices_sha256": digest_of(candidates),
                 "canonical": [text(m) for m in canonical]})
    return info


def candidates_from(state):
    if "candidates" not in MEMO:
        stored = state.get("enumerate")
        if stored:
            candidates = expand_candidates([tuple(map(int, word)) for word in stored["canonical"]])
            require(digest_of(candidates) == stored["matrices_sha256"], "stored candidate digest")
            MEMO["candidates"] = candidates
        else:
            MEMO["candidates"] = expand_candidates(enumerate_candidates(6)[0])
    return MEMO["candidates"]


# ---------------------------------------------------------------------------------------
# Stage `join`: triples of matrices in the lattice.

def full_code():
    if "full code" not in MEMO:
        code, pivots = rref_mod(gram(), 7)
        require(len(code) == 48, "dimension of the line code mod 7")
        MEMO["full code"] = (code, dual_basis(code, pivots, 147, 7))
    return MEMO["full code"]


def in_code(m):
    return all(sum(map(MUL, h, m)) % 7 == 0 for h in full_code()[1])


class JointKeys:
    """The 15 joint parity checks of a triple of single-pairing codewords.

    A codeword of the single-pairing code is determined by its 21 information coordinates.
    The triple code is the row space of G on the 63 information coordinates; its dual has
    5 checks ending in the second block and 10 ending in the third.  For a codeword m,
    `keys(m)` returns byte-packed residues (a0, -a1, b0, b1, -b2): the triple (m0, m1, m2)
    lies in the line code mod 7 exactly when a0(m0) = -a1(m1) and b0(m0) + b1(m1) = -b2(m2).
    """

    def __init__(self):
        G = gram()
        _, self.positions = pairing_code()
        positions63 = [49 * i + j for i in range(3) for j in self.positions]
        triple_code, pivots = rref_mod([[row[c] for c in positions63] for row in G], 7)
        require(len(triple_code) == 48, "the 63 information coordinates carry the whole code")
        staircase, joint_pivots = rref_mod(dual_basis(triple_code, pivots, 63, 7), 7, order=range(62, -1, -1))
        require(len(staircase) == 15, "15 independent joint checks")
        blocks = defaultdict(list)
        for h, pivot in zip(staircase, joint_pivots):
            blocks[pivot // 21].append(h)
        k1, k2 = blocks[1], blocks[2]
        self.n1, self.n2 = len(k1), len(k2)
        require((len(blocks[0]), self.n1, self.n2) == (0, 5, 10), "joint checks 0 + 5 + 10")

        def contribution(j, v):
            values = [h[j] * v % 7 for h in k1] + [h[21 + j] * v % 7 for h in k1]
            values += [h[j] * v % 7 for h in k2] + [h[21 + j] * v % 7 for h in k2]
            values += [h[42 + j] * v % 7 for h in k2]
            return sum(x << (8 * i) for i, x in enumerate(values))

        self.table = [[contribution(j, v) for v in range(7)] for j in range(21)]
        self.width = 2 * self.n1 + 3 * self.n2
        self.mod7 = bytes(x % 7 for x in range(256))
        self.neg7 = bytes((-x) % 7 for x in range(256))
        self.ones = sum(1 << (8 * i) for i in range(self.n2))

    def keys(self, m):
        total = 0
        for j, position in enumerate(self.positions):
            total += self.table[j][m[position]]
        reduced = total.to_bytes(self.width, "little").translate(self.mod7)
        n1, n2 = self.n1, self.n2
        cut = (n1, 2 * n1, 2 * n1 + n2, 2 * n1 + 2 * n2)
        return (int.from_bytes(reduced[:cut[0]], "little"),
                int.from_bytes(reduced[cut[0]:cut[1]].translate(self.neg7), "little"),
                int.from_bytes(reduced[cut[1]:cut[2]], "little"),
                int.from_bytes(reduced[cut[2]:cut[3]], "little"),
                int.from_bytes(reduced[cut[3]:].translate(self.neg7), "little"))

    def add(self, x, y):
        z = x + y
        return z - 7 * (((z + self.ones) >> 3) & self.ones)

    def accepts(self, m0, m1, m2):
        k0, k1, k2 = self.keys(m0), self.keys(m1), self.keys(m2)
        return k0[0] == k1[1] and self.add(k0[2], k1[3]) == k2[4]


def lattice_vectors(candidates, degree, joint):
    """Triples of single-pairing matrices with N3 and N4 by the plain route: every triple in
    the line code mod 7, then the 21 quadric sums read from the quadric line sets."""
    quadrics = special_quadrics()
    records = [(m,) + joint.keys(m) for m in candidates]
    second, third = defaultdict(list), defaultdict(list)
    for n, record in enumerate(records):
        second[record[2]].append(n)
        third[record[5]].append(n)
    lookup, ones = third.get, joint.ones
    pairs = triples = 0
    survivors = set()
    for record in records:
        m0, b0 = record[0], record[3]
        for j in second.get(record[1], ()):
            pairs += 1
            z = b0 + records[j][4]
            z -= 7 * (((z + ones) >> 3) & ones)
            for k in lookup(z, ()):
                triples += 1
                m = m0 + records[j][0] + records[k][0]
                if all(sum(m[n] for n in lines) == 2 * degree for lines in quadrics):
                    survivors.add(m)
    return sorted(survivors), pairs, triples


def check_conditions(m, degree):
    require(min(m) >= 0, "N1")
    require(all(sum(m[n] for n in lines) == degree for lines in special_planes()), "N2")
    require(all(sum(m[n] for n in lines) == 2 * degree for lines in special_quadrics()), "N3")
    require(in_code(m), "N4")
    require(all(row_cost(m[49 * i:49 * i + 49]) <= (degree - 1) ** 2 for i in range(3)), "N5")


def stage_join(state):
    candidates = candidates_from(state)
    G = gram()
    joint = JointKeys()
    code21 = pairing_code()[0]
    code48 = full_code()[0]

    # the packed test agrees with the 99 parity checks: on a basis and on random elements of
    # the line code, and on random triples of single-pairing codewords
    rng = random.Random(7)
    words = list(code48)
    for _ in range(200):
        mix = [rng.randrange(7) for _ in code48]
        words.append([sum(map(MUL, mix, column)) % 7 for column in zip(*code48)])
    for w in words:
        require(in_code(w) and joint.accepts(w[:49], w[49:98], w[98:]), "packed joint test rejects a codeword")
    rejected = 0
    for _ in range(200):
        triple = []
        for _ in range(3):
            mix = [rng.randrange(7) for _ in code21]
            triple.append([sum(map(MUL, mix, column)) % 7 for column in zip(*code21)])
        verdict = joint.accepts(*triple)
        require(verdict == in_code(triple[0] + triple[1] + triple[2]), "packed joint test disagrees")
        rejected += not verdict
    require(in_code([1] * 147) and not in_code([1] + [0] * 146) and rejected >= 199, "membership controls")

    weight = [(1 << (8 * ((a - b) % 7))) | (1 << (8 * (7 + (a + b) % 7))) for a in range(7) for b in range(7)]
    twelve = 12 * sum(1 << (8 * i) for i in range(7))
    low56 = (1 << 56) - 1
    records = []
    for m in candidates:
        sums = sum(map(MUL, m, weight))
        a0, a1, b0, b1, b2 = joint.keys(m)
        records.append((m, a0, a1, b0, b1, b2, sums & low56, sums >> 56,
                        max(sums.to_bytes(14, "little")) <= 12))

    # first pass: quadric sums N3 and the joint checks N4 as exact dictionary keys
    shift1, shift2 = 8 * joint.n1, 8 * joint.n2
    second, third = defaultdict(list), defaultdict(list)
    usable = [n for n, record in enumerate(records) if record[8]]
    for n in usable:
        m, a0, a1, b0, b1, b2, diagonal, anti, _ = records[n]
        second[a1 | ((twelve - diagonal) << shift1)].append(n)
        third[b2 | ((twelve - diagonal) << shift2) | ((twelve - anti) << (shift2 + 56))].append(n)
    ones = joint.ones
    left = [r[3] | (r[7] << shift2) for r in records]
    right = [r[4] | (r[7] << (shift2 + 56)) for r in records]
    lookup = third.get
    classes = []
    pairs = 0
    for i in usable:
        record = records[i]
        x = left[i]
        for j in second.get(record[1] | (record[6] << shift1), ()):
            pairs += 1
            z = x + right[j]
            z -= 7 * (((z + ones) >> 3) & ones)
            for k in lookup(z, ()):
                classes.append(record[0] + records[j][0] + records[k][0])
    classes = sorted(set(classes))

    # second pass: every triple in the line code mod 7, then N3 from the quadric line sets
    survivors, free_pairs, free_triples = lattice_vectors(candidates, 6, joint)
    require((free_pairs, free_triples) == (572173, 107016), "triples in the line code mod 7")
    require(survivors == classes, "the two passes disagree")
    for m in classes:
        check_conditions(m, 6)
    planar = sorted(tuple(1 - G[n][j] for j in range(147)) for n in range(147))
    with_six = [m for m in classes if max(m) == 6]
    nonplanar = [m for m in classes if max(m) < 6]
    require(with_six == planar, "the classes with an entry six are the 147 classes H - L")
    require(len(classes) == 1176 and len(nonplanar) == 1029, "1176 = 147 + 1029 lattice vectors")
    shapes = Counter(tuple(sorted(Counter(m).items())) for m in nonplanar)
    require(shapes == Counter({((0, 72), (1, 24), (2, 51)): 1029}), "entry pattern of the nonplanar classes")
    require(all(row_cost(m[49 * i:49 * i + 49]) == 17 for m in nonplanar for i in range(3)), "T_i = 17")
    MEMO["classes"] = classes
    return {"matrices_with_quadric_sums_at_most_12": len(usable), "compatible_pairs": pairs,
            "code_pairs_mod_7": free_pairs, "code_triples_mod_7": free_triples,
            "lattice_vectors": len(classes), "planar_classes": len(planar),
            "nonplanar_classes": len(nonplanar), "nonplanar_entry_counts": {"0": 72, "1": 24, "2": 51},
            "nonplanar_T": 51, "classes_sha256": digest_of(classes),
            "nonplanar_sha256": digest_of(nonplanar),
            "classes": [text(m) for m in classes]}


def classes_from(state):
    if "classes" not in MEMO:
        stored = state.get("join")
        if stored:
            classes = [tuple(map(int, word)) for word in stored["classes"]]
            require(digest_of(classes) == stored["classes_sha256"], "stored class digest")
            MEMO["classes"] = classes
        else:
            stage_join(state)
    return MEMO["classes"]


# ---------------------------------------------------------------------------------------
# Stage `control`: the same classification in degrees 2 to 5, where the answer is known.

def stage_control():
    G = gram()
    joint = JointKeys()
    expected = {1: (14, 0), 2: (91, 0), 3: (364, 0), 4: (1260, 343), 5: (6902, 0)}
    out = {}
    quartics = None
    for degree in (1, 2, 3, 4, 5):
        candidates = expand_candidates(enumerate_candidates(degree)[0])
        classes, pairs, triples = lattice_vectors(candidates, degree, joint)
        for m in classes:
            check_conditions(m, degree)
        require((len(candidates), len(classes)) == expected[degree], "known answer in low degree")
        out[str(degree)] = {"matrices": len(candidates), "code_triples_mod_7": triples,
                            "lattice_vectors": len(classes)}
        if degree == 4:
            quartics = classes
    triangles = []
    for i in range(49):
        for j in range(49, 98):
            if G[i][j]:
                third = [k for k in range(98, 147) if G[i][k] and G[j][k]]
                require(len(third) == 1, "two meeting lines of different pairings span a plane with a third line")
                triangles.append((i, j, third[0]))
    require(len(triangles) == 343, "343 planes x0 + zeta^a x1 + zeta^b x2 + zeta^c x3 = 0")
    residual = sorted(tuple(1 - G[i][n] - G[j][n] - G[k][n] for n in range(147)) for i, j, k in triangles)
    require(residual == quartics, "the degree-four classes are the residual plane quartics")
    require(self_intersection(residual[0]) == -8, "plane quartic: C^2 = 2 * 3 - 2 - 12")
    x, y, z = sp.symbols("x y z")
    e1, e2, e3 = x + y + z, x * y + y * z + z * x, x * y * z
    quartic = (e1 ** 2 - e2) ** 2 + e1 * e3
    require(sp.expand((x + y + z) ** 7 - x ** 7 - y ** 7 - z ** 7 - 7 * (x + y) * (y + z) * (z + x) * quartic) == 0,
            "plane section through a triangle of lines")
    partials = [sp.diff(quartic, v).subs(z, 1) for v in (x, y, z)]
    require(list(sp.groebner(partials, x, y, order="grevlex").exprs) == [1], "the residual quartic is smooth")
    out["plane_quartics"] = {"count": len(residual), "self_intersection": -8, "genus": 3, "smooth": True}
    return out


# ---------------------------------------------------------------------------------------
# The curves C_s.

def symmetric_functions(x):
    e1 = sum(x)
    e2 = sum(x[i] * x[j] for i, j in itertools.combinations(range(4), 2))
    e3 = sum(x[i] * x[j] * x[k] for i, j, k in itertools.combinations(range(4), 3))
    return e1, e2, e3, x[0] * x[1] * x[2] * x[3]


def singular_locus_generators(x, s):
    e1, e2, e3, _ = symmetric_functions(x)
    quadric = e2 - s * e1 ** 2
    cubic = e3 - (2 * s - 1) * e1 ** 3
    jacobian = [[sp.diff(f, v) for v in x] for f in (quadric, cubic)]
    minors = [jacobian[0][i] * jacobian[1][j] - jacobian[0][j] * jacobian[1][i]
              for i, j in itertools.combinations(range(4), 2)]
    return [sp.expand(f.subs(x[3], 1)) for f in [quadric, cubic] + minors]


def cubic_roots(p):
    roots = [s for s in range(p) if (7 * s ** 3 - 7 * s ** 2 + 1) % p == 0]
    require(len(roots) == 3, "the cubic splits completely")
    return roots


def poly_trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_mul(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return out


def poly_add(a, b, p):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]


def poly_rem(a, b, p):
    a, b = poly_trim(a), poly_trim(b)
    inverse = pow(b[-1], -1, p)
    while len(a) >= len(b):
        f = a[-1] * inverse % p
        shift = len(a) - len(b)
        for i, y in enumerate(b):
            a[shift + i] = (a[shift + i] - f * y) % p
        a = poly_trim(a)
    return a


def contact(f, g, df, dg, p):
    """Length of the common zero scheme on P^1 of binary forms of degrees df and dg."""
    f, g = poly_trim(f), poly_trim(g)
    require(f or g, "a line inside the curve")
    if not f:
        return dg
    if not g:
        return df
    at_infinity = min(df - (len(f) - 1), dg - (len(g) - 1))
    while g:
        f, g = g, poly_rem(f, g, p)
    return at_infinity + len(f) - 1


def incidence_vector(s, p, zeta):
    out = []
    for i, a, b in LABELS:
        (p0, q0), (r0, s0) = PAIRS[i]
        x = [None] * 4
        x[q0], x[p0] = [1], [(-pow(zeta, a, p)) % p]
        x[s0], x[r0] = [0, 1], [0, (-pow(zeta, b, p)) % p]
        e1 = [0]
        for form in x:
            e1 = poly_add(e1, form, p)
        e2, e3 = [0], [0]
        for u, v in itertools.combinations(range(4), 2):
            e2 = poly_add(e2, poly_mul(x[u], x[v], p), p)
        for u, v, w in itertools.combinations(range(4), 3):
            e3 = poly_add(e3, poly_mul(poly_mul(x[u], x[v], p), x[w], p), p)
        square = poly_mul(e1, e1, p)
        quadric = poly_add(e2, [(-s) * c % p for c in square], p)
        cubic = poly_add(e3, [(1 - 2 * s) * c % p for c in poly_mul(square, e1, p)], p)
        out.append(contact(quadric, cubic, 2, 3, p))
    return tuple(out)


def translates(vector):
    out = set()
    for g in itertools.product(range(7), repeat=3):
        perm = translation(g + (0,))
        moved = [0] * 147
        for n, value in enumerate(vector):
            moved[perm[n]] = value
        out.add(tuple(moved))
    return out


def curve_classes(p):
    zeta = next(z for z in range(2, p) if pow(z, 7, p) == 1)
    vectors = [incidence_vector(s, p, zeta) for s in cubic_roots(p)]
    orbit = set()
    for vector in vectors:
        images = translates(vector)
        require(len(images) == 343, "343 distinct translates")
        orbit |= images
    return vectors, orbit


def stage_curves(state):
    classes = classes_from(state)
    nonplanar = {m for m in classes if max(m) < 6}
    x = sp.symbols("x0:4")
    s, z = sp.symbols("s z")
    E = sp.symbols("E1:5")
    power_sum = (E[0] ** 7 - 7 * E[0] ** 5 * E[1] + 7 * E[0] ** 4 * E[2] + 14 * E[0] ** 3 * E[1] ** 2
                 - 7 * E[0] ** 3 * E[3] - 21 * E[0] ** 2 * E[1] * E[2] - 7 * E[0] * E[1] ** 3
                 + 14 * E[0] * E[1] * E[3] + 7 * E[0] * E[2] ** 2 + 7 * E[1] ** 2 * E[2] - 7 * E[2] * E[3])
    elementary = symmetric_functions(x)
    newton = sp.Poly(power_sum.subs(dict(zip(E, elementary)), simultaneous=True), *x)
    require(newton == sp.Poly(sum(v ** 7 for v in x), *x), "Newton identity for the seventh power sum")
    restricted = sp.expand(power_sum.subs({E[1]: s * E[0] ** 2, E[2]: (2 * s - 1) * E[0] ** 3}, simultaneous=True))
    cubic = 7 * s ** 3 - 7 * s ** 2 + 1
    require(sp.expand(restricted - cubic * E[0] ** 7) == 0, "the septic restricts to (7s^3-7s^2+1) e1^7")
    require(sp.discriminant(cubic, s) == 49, "discriminant 49")
    u = z + z ** 6 - z ** 2 - z ** 5
    require(sp.rem(sp.expand(u ** 3 - 7 * u + 7), sum(z ** k for k in range(7)), z) == 0,
            "1/s = zeta + zeta^-1 - zeta^2 - zeta^-2 up to conjugation")

    basis = sp.groebner(singular_locus_generators(x, s) + [cubic], x[0], x[1], x[2], s, order="grevlex")
    require(list(basis.exprs) == [1], "the singular locus of C_s is not empty")
    e1, e2, e3, _ = elementary
    b = sp.symbols("b")
    resultants = {}
    point = {v: 1 for v in x}
    resultants["all equal"] = abs(int(sp.resultant((e2 - s * e1 ** 2).subs(point), (e3 - (2 * s - 1) * e1 ** 3).subs(point), s)))
    two_two = {x[0]: 1, x[1]: 1, x[2]: b, x[3]: b}
    by_b = sp.resultant(sp.expand((e2 - s * e1 ** 2).subs(two_two)), sp.expand((e3 - (2 * s - 1) * e1 ** 3).subs(two_two)), b)
    require(sp.expand(by_b + 8 * (12 * s - 7) ** 2) == 0, "two-plus-two points need 12 s = 7")
    resultants["two plus two"] = abs(int(sp.resultant(12 * s - 7, cubic, s)))
    three_one = {x[0]: 1, x[1]: 1, x[2]: 1, x[3]: b}
    by_s = sp.resultant(sp.expand((e2 - s * e1 ** 2).subs(three_one)), sp.expand((e3 - (2 * s - 1) * e1 ** 3).subs(three_one)), s)
    special = b ** 3 + 3 * b ** 2 + 6 * b + 10
    require(sp.expand(by_s + (b + 3) ** 2 * special) == 0, "three-plus-one points")
    resultants["three plus one"] = abs(int(sp.resultant(special, b ** 7 + 3, b)))
    require(resultants == {"all equal": 320, "two plus two": 13, "three plus one": 10228672},
            "resultants of the two-value analysis")
    bad = sorted(set().union(*(sp.factorint(v) for v in resultants.values())) | {2, 3, 7})
    require(bad == [2, 3, 5, 7, 13, 181, 883], "primes of possibly singular reduction")

    vectors, orbit = curve_classes(29)
    require(orbit == nonplanar, "the translates of C_s do not realize the nonplanar classes")
    planes = special_planes()
    squares = []
    for vector in vectors:
        require(all(sum(vector[n] for n in lines) == 6 for lines in planes), "degree six")
        squares.append(self_intersection(vector))
    require(squares == [-12, -12, -12], "self-intersection -12")
    planar_square = self_intersection([1 - gram()[0][j] for j in range(147)])
    require(planar_square == 0, "(H - L)^2 = 0")
    genus = [int(c2 + 18) // 2 + 1 for c2 in squares]
    require(genus == [4, 4, 4], "adjunction")
    return {"restriction": "F = (7 s^3 - 7 s^2 + 1) e1^7 modulo (e2 - s e1^2, e3 - (2s-1) e1^3)",
            "cubic_discriminant": 49, "singular_locus_groebner_basis": [1],
            "two_value_resultants": resultants, "possibly_bad_primes": bad,
            "roots_mod_29": cubic_roots(29), "curves": len(orbit),
            "self_intersection": -12, "arithmetic_genus": 4,
            "classes_match_join": True}


# ---------------------------------------------------------------------------------------
# Stage `primitive`: supersingular reduction at 13.

def stage_primitive(lines_wanted=80, seed=20261211):
    p, nonresidue = 13, 2

    def mul(x, y):
        a, b = divmod(x, p)
        c, d = divmod(y, p)
        return ((a * c + nonresidue * b * d) % p) * p + (a * d + b * c) % p

    def add(x, y):
        a, b = divmod(x, p)
        c, d = divmod(y, p)
        return ((a + c) % p) * p + (b + d) % p

    def neg(x):
        a, b = divmod(x, p)
        return ((-a) % p) * p + (-b) % p

    def conj(x):
        a, b = divmod(x, p)
        return a * p + (-b) % p

    def power(x, n):
        out = p
        while n:
            if n & 1:
                out = mul(out, x)
            x = mul(x, x)
            n >>= 1
        return out

    one = p
    require(all(power(x, 168) == one for x in range(1, 169)), "the field with 169 elements")
    generator = next(x for x in range(1, 169) if all(power(x, 168 // q) != one for q in (2, 3, 7)))
    zeta = power(generator, 24)
    require(power(zeta, 7) == one and zeta != one, "seventh root of unity")
    roots = defaultdict(list)
    for y in range(169):
        roots[mul(y, y)].append(y)

    def hermitian(u, v):
        total = 0
        for x, y in zip(u, v):
            total = add(total, mul(x, conj(y)))
        return total

    require(all(conj(x) == power(x, 13) for x in range(169)), "conjugation is the 13th power")
    lifts = []
    for i, a, b in LABELS:
        (p0, q0), (r0, s0) = PAIRS[i]
        alpha, beta = neg(power(zeta, a)), neg(power(zeta, b))
        four = [(p0, q0, x, r0, s0, y) for x in roots[alpha] for y in roots[beta]]
        require(len(four) == 4, "four lines of the Hermitian surface over each Fermat line")
        lifts.append(four)

    rng = random.Random(seed)
    columns = []
    while len(columns) < lines_wanted:
        u = [rng.randrange(169) for _ in range(4)]
        if not any(u) or hermitian(u, u) or u[3] == 0:
            continue
        v = [rng.randrange(169) for _ in range(3)]
        partial = 0
        for i in range(3):
            partial = add(partial, mul(v[i], conj(u[i])))
        v.append(mul(neg(partial), power(conj(u[3]), 167)))
        if hermitian(v, v):
            continue
        if all(mul(u[i], v[j]) == mul(u[j], v[i]) for i in range(4) for j in range(4)):
            continue
        require(hermitian(u, v) == 0 and hermitian(v, u) == 0, "isotropic line")
        column = []
        for four in lifts:
            count = 0
            for p0, q0, x, r0, s0, y in four:
                m11 = add(u[p0], neg(mul(x, u[q0])))
                m12 = add(v[p0], neg(mul(x, v[q0])))
                m21 = add(u[r0], neg(mul(y, u[s0])))
                m22 = add(v[r0], neg(mul(y, v[s0])))
                if m11 == m12 == m21 == m22 == 0:
                    count = None
                    break
                count += add(mul(m11, m22), neg(mul(m12, m21))) == 0
            if count is None:
                break
            column.append(count)
        if len(column) < 147:
            continue
        require(all(sum(column[n] for n in lines) == 2 for lines in special_planes()),
                "the image of a Hermitian line has degree two")
        columns.append(column)
    G = gram()
    augmented = [G[n] + [column[n] for column in columns] for n in range(147)]
    rank_lines = rank_mod(G, 7)
    rank_augmented = rank_mod(augmented, 7)
    require(rank_lines == 48 and rank_augmented == 91, "saturation at 7")
    return {"prime": 13, "hermitian_lines": lines_wanted, "seed": seed,
            "rank_mod_7_of_G": rank_lines, "rank_mod_7_augmented": rank_augmented}


# ---------------------------------------------------------------------------------------
# Stage `finite`.

def jacobi_data(p):
    """Frobenius eigenvalues on primitive H^2 as Jacobi sums in Z[zeta_7], and point counts."""
    generator = next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in sp.primefactors(p - 1)))
    residue = [None] * p
    value = 1
    for exponent in range(p - 1):
        residue[value] = exponent % 7
        value = value * generator % p
    counts = [[[0] * 7 for _ in range(7)] for _ in range(7)]
    for v0 in range(1, p):
        row = counts[residue[v0]]
        for v1 in range(1, p):
            v2 = (1 - v0 - v1) % p
            if v2:
                row[residue[v1]][residue[v2]] += 1
    algebraic = 0
    trace = [0] * 7
    characters = 0
    for a in itertools.product(range(1, 7), repeat=3):
        if sum(a) % 7 == 0:
            continue
        characters += 1
        coefficient = [0] * 7
        for c0 in range(7):
            for c1 in range(7):
                row, base = counts[c0][c1], a[0] * c0 + a[1] * c1
                for c2 in range(7):
                    coefficient[(base + a[2] * c2) % 7] += row[c2]
        trace = [x + y for x, y in zip(trace, coefficient)]
        common = sorted(coefficient)[3]
        deviation = [c - common for c in coefficient if c != common]
        if len(deviation) == 1 and abs(deviation[0]) == p:
            algebraic += 1
    require(characters == 186 and len(set(trace[1:])) == 1, "186 characters with rational total")
    multiplicity = [0] * p
    multiplicity[0] = 1
    for v in range(1, p):
        multiplicity[pow(v, 7, p)] += 1
    powers = [y for y in range(p) if multiplicity[y]]
    pair = [0] * p
    for y0 in powers:
        for y1 in powers:
            pair[(y0 + y1) % p] += multiplicity[y0] * multiplicity[y1]
    affine = sum(pair[w] * pair[(-w) % p] for w in range(p))
    points = (affine - 1) // (p - 1)
    require(points == 1 + p + p * p + trace[0] - trace[1], "Weil's formula")
    present = set(powers)
    off_lines = with_zero = 0
    for y0, y1, y2 in itertools.product(powers, repeat=3):
        y3 = (-(y0 + y1 + y2)) % p
        if y3 not in present or not (y0 or y1 or y2 or y3):
            continue
        y = (y0, y1, y2, y3)
        if any((y[u] + y[v]) % p == 0 and (y[w] + y[t]) % p == 0 for (u, v), (w, t) in PAIRS.values()):
            continue
        weight = multiplicity[y0] * multiplicity[y1] * multiplicity[y2] * multiplicity[y3]
        off_lines += weight
        if 0 in y:
            with_zero += weight
    require(off_lines % (p - 1) == 0, "projective count")
    return {"eigenvalues_p_times_root_of_unity": algebraic, "picard_number_bound": 1 + algebraic,
            "points": points, "off_lines": off_lines // (p - 1), "off_lines_with_zero": with_zero // (p - 1)}


# Plane sextics over F_29 with seventh-order contact along the plane Fermat septic and
# noncollinear contact divisor, as published by the independent contact-divisor search of the
# same wave.  Row j lists the coefficients of x^i y^j for i = 0..6-j, in the affine
# coordinates x = -x0/x2, y = -x1/x2, with constant term one.
CONTACT_SEXTICS = (
    ((1, 2, 20, 28, 20, 2, 1), (2, 9, 16, 13, 20, 27), (20, 16, 3, 16, 20), (28, 13, 16, 1),
     (20, 20, 20), (2, 27), (1,)),
    ((1, 4, 18, 8, 8, 28, 16), (4, 19, 24, 13, 18, 20), (18, 24, 1, 1, 10), (8, 13, 1, 3),
     (8, 18, 10), (28, 20), (16,)),
    ((1, 2, 7, 16, 1, 3, 23), (2, 22, 24, 4, 24, 15), (7, 24, 27, 20, 25), (16, 4, 20, 28),
     (1, 24, 25), (3, 15), (23,)),
)


def plane_projection(s, p):
    """Equation of the plane sextic onto which C_s projects from (0:0:0:1), as the table of
    coefficients of x^i y^j (row j, i = 0..6-j) with constant term one, in the affine
    coordinates x = -x0/x2, y = -x1/x2.  It is the resultant in t = x3 of the two equations."""
    def mul(f, g):
        h = defaultdict(int)
        for (i, j), a in f.items():
            for (k, l), b in g.items():
                h[i + k, j + l] = (h[i + k, j + l] + a * b) % p
        return {m: c for m, c in h.items() if c}

    def lin(*terms):
        h = defaultdict(int)
        for c, f in terms:
            for m, a in f.items():
                h[m] = (h[m] + c * a) % p
        return {m: c for m, c in h.items() if c}

    A = {(0, 0): 1, (1, 0): p - 1, (0, 1): p - 1}      # e1 = A + t
    B = {(1, 1): 1, (1, 0): p - 1, (0, 1): p - 1}      # e2 = B + t A
    D = {(1, 1): 1}                                     # e3 = D + t B
    lam = 2 * s - 1
    A2 = mul(A, A)
    # quadric a t^2 + b t + c and cubic S3 t^3 + S2 t^2 + S1 t + S0; a and S3 are constants
    a, b, c = -s % p, lin((1 - 2 * s, A)), lin((1, B), (-s, A2))
    S3, S2, S1, S0 = -lam % p, lin((-3 * lam, A)), lin((1, B), (-3 * lam, A2)), lin((1, D), (-lam, mul(A, A2)))
    require(a and S3, "leading coefficients of the two equations")
    inverse = pow(a, -1, p)
    q1 = S3 * inverse % p
    q0 = lin((inverse, S2), (-q1 * inverse, b))
    u = lin((1, S1), (-q1, c), (-1, mul(q0, b)))        # cubic = (q1 t + q0) quadric + u t + v
    v = lin((1, S0), (-1, mul(q0, c)))
    R = lin((1, mul(c, mul(u, u))), (-1, mul(b, mul(u, v))), (a, mul(v, v)))
    require(R.get((0, 0), 0) and max(i + j for i, j in R) == 6, "plane projection of C_s")
    unit = pow(R[0, 0], -1, p)
    return tuple(tuple(R.get((i, j), 0) * unit % p for i in range(7 - j)) for j in range(7))


def stage_finite(state):
    classes = classes_from(state)
    nonplanar = {m for m in classes if max(m) < 6}
    x = sp.symbols("x0:4")
    out = {}
    expected = {29: (3129, 0), 71: (9303, 0), 113: (23709, 8232)}
    for p in (29, 71, 113):
        data = jacobi_data(p)
        require(data["eigenvalues_p_times_root_of_unity"] == 90, "Picard number 91 in characteristic p")
        require((data["points"], data["off_lines"]) == expected[p] and data["off_lines_with_zero"] == 0,
                "prime-field point table")
        require(all(p % q for q in (2, 3, 5, 7, 13, 181, 883)), "prime of smooth reduction")
        for s in cubic_roots(p):
            basis = sp.groebner(singular_locus_generators(x, s), x[0], x[1], x[2], modulus=p, order="grevlex")
            require(list(basis.exprs) == [1], "singular reduction of C_s")
        _, orbit = curve_classes(p)
        require(orbit == nonplanar, "incidence vectors in characteristic p")
        data.update({"roots": cubic_roots(p), "smooth_reductions": 3, "classes_match_join": True})
        out[str(p)] = data
    # all prime-field points of the three curves at 29 lie on the surface, hence on its lines
    p = 29
    seventh = [pow(v, 7, p) for v in range(p)]
    points = [(1, a, b, c) for a in range(p) for b in range(p) for c in range(p)]
    points += [(0, 1, b, c) for b in range(p) for c in range(p)] + [(0, 0, 1, c) for c in range(p)] + [(0, 0, 0, 1)]
    require(len(points) == p ** 3 + p ** 2 + p + 1, "points of projective space")
    rational = []
    for s in cubic_roots(p):
        count = 0
        for q in points:
            e1 = sum(q)
            e2 = (e1 * e1 - sum(v * v for v in q)) // 2
            if (e2 - s * e1 * e1) % p:
                continue
            e3 = sum(q[i] * q[j] * q[k] for i, j, k in itertools.combinations(range(4), 3))
            if (e3 - (2 * s - 1) * e1 ** 3) % p:
                continue
            count += 1
            y = [seventh[v] for v in q]
            require(sum(y) % p == 0, "a point of C_s off the surface")
            require(any((y[u] + y[v]) % p == 0 and (y[w] + y[t]) % p == 0 for (u, v), (w, t) in PAIRS.values()),
                    "a prime-field point of C_s off the lines")
        require((count - p - 1) ** 2 <= 64 * p, "Weil bound in genus four")
        rational.append(count)
    out["prime_field_points_of_C_s_at_29"] = rational
    # Projection from (0:0:0:1).  Its deck group is part of the diagonal group, so the 1,029
    # curves have 1,029 / 7 = 147 images: the 49 scalings of three plane sextics.  They contain
    # the noncollinear survivors of the independent contact-divisor search over F_29.
    zeta = next(z for z in range(2, p) if pow(z, 7, p) == 1)
    images, smooth_points = set(), []
    for s, count in zip(cubic_roots(p), rational):
        table = plane_projection(s, p)
        scaled = {tuple(tuple(c * pow(zeta, a * i + b * j, p) % p for i, c in enumerate(row))
                        for j, row in enumerate(table)) for a in range(7) for b in range(7)}
        require(len(scaled) == 49 and not scaled & images, "images of the diagonal translates")
        require(len(scaled & set(CONTACT_SEXTICS)) == 1, "comparison with the contact-divisor search")
        images |= scaled
        smooth = singular = 0
        for u in range(p):
            for v in range(p):
                f = fx = fy = 0
                for j, row in enumerate(table):
                    for i, c in enumerate(row):
                        f += c * u ** i * v ** j
                        fx += i * c * u ** (i - 1) * v ** j if i else 0
                        fy += j * c * u ** i * v ** (j - 1) if j else 0
                if f % p == 0:
                    if fx % p or fy % p:
                        smooth += 1
                    else:
                        singular += 1
        require(smooth == count and singular == 0, "smooth prime-field points of the plane model")
        smooth_points.append(smooth)
    require(len(images) == 147 and set(CONTACT_SEXTICS) <= images, "the 147 plane images")
    out["plane_images_at_29"] = len(images)
    out["smooth_affine_points_of_plane_models_at_29"] = smooth_points
    return out


# ---------------------------------------------------------------------------------------
# Driver, checkpoints and self-test.

STAGES = {
    "lattice": lambda state: stage_lattice(),
    "enumerate": lambda state: stage_enumerate(),
    "join": stage_join,
    "control": lambda state: stage_control(),
    "curves": stage_curves,
    "primitive": lambda state: stage_primitive(),
    "finite": stage_finite,
}


def identity():
    source = Path(__file__).read_bytes()
    return {"pin": PIN, "verifier_sha256": hashlib.sha256(source).hexdigest(),
            "ground_types": GROUND_TYPES, "sympy": sp.__version__}


def result_digest(result):
    return hashlib.sha256(json.dumps(result, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def atomic_checkpoint(path, payload):
    path = Path(path)
    with tempfile.TemporaryDirectory(dir=path.parent, prefix=".checkpoint-") as scratch:
        temporary = Path(scratch) / path.name
        temporary.write_text(json.dumps(payload, sort_keys=True))
        os.replace(temporary, path)


def load_checkpoint(path):
    payload = json.loads(Path(path).read_text())
    require(payload.get("identity") == identity(), "checkpoint was written by a different verifier, pin or backend")
    for name, entry in payload.get("stages", {}).items():
        require(name in STAGES, "unknown stage in checkpoint")
        require(result_digest(entry["result"]) == entry["digest"], f"checkpoint digest mismatch in stage {name}")
    return payload


def timeout(signum, frame):
    raise TimeoutError(f"stage exceeded {STAGE_SECONDS} seconds")


def run(argv):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--stage", default="all", choices=["all"] + list(STAGES))
    parser.add_argument("--checkpoint", help="JSON file updated atomically after every stage")
    parser.add_argument("--resume", action="store_true", help="reuse the completed stages of --checkpoint")
    parser.add_argument("--selftest", action="store_true", help="checkpoint, resume and tamper round trip")
    args = parser.parse_args(argv)
    if args.selftest:
        return selftest()
    if args.resume and not args.checkpoint:
        parser.error("--resume needs --checkpoint")
    MEMO.clear()
    payload = {"identity": identity(), "stages": {}}
    if args.resume and Path(args.checkpoint).exists():
        try:
            payload = load_checkpoint(args.checkpoint)
        except (AssertionError, ValueError, KeyError, TypeError) as error:
            print(f"REJECTED checkpoint, left untouched: {error}")
            return 2
    elif args.resume:
        print("no checkpoint yet, starting from the first stage")
    state = {name: entry["result"] for name, entry in payload["stages"].items()}
    wanted = list(STAGES) if args.stage == "all" else [args.stage]
    signal.signal(signal.SIGALRM, timeout)
    started = time.perf_counter()
    for name in wanted:
        if name in state:
            print(f"{name:10s} reused from checkpoint  {payload['stages'][name]['digest'][:16]}")
            continue
        clock = time.perf_counter()
        signal.alarm(STAGE_SECONDS)
        try:
            result = STAGES[name](state)
        finally:
            signal.alarm(0)
        seconds = time.perf_counter() - clock
        state[name] = result
        payload["stages"][name] = {"result": result, "digest": result_digest(result), "seconds": round(seconds, 3)}
        if args.checkpoint:
            atomic_checkpoint(args.checkpoint, payload)
        print(f"{name:10s} ok  {seconds:6.3f}s  {payload['stages'][name]['digest'][:16]}")
    digests = {name: payload["stages"][name]["digest"] for name in STAGES if name in payload["stages"]}
    print(f"stages {len(wanted)}/{len(wanted)} passed in {time.perf_counter() - started:.3f}s"
          f"  backend {GROUND_TYPES}  sympy {sp.__version__}")
    print("results sha256", result_digest(digests))
    for name in STAGES:
        if name in state and name in wanted:
            summary = {k: v for k, v in state[name].items() if k not in ("canonical", "classes")}
            print(f"  {name}: {json.dumps(summary, sort_keys=True)[:600]}")
    return 0


def quiet(argv):
    buffer = io.StringIO()
    with redirect_stdout(buffer):
        code = run(argv)
    return code, buffer.getvalue()


def selftest():
    started = time.perf_counter()
    # unit controls
    a, b = plucker((0, 0, 0)), plucker((0, 0, 1))
    require(lines_meet_exact(a, b) and not lines_meet_exact(a, plucker((0, 1, 1))), "incidence control")
    require(rank_mod([[1, 2], [2, 4]], 7) == 1 and rank_mod([[1, 2], [2, 5]], 7) == 2, "rank control")
    require(local_smith([[7, 0], [0, 49]], 7, 4) == Counter({1: 1, 2: 1}), "Smith control")
    require(contact([1, 1], [1, 2, 1], 2, 3, 29) == 2, "contact control: one finite and one infinite point")
    try:
        self_intersection([1] + [0] * 146)
    except AssertionError:
        pass
    else:
        raise AssertionError("a vector outside the rational span was accepted")
    with tempfile.TemporaryDirectory() as scratch:
        checkpoint = str(Path(scratch) / "state.json")
        code, _ = quiet(["--stage", "primitive", "--checkpoint", checkpoint])
        require(code == 0, "first stage with a checkpoint")
        first = json.loads(Path(checkpoint).read_text())
        require(list(first["stages"]) == ["primitive"], "one stage stored")
        code, log = quiet(["--stage", "lattice", "--checkpoint", checkpoint, "--resume"])
        require(code == 0 and "reused" not in log, "second stage after an interruption")
        code, log = quiet(["--stage", "primitive", "--checkpoint", checkpoint, "--resume"])
        require(code == 0 and "reused from checkpoint" in log, "completed stage is reused")
        second = json.loads(Path(checkpoint).read_text())
        require(sorted(second["stages"]) == ["lattice", "primitive"], "both stages stored")
        require(second["stages"]["primitive"] == first["stages"]["primitive"], "stored stage unchanged by resume")
        fresh = stage_primitive()
        require(result_digest(fresh) == first["stages"]["primitive"]["digest"], "deterministic stage result")
        tampered = json.loads(Path(checkpoint).read_text())
        tampered["stages"]["primitive"]["result"]["rank_mod_7_augmented"] = 90
        Path(checkpoint).write_text(json.dumps(tampered, sort_keys=True))
        before = Path(checkpoint).read_bytes()
        code, log = quiet(["--stage", "primitive", "--checkpoint", checkpoint, "--resume"])
        require(code == 2 and "REJECTED" in log, "tampered result accepted")
        require(Path(checkpoint).read_bytes() == before, "rejected checkpoint was modified")
        foreign = json.loads(Path(checkpoint).read_text())
        foreign["identity"]["pin"] = "0" * 40
        Path(checkpoint).write_text(json.dumps(foreign, sort_keys=True))
        code, log = quiet(["--stage", "primitive", "--checkpoint", checkpoint, "--resume"])
        require(code == 2 and "REJECTED" in log, "foreign identity accepted")
        Path(checkpoint).write_text("{ not json")
        code, log = quiet(["--stage", "primitive", "--checkpoint", checkpoint, "--resume"])
        require(code == 2 and "REJECTED" in log, "corrupt checkpoint accepted")
        missing = str(Path(scratch) / "absent.json")
        code, log = quiet(["--stage", "primitive", "--checkpoint", missing, "--resume"])
        require(code == 0 and "no checkpoint yet" in log and Path(missing).exists(), "resume without a checkpoint")
    print(f"selftest passed in {time.perf_counter() - started:.3f}s")
    return 0


if __name__ == "__main__":
    sys.exit(run(sys.argv[1:]))
