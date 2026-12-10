#!/usr/bin/env python3
"""Independent exact audit of integral curves of degree at most six on the diagonal septic.

Run a stage or the entire audit with Python 3.12 and SymPy. The projection stage
reads only the pinned coefficient witnesses. No other verifier supplies code or data.
"""
import argparse
import ast
import hashlib
import json
import os
import signal
import sys
import tempfile
import time
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, gcd, prod
from operator import itemgetter
from pathlib import Path


def deadline(signum, frame):
    raise TimeoutError("whole verifier exceeded 15 seconds")


if __name__ == "__main__":
    signal.signal(signal.SIGALRM, deadline)
    signal.alarm(15)

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.matrices import DomainMatrix


PAIRS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))
LABELS = tuple(product(range(3), range(7), range(7)))
PRIMES = (29, 71, 113)
PIN = "f3ca3093023bdca977f7f3d184bda1ae9961954e"
WITNESS = "0c0a06ac94ea1cbdc903dd31093a5500c55cf7f628c1c8545a545960f1de6d05"
MOD7 = bytes(i % 7 for i in range(256))
NEG7 = bytes(-i % 7 for i in range(256))


def check(ok, explanation):
    if not ok:
        raise ValueError(explanation)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def vector_digest(words):
    return sha(b"\n".join(bytes(x + 48 for x in w) for w in sorted(words)))


def roots(p):
    ans = [s for s in range(p) if (7*s**3 - 7*s**2 + 1) % p == 0]
    check(len(ans) == 3, "three distinct parameters")
    return ans


def unity(p):
    z = next(x for x in range(2, p) if pow(x, 7, p) == 1)
    return [pow(z, j, p) for j in range(7)]


def point_key(coords, p):
    scale = pow(next(x for x in coords if x % p), -1, p)
    return tuple(x * scale % p for x in coords)


@cache
def gram():
    p = 29
    mu = unity(p)
    lines = []
    for family, a, b in LABELS:
        i, j, k, l = PAIRS[family]
        points = set()
        for u, v in [(1, t) for t in range(p)] + [(0, 1)]:
            x = [0] * 4
            x[i], x[j], x[k], x[l] = -mu[a]*u, u, -mu[b]*v, v
            points.add(point_key(x, p))
        check(len(points) == 30, "points of a line")
        lines.append(points)
    matrix = [[-5 if i == j else len(x & y) for j, y in enumerate(lines)]
              for i, x in enumerate(lines)]
    check(all(row.count(1) == 26 and sum(row) == 21 for row in matrix), "line incidences")
    return matrix


def echelon(rows, prime, modulus=None, reduced=True):
    """Unit pivots modulo a prime or its square, retaining the unpivoted rows."""
    modulus = modulus or prime
    a = [[x % modulus for x in row] for row in rows]
    pivots = []
    for col in range(len(a[0])):
        r = len(pivots)
        k = next((i for i in range(r, len(a)) if a[i][col] % prime), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        inv = pow(a[r][col], -1, modulus)
        a[r] = [inv * v % modulus for v in a[r]]
        for i in range(0 if reduced else r + 1, len(a)):
            f = a[i][col]
            if i != r and f:
                a[i] = [(x - f*y) % modulus for x, y in zip(a[i], a[r])]
        pivots.append(col)
        if len(pivots) == len(a):
            break
    return a, pivots


@cache
def sections():
    planes, quadrics = [], []
    for family, axis, value in product(range(3), range(2), range(7)):
        planes.append([n for n, (i, a, b) in enumerate(LABELS)
                       if family == i and (a, b)[axis] == value])
    for missing, value in product(range(3), range(7)):
        quadric = []
        for n, (i, a, b) in enumerate(LABELS):
            if i != missing:
                sign = -1 if missing == 2 or (missing == 1 and i == 2) else 1
                if (a + sign*b) % 7 == value:
                    quadric.append(n)
        quadrics.append(quadric)
    return planes, quadrics


def shifted(n, g):
    family, a, b = LABELS[n]
    i, j, k, l = PAIRS[family]
    return 49*family + 7*((a + g[i] - g[j]) % 7) + (b + g[k] - g[l]) % 7


@cache
def basis_indices():
    return echelon(gram(), 29, reduced=False)[1]


def solve_integrally(matrix, rhs):
    num, den = matrix.solve_den(rhs)
    entries = num.to_list()
    check(all(x % den == 0 for row in entries for x in row), "integral basis coordinates")
    return DomainMatrix.from_list([[int(x//den) for x in row] for row in entries], sp.ZZ)


def lattice():
    g = gram()
    b = basis_indices()
    check(len(b) == 91, "independent principal minor")
    minor = [[g[i][j] for j in b] for i in b]
    basis_matrix = DomainMatrix.from_list(minor, sp.ZZ)
    det = int(basis_matrix.det())
    check(det == 7**48, "integral determinant")
    reduced, pivots = echelon(minor, 7, 49, reduced=False)
    tail = [[a//7 for a in row] for row in reduced[len(pivots):]]
    check(all(x % 7 == 0 for row in reduced[len(pivots):] for x in row), "divisible tail")
    first = len(pivots)
    second = len(echelon(tail, 7, reduced=False)[1])
    check((first, second, len(b)-first-second) == (48, 38, 5), "invariant factors")
    planes, quadrics = sections()
    relations = []
    for degree, cuts in ((1, planes), (2, quadrics)):
        for cut in cuts:
            check(len(cut) == 7*degree, "section degree")
            check(all(sum(g[i][j] for i in cut) == degree for j in range(147)), "section class")
            relations.append([int(i in cut) - degree*int(i in planes[0]) for i in range(147)])
    outside = [i for i in range(147) if i not in b]
    cross = DomainMatrix.from_list([[g[i][j] for j in outside] for i in b], sp.ZZ)
    coordinates = solve_integrally(basis_matrix, cross)
    rest = DomainMatrix.from_list([[g[i][j] for j in outside] for i in outside], sp.ZZ)
    check(cross.transpose()*coordinates == rest, "full Gram matrix reconstruction")
    quotient = [[r[i] for i in outside] for r in relations]
    h = hermite_normal_form(sp.Matrix(quotient).T)
    relation_index = int(prod(h.diagonal()))
    rel_basis, rel_pivots = echelon(quotient, 7)
    relation_rank = len(rel_pivots)
    check(h.shape == (56, 56) and relation_index == 7**4 and relation_rank == 52, "integer relation index")
    # Pick an actual integral relation outside the displayed subgroup and a functional detecting it.
    j = next(k for k in range(56) if k not in rel_pivots)
    dual = [int(k == j) for k in range(56)]
    for i, k in enumerate(rel_pivots):
        dual[k] = -rel_basis[i][j] % 7
    check(all(sum(x*y for x,y in zip(row,dual)) % 7 == 0 for row in quotient), "separating functional")
    witness = [0]*147
    witness[outside[j]] = 1
    for i, row in zip(b, coordinates.to_list()):
        witness[i] = -int(row[j])
    check(all(sum(x*y for x,y in zip(witness,row)) == 0 for row in g), "missing integral relation")
    check(sum(witness[i]*v for i,v in zip(outside,dual)) % 7 == 1, "separation of the missing relation")
    # The diagonal group commutes with each subgroup and is transitive on each family.
    for family, (i, j, k, l) in enumerate(PAIRS):
        for origin in (0, 49, 98):
            moves = [shifted(origin, tuple(t if u in (i, j) else 0 for u in range(4)))
                     for t in range(7)]
            block = range(49*family, 49*family+49)
            check(all(sum(g[m][v] for m in moves) + sum(g[origin][m]*g[m][v] for m in block)
                      == 2 for v in range(147)), "translate formula")
    return dict(rank=len(b), determinant=str(det), smith=[48, 38, 5], relation_index=relation_index,
                relation_rank_mod7=relation_rank, full_kernel_rank_mod7=56,
                witness=[[i,x] for i,x in enumerate(witness) if x],
                functional=[[i,x] for i,x in zip(outside,dual) if x])


def saturation():
    # Encode the field by x + y*i, i^2=2, at index x + 13*y.
    field = range(169)
    add = [[(x % 13 + y % 13) % 13 + 13*((x//13 + y//13) % 13) for y in field] for x in field]
    mul = [[(x*y + 2*(x//13)*(y//13)) % 13 + 13*((x*(y//13) + y*(x//13)) % 13)
            for y in field] for x in field]
    conj = [x % 13 + 13*(-(x//13) % 13) for x in field]
    norm = [mul[x][conj[x]] for x in field]
    inv = [0] + [mul[conj[x]][pow(norm[x], -1, 13)] for x in range(1,169)]
    sq = [mul[x][x] for x in field]
    def power(x, n):
        a = 1
        for _ in range(n):
            a = mul[a][x]
        return a
    check(all(power(x, 13) == conj[x] for x in field), "quadratic field involution")
    z = next(x for x in range(2, 169) if power(x, 7) == 1)
    label = {mul[12][power(z, j)]: j for j in range(7)}
    check(len(label) == 7 and set(label) <= set(sq), "split line pullbacks")
    frames = [(a,c,t) for a in range(1,169) for c in range(1,169)
              if (norm[a]+norm[c]) % 13 == 12 for t in range(1,169) if norm[t] == 1]
    basis = basis_indices()
    plane_cuts = sections()[0]
    rows = {}
    def insert(vector):
        v = [vector[j] % 7 for j in basis]
        for j in range(len(v)):
            if v[j]:
                if j not in rows:
                    scale = pow(v[j], -1, 7)
                    rows[j] = [scale*x % 7 for x in v]
                    return True
                f = v[j]
                v = [(x - f*y) % 7 for x, y in zip(v, rows[j])]
        return False
    for j in basis:
        insert(gram()[j])
    initial = len(rows)
    step = 101
    check(gcd(step, len(frames)) == 1, "frame traversal")
    witnesses = []
    for n in range(len(frames)):
        a, c, t = frames[(n*step) % len(frames)]
        b, d = mul[12][mul[t][conj[c]]], mul[t][conj[a]]
        count = [0]*147
        for u, v in [(1, v) for v in field] + [(0, 1)]:
            y = (u, v, add[mul[a][u]][mul[b][v]], add[mul[c][u]][mul[d][v]])
            check(sum(norm[h] for h in y) % 13 == 0, "isotropic graph")
            if 0 in y:
                continue
            x = [sq[h] for h in y]
            for family, (i,j,k,l) in enumerate(PAIRS):
                left = label.get(mul[x[i]][inv[x[j]]])
                right = label.get(mul[x[k]][inv[x[l]]])
                if left is not None and right is not None:
                    count[49*family+7*left+right] += 1
        check(all(sum(count[j] for j in cut) == 2 for cut in plane_cuts), "conic plane degrees")
        if insert(count):
            witnesses.append([a,c,t])
        if len(rows) == len(basis):
            break
    check((initial, len(rows), len(witnesses)) == (48, 91, 43), "no index-seven extension")
    return dict(initial=initial, augmented=len(rows), graphs_tested=n+1, independent_graphs=witnesses)


def code_checks(generators):
    """One systematic equation per nonpivot coordinate, in coordinate order."""
    reduced, pivots = echelon(generators, 7)
    lookup = {v: i for i, v in enumerate(pivots)}
    width = len(generators[0])
    free = [j for j in range(width) if j not in lookup]
    columns = []
    for j in range(width):
        if j in lookup:
            column = [reduced[lookup[j]][k] for k in free]
        else:
            column = [int(j == k)*6 for k in free]
        columns.append([int.from_bytes(bytes(v*x % 7 for x in column), "little") for v in range(7)])
    return free, columns


def pack_sum(tables, word, width):
    # Callers have at most 21 pivot columns and one free entry per byte.
    total = sum(t[v] for t, v in zip(tables, word))
    return total.to_bytes(width, "little").translate(MOD7)


@cache
def cell_maps():
    return [itemgetter(*(7*((u*a+v) % 7)+(u*b+w) % 7 for a, b in product(range(7), repeat=2)))
            for u, v, w in product(range(1,7), range(7), range(7))]


ORDER = (0, 1, 3, 2, 6, 4, 5)


@cache
def grid_checks():
    order = [7*r+c for r in ORDER for c in range(7)]
    systems = [code_checks([[row[49*i+k] for k in order] for row in gram()]) for i in range(3)]
    check(systems[0] == systems[1] == systems[2], "identical projected codes")
    free, tables = systems[0]
    check(len(free) == 28, "projected dimension 21")
    for u, v, w in ((1,1,0),(1,0,1),(3,0,0)):
        perm = [7*((u*(k//7)+v) % 7)+(u*(k%7)+w) % 7 for k in order]
        for col in gram():
            image = [col[k] % 7 for k in perm]
            check(not any(pack_sum(tables, image, len(free))), "grid symmetry")
    return free, tables


def grid_candidates(d):
    # Stars and bars gives the entire alphabet of rows.
    rows = []
    for cuts in combinations(range(d+6), 6):
        bounds = (-1, *cuts, d+6)
        rows.append(bytes(b-a-1 for a, b in zip(bounds, bounds[1:])))
    cost = lambda w: sum(x*(x-1)//2 for x in w)
    rows.sort(key=lambda w: (cost(w), w))
    check(len(rows) == comb(d+6,6), "full row alphabet")
    budget = (d-1)**2
    free, tables = grid_checks()
    width = len(free)
    offsets = [sum(j < 7*r for j in free) for r in range(8)]
    mask = [(1 << (8*(b-a)))-1 for a, b in zip(offsets, offsets[1:])]
    weights = [cost(w) for w in rows]
    columns = [int.from_bytes(w, "little") for w in rows]
    units7 = int.from_bytes(b"\x01"*7, "little")
    units = int.from_bytes(b"\x01"*width, "little")
    buckets, effects = [], []
    for r in range(7):
        by_key, tail = defaultdict(list), []
        for index, row in enumerate(rows):
            effect = pack_sum(tables[7*r:7*r+7], row, width)
            own = effect[offsets[r]:offsets[r+1]].translate(NEG7)
            by_key[int.from_bytes(own, "little")].append(index)
            tail.append(int.from_bytes(effect[offsets[r+1]:], "little") << (8*offsets[r+1]))
        buckets.append(by_key)
        effects.append(tail)
    firsts = []
    for i, row in enumerate(rows):
        if weights[i] > budget//7:
            break
        if all(row <= bytes(row[(u*j+v) % 7] for j in range(7))
               for u in range(1,7) for v in range(7)):
            firsts.append(i)
    orbit_reps, chosen = [], [b""]*7
    ceiling_offset = (7-d)*units7
    high = 8*units7
    def visit(r, pending, col, used, floor):
        if r == 7:
            check(col == d*units7, "integer column degrees")
            orbit_reps.append(b"".join(chosen))
            return
        key = (pending >> (8*offsets[r])) & mask[r]
        for idx in buckets[r].get(key, ()):
            c = weights[idx]
            if c < floor:
                continue
            if used+c+(6-r)*floor > budget:
                break
            nxt = col+columns[idx]
            if (nxt+ceiling_offset) & high:
                continue
            updated = pending+effects[r][idx]
            # Each byte is between 0 and 12. Subtract seven from exactly the bytes >= 7.
            updated -= 7*(((updated+units) >> 3) & units)
            chosen[ORDER[r]] = rows[idx]
            visit(r+1, updated, nxt, used+c, floor)
    for i in firsts:
        chosen[0] = rows[i]
        visit(1, effects[0][i], columns[i], weights[i], weights[i])
    moves = cell_maps()
    return {bytes(f(w)) for w in orbit_reps for f in moves}


@cache
def triple_checks():
    free, tables = code_checks(gram())
    cuts = [sum(j < end for j in free) for end in (49,98,147)]
    check(cuts == [28,61,99], "full systematic syndrome dimensions")
    return cuts, tables


def join_grids(grids, d):
    cuts, tables = triple_checks()
    a, b, w = cuts
    moments = [(1 << (8*((i-j) % 7))) + (1 << (8*(7+(i+j) % 7)))
               for i, j in product(range(7), repeat=2)]
    target = int.from_bytes(bytes([2*d])*7, "little")
    low = (1 << 56)-1
    blocks = [tables[r:r+49] for r in (0,49,98)]
    first, second, third = [], defaultdict(list), defaultdict(list)
    for m in grids:
        sums = sum(x*y for x, y in zip(m, moments))
        if max(sums.to_bytes(14, "little")) > 2*d:
            continue
        diag, anti = sums & low, sums >> 56
        s0, s1, s2 = [pack_sum(block, m, w) for block in blocks]
        check(not any(s0[:a]) and not any(s1[:a]) and not any(s2[:b]), "triangular syndrome")
        first.append((m, target-diag, target-anti, s0[a:b], int.from_bytes(s0[b:], "little")))
        second[diag, s1[a:b].translate(NEG7)].append((m, target-anti, int.from_bytes(s1[b:], "little")))
        third[diag, anti, s2[b:].translate(NEG7)].append(m)
    out = set()
    for m0, diag1, diag2, mid, end in first:
        for m1, anti2, add in second.get((diag1,mid), ()):
            required = (end+add).to_bytes(w-b, "little").translate(MOD7)
            for m2 in third.get((diag2,anti2,required), ()):
                out.add(m0+m1+m2)
    return out


def geometric_quartics():
    g = gram()
    quartics = set()
    for t in product(range(7), repeat=3):
        i,j,k = (shifted(n, (*t,0)) for n in (0,49,98))
        quartics.add(bytes(1-u-v-w for u,v,w in zip(g[i],g[j],g[k])))
    return quartics


def enumeration():
    counts, hashes = [], []
    for d in range(1, 7):
        grids = grid_candidates(d)
        words = join_grids(grids, d)
        counts.append([len(grids), len(words)])
        hashes.append(vector_digest(words))
        if d == 4:
            check(words == geometric_quartics(), "all quartic classes")
        if d == 6:
            plane = {bytes(1-x for x in row) for row in gram()}
            space = words-plane
            check(len(plane & words) == 147 and all(Counter(m) == {0:72,1:24,2:51} for m in space),
                  "plane and space class patterns")
            check(space == curve_words(29), "exhausted vectors equal the actual curves as sets")
            check(vector_digest(space) == SPACE_DIGEST, "geometric space-class receipt")
            grid_hash = vector_digest(grids)
    check(counts == [[14,0],[91,0],[364,0],[1260,343],[6902,0],[28483,1176]], "degree census")
    return dict(counts=counts, class_digests=hashes, sextic_grid_digest=grid_hash,
                space_digest=vector_digest(space))


SPACE_DIGEST = "a21eef3854741591ba87dfaab0c16e0c078ed670740216ea7b39a1133696c548"


def equations():
    s, h, v, t = sp.symbols("s h v t")
    f = 7*s**3-7*s**2+1
    coeff = [1, -h, s*h**2, -(2*s-1)*h**3, v]
    powers = [0]
    for n in range(1,8):
        own = n*coeff[n] if n <= 4 else 0
        powers.append(sp.expand(-own-sum(coeff[k]*powers[n-k] for k in range(1,min(n,5)))))
    check(sp.expand(powers[7]-f*h**7) == 0 and sp.discriminant(f,s) == 49, "septic identity")
    phi = sp.Poly(sum(t**j for j in range(7)),t)
    conjugates = [sp.Poly(t**j+t**((-j) % 7)-t**((2*j) % 7)-t**((-2*j) % 7),t).rem(phi)
                  for j in (1,2,3)]
    check(all((u**3-7*u+7).rem(phi).is_zero for u in conjugates), "exact reciprocal parameters")
    signatures = set()
    for u in conjugates:
        off = [((2-u)*sp.Poly(t**j,t)).rem(phi) for j in range(7)]
        for a,b,c in product(range(7),repeat=3):
            signature = (2*a % 7,2*b % 7,2*c % 7,tuple(off[(a+b) % 7].all_coeffs()))
            signatures.add(signature)
    check(len(signatures) == 1029, "distinct normalized quadrics over the cyclotomic field")
    quad = int(sp.resultant(f, 8*s-3, s))
    # A rank drop forces at most two coordinate values. Normalize the repeated value to one.
    eliminate = []
    for x in ((1,1,1,t), (1,1,t,t)):
        e1 = sum(x)
        e2 = sum(prod(pair) for pair in combinations(x,2))
        e3 = sum(prod(triple) for triple in combinations(x,3))
        rel = sp.expand(e1**3-2*e1*e2+e3)
        if x[2] == t:
            check(e2.subs(t,-1) == -2, "discarded two-pair point")
            rel = sp.div(rel, 2*(t+1), t)
            check(rel[1] == 0, "exact two-pair division")
            rel = rel[0]
        eliminate.append(abs(int(sp.resultant(sum(y**7 for y in x), rel, t))))
    check(quad == -197 and eliminate == [10228672, 2028], "smoothness resultants")
    check(all(quad % p and all(n % p for n in eliminate) for p in PRIMES), "good reductions")
    return dict(restriction=str(f*h**7), cubic_disc=49, quadric_resultant=quad, quadrics=len(signatures),
                repeated_coordinate_resultants=eliminate, degree=2*3, genus=1+(2+3-4)*6//2)


def pencil():
    t,u,x,y = sp.symbols("t u x y")
    critical = sp.div(t**6-1, t+1, t)[0]
    values = sp.resultant(critical, u-(1+t)**6, t)
    check(sp.expand(values-(u-64)*(u-1)**2*(u+27)**2) == 0, "pencil critical values")
    weights = {64:1, 1:2, -27:2}
    nodes = Counter()
    for a,b in product(weights,repeat=2):
        nodes[-Fraction(a,b)] += weights[a]*weights[b]
    out = {}
    for p in (0,*PRIMES):
        table = Counter()
        for ratio, n in nodes.items():
            key = ratio if p == 0 else ratio.numerator*pow(ratio.denominator,-1,p) % p
            table[key] += n
        check(sorted(table.values()) == [2,2,2,2,4,4,9], "separated singular pencil members")
        out[str(p)] = {str(k):n for k,n in sorted(table.items())}
    # Symmetric in the three residual plane coordinates, so z=1 covers smoothness up to permutation.
    z = sp.Symbol("z")
    e, b = x+y+z, x*y+y*z+z*x
    quartic = (e**2-b)**2 + e*x*y*z
    check(sp.expand(e**7-x**7-y**7-z**7-7*(x+y)*(y+z)*(z+x)*quartic) == 0, "quartic section")
    partials = [sp.diff(quartic, a).subs(z,1) for a in (x,y,z)]
    for p in (0,*PRIMES):
        options = {"modulus":p} if p else {"domain":sp.QQ}
        check(sp.groebner(partials,x,y,**options).exprs == [1], "geometric quartic smoothness")
    return dict(nodes=out, smooth_quartics=343, integral_plane_genera=[6,8,10])


def picard():
    out = {}
    for p in PRIMES:
        # Reduce binary character sums at an embedding of the seventh roots into the prime field.
        chi = [[pow(x,a*((p-1)//7),p) for x in range(p)] for a in range(1,7)]
        pair = {(a,b): sum(chi[a-1][x]*chi[b-1][(1-x) % p] for x in range(p)) % p
                for a,b in product(range(1,7),repeat=2)}
        count, other = 0, 0
        for a,b,c in product(range(1,7),repeat=3):
            if (a+b+c) % 7 == 0:
                continue
            residues = []
            for t in range(1,7):
                i,j,k = ((t*x) % 7 for x in (a,b,c))
                h = (i+j) % 7
                residues.append((pair[i,j]*pair[h,k]) % p if h else 0)
            split = any((i+j) % 7 == 0 for i,j in combinations((a,b,c),2))
            check(split == (not any(residues)), "unaccounted divisible character sum")
            count += split
            other += not split
        n = Counter(pow(x,7,p) for x in range(p))
        surface = off = 0
        for a,b,c in product(n,repeat=3):
            d = -(a+b+c) % p
            weight = n[a]*n[b]*n[c]*n[d]
            surface += weight
            if all((a+v) % p for v in (b,c,d)):
                off += weight
        check((surface-1) % (p-1) == off % (p-1) == 0, "projectivization")
        check((count,other) == (90,96), "geometric Picard upper bound")
        out[str(p)] = dict(characters=[count,other], geometric_rank=1+count,
                           points=(surface-1)//(p-1), off_lines=off//(p-1))
    check([(v["points"],v["off_lines"]) for v in out.values()] == [(3129,0),(9303,0),(23709,8232)],
          "projective point controls")
    return out


@cache
def curve_seed(p,s):
    t = sp.Symbol("t")
    mu = unity(p)
    block = []
    for a,b in product(mu,repeat=2):
        A,B,U,V = 1-a, 1-b, -a, -b
        # Ascending coefficients on [-a:1:-bt:t], with the point at infinity retained.
        q = [U-s*A*A, (1-2*s)*A*B, V-s*B*B]
        v = 2*s-1
        k = [-v*A**3, U*B-3*v*A*A*B, A*V-3*v*A*B*B, -v*B**3]
        q,k = (sp.Poly.from_list(list(reversed(h)),t,modulus=p) for h in (q,k))
        check(not (q.is_zero and k.is_zero), "line component")
        if q.is_zero or k.is_zero:
            mult = 3 if q.is_zero else 2
        else:
            mult = q.gcd(k).degree()+min(2-q.degree(),3-k.degree())
        block.append(mult)
    return bytes(block*3)


@cache
def curve_words(p):
    moves = [itemgetter(*(shifted(j,(*g,0)) for j in range(147))) for g in product(range(7),repeat=3)]
    curves = set()
    for s in roots(p):
        base = curve_seed(p,s)
        orbit = {bytes(move(base)) for move in moves}
        check(len(orbit) == 343 and not orbit & curves, "distinct diagonal orbits")
        curves.update(orbit)
    return curves


def incidence_orbits():
    out = {}
    for p in PRIMES:
        curves = curve_words(p)
        receipt = vector_digest(curves)
        check(receipt == SPACE_DIGEST and curves == curve_words(29), "same geometric class set at every prime")
        out[str(p)] = dict(roots=roots(p), orbit_sizes=[343]*3, vectors=receipt)
    # Recover integral coordinates and squares of every geometric type from the principal Gram matrix.
    g, b = gram(), basis_indices()
    words = [g[0], min(geometric_quartics()), [1-x for x in g[0]], *[curve_seed(29,s) for s in roots(29)]]
    matrix = DomainMatrix.from_list([[g[i][j] for j in b] for i in b], sp.ZZ)
    rhs = DomainMatrix.from_list([[w[i] for w in words] for i in b], sp.ZZ)
    coordinates = solve_integrally(matrix, rhs)
    all_lines = DomainMatrix.from_list([[row[j] for j in b] for row in g], sp.ZZ)
    check(all_lines*coordinates == DomainMatrix.from_list(list(zip(*words)), sp.ZZ), "all 147 intersections")
    intersections = rhs.transpose()*coordinates
    squares = [int(row[i]) for i,row in enumerate(intersections.to_list())]
    check(squares == [-5,-8,0,-12,-12,-12], "geometric class squares")
    out["squares"] = squares
    return out


MONOMIALS = [(i,j) for j in range(7) for i in range(7-j)]


def fibre_equations(s, X, Y, Z, p):
    a, b, c = X+Y+Z, X*Y+X*Z+Y*Z, X*Y*Z
    v = 2*s-1
    q = [-s, (1-2*s)*a, b-s*a*a]
    k = [-v, -3*v*a, b-3*v*a*a, c-v*a**3]
    return [i % p for i in q], [i % p for i in k]


def projection(s,p):
    data = []
    for x,y in MONOMIALS:
        q,k = fibre_equations(s,-x,-y,1,p)
        syl = [q+[0,0], [0]+q+[0], [0,0]+q, k+[0], [0]+k]
        result = int(DomainMatrix.from_list(syl,sp.ZZ).det()) % p
        data.append([pow(x,i,p)*pow(y,j,p) % p for i,j in MONOMIALS]+[result])
    reduced, pivots = echelon(data,p)
    check(pivots == list(range(28)), "unique interpolation of a sextic")
    norm = pow(reduced[0][-1],-1,p)
    return tuple(row[-1]*norm % p for row in reduced)


def projection_counts(s,p,coeff):
    square_roots = defaultdict(list)
    for t in range(p):
        square_roots[t*t % p].append(t)
    powers = [[pow(x,i,p) for i in range(7)] for x in range(p)]
    space = smooth = singular = infinity = 0
    # The homogeneous plane variables are [-X:-Y:Z] in the terminal coefficient table.
    points = [(x,y,1) for x,y in product(range(p),repeat=2)] + [(1,y,0) for y in range(p)] + [(0,1,0)]
    inverse = pow(-2*s,-1,p)
    for x,y,z in points:
        q,k = fibre_equations(s,-x,-y,z,p)
        A,B,C = q
        fibre = 0
        for r in square_roots.get((B*B-4*A*C) % p, ()):
            t = (r-B)*inverse % p
            fibre += (((k[0]*t+k[1])*t+k[2])*t+k[3]) % p == 0
        space += fibre
        xp,yp,zp = powers[x],powers[y],powers[z]
        value = sum(c*xp[i]*yp[j]*zp[6-i-j] for c,(i,j) in zip(coeff,MONOMIALS))
        if value % p:
            check(fibre == 0, "rational lift outside resultant")
            continue
        dx = sum(i*c*xp[i-1]*yp[j]*zp[6-i-j] for c,(i,j) in zip(coeff,MONOMIALS) if i)
        dy = sum(j*c*xp[i]*yp[j-1]*zp[6-i-j] for c,(i,j) in zip(coeff,MONOMIALS) if j)
        dz = sum((6-i-j)*c*xp[i]*yp[j]*zp[5-i-j] for c,(i,j) in zip(coeff,MONOMIALS) if i+j<6)
        if dx % p or dy % p or dz % p:
            check(fibre == 1, "smooth plane point must lift uniquely")
            smooth += 1
        else:
            singular += 1
        infinity += z == 0
    return [space,smooth,singular,infinity]


def witness_bytes():
    path = Path(__file__).resolve().parents[1]/"lean_direct"/"Wave11_Wall2_X7_QuadricSextics_And_Rigidity.lean"
    raw = path.read_bytes()
    check(sha(raw) == WITNESS, "pinned terminal coefficient witnesses")
    return raw


def projections():
    part = witness_bytes().decode().split("def witnesses :",1)[1].split(":= ",1)[1].split("set_option",1)[0]
    archive = [tuple(x for row in rows for x in row) for rows,_ in ast.literal_eval(part.strip())]
    check(len(archive) == 10 and all(len(row) == 28 for row in archive), "ten terminal rows")
    out = {}
    for p in PRIMES:
        models, data = set(), []
        for s in roots(p):
            coeff = projection(s,p)
            orbit = {tuple(c*pow(u,i,p)*pow(v,j,p) % p for c,(i,j) in zip(coeff,MONOMIALS))
                     for u,v in product(unity(p),repeat=2)}
            check(len(orbit) == 49 and not orbit & models, "plane orbit size")
            models.update(orbit)
            counts = projection_counts(s,p,coeff)
            row = dict(parameter=s, point_counts=counts)
            if p == 29:
                matches = [i for i,h in enumerate(archive,1) if h in orbit]
                check(len(matches) == 1 and counts[:3] == [54,54,0], "contact equation and smooth points")
                row["terminal_row"] = matches[0]
            data.append(row)
        check(len(models) == 147, "distinct projection images")
        out[str(p)] = data
    check([r["terminal_row"] for r in out["29"]] == [6,1,2], "terminal row correspondence")
    return out


STAGES = dict(lattice=lattice, saturation=saturation, enumeration=enumeration, equations=equations,
              pencil=pencil, picard=picard, incidences=incidence_orbits, projections=projections)


def atomic_state(path, state):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False, prefix=".septic-state-") as f:
        staged = Path(f.name)
        try:
            f.write(canonical(state))
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            staged.unlink(missing_ok=True)
            raise
    try:
        os.replace(staged, path)
    finally:
        staged.unlink(missing_ok=True)


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=["all",*STAGES], default="all")
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    started = time.perf_counter()
    token = dict(pin=PIN, verifier=sha(Path(__file__).read_bytes()), sympy=sp.__version__,
                 ground=str(GROUND_TYPES), witnesses=sha(witness_bytes()))
    requested = os.environ.get("SYMPY_GROUND_TYPES")
    if requested in ("flint", "python"):
        check(requested == token["ground"], "requested arithmetic backend unavailable")
    print(f"ground={GROUND_TYPES} sympy={sp.__version__}")
    with tempfile.TemporaryDirectory() as scratch:
        path = args.checkpoint or Path(scratch)/"state.json"
        if args.resume:
            check(args.checkpoint and path.is_file(), "resume needs an existing checkpoint")
            state = json.loads(path.read_bytes())
            check(state["identity"] == token, "checkpoint provenance mismatch")
            results = state["results"]
            check(set(results) <= STAGES.keys() and sha(canonical(results)) == state["receipt"],
                  "checkpoint data mismatch")
            for name, result in results.items():
                check(sha(canonical(result)) == RECEIPTS[name], "unexpected cached result")
        else:
            check(not path.exists(), "existing checkpoint requires resume")
            results = {}
        for name in STAGES if args.stage == "all" else [args.stage]:
            if name in results:
                print(f"{name} reused")
                continue
            before = time.perf_counter()
            result = STAGES[name]()
            digest = sha(canonical(result))
            check(digest == RECEIPTS[name], f"unexpected result in {name}")
            results[name] = result
            atomic_state(path, dict(identity=token, results=results, receipt=sha(canonical(results))))
            print(f"{name} {time.perf_counter()-before:.3f}s {digest}")
        print(f"results_sha256={sha(canonical(results))} elapsed={time.perf_counter()-started:.3f}s")
    signal.alarm(0)


RECEIPTS = {
    "lattice": "2fbac9f0f6823aff9b1441b6754e44a407208f9f45a48dccaf3e493599fede56",
    "saturation": "f5e682c9b72251d99b967a5754878fa57e58d8fb9c6e388317f5a5178e9d7aec",
    "enumeration": "f4238ddc906509240e12737457b64030dcab0407c3f68ddeccbef9068eb833fc",
    "equations": "d1c00e5a24c22079c4028689aefd7b29dab8fa6fdced5db4111bd2fc51fe94f8",
    "pencil": "12a64a9ac2b3d9ee03be98306ba7817c1b4ce87920dec4223e9f9386d3e2cc3d",
    "picard": "f5398e1fa6280cc67c1bbef165f3b82eda6724ea4c6fc870069782486e018667",
    "incidences": "05b62b565374f1886ac8b4fd12513d818c24872d76b007b9e1474a15ebc493cf",
    "projections": "04deac970c6bbdde0856daf147e88406c8cdbc266f6afa4e7448bc9602101ee0",
}


if __name__ == "__main__":
    try:
        run()
    except (ValueError, OSError, KeyError, TypeError, TimeoutError) as error:
        sys.exit(str(error))
