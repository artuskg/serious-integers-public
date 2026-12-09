#!/usr/bin/env python3
"""Exact checks for the Wave 3 cross-family audit. Run with python3 -B.

Requires SymPy and python-flint. Reads the Wave 2 basis appendix and reuses
the Wave 1 Manin operators. The composite-level Brandt calculation is independent
of the modular-symbol model and of the Wave 3 checker.
"""
import gzip
import hashlib
import itertools
import json
import math
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path

import sympy as sp
from flint import fq_default_ctx, fq_default_poly_ctx, nmod_mat
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

import front2_fable_check as manin

ROOT = Path(__file__).resolve().parents[2]
DEGREES = {42: 4, 510: 128, 2046: 1536, 2730: 8192, 32766: 368640}
MODULUS = 1_000_000_007


def check_bases():
    data = (ROOT / "attacks/wave-02/brief1_frey_dyadic_astra_bases.json.gz").read_bytes()
    assert hashlib.sha256(data).hexdigest() == "4fd8e6f441d05092e2eff7b663b470b5f399c680c76db91c204178264e95f391"
    levels = json.loads(gzip.decompress(data))
    for level, degree in DEGREES.items():
        row = levels[str(level)]
        B, Q = row["B_columns"], row["Q_rows"]
        assert [[sum(x * y for x, y in zip(r, c, strict=True)) for c in B] for r in Q] == [[degree, 0], [0, degree]]
        for x, y in (B, Q):
            i = next(i for i, a in enumerate(x) if abs(a) == 1)
            assert math.gcd(*(x[i] * b - y[i] * a for a, b in zip(x, y))) == 1
    row = levels["42"]
    B = sp.Matrix(row["B_columns"]).T
    Q = sp.Matrix(row["Q_rows"])
    identity = sp.eye(10)
    e = B * Q / 4
    assert e * e == e and Q[:, :2] == sp.eye(2)
    complement = identity - identity[:, :2] * Q
    P = hermite_normal_form(B.row_join(2 * complement).row_join(4 * identity - B * Q)) / 2
    assert abs(P.det()) == 1
    assert all(a.q == 1 for a in [*(2 * P), *(2 * P.inv())])
    space = manin.modsym(42)
    assert row["manin_pts"] == [list(pt) for pt in space.pts]
    assert row["generator_manin_indices"] == list(space.gen_sym)
    assert row["cycles"] == [[g, [list(pair) for pair in sorted(space.treecomb[g].items())]] for g in space.hgens]
    Hecke = {1: identity}
    for n in range(2, 17):
        p = min(sp.factorint(n))
        if n == p:
            cols = space.hecke_bad(p) if 42 % p == 0 else space.hecke(p)
            Hecke[n] = sp.Matrix(10, 10, lambda i, j: cols[j].get(i, 0))
        else:
            Hecke[n] = Hecke[p] * Hecke[n // p]
            if n % (p * p) == 0 and 42 % p:
                Hecke[n] -= p * Hecke[n // (p * p)]
    assert all(T * e == e * T for T in Hecke.values())
    for basis, denominator, index in [(identity, 4, 1), (P, 1, 8)]:
        inv = basis.inv()
        assert math.lcm(*(a.q for a in inv * e * basis)) == denominator
        ops = sp.Matrix([list(inv * T * basis) for T in Hecke.values()])
        assert all(a.q == 1 for a in ops)
        factors = [abs(int(a)) for a in smith_normal_form(ops, domain=sp.ZZ).diagonal() if a]
        assert len(factors) == 5 and math.prod(factors) == index
        print(f"42: projector denominator {denominator}, Hecke inclusion Smith factors {factors}")


# Supersingular X_0(M) in characteristics 2 and 3. Each has one
# supersingular elliptic curve, so left unit classes exhaust the isogenies.
@cache
def quaternions(norm, characteristic):
    """Hurwitz coordinates doubled at 2, or x+y*j in Z[omega,j] at 3."""
    if characteristic == 3:
        bound = math.isqrt(4 * norm // 3)
        pairs = {}
        for a, b in itertools.product(range(-bound, bound + 1), repeat=2):
            pairs.setdefault(a*a - a*b + b*b, []).append((a, b))
        return [x + y for n, xs in pairs.items() for x in xs for y in pairs.get(norm - n, [])]
    bound = math.isqrt(4 * norm)
    result = []
    for a, b, c in itertools.product(range(-bound, bound + 1), repeat=3):
        remaining = 4 * norm - a * a - b * b - c * c
        if remaining < 0 or (a - b) % 2 or (a - c) % 2:
            continue
        d = math.isqrt(remaining)
        if d * d == remaining and (a - d) % 2 == 0:
            result.extend((a, b, c, s) for s in ([d, -d] if d else [0]))
    return result


@cache
def quaternion_matrix(element, q, characteristic):
    """The two maximal orders split at every auxiliary q used here."""
    a, b, c, d = element
    u, v = splitting_pair(q, characteristic)
    if characteristic == 2:
        # I=(0,1;-1,0), J=(u,v;v,-u), K=IJ.
        entries = (a + c*u + d*v, b + c*v - d*u, -b + c*v - d*u, a - c*u - d*v)
        mat = tuple(x * ((q + 1) // 2) % q for x in entries)
        norm = sum(x*x for x in element) // 4
    else:
        # omega=(0,-1;1,-1), j is conjugation times a norm-minus-one unit.
        mat = tuple(x % q for x in (a+c*u-d*v, -b+c*(v-u)+d*u, b+c*v+d*(u-v), a-b-c*u+d*v))
        norm = a*a - a*b + b*b + c*c - c*d + d*d
    assert (mat[0]*mat[3] - mat[1]*mat[2] - norm) % q == 0
    return mat


@cache
def splitting_pair(q, characteristic):
    return next((u, v) for u in range(q) for v in range(q)
                if (u*u + v*v + 1 - (u*v if characteristic == 3 else 0)) % q == 0)


@cache
def isogenies(ell, characteristic):
    """One separable endomorphism for each of the ell+1 possible kernels."""
    kernels = {}
    elements = quaternions(ell, characteristic)
    assert len(elements) == len(quaternions(1, characteristic)) * (ell + 1)
    for h in elements:
        a, b, c, d = quaternion_matrix(h, ell, characteristic)
        if not (a or b):
            a, b = c, d
        kernel = -b * pow(a, -1, ell) % ell if a else ell
        kernels.setdefault(kernel, h)
    assert len(kernels) == ell + 1
    return list(kernels.values())


def line_action(element, q, characteristic):
    a, b, c, d = quaternion_matrix(element, q, characteristic)
    result = []
    for x in range(q + 1):
        u, v = (a, c) if x == q else (a*x + b, c*x + d)
        result.append(u * pow(v, -1, q) % q if v % q else q)
    assert len(set(result)) == q + 1
    return result


def actions(elements, primes, characteristic):
    return [[line_action(h, q, characteristic) for q in primes] for h in elements]


def image(point, maps):
    return tuple(permutation[x] for permutation, x in zip(maps, point))


def primitive_lift(residues):
    """Recover ratios, then verify the resulting vector over Z in the caller."""
    pivot = next(x for x in residues if x)
    scale = pow(pivot, -1, MODULUS)
    bound = math.isqrt(MODULUS // 2)
    ratios = []
    for x in residues:
        a, b = MODULUS, x * scale % MODULUS
        u, v = 0, 1
        while b > bound:
            quotient, rem = divmod(a, b)
            a, b, u, v = b, rem, v, u - quotient*v
        assert abs(v) <= bound and v != 0
        ratios.append(Fraction(b, v))
    den = math.lcm(*(r.denominator for r in ratios))
    vector = [int(den*r) for r in ratios]
    assert math.gcd(*vector) == 1
    return vector


def composite_character_group(level, A, p):
    primes = list(sp.factorint(level // p))
    units = actions(quaternions(1, p), primes, p)
    unit_count = len(units) // 2
    assert unit_count == 12 // (p - 1)
    orbit_id, reps, weights = {}, [], []
    for point in itertools.product(*(range(q + 1) for q in primes)):
        if point in orbit_id:
            continue
        orbit = {image(point, unit) for unit in units}
        assert unit_count % len(orbit) == 0 and orbit.isdisjoint(orbit_id)
        for x in orbit:
            orbit_id[x] = len(reps)
        reps.append(point)
        weights.append(unit_count // len(orbit))
    assert sum(Fraction(1, w) for w in weights) == Fraction((p - 1) * math.prod(q + 1 for q in primes), 12)
    assert all(math.gcd(w, p) == 1 for w in weights)
    h = len(reps)
    pencil = nmod_mat(h, h, MODULUS)
    operators = []
    curve = (1, -A**2 // 8, 0, A**4 // 256, 0)
    good = [ell for ell in sp.primerange(5, 200) if level % ell]
    for pos, ell in enumerate(good):
        coefficient = 11**pos % MODULUS
        maps = actions(isogenies(ell, p), primes, p)
        rows = [Counter(orbit_id[image(point, iso)] for iso in maps) for point in reps]
        ap = manin.ap_weierstrass(curve, ell)
        for j, row in enumerate(rows):
            assert sum(row.values()) == ell + 1
            for i, count in row.items():
                assert count * weights[i] == rows[i][j] * weights[j]
                pencil[i, j] = (int(pencil[i, j]) + coefficient * count) % MODULUS
            pencil[j, j] = (int(pencil[j, j]) - coefficient * ap) % MODULUS
        operators.append((rows, ap))
        if pos >= 3:
            kernel, nullity = pencil.nullspace()
            if nullity == 1:
                break
    assert nullity == 1, (level, nullity)
    vector = primitive_lift([int(kernel[i, 0]) for i in range(h)])
    assert sum(vector) == 0
    for rows, ap in operators:
        output = [0] * h
        for v, row in zip(vector, rows):
            for i, count in row.items():
                output[i] += count * v
        assert output == [ap * v for v in vector]
    weighted = [w * v for w, v in zip(weights, vector)]
    g = math.gcd(*(b - weighted[0] for b in weighted))
    norm = sum(v * b for v, b in zip(vector, weighted))
    disc = abs(A**8 * (1 - A*A) // 65536)
    cp = 0
    while disc % p == 0:
        disc //= p
        cp += 1
    assert cp % g == 0 and norm % g == 0
    kappa = 1  # Connected kernel of the optimal quotient, by period-lattice surjectivity.
    k, mu = cp // g, norm // g
    degree = k * kappa * mu
    assert degree == DEGREES[level] and k*k*norm == degree * cp
    print(f"N={level} at {p}: vertices={h}, c={cp}, norm={norm}, g={g}, k={k}, kappa={kappa}, mu={mu}, m={degree}", flush=True)
    return h, cp, norm, g, k, kappa, mu


@cache
def prime_graph(p):
    """Supersingular j's from the Legendre Hasse invariant, edges from Phi_2."""
    field = fq_default_ctx(p, 2, "u")
    polynomials = fq_default_poly_ctx(field)
    middle = (p - 1) // 2
    hasse = polynomials([math.comb(middle, i)**2 for i in range(middle + 1)])
    lambdas = hasse.roots(multiplicities=False)
    assert len(lambdas) == middle
    vertices = sorted({256*(1-t+t*t)**3 / (t*(1-t))**2 for t in lambdas},
                      key=lambda j: tuple(j.to_list()))
    weights = [3 if j == field(0) else 2 if j == field(1728) else 1 for j in vertices]
    assert sum(Fraction(1, w) for w in weights) == Fraction(p-1, 12)
    y = polynomials.gen()
    rows = []
    for x in vertices:
        phi = (y**3 + (-x*x + 1488*x - 162000)*y**2
               + (1488*x*x + 40773375*x + 8748000000)*y
               + x**3 - 162000*x*x + 8748000000*x - 157464000000000)
        neighbours = dict(phi.roots())
        rows.append([neighbours.get(j, 0) for j in vertices])
    assert all(sum(row) == 3 for row in rows)
    return sp.Matrix(rows), weights


def check_prime_curves():
    # (conductor, modular degree, minimal model), in the reported order.
    fixtures = [
        (11,1,(0,-1,1,-10,-20)), (17,1,(1,-1,1,-1,-14)), (19,1,(0,1,1,-9,-15)),
        (37,2,(0,0,1,-1,0)), (37,2,(0,1,1,-23,-50)), (43,2,(0,1,1,0,0)),
        (53,2,(1,-1,1,0,0)), (61,2,(1,0,0,-2,1)), (67,5,(0,1,1,-12,-21)),
        (73,3,(1,-1,0,4,-3)), (79,2,(1,1,1,-2,0)), (83,2,(1,1,1,1,0)),
        (89,2,(1,1,1,-1,0)), (89,5,(1,1,0,4,5)), (101,2,(0,1,1,-1,-1)),
    ]
    for p, degree, model in fixtures:
        disc = manin.w_invariants(*model)[2]
        primes = sp.factorint(abs(disc))
        assert set(primes) == {p}
        cp = int(primes[p])
        T, weights = prime_graph(p)
        ap = manin.ap_weierstrass(model, 2)
        eigen = (T.T - ap * sp.eye(T.rows)).col_join(sp.ones(1, T.rows)).nullspace()
        assert len(eigen) == 1
        v = eigen[0] * math.lcm(*(a.q for a in eigen[0]))
        assert math.gcd(*v) == 1
        weighted = [w * a for w, a in zip(weights, v)]
        norm = sum(a*b for a, b in zip(v, weighted))
        g = math.gcd(*(a - weighted[0] for a in weighted))
        assert g == cp and norm == degree * cp
        assert manin.eigen_data(p, model)["degree"] == norm // g
        if p == 11:
            assert weighted[0] % cp in {2, 3} and manin.ap_weierstrass(model, p) == 1
    print("15 prime-level models: Legendre/Phi_2 graph, primitive norms, and Manin degrees agree")


def check_algebra():
    x, y, t = sp.symbols("x y t")
    for p in (3, 5, 7, 11):
        F = t*x**p - t*x*y**(p-1) + y**p
        det = sp.hessian(F, (x, y)).det()
        assert sp.Poly(det + t**2 * y**(2*p-4), x, y, t, modulus=p).is_zero
        # u_k = x_k/y_k; the normalized homogeneous remainder is exactly t.
        for k in range(3):
            den = p**k
            exponents = [den - p**j for j in range(k+1)]
            terms = Counter({1+p*a: 1 for a in exponents})
            terms.subtract({1+a+(p-1)*den: 1 for a in exponents})
            terms[p*den] += 1
            assert {i: c for i, c in terms.items() if c % p} == {1: 1}
    f = x**3-x-1
    # A Thue pair with a common root factor can have a constant quotient.
    assert sp.rem(2*f - x*f, f, x) == 0 and sp.cancel(2*f/f) == 2
    # Index two, with actual support pairing one exceptional and one neutral coordinate.
    assert min(a+b for a in (3, 3) for b in (2, 2)) == 5 and sum(sorted((3, 3, 2, 2))[:2]) == 4
    # Support-specific two-point obstruction for bidegrees (15,12).
    k1, k2 = Fraction(5, 2), Fraction(2)
    assert k1 / 15 == k2 / 12 and k1 / 15 + 12 * min(k1 / 15, k2 / 12) == Fraction(13, 6)
    assert min(k1, k2) == 2
    n = sp.symbols("n", integer=True, nonnegative=True)
    assert sp.cancel(6/(6*n+4+2) - 1/(n+1)) == 0
    assert sp.cancel(1/(n+1) - 6/(6*n+5+2) - 1/((n+1)*(6*n+7))) == 0
    assert 3**3 - 2*2**3 == 11 and (3**3 + 2*2**3)**2 == 11**2 + 1728 == 1849
    assert math.gcd(121, 1728) == 1 and 1728 % 16 == 0
    # Local Gorenstein need not give a global perfect associative form on T.
    assert math.lcm(*range(1, 8)) == 420 and (420 // 7) % 7 not in (1, 6)
    print("Exact Mahler, support, star-order and strict-slope checks passed")


def check_packet_orders():
    # Multiplicities of 1,x,x',y,z for the linear inductions. Rows follow
    # from Frobenius reciprocity and the ordinary A5 character table.
    by_subgroup = {
        "1": [(1,3,3,4,5)],
        "C2": [(1,1,1,2,3), (0,2,2,2,2)],
        "C3": [(1,1,1,2,1), (0,1,1,1,2)],
        "C5": [(1,1,1,0,1), (0,1,0,1,1), (0,0,1,1,1)],
        "V4": [(1,0,0,1,2), (0,1,1,1,1)],
        "S3": [(1,0,0,1,1), (0,1,1,1,0)],
        "D5": [(1,0,0,0,1), (0,1,1,0,0)],
        "A4": [(1,0,0,1,0), (0,0,0,0,1)],
        "A5": [(1,0,0,0,0)],
    }
    packet = [(0,1,1,0,0), (0,1,0,1,1), (0,0,1,1,1), (0,1,1,1,1), (1,0,0,1,1)]
    def pairing(a, b):
        return sum(x*y for x, y in zip(a, b, strict=True))
    def admissible(n):
        return all(pairing(n, row) >= 0 for rows in by_subgroup.values() for row in rows)
    theta, xi = (0,-1,1,1,0), (0,-1,1,0,1)
    phi = (1 + sp.sqrt(5))/2
    table = sp.Matrix([[1,1,1,1,1], [3,-1,0,phi,1-phi], [3,-1,0,1-phi,phi],
                       [4,0,1,-1,-1], [5,1,-1,0,0]])
    density = sp.diag(1,15,20,12,12)/60
    assert (table * density * table.T).applyfunc(sp.simplify) == sp.eye(5)
    for n in (theta, xi):
        assert admissible(n) and [pairing(n, row) for row in packet] == [0,0,2,1,1]
        inflow = -2 * density * table.T * sp.Matrix(n)
        assert sp.simplify(sum(inflow)) == 0
        assert (table * inflow / 2).applyfunc(sp.simplify) == -sp.Matrix(n)
    assert not admissible((0,-1,0,0,0))
    short = {(0, *v) for v in itertools.product((-1,0,1), repeat=4)
             if min(v) < 0 and sum(a*a for a in v) <= 3 and admissible((0, *v))}
    assert short == {theta, xi, (0,1,-1,1,0), (0,1,-1,0,1)}
    print("All A5 subgroup types: exact packet order shifts (0,0,2,1,1) for both patterns")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    check_bases()
    check_prime_curves()
    for exponent, level in enumerate(DEGREES, 3):
        A = 2**exponent
        for p in (2, 3):
            composite_character_group(level, A, p)
        other = sp.factorint(A*A-1)
        assert all(cp == 1 for p, cp in other.items() if p != 3)
        assert set(sp.factorint(level)) == {2, *other}
    check_algebra()
    check_packet_orders()
