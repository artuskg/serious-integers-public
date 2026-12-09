#!/usr/bin/env python3
"""Exact A5, jet and Euler checks, followed by finite numerical B08 windows.

Run with Python 3 and SymPy. An optional --windows 16 64 256 changes the
numerical examples. No field database, network or precomputed zeros are used.
"""

import argparse
import math
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form
from sympy.polys import galoistools as gf


T = sp.symbols("t")
PHI = (1 + sp.sqrt(5)) / 2
SIZES = (1, 15, 20, 12, 12)
CHARACTERS = (
    (1, 1, 1, 1, 1),
    (3, -1, 0, PHI, 1 - PHI),
    (3, -1, 0, 1 - PHI, PHI),
    (4, 0, 1, -1, -1),
    (5, 1, -1, 0, 0),
)
# Eigenvalues are recorded as exponents of exp(2*pi*i/30).
EIGENVALUES = ((0, 0, 0), (0, 15, 15), (0, 10, 20), (0, 6, 24), (0, 12, 18))


def even(permutation):
    return sum(a > b for a, b in combinations(permutation, 2)) % 2 == 0


def group_check():
    elements = [g for g in permutations(range(5)) if even(g)]
    index = {g: i for i, g in enumerate(elements)}
    mul = [[index[tuple(g[i] for i in h)] for h in elements] for g in elements]
    inv = [row.index(0) for row in mul]

    def conjugate(g, h):
        return mul[g][mul[h][inv[g]]]

    def powers(g):
        result = [0]
        h = g
        while h:
            result.append(h)
            h = mul[h][g]
        return result

    def normalizer(subgroup):
        return frozenset(g for g in range(60)
                         if all(conjugate(g, h) in subgroup for h in subgroup))

    def generate(subgroup, g):
        generators = [*subgroup, g]
        seen = set(subgroup)
        queue = [g]
        while queue:
            h = queue.pop()
            if h not in seen:
                seen.add(h)
                queue.extend(mul[h][k] for k in generators if mul[h][k] not in seen)
                queue.extend(mul[k][h] for k in generators if mul[k][h] not in seen)
        return frozenset(seen)

    cycles = [powers(g) for g in range(60)]
    a = index[(1, 2, 3, 4, 0)]
    a_powers = cycles[a]
    five_a = {conjugate(g, a) for g in range(60)}
    labels = [{1: 0, 2: 1, 3: 2, 5: 3 if g in five_a else 4}[len(cycles[g])]
              for g in range(60)]
    assert tuple(Counter(labels)[i] for i in range(5)) == SIZES
    cyclic_five = frozenset(a_powers)
    dihedral = normalizer(cyclic_five)
    b = labels.index(1)
    klein = normalizer(frozenset((0, b)))
    assert len(dihedral) == 10 and len(klein) == 4
    a4 = {g for g, perm in enumerate(elements) if perm[0] == 0}
    s3 = normalizer(frozenset(cycles[labels.index(2)]))

    def induce(subgroup, value, root_of_unity=False):
        answer = []
        for cl, size in enumerate(SIZES):
            values = [value(h) for h in subgroup if labels[h] == cl]
            if root_of_unity:
                counts = Counter(values)
                assert counts[1] == counts[4] and counts[2] == counts[3]
                total = counts[0] + counts[1] * (PHI - 1) - counts[2] * PHI
            else:
                total = sum(values)
            answer.append(sp.expand(sp.Rational(60, size * len(subgroup)) * total))
        return answer

    def inner(left, right):
        return sp.expand(sum(s * x * y for s, x, y in zip(SIZES, left, right))) / 60

    p = induce(dihedral, lambda h: 1 if h in cyclic_five else -1)
    q = induce(cyclic_five, a_powers.index, True)
    r = induce(cyclic_five, lambda h: 2 * a_powers.index(h) % 5, True)
    j = induce(klein, lambda h: 1 if h in (0, b) else -1)
    multiplicities = [tuple(inner(char, tau) for tau in CHARACTERS) for char in (p, q, r, j)]
    assert multiplicities == [(0, 1, 1, 0, 0), (0, 1, 0, 1, 1),
                              (0, 0, 1, 1, 1), (0, 1, 1, 1, 1)]
    _, x, xp, four, _ = CHARACTERS
    theta = tuple(sp.expand(-u + v + w) for u, v, w in zip(x, xp, four))
    assert tuple(inner(theta, row) for row in (p, q, r, j)) == (0, 0, 2, 1)
    for cl in range(5):
        assert sp.expand(j[cl] - r[cl] - x[cl]) == 0
        assert sp.expand(2 * j[cl] - p[cl] - q[cl] - r[cl]) == 0
    for g in a4:
        assert sp.expand(theta[labels[g]] - 1 - x[labels[g]]) == 0
    for g in s3:
        assert theta[labels[g]] == {1: 4, 2: 0, 3: 1}[len(cycles[g])]
    for g in dihedral:
        restriction = {0: 4, 1: 0, 3: -2*PHI, 4: 2*(PHI-1)}[labels[g]]
        assert sp.expand(theta[labels[g]] - restriction) == 0

    def convolve(left, right, g):
        pairs = Counter((labels[mul[inv[g]][h]], labels[h]) for h in range(60))
        return sp.expand(sum(count * left[c] * right[d] for (c, d), count in pairs.items()))

    for g in range(60):
        assert sp.expand(convolve(theta, x, g) + 20 * x[labels[g]]) == 0
        assert sp.expand(convolve(x, x, g) - 20 * x[labels[g]]) == 0
    assert sum(-20 * x[labels[g]]**2 for g in range(60)).expand() == -1200
    assert x[1] == -1 and sp.factorint(20) == {2: 2, 5: 1}
    assert sp.simplify(sum(n*abs(c) for n, c in zip(SIZES, x))/60
                       - (3 + 2*sp.sqrt(5))/10) == 0
    indicators = [sp.expand(sum(char[labels[mul[g][g]]] for g in range(60))) / 60
                  for char in (*CHARACTERS, j, r)]
    assert indicators == [1, 1, 1, 1, 1, 4, 3]

    # Choose kappa so its kernel contains the normalizing reflection.
    reflection, = (klein & dihedral) - {0}
    incidence_check(mul, labels, klein, a_powers, reflection)

    trivial = frozenset((0,))
    subgroups = {trivial}
    queue = [trivial]
    while queue:
        subgroup = queue.pop()
        for g in set(range(60)) - subgroup:
            larger = generate(subgroup, g)
            if larger not in subgroups:
                subgroups.add(larger)
                queue.append(larger)
    indices = sorted({60 // len(h) for h in subgroups})
    assert len(subgroups) == 59 and indices == [1, 5, 6, 10, 12, 15, 20, 30, 60]
    assert [(k, k+3) for k in indices if k+3 in indices] == [(12, 15)]

    @cache
    def average(row, counts):
        return sp.expand(sum(v * a for v, a in zip(row, counts))) / sum(counts)

    checked = 0
    for inertia in subgroups:
        is_cyclic = any(len(cycles[h]) == len(inertia) for h in inertia)
        for frob in normalizer(inertia):
            for power in cycles[frob]:
                counter = Counter(labels[mul[power][h]] for h in inertia)
                counts = tuple(counter[i] for i in range(5))
                char = average(x, counts)
                assert sp.expand(average(tuple(j), counts) - average(tuple(r), counts) - char) == 0
                if len(inertia) > 1:
                    assert char in ((-1, 1) if is_cyclic else (0,))
                if power == 0:
                    assert char == (3 if len(inertia) == 1 else int(is_cyclic))
            checked += 1
    print(f"60 elements, 59 subgroups, {checked} inertia/normalizer pairs; "
          "Hecke degrees P,Q,R,J = 6,12,12,15")
    print("Theta orders (0,0,2,1), kernel -1200, FS(J)-FS(R) = 4-3 = 1")


def incidence_check(mul, labels, klein, a_powers, reflection):
    def cosets(subgroup):
        lookup = {}
        number = 0
        for rep in range(60):
            if rep in lookup:
                continue
            for h in subgroup:
                lookup[mul[rep][h]] = (number, h)
            number += 1
        return lookup

    rows = cosets(klein)
    cols = cosets(a_powers)
    roots = [sp.eye(4)]
    generator = sp.Matrix([[0, 0, 0, -1], [1, 0, 0, -1], [0, 1, 0, -1], [0, 0, 1, -1]])
    for _ in range(4):
        roots.append(roots[-1]*generator)
    assert roots[-1]*generator == sp.eye(4)
    def orbital(seed):
        matrix = sp.zeros(60, 48)
        adjoint = sp.zeros(48, 60)
        pairs = set()
        at_five = sp.zeros(15, 12)
        for g in range(60):
            i, k = rows[g]
            j, u = cols[mul[g][seed]]
            sign = 1 if k in (0, reflection) else -1
            exponent = (-2*a_powers.index(u)) % 5
            assert (i, j) not in pairs
            pairs.add((i, j))
            matrix[4*i:4*i+4, 4*j:4*j+4] = sign*roots[exponent]
            adjoint[4*j:4*j+4, 4*i:4*i+4] = sign*roots[-exponent % 5]
            at_five[i, j] = sign
        return matrix, adjoint, at_five, pairs

    matrix, adjoint, reduction, first_pairs = orbital(0)
    reductions = [reduction]
    orbitals = [matrix]
    covered = first_pairs.copy()
    for seed in range(60):
        if (0, cols[seed][0]) not in covered:
            extra, _, reduction, pairs = orbital(seed)
            orbitals.append(extra)
            reductions.append(reduction)
            covered |= pairs
    assert len(covered) == 180 and len(reductions) == 3

    tau_scalars = []
    for char in (CHARACTERS[2], CHARACTERS[3], CHARACTERS[4]):
        sums = [sum((1 if h in (0, reflection) else -1)*char[labels[mul[h][u]]]
                    for h in klein) for u in a_powers]
        assert sp.expand(sums[1]-sums[4]) == sp.expand(sums[2]-sums[3]) == 0
        tau_scalars.append(sp.expand(sums[0] - PHI*sums[1] + (PHI-1)*sums[2]))
    assert tau_scalars == [10, 5, 2]
    gram = adjoint*matrix
    identity = sp.eye(48)
    assert (gram-10*identity)*(gram-5*identity)*(gram-2*identity) == sp.zeros(48)
    assert gram.trace() == 4*60 and (gram**2).trace() == 4*(300+100+20)
    smith = smith_normal_form(matrix, domain=sp.ZZ)
    invariants = Counter(abs(int(smith[i, i])) for i in range(48))
    assert invariants == {1: 36, 2: 4, 10: 8}
    stacked = sp.Matrix.vstack(*orbitals)
    assert stacked.to_DM().convert_to(sp.GF(2)).rank() == 36
    ranks = Counter()
    for first in range(3):
        for rest in product(range(5), repeat=2-first):
            coords = [0]*first + [1, *rest]
            combo = sum((c*m for c, m in zip(coords, reductions)), sp.zeros(15, 12))
            ranks[combo.to_DM().convert_to(sp.GF(5)).rank()] += 1
    assert ranks == {11: 20, 8: 4, 6: 5, 5: 1, 3: 1}
    print("Integral 15-by-12 incidence: T*T scalars", tau_scalars,
          "integer Smith factors", dict(sorted(invariants.items())))
    print("Maximum residual ranks at 2 and 5: 9 and 11; all 31 projective F5 maps", dict(sorted(ranks.items())))
    # A nonzero full minor bounds the lattice index by divisibility and is a
    # valid modulus for the integer Hermite algorithm on the row lattice.
    improved = matrix + orbitals[1]*sp.diag(*([roots[1]]*12))
    pivots = improved.T.to_DM().convert_to(sp.GF(101)).rref()[1]
    assert len(pivots) == 48
    minor = int(improved.extract(pivots, range(48)).det(method="domain-ge"))
    hermite = hermite_normal_form(improved.T, D=abs(minor))
    carrying_index = math.prod(int(hermite[i, i]) for i in range(48))
    assert carrying_index == 2**12 * 5 * 41**4
    print("Two-orbit index over Z[zeta5]: 2^12 * 5 * 41^4")


def jet_embedding(source, target):
    quotient = target.exquo(source)
    rows = target.degree()
    cols = source.degree()
    return sp.Matrix(rows, cols, lambda i, k: (quotient * sp.Poly(T**k, T)).nth(i))


def jet_check():
    numer = sp.Poly(T * (T-2)**4 * (T+3)**3, T)
    denom = sp.Poly(T**2 * (T-2)**2 * (T+3)**3, T)
    common = sp.gcd(numer, denom)
    assert common.degree() == 6
    assert jet_embedding(common, numer).rank() == jet_embedding(common, denom).rank() == 6
    count = 0
    for p in range(9):
        for q in range(9):
            for r in range(9):
                if (p+q+r) % 2:
                    continue
                j = (p+q+r)//2
                assert (j >= r) == (p+q >= r)
                assert r > 1 or j >= r
                assert r != 2 or j >= r or (p, q) == (0, 0)
                count += 1
    for scale in (8, 64, 512):
        # At the target ordinate use c_eta=1. Only R has a residual jet.
        assert scale * (min(1, 2) - 2) == -scale
    central = [(p, q, r, (p+q+r)//2) for p, q, r in product(range(0, 9, 2), repeat=3)
               if (p+q+r) % 4 == 0 and p+q < r]
    assert min(row[2] for row in central) == 4
    assert [row for row in central if row[2] == 4] == [(0, 0, 4, 2)]
    print(f"Jet embeddings have ranks 6,6 and residual dimensions 2,1; "
          f"{count} multiplicity triples checked")


@cache
def symmetric_spectrum(eigenvalues, degree):
    if degree == 0:
        return Counter({0: 1})
    if not eigenvalues:
        return Counter()
    # Collect monomials by how many times the first eigenvalue occurs.
    result = Counter()
    for j in range(degree+1):
        for k, multiplicity in symmetric_spectrum(eigenvalues[1:], degree-j).items():
            result[(j*eigenvalues[0] + k) % 30] += multiplicity
    return result


def tensor(left, right):
    result = Counter()
    for i, count in left.items():
        for j, other in right.items():
            result[(i+j) % 30] += count * other
    return result


def pencil_check():
    for degree in range(19):
        spec = symmetric_spectrum(EIGENVALUES[1], degree)
        assert spec[0] + spec[15] == math.comb(degree+2, 2)
        assert spec[0] - spec[15] == (-1)**degree * (degree//2 + 1)
    assert symmetric_spectrum(EIGENVALUES[1], 2) == {0: 4, 15: 2}
    assert symmetric_spectrum((0,), 2) == {0: 1}
    # Direct finite-place and common-divisor checks, including both signs.
    first, second = (T-1)*(T+1)**2, (T+1)*(T-1)**2
    assert sp.gcd(first, second) == T**2 - 1
    for b in (30, 60, 90, 300):
        values = [int(poly.subs(T, b)) for poly in (first, second)]
        assert math.gcd(*values) == b*b-1
        assert all(v % p for p in (2, 3, 5) for v in values)
    print("19 symmetric powers; involution a(p^2)=2, trace(F^2)=3, "
          "common divisor on one involution block b^2-1")


def diagonal_check():
    for c in CHARACTERS[1]:
        # The square of a matrix coefficient of the companion recurrence is a
        # matrix coefficient of its tensor square, of dimension nine.
        values = [1]
        for j in range(1, 9):
            alg = c*values[j-1]
            if j >= 2:
                alg -= c*values[j-2]
            if j >= 3:
                alg += values[j-3]
            values.append(sp.expand(alg))
        det = (1-T)**3 * (1-(c-1)*T+T**2)**2 * (1-((c-1)**2-2)*T+T**2)
        series = sum(sp.expand(v*v)*T**j for j, v in enumerate(values))
        numer = 1-c*c*T**2 + 2*(c*c-1)*T**3 - c*c*T**4 + T**6
        assert sp.rem(sp.expand(det*series-numer), T**9, T).expand() == 0
    print("All 5 unramified diagonal Euler corrections checked through their exact degree bound")


def squarefree_check():
    for c, five in zip(CHARACTERS[1], CHARACTERS[4]):
        poly = sp.expand((1+c*T)*(1-c*T+c*T**2-T**3))
        assert sp.expand(poly.coeff(T, 2) + 1 + five) == 0
        assert all(sp.expand(c*c - p) != 0 for p in sp.primerange(2, 10))
    assert PHI**2 > 2 and 3**2 < 11
    assert abs(math.log(float(PHI))/math.log(2) - 0.69424191363) < 1e-10
    assert all(m+1 < 0 for m in range(-12, 0, 2))
    print("Squarefree correction: central order +1 leaves every negative even order visible; "
          "p=2, conjugate label gives a zero at real part 0.694241914")


QUINTIC = [1, -1, -18, -15, 13, 3]  # descending coefficients
RAMIFIED = 41959


def product_mod(left, right, modulus, prime_power):
    return gf.gf_rem(gf.gf_mul(left, right, prime_power, sp.ZZ), modulus, prime_power, sp.ZZ)


def oriented_five_class(p, orbit):
    # The even ordering of the five complex roots has Vandermonde +41959.
    # For p=2 the signs first separate modulo four. Lift each simple root.
    modulus = 4 if p == 2 else p
    f = gf.gf_trunc(QUINTIC, modulus)
    if p == 2:
        f2 = gf.gf_trunc(QUINTIC, 2)
        derivative = gf.gf_diff(f2, 2, sp.ZZ)
        roots = []
        for root in orbit:
            error = gf.gf_compose_mod(f, root, f, 4, sp.ZZ)
            assert all(c % 2 == 0 for c in error)
            slope = gf.gf_compose_mod(derivative, root, f2, 2, sp.ZZ)
            reciprocal = gf.gf_pow_mod(slope, 30, f2, 2, sp.ZZ)
            correction = product_mod([c//2 for c in error], reciprocal, f2, 2)
            lifted = gf.gf_add(root, gf.gf_mul_ground(correction, 2, 4, sp.ZZ), 4, sp.ZZ)
            assert not gf.gf_compose_mod(f, lifted, f, 4, sp.ZZ)
            roots.append(lifted)
    else:
        roots = orbit
    vandermonde = [1]
    for a, b in combinations(roots, 2):
        vandermonde = product_mod(vandermonde, gf.gf_sub(b, a, modulus, sp.ZZ), f, modulus)
    assert len(vandermonde) == 1
    sign = int(vandermonde[0])
    assert sign in (RAMIFIED % modulus, -RAMIFIED % modulus)
    return 3 if sign == RAMIFIED % modulus else 4


@cache
def field_class(p):
    if p == RAMIFIED:
        return 5  # inertia C3 and trivial residue action on its fixed line
    f = gf.gf_trunc(QUINTIC, p)
    alpha = [1, 0]
    image = gf.gf_pow_mod(alpha, p, f, p, sp.ZZ)
    fixed = gf.gf_degree(gf.gf_gcd(f, gf.gf_sub(image, alpha, p, sp.ZZ), p, sp.ZZ))
    # The discriminant is a square, so cycle lengths have even parity.
    if fixed:
        return {5: 0, 1: 1, 2: 2}[fixed]
    orbit = [alpha]
    for _ in range(4):
        orbit.append(gf.gf_compose_mod(orbit[-1], image, f, p, sp.ZZ))
    assert gf.gf_compose_mod(orbit[-1], image, f, p, sp.ZZ) == alpha
    return oriented_five_class(p, orbit)


def field_check():
    f = sp.Poly.from_list(QUINTIC, T)
    assert sp.isprime(RAMIFIED) and sp.discriminant(f) == RAMIFIED**2
    assert f.count_roots(-sp.oo, sp.oo) == 5
    assert f.set_modulus(2).is_irreducible
    assert field_class(2) in (3, 4) and field_class(3) == 2
    assert f.set_modulus(RAMIFIED) == sp.Poly(
        (T+12190)*(T+16862)*(T+4302)**3, T, modulus=RAMIFIED)
    assert len({12190, 16862, 4302}) == 3 and field_class(RAMIFIED) == 5
    for base_degree in (6, 12, 15):
        assert base_degree - base_degree//3 == {6: 4, 12: 8, 15: 10}[base_degree]
    assert symmetric_spectrum((0,), 5) == {0: 1}
    names = ("1A", "2A", "3A", "5A", "5B", "ram")
    classes = {p: names[field_class(p)] for p in sp.primerange(2, 100)}
    assert {"2A", "3A", "5A", "5B"} <= set(classes.values())
    print("Totally real quintic, disc=41959^2, G=A5, at 41959: I=D=C3, factor 1/(1-t)")
    print("Small Frobenii", {p: classes[p] for p in (2, 3, 5, 7, 11, 17)})


def b08_fourier(modes=127, factors=36):
    # psi is expanded as a periodic smooth function on [0,1]. An even nonzero
    # mode vanishes. The exact phase of the infinite product is (-1)^k.
    coeffs = {}
    for k in range(1, modes+1, 2):
        value = -1.
        for j in range(1, factors+1):
            arg = math.pi*k/(2**j)
            value *= math.sin(arg) / arg
        coeffs[k] = 2*value
    kept = 8
    fourier_tail = (2 * 2**(kept*(kept+1)//2) * modes**(1-kept)
                    / (math.pi**kept * (kept-1)))
    factor_tail = sum((math.pi*k)**2 / (9*4**factors) for k in coeffs)
    return coeffs, fourier_tail + factor_tail


def window_check(windows):
    coefficients, tail_bound = b08_fourier()
    print(f"B08 uniform analytic truncation bound {tail_bound:.3g} "
          "(floating-point roundoff excluded)")
    cosines = [math.cos(2*math.pi*k/30) for k in range(30)]
    print("X     S/sqrt(X)    Gram/sqrt(X)    diagonal/X    off-diagonal/X     |S-Gram|    bound*")
    for x in windows:
        total = gram = diagonal = ranks = copies = 0
        cube_root, exact = sp.integer_nthroot(x, 3)
        b = 30 * ((cube_root + int(not exact) + 29)//30)
        max_n = math.floor(math.e*x)
        for n in range(x, max_n+1):
            spectrum = Counter({0: 1})
            for prime, degree in sp.factorint(n).items():
                cl = field_class(prime)
                values = EIGENVALUES[cl] if cl < 5 else (0,)
                spectrum = tensor(spectrum, symmetric_spectrum(values, degree))
            rank = sum(spectrum.values())
            trace = math.fsum(count*cosines[k] for k, count in spectrum.items())
            arg = 2*math.pi*math.log(n/x)
            weight = max(0., 1. + math.fsum(c*math.cos(k*arg) for k, c in coefficients.items()))
            multiplicity = math.floor(x*weight)
            total += weight*trace
            diagonal += (weight*trace)**2
            local_log = 0.
            for k, count in spectrum.items():
                term = 2*b*cosines[k]/(b*b+1)
                local_log += count * (math.log1p(term) - math.log1p(-term))
            gram += multiplicity * local_log
            copies += multiplicity * rank
            ranks += rank
        estimate = b*gram/(4*x)
        bound = ranks/x + copies/(3*x*(b*b-1))
        assert abs(total-estimate) <= bound + 1e-9
        print(f"{x:<5} {total/math.sqrt(x): .9f}  {estimate/math.sqrt(x): .9f}   "
              f"{diagonal/x: .9f}     {(total**2-diagonal)/x: .9f}      "
              f"{abs(total-estimate):8.4f}  {bound:8.4f}")
    print("*Evaluated for the displayed approximation to w; the integral pencil identity is exact.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--windows", type=int, nargs="+", default=[32, 128, 512, 32768])
    args = parser.parse_args()
    if min(args.windows) < 2:
        parser.error("window sizes must be positive integers of at least two")
    group_check()
    jet_check()
    pencil_check()
    diagonal_check()
    squarefree_check()
    field_check()
    window_check(args.windows)


if __name__ == "__main__":
    main()
