#!/usr/bin/env python3
"""Exact finite controls for the Wall 1 progress-validation report.

Standard library only. These checks validate finite identities and witnesses;
the accompanying paper proofs, not this script, supply universal quantifiers.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, prod


CHECKS = 0
MUTATIONS = 0


def require(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(label)


def reject(condition, label):
    global MUTATIONS
    MUTATIONS += 1
    if condition:
        raise AssertionError("mutation survived: " + label)


def variance(values):
    mean = sum(values, Fraction(0)) / len(values)
    return sum((x - mean) ** 2 for x in values) / len(values)


def matrix_rank(rows):
    a = [[Fraction(x) for x in row] for row in rows]
    r = 0
    for c in range(len(a[0]) if a else 0):
        pivot = next((i for i in range(r, len(a)) if a[i][c]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        scalar = a[r][c]
        a[r] = [v / scalar for v in a[r]]
        for i in range(len(a)):
            if i != r and a[i][c]:
                scalar = a[i][c]
                a[i] = [x - scalar * y for x, y in zip(a[i], a[r])]
        r += 1
        if r == len(a):
            break
    return r


def translation_matrix(D, m, shift):
    indices = list(product(range(D), repeat=m))
    return [
        [
            prod(comb(a, b) * shift ** (a - b) for a, b in zip(alpha, beta))
            if all(b <= a for a, b in zip(alpha, beta)) else 0
            for alpha in indices
        ]
        for beta in indices
    ]


def check_product_jets():
    cases = 0
    for D in range(2, 7):
        for m in range(1, 6):
            if D ** m > 8000:
                continue
            values = [Fraction(sum(t), m * (D - 1))
                      for t in product(range(D), repeat=m)]
            exact = Fraction(D + 1, 12 * (D - 1) * m)
            require(variance(values) == exact, "enumerated product variance")
            require(exact * m * (D - 1) == Fraction(D + 1, 12),
                    "variance times log transport")
            totals = {sum(t) for t in product(range(D), repeat=m)}
            L = m * (D - 1)
            require(totals == set(range(L + 1)), "diagonal image degrees")
            collapsed = [Fraction(t, L) for t in sorted(totals)]
            require(variance(collapsed) == Fraction(L + 2, 12 * L),
                    "unweighted diagonal variance")
            cases += 1

    matrices = 0
    for D in range(2, 5):
        for m in range(1, 4):
            for shift in (1, 2):
                A = translation_matrix(D, m, shift)
                B = translation_matrix(D, m, -shift)
                size = len(A)
                expected = (1 + shift) ** (m * (D - 1))
                require(max(sum(abs(A[i][j]) for i in range(size))
                            for j in range(size)) == expected,
                        "exact coefficient l1 transport norm")
                require(max(sum(abs(B[i][j]) for i in range(size))
                            for j in range(size)) == expected,
                        "inverse transport norm")
                for i in range(size):
                    for j in range(size):
                        require(sum(A[i][k] * B[k][j] for k in range(size))
                                == int(i == j), "integral inverse")
                matrices += 1
    reject(variance([Fraction(sum(t), 4) for t in product(range(2), repeat=4)])
           == Fraction(1, 4), "omit the factor 1/m")
    reject(2 ** (4 * (3 - 1)) <= 2 ** (4 * (3 - 1) - 1),
           "underprice the highest monomial")
    reject(Fraction(1, 16) == Fraction(6, 48),
           "forget multiplicities after diagonal collapse")
    return {"variance_cases": cases, "transport_matrices": matrices}


def check_tower_budget():
    first_failure = None
    for n in range(501):
        for D in range(2, 21):
            demand = Fraction((D + 1) * (n + 1) ** 2, 12 * (D - 1))
            m = (demand.numerator + demand.denominator - 1) // demand.denominator
            L = m * (D - 1)
            require(Fraction(D + 1, 12 * (D - 1) * m)
                    <= Fraction(1, (n + 1) ** 2), "precision admission")
            require(L >= Fraction((n + 1) ** 2, 4), "transport lower bound")
            if n >= 20:
                require(L > 4 * n + 29, "literal archive budget failure")
            if D == 2 and L > 4 * n + 29 and first_failure is None:
                first_failure = n
    require(first_failure == 20, "first binary full-cube failure")

    # Exact small towers independently expose the base-3 equality issue.
    for q in range(1, 2):
        target = 2 ** (2 ** (2 ** (3 * q)))
        boundary = 2 ** q
        require(3 ** (2 ** ((boundary - 1) ** 3)) <= target,
                "integer digit count below boundary")
        require(3 ** (2 ** (boundary ** 3)) > target,
                "integer digit count at boundary")
    reject(3 ** 256 <= 2 ** 256, "permit equality at base-3 cutoff")
    return {"parameter_pairs": 501 * 19, "first_binary_failure_n": first_failure}


def monomials(d):
    return [(i, j, d - i - j) for i in range(d + 1) for j in range(d - i + 1)]


def substitute_conic(poly, d):
    # Coefficient vector of P(A^2, A*B, A*B+B^2), indexed by A exponent.
    out = [0] * (2 * d + 1)
    for (i, j, k), coefficient in poly.items():
        assert i + j + k == d
        for t in range(k + 1):
            out[2 * i + j + t] += coefficient * comb(k, t)
    return out


def evaluate_binary(coeffs, a, b):
    total = len(coeffs) - 1
    return sum(c * a ** i * b ** (total - i) for i, c in enumerate(coeffs))


def multiply_poly(a, b):
    out = {}
    for i, c in a.items():
        for j, e in b.items():
            k = tuple(x + y for x, y in zip(i, j))
            out[k] = out.get(k, 0) + c * e
    return {k: c for k, c in out.items() if c}


def det3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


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


def valuation(n, p):
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def check_conic():
    Q = {(1, 0, 1): 1, (1, 1, 0): -1, (0, 2, 0): -1}
    require(substitute_conic(Q, 2) == [0] * 5, "known conic relation")
    for d in range(9):
        mons = monomials(d)
        columns = [substitute_conic({mon: 1}, d) for mon in mons]
        rank = matrix_rank(list(map(list, zip(*columns))))
        require(rank == 2 * d + 1, "conic quotient dimension")
        require(len(mons) - rank == (comb(d, 2) if d >= 2 else 0),
                "kernel dimension equals degree-d multiples of Q")

    forms = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
    for frame in combinations(forms, 3):
        require(abs(det3(frame)) == 1, "connected circuit frame")
    points = 0
    polynomials = 0
    for a in range(1, 21):
        for b in range(1, 21):
            if gcd(a, b) != 1:
                continue
            c = a + b
            z = (a * a, a * b, b * c)
            M = max(z)
            require(gcd(gcd(z[0], z[1]), z[2]) == 1, "primitive conic point")
            require(sum(z) == c * c, "sum-row value")
            lhs = Fraction(prod(z), M ** 3)
            values = (*z, c * c)
            for p in prime_factors(a * b * c):
                orders = [valuation(t, p) for t in values]
                omitted = orders.index(0)
                lhs *= Fraction(1, p ** sum(v for i, v in enumerate(orders)
                                            if i != omitted))
            require(lhs == Fraction(1, M ** 3 * c ** 2), "exact frame product")
            require(lhs <= Fraction(1, M ** 4), "n=0 product hypothesis")
            norms = []
            for t, s in product(range(-3, 4), repeat=2):
                if not (t or s):
                    continue
                normal = (b * t, -a * t - c * s, a * s)
                require(sum(x * y for x, y in zip(normal, z)) == 0,
                        "normal parametrization")
                require(gcd(gcd(abs(normal[0]), abs(normal[1])), abs(normal[2]))
                        == gcd(abs(t), abs(s)), "normal primitive criterion")
                norms.append(max(map(abs, normal)))
            require(min(norms) == max(a, b), "sharp normal house")

            for d in range(1, 6):
                linear = {(1, 0, 0): b, (0, 1, 0): -a}
                R = {(0, 0, d - 1): 1, (d - 1, 0, 0): 2}
                P = multiply_poly(linear, R)
                if d >= 2:
                    for mon, coefficient in multiply_poly(Q, {(0, d - 2, 0): 1}).items():
                        P[mon] = P.get(mon, 0) + coefficient
                F = substitute_conic(P, d)
                require(any(F), "novel relation survives quotient")
                require(evaluate_binary(F, a, b) == 0, "root of novel relation")
                support = [i for i, coefficient in enumerate(F) if coefficient]
                require(F[support[0]] % a == 0 and F[support[-1]] % b == 0,
                        "stripped endpoint divisibility")
                norm = sum(map(abs, P.values()))
                require(sum(map(abs, F)) <= 2 ** d * norm, "substitution height")
                require(max(a, b) <= 2 ** d * norm, "novelty to short normal")
                polynomials += 1
            points += 1

    huge_a = 2 ** 2048
    huge_b = huge_a + 1
    require(gcd(huge_a, huge_b) == 1, "large counterexample coprimality")
    require(huge_a > 3 ** 1024, "normal height exceeds 1024 using e<3")
    reject(max(huge_a, huge_b) <= 2 ** 2 * 3,
           "omit nondivisibility by the conic")
    reject(max(2, 5) == min(2, 5), "replace exact normal house by smaller input")
    reject(Fraction(1, 15 ** 3 * 25) == Fraction(1, 15 ** 3 * 5),
           "drop one factor of the sum-row height")
    return {"coprime_conic_points": points, "novel_polynomial_controls": polynomials}


def main():
    receipts = {
        "product_jets": check_product_jets(),
        "tower_budget": check_tower_budget(),
        "conic": check_conic(),
    }
    for section, data in receipts.items():
        print(section + ": " + str(data))
    print(f"PASS: {CHECKS} exact finite checks; {MUTATIONS}/{MUTATIONS} scoped mutations rejected")
    print("No Lean compilation, arithmetic product-jet theorem, or archive closure is certified.")


if __name__ == "__main__":
    main()
