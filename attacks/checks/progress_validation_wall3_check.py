#!/usr/bin/env python3
"""Exact controls for the scoped Wall 3 formal-logarithm reduction.

These finite linear-algebra controls do not certify the theta comparison,
the existence of enough small reduction images, or a Lang--Silverman theorem.
Only the Python standard library is used; assertions remain active under -O.
"""

from fractions import Fraction
from itertools import product
import json
import random


checks = 0
mutations = []


def require(ok, name):
    global checks
    if not ok:
        raise RuntimeError(name)
    checks += 1


def reject(ok, name):
    require(not ok, "mutation survived: " + name)
    mutations.append(name)


def image_size(z1, z2, p, k):
    """Enumerate the image of one row of M_2(Z/p^k) directly."""
    modulus = p**k
    return len({tuple((a*x + b*y) % modulus for x, y in zip(z1, z2))
                for a, b in product(range(modulus), repeat=2)})


def degree_sum(n):
    left, degree, total = n, 0, 0
    while left:
        take = min(left, degree + 1)
        total += take * degree
        left -= take
        degree += 1
    return total


def monomials(n):
    ans, degree = [], 0
    while len(ans) < n:
        for i in range(degree + 1):
            ans.append((i, degree-i))
            if len(ans) == n:
                return ans
        degree += 1
    return ans


def det_bareiss(matrix):
    a = [row[:] for row in matrix]
    n, denominator, sign = len(a), 1, 1
    for k in range(n-1):
        if a[k][k] == 0:
            pivot = next((i for i in range(k+1, n) if a[i][k]), None)
            if pivot is None:
                return 0
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                numerator = a[i][j]*pivot-a[i][k]*a[k][j]
                if numerator % denominator:
                    raise RuntimeError("non-exact Bareiss division")
                a[i][j] = numerator // denominator
        for i in range(k+1, n):
            a[i][k] = 0
        denominator = pivot
    return sign*a[-1][-1]


def valuation(n, p):
    n, v = abs(n), 0
    if not n:
        return None
    while n % p == 0:
        n //= p
        v += 1
    return v


def tree_bound(points, p):
    modulus, total = p, 0
    for _ in range(20):
        classes = {}
        for x, y in points:
            key = (x % modulus, y % modulus)
            classes[key] = classes.get(key, 0)+1
        total += sum(degree_sum(size) for size in classes.values())
        if len(classes) == len(points):
            return total
        modulus *= p
    raise RuntimeError("unexpected repeated points")


def determinant_controls():
    for p in (5, 7):
        for h in (2, 3, 4):
            points = [(p*i, p*j) for i in range(h) for j in range(h-i)]
            powers = monomials(len(points))
            d = det_bareiss([[x**i*y**j for i, j in powers] for x, y in points])
            require(valuation(d, p) == degree_sum(len(points)), "sharp first-layer grid")
            require(tree_bound(points, p) == degree_sum(len(points)), "grid partition")
    rng = random.Random(213)
    nonzero = 0
    for p in (3, 5):
        for n in range(3, 9):
            for _ in range(4):
                points = rng.sample([(x, y) for x in range(16) for y in range(16)], n)
                powers = monomials(n)
                d = det_bareiss([[x**i*y**j for i, j in powers] for x, y in points])
                if d:
                    require(valuation(d, p) >= tree_bound(points, p), "multilevel determinant")
                    nonzero += 1
    require(nonzero >= 40, "nonzero determinant coverage")


def local_controls():
    models = 0
    for p in (5, 7):
        for k in (1, 2):
            for a in (1, 2):
                vectors = [((p**a,), (3*p**a,), (a,)),
                           ((p**a, 2*p**a), (3*p**a, 6*p**a), (a,)),
                           ((p**a, p**a), (2*p**a, 2*p**a+p**(a+1)), (a, a+1))]
                for z1, z2, depths in vectors:
                    actual = image_size(z1, z2, p, k)**2
                    predicted = p**(2*sum(max(0, k-t) for t in depths))
                    require(actual == predicted, "Morita-Smith image cardinality")
                    models += 1
    actual = image_size((5, 5), (10, 35), 5, 3)**2
    require(actual == 5**6, "two active Smith depths")
    models += 1
    for p in (5, 7, 11):
        for a in (1, 2, 5):
            for b in (a, a+1, a+4):
                gap = b-a
                exact = (Fraction(a) + (1-Fraction(1, p**gap))/(p-1)
                         + Fraction(1, p**gap*(p*p-1)))
                partial = sum((Fraction(1, p**(max(0, k-a)+max(0, k-b)))
                               for k in range(1, b+8)), Fraction())
                remainder = Fraction(1, p**(gap+14)*(p*p-1))
                require(partial+remainder == exact, "closed geometric tail")
                require(Fraction(a)+Fraction(1, p*p-1) <= exact
                        <= Fraction(a)+Fraction(1, p-1), "tail envelope")
    reject(actual == 5**3, "dropping the square from the two Morita coordinates")
    rank_one_tail = sum((Fraction(1, 5**(k-1)) for k in range(1, 9)), Fraction())
    rank_one_tail += Fraction(1, 4*5**7)
    require(rank_one_tail == Fraction(1)+Fraction(1, 4), "rank-one tail control")
    reject(rank_one_tail == Fraction(1)+Fraction(1, 24),
           "using rank-two tail for a rank-one local logarithm")
    depth_two_image = image_size((25,), (50,), 5, 3)**2
    require(depth_two_image == 5**(2*max(0, 3-2)), "first-kernel depth control")
    reject(depth_two_image == 5**(2*max(0, 3-1)),
           "dropping the first-kernel depth")
    return models


def constant_controls():
    require(400*2048**3 <= 2**42, "ramified coefficient absorption")
    for j in range(21):
        eta = Fraction(1, 2**j)
        q = 1024*2**j
        require((q*q-1)*eta/2-64*(11+j) >= q*q*eta/4,
                "determinant error budget")
        for d in (2, 3, 17):
            require(Fraction(1, 2**42)*eta**4 >= (eta/(2*d))**21,
                    "exponent 21 under degree at least two")
    reject(Fraction(1, 2**42) >= Fraction(1, 4)**20,
           "exponent 20 from the displayed bound alone")
    require(1**4 <= 4 and (-1)**4 <= 4, "unit reduced norms")
    reject(2**4 <= 4, "nonunit reduced norm in the minimum")
    require(det_bareiss([[2, 0, 0, 0], [0, 2, 0, 0],
                         [0, 0, 2, 0], [0, 0, 0, 2]]) == 16,
            "factor 16 between four-dimensional pairings")


def main():
    determinant_controls()
    models = local_controls()
    constant_controls()
    print(json.dumps({"status": "PASS", "exact_predicates": checks,
                      "local_image_models": models,
                      "mutations_rejected": mutations,
                      "scope": "finite algebra and constants; no theta comparison or mass existence"},
                     sort_keys=True))


if __name__ == "__main__":
    main()
