"""Exact algebra checks accompanying arithmetic_framework_attack.md.

Requires Python 3 and SymPy. No network, external files, or floating-point
arithmetic are used. These checks supplement the written proofs; they do
not test or establish a global Diophantine height inequality.
"""

def check_block_calculus():
    """Exact, bounded checks of the local block determinant calculation.

    This script corroborates the explicit proof; it is not a proof of a global
    height inequality or of the proposed arithmetic framework.
    """

    from itertools import combinations
    import json
    import random

    import sympy as sp


    rng = random.Random(20261209)


    def integer_matrix(rows, cols):
        return sp.Matrix(rows, cols, lambda _i, _j: rng.randint(-3, 3))


    cases = 0
    singular_k_cases = 0
    nonzero_j_cases = 0
    minor_checks = 0
    for n in range(1, 5):
        for r in range(1, 5):
            for force_singular_k in (False, True):
                Q = integer_matrix(r, r)
                while Q.det() == 0:
                    Q = integer_matrix(r, r)
                A = integer_matrix(n, n)
                C = integer_matrix(n, r)
                B = integer_matrix(r, n)
                if force_singular_k:
                    # Upper row 0 equals lower row n, while every entry is integral.
                    for j in range(n):
                        A[0, j] = B[0, j]
                    for j in range(r):
                        C[0, j] = Q[0, j]
                e = integer_matrix(n, 1)
                a = integer_matrix(1, n)
                c = integer_matrix(1, r)
                pi = sp.Integer(rng.choice((2, 3, 5)))
                d = Q.det()
                K = A.row_join(C).col_join(B.row_join(Q))
                v = e.col_join(sp.zeros(r, 1))
                w = a.row_join(c)
                J = A + e * a / pi - (C + e * c / pi) * Q.inv() * B
                lhs = pi * d * J.det()
                rhs = pi * K.det() + (w * K.adjugate() * v)[0]
                assert sp.cancel(lhs - rhs) == 0, (n, r, force_singular_k)
                assert lhs.is_Integer
                cases += 1
                singular_k_cases += int(K.det() == 0)
                nonzero_j_cases += int(J.det() != 0)
                for k in range(1, n + 1):
                    row_options = list(combinations(range(n), k))
                    col_options = list(combinations(range(n), k))
                    rows = rng.choice(row_options)
                    cols = rng.choice(col_options)
                    numerator = sp.cancel(pi * d * J.extract(rows, cols).det())
                    assert numerator.is_Integer, (n, r, k, rows, cols, numerator)
                    minor_checks += 1

    t = sp.Symbol("t", nonzero=True)
    dx = lambda expression: sp.diff(expression, t) / (2 * t)
    first = dx(sp.log(1 + t))
    second = dx(first)
    assert sp.simplify(first - 1 / (2 * t * (1 + t))) == 0
    assert sp.simplify(second + (1 + 2 * t) / (4 * t**3 * (1 + t)**2)) == 0

    N = sp.Symbol("N", nonzero=True, integer=True)
    evaluation = sp.Matrix([[1, N], [1, -N]])
    assert sp.expand(evaluation.det() + 2 * N) == 0

    print(json.dumps({
        "block_identity_cases": cases,
        "singular_K_cases": singular_k_cases,
        "nonzero_det_J_cases": nonzero_j_cases,
        "selected_minor_denominator_checks": minor_checks,
        "symbolic_iterated_derivative_checks": 2,
        "normalization_index_determinant_checks": 1,
        "result": "all exact checks passed",
    }, indent=2))


def check_relation_motions():
    """Exact checks for the relation-preserving motion calculation.

    This tests finite-lattice generators and the quotient metric. It does not test
    or assume any Diophantine height inequality.
    """

    from fractions import Fraction as F
    from math import gcd, lcm


    def radical(n):
        n = abs(n)
        result = 1
        p = 2
        while p * p <= n:
            if n % p == 0:
                result *= p
                while n % p == 0:
                    n //= p
            p += 1
        return result * n


    def bezout(a, b):
        """Return s,t with a*s+b*t=gcd(a,b)."""
        old_r, r = a, b
        old_s, s = 1, 0
        old_t, t = 0, 1
        while r:
            q = old_r // r
            old_r, r = r, old_r - q * r
            old_s, s = s, old_s - q * s
            old_t, t = t, old_t - q * t
        return old_s, old_t


    def check(a, b):
        assert 0 < a < b and gcd(a, b) == 1
        lengths = (a, b, a + b, b - a)
        qs = tuple(m // radical(m) for m in lengths)
        for i in range(4):
            for j in range(i):
                assert gcd(qs[i], qs[j]) == 1
        d = 1
        for q in qs:
            d *= q
        R = radical(a * b * (b * b - a * a))
        kappa = 2 if a % 2 and b % 2 else 1
        assert d * kappa * R == a * b * (b * b - a * a)
        d_full = lcm(*lengths)
        assert d_full * kappa == a * b * (b * b - a * a)
        assert d_full == d * R

        # z=a*v-b*u=1, then d*(u,v) is an actual allowed primitive lift.
        s, t = bezout(a, b)
        u, v = -t, s
        assert a * v - b * u == 1
        U, V = d * u, d * v
        for value, q in zip((U, V, U + V, V - U), qs):
            assert value % q == 0
        U_full, V_full = d_full * u, d_full * v
        for value, length in zip((U_full, V_full, U_full + V_full, V_full - U_full), lengths):
            assert value % length == 0

        # Compute the Gram matrix directly from the six edge logarithms.
        m00 = F(2, a * a) + F(1, (a + b) ** 2) + F(1, (b - a) ** 2)
        m11 = F(2, b * b) + F(1, (a + b) ** 2) + F(1, (b - a) ** 2)
        m01 = F(1, (a + b) ** 2) - F(1, (b - a) ** 2)
        e_norm = a * a * m00 + 2 * a * b * m01 + b * b * m11
        assert e_norm == 6
        w_norm = u * u * m00 + 2 * u * v * m01 + v * v * m11
        ew = a * u * m00 + (a * v + b * u) * m01 + b * v * m11
        quotient_norm_squared = w_norm - ew * ew / e_norm
        determinant = m00 * m11 - m01 * m01
        assert quotient_norm_squared == determinant / 6
        target = F(2 * (2 * a ** 4 + a * a * b * b + 2 * b ** 4),
                   3 * a * a * b * b * (b * b - a * a) ** 2)
        assert quotient_norm_squared == target
        primitive_norm_squared = d * d * quotient_norm_squared
        assert primitive_norm_squared == F(4 * a ** 4 + 2 * a * a * b * b + 4 * b ** 4,
                                           3 * kappa * kappa * R * R)


    pairs = {(1, N) for N in range(2, 101)}
    pairs.update((a, b) for b in range(2, 51) for a in range(1, b) if gcd(a, b) == 1)
    for a, b in sorted(pairs):
        check(a, b)
    print(f"PASS: {len(pairs)} primitive pairs; N=2,...,100 included; exact rational arithmetic.")



def check_cyclotomic_lattices():
    import json
    from math import gcd
    import sympy as sp

    q = sp.Symbol("q")
    gluing_checks = 0
    for p in (2, 3, 5, 7, 11):
        # Evaluation from the group-ring basis to Z + Z[zeta_p].
        evaluation = sp.ones(1, p).col_join(
            sp.eye(p - 1).row_join(-sp.ones(p - 1, 1))
        )
        primitive_gram = sp.eye(p - 1) - sp.ones(p - 1) / p
        product_gram = sp.diag(sp.Rational(1, p), primitive_gram)
        assert abs(evaluation.det()) == p
        assert evaluation.T * product_gram * evaluation == sp.eye(p)
        assert primitive_gram.det() == sp.Rational(1, p)
        assert sp.discriminant(sp.cyclotomic_poly(p, q), q).__abs__() == p ** (p - 2)
        gluing_checks += 1

    frobenius_checks = 0
    for n in range(1, 16):
        for k in (2, 3, 5, 7):
            d = gcd(k, n)
            matrix = sp.zeros(n)
            for j in range(n):
                matrix[k * j % n, j] = 1
            product = matrix * matrix.T
            image = {k * j % n for j in range(n)}
            expected = sp.diag(*[d if i in image else 0 for i in range(n)])
            assert product == expected
            assert len(image) == n // d
            frobenius_checks += 1

    congruence_checks = 0
    for n in (2, 6, 10):
        a = sum((j - 2) * q ** j for j in range(n))
        for p in (2, 3, 5):
            difference = sp.rem(a.subs(q, q ** p) - a ** p, q ** n - 1, q)
            assert all(int(c) % p == 0 for c in sp.Poly(difference, q).all_coeffs())
            congruence_checks += 1

    resultant_checks = 0
    for p in (2, 3, 5):
        phi = sp.cyclotomic_poly(p, q)
        for m in (1, 2, 3):
            for n in (1, 2, 3):
                assert abs(sp.resultant((q - 1) ** m, phi ** n, q)) == p ** (m * n)
                resultant_checks += 1
    for p, ell in ((2, 3), (2, 5), (3, 5), (3, 7), (5, 7)):
        assert abs(sp.resultant(sp.cyclotomic_poly(p, q), sp.cyclotomic_poly(ell, q), q)) == 1
        resultant_checks += 1

    hasse_checks = 0
    for m in (1, 2, 3):
        for n in (1, 2, 3):
            rows = []
            for node, order in ((1, m), (4, n)):
                for derivative in range(order):
                    rows.append([
                        sp.binomial(power, derivative) * node ** (power - derivative)
                        if power >= derivative else 0
                        for power in range(m + n)
                    ])
            assert abs(sp.Matrix(rows).det()) == 3 ** (m * n)
            hasse_checks += 1

    print(json.dumps({
        "cyclotomic_gluing_and_metric_cases": gluing_checks,
        "frobenius_singular_value_cases": frobenius_checks,
        "frobenius_congruence_cases": congruence_checks,
        "resultant_cases": resultant_checks,
        "hasse_interpolation_cases": hasse_checks,
        "result": "all exact checks passed",
    }, indent=2))


def check_complex_metric():
    import json
    import sympy as sp

    x, y = sp.symbols("x y", real=True)
    r2 = x*x + y*y
    q = 2*r2*r2 + 3*r2 - 2*(x*x-y*y) + 2
    assert sp.expand(q - sp.Rational(5, 4)*(1+r2)**2
                     - sp.Rational(3, 4)*(r2-1)**2 - 4*y*y) == 0
    assert sp.expand(sp.Rational(9, 4)*(1+r2)**2 - q
                     - sp.Rational(1, 4)*(r2-1)**2 - 4*x*x) == 0

    checked = 0
    for real in (-3, -1, 0, 1, 2, 4):
        for imag in (1, 2):
            t = sp.Integer(real) + sp.I*imag
            z = [sp.Integer(0), sp.Integer(0), 1/t, 1/t, 1/(1+t), 1/(t-1)]
            s = sum(z)
            computed = sum(v*sp.conjugate(v) for v in z) - s*sp.conjugate(s)/6
            q_value = q.subs({x: real, y: imag})
            denominator = (t*(t*t-1))*sp.conjugate(t*(t*t-1))
            target = 2*q_value/(3*denominator)
            assert sp.simplify(computed-target) == 0
            checked += 1
    print(json.dumps({
        "complex_quotient_metric_cases": checked,
        "symbolic_metric_bound_certificates": 2,
        "result": "all exact checks passed",
    }, indent=2))


if __name__ == "__main__":
    check_block_calculus()
    check_relation_motions()
    check_cyclotomic_lattices()
    check_complex_metric()
    print("PASS: every check completed successfully.")
