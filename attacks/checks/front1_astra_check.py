#!/usr/bin/env python3
"""Exact certificates for the scalar witnesses and the rank-two correspondence.

Run with Python 3 and SymPy. Lattice reduction and floating-point arithmetic
are unnecessary for verification.
"""

from functools import cache
from math import comb, factorial, gcd, prod

import sympy as sp


T, X, S = sp.symbols("T X S")
A = sp.Matrix([[0, 1], [1, 1]])  # multiplication by alpha in (1, alpha)
ONE = sp.eye(2)
F2 = sp.Poly(T**2 - 3*T + 1, T)
F3 = sp.Poly(T**2 - 4*T - 1, T)
F6 = sp.Poly(T**2 - 18*T + 1, T)
PHI12 = sp.Poly(T**4 - T**2 + 1, T)


def centered_polynomial(real_poly, half_degree):
    """Return T^D g(T+T^-1) as an ordinary integer polynomial."""
    coefficients = [0] * (2*half_degree + 1)
    for (j,), coefficient in real_poly.terms():
        assert j <= half_degree
        for i in range(j + 1):
            coefficients[half_degree - j + 2*i] += coefficient * comb(j, i)
    return sp.Poly.from_list(coefficients[::-1], T, domain=sp.ZZ)


def in_leg(poly, generator, prime, order):
    for j in range(order):
        poly, remainder = poly.div(generator)
        if any(c % prime**(order-j) for c in remainder.all_coeffs()):
            return False
    return True


def positive_on(poly, left, right):
    """Sturm certificate, including the endpoints."""
    assert poly.eval(left) > 0 and poly.eval(right) > 0
    assert poly.count_roots(left, right) == 0


def check_block(k, real_poly, mass, value_factors, forced_order):
    g = centered_polynomial(real_poly, 4*k)
    assert g.degree() == 8*k and g.content() == 1
    assert sum(map(abs, g.all_coeffs())) == mass
    assert g.rem(PHI12**forced_order).is_zero
    assert in_leg(g, F3, 2, 3*k) and in_leg(g, F2, 3, 3*k)
    magnitude = prod(p**v for p, v in value_factors.items())
    assert abs(real_poly.eval(18)) == magnitude
    # Keep f6 first. The resultant is the global determinant in the question.
    assert F6.resultant(g) == magnitude**2
    assert all(2*value_factors[p] >= 12*k for p in (2, 3))
    print(f"k={k}: degree {g.degree()}, content 1, mass {mass}, "
          f"resultant valuations {(2*value_factors[2], 2*value_factors[3])}")


def scalar_certificates():
    h = sp.Poly((T**2+1)**3 * (T**2-1), T)
    seed = sp.Poly((T**2+1)**24 * (T-1)**12, T) * PHI12
    assert F6.resultant(h) == -5*2**12*3**12
    assert F6.resultant(seed) == 18**48 * 16**12 * 321**2
    assert in_leg(seed, F3, 2, 24) and in_leg(seed, F2, 3, 24)

    z = S-3
    b = 467*z**5-9*z**4-310*z**3+108*z**2+27*z-27
    r = sp.Poly(S**10*(S-4)**2*z*b, S)
    check_block(9, sp.Poly(r.as_expr().subs(S, X**2), X), 2262600,
                {2: 55, 3: 54, 5: 2, 7: 1, 17: 1, 107: 1}, 1)
    assert 2262600**2 < 27**9
    positive_on(27**9 - 4*r**2, 0, 4)

    z = X**2-3
    a = 219*z**4-101*z**3-351*z**2-27*z+108
    b = 93*z**4-57*z**3-156*z**2-18*z+54
    g = sp.Poly(X**22*(X-2)**3*(X+2)**2*z**2*(a+X*b), X)
    check_block(10, g, 2939632, {2: 60, 3: 60, 5: 2, 107: 2}, 2)
    for sign in (-1, 1):
        positive_on(1417554 + sign*g, -2, 2)
    assert 10*1417554 < 27**5

    # The exact maximum is -g(c), with c specified by an isolating interval.
    left, right = sp.Rational(129, 100), sp.Rational(131, 100)
    assert g.diff().count_roots(left, right) == 1
    assert -g.eval(sp.Rational(12987, 10000)) > 1417553
    for sign in (-1, 1):
        positive_on(1417553 + sign*g, -2, left)
        positive_on(1417553 + sign*g, right, 2)
    print("degree-80 circle maximum lies strictly between 1417553 and 1417554")


def matrix_eval(poly, point):
    value = sp.zeros(2)
    for coefficient in poly.all_coeffs():
        value = value*point + coefficient*ONE
    return value


def ghost_and_rational_pencil():
    conjugation = sp.Matrix([[1, 1], [0, -1]])
    conjugate = ONE-A
    beta = A**6
    assert conjugation*A*conjugation == conjugate
    assert beta == 5*ONE+8*A
    f1 = sp.Poly(T**2-T-1, T)
    assert [matrix_eval(f, beta).det() for f in (f1, F2, F3)] == [-319, 225, -304]
    assert matrix_eval(f1*F2*F3, beta).det() == 21819600
    assert matrix_eval(f1, A**11).det() == -39204
    for p, order, separable_degree in ((2, 3, 3), (3, 8, 2)):
        assert sp.Poly(f1.as_expr(), T, modulus=p).is_irreducible
        assert (A**p-conjugate).applyfunc(lambda c: c % p).is_zero_matrix
        assert next(j for j in range(1, order+1)
                    if (A**j-ONE).applyfunc(lambda c: c % p).is_zero_matrix) == order
        reduced = sp.Poly(T**separable_degree-1, T, modulus=p)
        assert reduced.gcd(reduced.diff()).degree() == 0
        assert reduced**p == sp.Poly(T**6-1, T, modulus=p)

    c = 3*conjugate**3-2*conjugate**2
    gamma = 4*conjugate**2-3*ONE
    assert c == gamma == 5*ONE-4*A
    assert beta-gamma == 12*A and (beta-gamma).det() == -144

    x, y = sp.symbols("x y")
    pencil = 12*x*ONE-y*(beta-gamma)
    assert pencil.det().expand() == 144*(x**2-x*y-y**2)
    for p in (2, 3):
        assert all((i*i-i*j-j*j) % p for i in range(p) for j in range(p)
                   if i != 0 or j != 0)
    print("ghost norms -319, 21819600, -39204; common cubic determinant -144")


def horizontal_and_mahler():
    for p in (2, 3, 5, 7):
        # Diagonal additive relations in the basis 1, u, ..., u^(p-1).
        diagonal = [0] + [p]*(p-1)
        assert prod(diagonal[1:]) == p**(p-1)
        for s in range(2 if p == 2 else 1, 7):
            n = (1+p**s)**p-1
            assert n % p**(s+1) == 0 and n % p**(s+2) != 0
    diagonal6 = [gcd(*(a for a, i in [(6, 1), (3, 2), (2, 3)] if i <= j))
                 for j in range(6)]
    assert diagonal6 == [0, 6, 3, 1, 1, 1]
    assert prod(diagonal6[1:]) == 18 and prod(gcd(6, a) for a in diagonal6) == 108

    w, Y = sp.symbols("w Y")
    for p, q in [(2, 4), (3, 3), (3, 9)]:
        relation = sp.Poly(Y**q-Y+w, Y, w, modulus=p)
        assert relation.diff(Y) == sp.Poly(-1, Y, w, modulus=p)
        for m in range(3):
            trunc = sp.Poly(sum(w**(q**j) for j in range(m+1)), w, modulus=p)
            residual = trunc**q-trunc+sp.Poly(w, w, modulus=p)
            assert residual == sp.Poly(w**(q**(m+1)), w, modulus=p)
            # y = T^(q^m) = w^(-q^m). The degree-q norm numerator is exactly 1.
            assert sp.cancel(residual.as_expr() / w**(q*q**m)) == 1
    print("horizontal valuations, torsion 18 versus 108, and Mahler numerator 1 verified")


@cache
def sixth_power(u, v):
    value = (u*ONE+v*A)**6
    return int(value[0, 0]), int(value[1, 0])


def finite_difference(i, j):
    weights = [((-1)**(i+j-h-k)*comb(i, h)*comb(j, k), sixth_power(h, k))
               for h in range(i+1) for k in range(j+1)]
    return tuple(sum(w*pair[c] for w, pair in weights) for c in (0, 1))


def optimal_coordinate_degrees():
    diffs = {(i, j): finite_difference(i, j) for i in range(7) for j in range(7-i)}
    for (i, j), pair in diffs.items():
        assert all(c % (factorial(i)*factorial(j)) == 0 for c in pair)
    moduli = [gcd(*(c for (i, j), pair in diffs.items() if i+j > d for c in pair))
              for d in range(6)]
    assert moduli == [1, 1, 30, 60, 360, 720]
    for u in range(12):
        for v in range(12):
            j = u*u+v*v-u*v*(u+v-1)
            star = u*ONE+v*(ONE-A)
            gamma = 4*star**2-3*j*ONE
            actual = sixth_power(u, v)
            assert all((actual[i]-gamma[i, 0]) % 12 == 0 for i in (0, 1))

    u, v = sp.symbols("u v")
    removed = sp.zeros(2)
    for i in range(7):
        removed += (comb(6, i)*A**(6-i) * sp.FallingFactorial(u+5, i)
                    * sp.FallingFactorial(v, 6-i))
    p5 = (u*ONE+v*A)**6-removed
    assert max(sp.Poly(entry, u, v).total_degree() for entry in p5[:, 0]) == 5
    at_alpha = removed.subs({u: 0, v: 1})
    assert at_alpha == 720*A and at_alpha.det() == -(720**2)
    print(f"optimal integral-coordinate moduli for degrees 0..5: {moduli}")
    print("all 144 cubic residue pairs and degree-five determinant -518400 verified")


if __name__ == "__main__":
    scalar_certificates()
    ghost_and_rational_pencil()
    horizontal_and_mahler()
    optimal_coordinate_degrees()
