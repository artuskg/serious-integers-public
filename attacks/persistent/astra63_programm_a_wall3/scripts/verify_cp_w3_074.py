#!/usr/bin/env python3
"""The first-order deformation and absolute simplicity test at 23."""
from sys import argv
from sympy import Matrix, Poly, diff, prod, resultant, symbols


def count_points(roots, p, degree):
    # x = a + b*i.  -1 is a nonsquare modulo 23.
    total = 1
    for a in range(p):
        for b in range(p if degree == 2 else 1):
            u, v = 1, 0
            for r in roots:
                u, v = (u * (a-r) - b*v) % p, (u*b + v*(a-r)) % p
            arg = u if degree == 1 else (u*u+v*v) % p
            # In the quadratic field square status is read from the norm.
            total += 1 if arg == 0 else (2 if pow(arg, (p-1)//2, p) == 1 else 0)
    return total


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    p = 23
    x, t = symbols("x t")
    roots = [0, 1, 2, 4, 7]
    f = prod(x-a for a in roots)
    matrix = Matrix(2, 2, lambda i, j: sum(
        a**(i+j) / diff(f, x).subs(x, a) for a in (4, 7)))
    if matrix.det()*5040 != -1 or any(int(n) % p == 0 for n in
                                      [matrix.det().p, matrix.det().q]):
        raise RuntimeError(f"bad Kodaira-Spencer form {matrix}")
    s1 = p + 1 - count_points(roots, p, 1)
    s2 = p*p + 1 - count_points(roots, p, 2)
    P = Poly(x**4 - s1*x**3 + (s1**2-s2)*x**2/2 - p*s1*x + p**2, x)
    if P.all_coeffs() != [1, -4, -2, -92, 529] or not P.is_irreducible:
        raise RuntimeError(f"wrong special-fibre characteristic polynomial {P}")
    ratios = Poly(resultant(P.as_expr(), P.as_expr().subs(x, t*x), x), t)
    others = ratios.exquo(Poly((t-1)**4, t))
    if any(Q.is_cyclotomic for Q, _ in others.factor_list()[1]):
        raise RuntimeError("a non-diagonal Frobenius ratio has finite order")
    print("The Jacobian has invertible first variation and absolutely simple reduction at 23.")


if __name__ == "__main__":
    main()
