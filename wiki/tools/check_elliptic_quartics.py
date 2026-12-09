"""Exact characteristic-zero certificates for the two complete intersections in B13."""
from itertools import product

import sympy as sp


def even_quartic_j(a, b, c):
    """j of the double cover branched at the roots of a*T^4 + b*T^2 + c."""
    a, b, c = map(sp.sympify, (a, b, c))
    assert a*c != 0 and b**2 != 4*a*c
    return sp.cancel(16*(b**2 + 12*a*c)**3 / (a*c*(b**2 - 4*a*c)**2))


def check_octic():
    x0, x1, x2, x3, lam, mu, nu = sp.symbols("x0 x1 x2 x3 lam mu nu")
    coords = (x0, x1, x2, x3)
    u, v = x0**2 + x2**2, x1**2 + x3**2
    p, s = x0*x2, x1*x3
    q1, q2 = u + lam*s, v + lam*p
    octic = x0**8 + x2**8 - x1**8 - x3**8
    a = (u - lam*s)*(u**2 + (lam*s)**2 - 4*p**2)
    b = (v - lam*p)*(v**2 + (lam*p)**2 - 4*s**2)
    assert sp.expand(octic - a*q1 + b*q2 - (lam**4 - 2)*(s**4 - p**4)) == 0

    pencil = (sp.hessian(mu*q1 + nu*q2, coords) / 2).det()
    factors = (mu**2 - (lam*nu/2)**2)*(nu**2 - (lam*mu/2)**2)
    assert sp.expand(pencil - factors) == 0
    # At lam^4 = 2 the product of the outer coefficients is 1/8.
    f = sp.Poly(pencil.subs(nu, 1), mu)
    ac = sp.rem(f.nth(4)*f.nth(0), lam**4 - 2, lam)
    middle = sp.rem(f.nth(2), lam**4 - 2, lam)
    assert (ac, middle) == (sp.Rational(1, 8), sp.Rational(9, 8))
    assert sp.rem(sp.discriminant(f.as_expr(), mu), lam**4 - 2, lam) != 0
    j_source = even_quartic_j(ac, middle, 1)
    assert j_source == sp.Rational(2*177**3, 7**4)

    # Work over Q including the parameter equation, before taking any radicals.
    ideal = sp.groebner([q1, q2, lam**4 - 2], *coords, lam, order="grevlex", domain=sp.QQ)
    t4 = 2*x3**4 + 3*x1**2*x3**2 + 2*x1**4
    assert ideal.reduce((x0**2 - x2**2)**2 + lam**2*t4)[1] == 0
    assert ideal.reduce(4*x0**8*x2**8 - (x1**2 + x3**2)**8)[1] == 0
    j_double = even_quartic_j(2, 3, 2)
    assert j_double == sp.Rational(740772, 49)

    # Diagonal phases zeta_8^(0,i,j,k) preserving the two quadric lines.
    stabilizer = {(i, j, k) for i, j, k in product(range(8), repeat=3)
                  if 2*j % 8 == (i+k) % 8 == 0 and 2*i % 8 == 2*k % 8 == j}
    assert stabilizer == {(2*n, 4*n % 8, -2*n % 8) for n in range(4)}
    # A stabilizer in G4 contains its involution. Test both projective fixed lines.
    for vanished, left, right in [({x0: 0, x2: 0}, x1, x3), ({x1: 0, x3: 0}, x0, x2)]:
        restrictions = [q.subs(vanished) for q in (q1, q2)]
        affine = [q.subs(right, 1) for q in restrictions]
        assert sp.resultant(*affine, left) == lam**2
        assert any(q.subs({left: 1, right: 0}) == 1 for q in restrictions)
    assert 8*4 // len(stabilizer) == 8

    # Residual involution (t,w) -> (-t,-w) on w^2 = 2t^4 + 3t^2 + 2.
    t, w = sp.symbols("t w")
    X, Y = 2*t**2, 2*t*w
    quartic = t4.subs({x1: 1, x3: t})
    assert sp.expand(Y**2 - X*(X**2 + 3*X + 4) - 4*t**2*(w**2 - quartic)) == 0
    b2, b4, b8 = 12, 8, -16  # Weierstrass invariants for Y^2 = X^3 + 3X^2 + 4X
    j_plane = sp.Rational((b2**2 - 24*b4)**3, -b2**2*b8 - 8*b4**3)
    assert j_plane == sp.Rational(432, 7)
    # At x0=0 and x2=0, t^2=-1 and w=-i*t and i*t respectively.
    for sign in (1, -1):
        four_torsion = {t: sp.I, w: sign}
        assert (X.subs(four_torsion), Y.subs(four_torsion)) == (-2, sign*2*sp.I)
    x, y = -2, 2*sp.I
    slope = (3*x**2 + 6*x + 4)/(2*y)
    double_x = slope**2 - 3 - 2*x
    assert (double_x, slope*(x-double_x)-y) == (0, 0)
    return j_source, j_double, j_plane


def check_plane_contacts():
    # Eliminate the fourth roots in 4*y0*y2 = (A+B)^8 and impose the plane.
    A, B, Z = sp.symbols("A B Z")
    y0, y1, y3 = sp.symbols("y0 y1 y3")
    y2 = y1 + y3 - y0
    norm = sp.Poly(sp.prod(Z - (A + phase*B)**8 for phase in (1, sp.I, -1, -sp.I)), A, B, Z)
    equation = 0
    for (i, j, k), coefficient in norm.terms():
        assert i % 4 == j % 4 == 0
        equation += coefficient*y1**(i//4)*y3**(j//4)*(4*y0*y2)**k
    plane = sp.Poly(equation, y0, y1, y3)
    assert plane.is_homogeneous and plane.total_degree() == 8
    restrictions = [
        ({y0: 0}, y1-y3, (0, 1, 1)),          # y0 = 0
        ({y1: 0}, 2*y0-y3, (1, 0, 2)),        # y1 = 0
        ({y0: y1+y3}, y1-y3, (2, 1, 1)),      # y2 = 0
        ({y3: 0}, 2*y0-y1, (1, 2, 0)),        # y3 = 0
    ]
    for line, linear_form, point in restrictions:
        assert sp.expand(plane.as_expr().subs(line) - linear_form**8) == 0
        assert any(plane.diff(var)(*point) != 0 for var in plane.gens)


def check_sextic():
    x0, x1, x2, x3, alpha, gamma, mu, nu = sp.symbols("x0 x1 x2 x3 alpha gamma mu nu")
    coords = (x0, x1, x2, x3)
    v, d = x1**2 + x3**2, x3**2 - x1**2
    q1 = x0**2 + x2**2 - alpha*v
    q2 = x0*x2 - gamma*d
    parameters = [4*alpha**3 - 1, 4*alpha*gamma**2 + 1]
    basis = sp.groebner([q1, q2, *parameters], *coords, alpha, gamma, order="grevlex", domain=sp.QQ)
    assert basis.reduce(x0**6 + x2**6 - x1**6 - x3**6)[1] == 0
    assert sp.expand(v**3/4 + 3*v*d**2/4 - x1**6 - x3**6) == 0

    pencil = (sp.hessian(mu*q1 + nu*q2, coords) / 2).det()
    expected = alpha**2*(mu**2 - nu**2/4)*(mu**2 + nu**2)
    parameters_only = sp.groebner(parameters, alpha, gamma, domain=sp.QQ.frac_field(mu, nu))
    assert parameters_only.reduce(pencil - expected)[1] == 0
    f = sp.Poly((mu**2 - sp.Rational(1, 4))*(mu**2 + 1), mu)
    assert f.degree() == 4 and f.gcd(f.diff()).degree() == 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the exact assertions are enabled.")
    j_source, j_double, j_plane = check_octic()
    check_plane_contacts()
    check_sextic()
    print(f"N=8: exact identity, smooth genus-one quartic, j(E)={j_source}, "
          f"j(E/G2)={j_double}, j(E/G4)={j_plane}")
    print("Plane image: degree 8, four smooth contacts of order 8")
    print("N=6: exact sextic identity, square-free pencil; smooth genus-one quartic")
