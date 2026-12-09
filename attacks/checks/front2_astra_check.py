#!/usr/bin/env python3
"""Exact Front 2 checks. Run with Python 3 and SymPy. No file or network I/O."""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, gcd, lcm, prod

from sympy import Matrix, Poly, Rational, diff, divisor_sigma, eye, factor, factorint
from sympy import fibonacci, simplify, symbols
from sympy.ntheory.modular import crt


@lru_cache(maxsize=None)
def radical(n):
    return prod(int(p) for p in factorint(abs(n)))


def valuation(n, p):
    if n == 0:
        raise ValueError("valuation needs a nonzero argument")
    value = 0
    while n % p == 0:
        n //= p
        value += 1
    return value


def exponentiated_cost(a_value, b_value, c, rad, weight):
    """Compare actual local norms with the closed determinant cost formula."""
    image = Fraction(rad**weight * a_value, b_value)
    real_norm = Fraction(c**weight * abs(a_value), abs(b_value))
    actual = image.denominator * max(1, real_norm)
    expected = Fraction(max(abs(b_value), c**weight * abs(a_value)),
                        gcd(abs(b_value), rad**weight * abs(a_value)))
    assert actual == expected
    return actual


def bounded_coefficients(length, budget):
    if length == 0:
        yield ()
        return
    for coefficient in range(-budget, budget + 1):
        for rest in bounded_coefficients(length - 1, budget - abs(coefficient)):
            yield (coefficient,) + rest


def check_selected_differential():
    t = symbols('t')
    phi = 1 - t**-2
    assert factor(diff(phi, t) / (phi*(1-phi))) == 2*t/((t-1)*(t+1))
    hull_tests = 0
    for a0, ax, ay, axx, axy, ayy in bounded_coefficients(6, 4):
        q0, q1, q2 = a0 + ay + ayy, ax + ay + axy + 2*ayy, axx + axy + ayy
        for n in (16, 20, 64):
            if q0 + q1*n + q2*n*n == 0:
                assert (q0, q1, q2) == (0, 0, 0)
            hull_tests += 1
    for n in range(2, 2050, 2):
        rad = radical((n-1)*n*(n+1))
        assert rad == radical(n-1)*radical(n)*radical(n+1)
        parallel = prod(j // radical(j) for j in (n-1, n, n+1))
        assert parallel == n*(n*n-1)//rad
        primitive_image = Fraction(rad, n*n) * Fraction(2*n, n*n-1) * parallel
        assert primitive_image == 2
        d_squared = Fraction(2*(2*n**4 + n*n + 2), 3)
        norm_squared = 4*n**4 / d_squared
        assert 1 < norm_squared < 3
        assert d_squared/rad**2 * norm_squared == Fraction(2*n*n, rad)**2
    print(f"T07: {hull_tests} bounded quadratic evaluations; 1024 even N, primitive index 2.")
    print(f"N=64: R={radical(64*4095)}, tangent step=96, exp(budget)=",
          Fraction(2*64**2, radical(64*4095)))
    parity_counts = {1: 0, 2: 0}
    for b in range(2, 65):
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            m = a*b*(b*b-a*a)
            rad = radical(m)
            kappa = 2 if a % 2 == b % 2 == 1 else 1
            assert m % (kappa*rad) == 0
            z = m // (kappa*rad)
            point = Fraction(b*b-a*a, b*b)
            dy = Fraction(2*a*z, b**3)
            image = Fraction(rad, b*b)*dy/(point*(1-point))
            assert image == 2//kappa
            d_squared = Fraction(2*(2*a**4 + a*a*b*b + 2*b**4), 3)
            norm_squared = 4*b**4/d_squared
            assert 1 < norm_squared < 3
            assert (d_squared/(kappa*rad)**2)*norm_squared == Fraction(2*b*b, kappa*rad)**2
            parity_counts[int(image)] += 1
    print(f"Primitive parallelograms: index-one and index-two counts {parity_counts}.")


def check_specialization_and_gram():
    x = symbols('x', nonzero=True)
    for n in (2, 10, 16, 64, 512):
        order = Matrix([[1, n], [1, -n]])
        assert abs(order.det()) == 2*n
        assert order.inv()*Matrix([2*n, 0]) == Matrix([n, 1])
        assert (order.inv()*Matrix([1, 0]))[1] == Rational(1, 2*n)
    for ramification, size in product((2, 3, 5), range(1, 6)):
        different = ramification*x**(ramification-1)
        rows = []
        for i in range(size):
            values = [x**i]
            for j in range(1, size):
                values.append(diff(values[-1], x)/(j*different))
            rows.append(values)
        assert simplify(Matrix(rows).det()*different**comb(size, 2)) == 1
    column = Matrix([3, 4])
    integral = Matrix([[-1, 1]])
    orthogonal = column.T/25
    assert integral*column == orthogonal*column == Matrix([1])
    assert integral.dot(integral) == 2 and orthogonal.dot(orthogonal) == Rational(1, 25)
    assert lcm(*(int(v.q) for v in orthogonal)) == 25
    assert lcm(*(int((a*b).q) for a in orthogonal for b in orthogonal)) == 625
    print("T08/T09: 5 order indices, 15 divided Wronskians, Gram denominators 25 and 625.")


def check_moving_poles():
    checks = 0
    for c in range(2, 51):
        for a in range(1, c):
            if gcd(a, c) != 1:
                continue
            rad = radical(a*(c-a)*c)
            for r, s in ((7, -1), (2, 3), (1 + a % 7, -9), (-3, 1)):
                b_value = r*a + s*c
                boundary = r*s*(r+s)
                if b_value and boundary:
                    exp_cost = exponentiated_cost(1, b_value, c, rad, 1)
                    assert exp_cost*radical(boundary) >= c
                    checks += 1
            for w in (1, 2, 3):
                # Numerator X+2Z, denominator X^(w+1)+s Z^(w+1).
                s = 2 + a % 5
                exp_cost = exponentiated_cost(a + 2*c, a**(w+1) + s*c**(w+1), c, rad, w)
                assert exp_cost*radical(s*(1+s))**w >= c**w
                # Scale the optimal primitive map by a nonzero rational.
                for z in (Fraction(1), Fraction(-5, 7), Fraction(13, 2)):
                    cost = z.denominator*max(1, abs(z)*Fraction(c, rad)**w)
                    optimum = max(1, Fraction(c, rad)**w)
                    assert cost >= optimum and (z != 1 or cost == optimum)
                checks += 1
    print(f"Moving poles: {checks} exact cost and boundary-radical inequalities.")


def check_balanced():
    for p, n in product((5, 7, 11, 13, 17), range(1, 11)):
        a = p**n
        b, c = 6*a+1, 7*a+1
        assert gcd(a, c) == 1 and Fraction(1, 8) <= Fraction(a, c) < Fraction(1, 7)
        rad = p*radical(b)*radical(c)
        assert valuation(a, p) - valuation(rad, p) == n-1
        assert exponentiated_cost(1, a, c, rad, 1) == Fraction(c, p)
        assert exponentiated_cost(1, 7*a-c, c, rad, 1) == c
        assert exponentiated_cost(1, c, c, rad, 1) == Fraction(c, radical(c))
        # For P(e)=abc, J=(rad/a)Ze, L=rad Z. Finite losses are zero;
        # the negative part sums to log(bc), and the real norm is bc^2.
        coefficient_on_primitive_bases = Fraction(rad, a)*a*b*c/rad
        assert coefficient_on_primitive_bases == b*c
        real_norm = Fraction(a*b*c, 1) / Fraction(a, c)
        assert real_norm/rad == Fraction(c, rad)*b*c >= Fraction(c, p)
        assert (real_norm/(b*c))/rad == Fraction(c, rad)
        if (p, n) == (11, 4):
            print(f"Balanced (p,n)=(11,4): (a,b,c)=({a},{b},{c}), R={rad}, "
                  f"pole at 0 finite factor={p**(n-1)}, pole 7X-Z total={c}, "
                  f"exp(depth-glued budget)={real_norm/rad}.")
    bad_primes = (2, 3, 5, 7)
    p = 11
    period = lcm(*(q**valuation(56, q)*(q-1) for q in bad_primes))
    for n in (period, 2*period, 3*period):
        a = p**n
        bc = (6*a+1)*(7*a+1)
        assert prod(q**valuation(bc, q) for q in bad_primes) == 56
    print(f"Balanced: 50 triples and 3 exceptional-support checks (period {period}).")


def check_finite_menu():
    # Four simple poles at 0, 1, infinity, 1/2, on one balanced rational point.
    primes = (5, 7, 11, 13)
    for target in (100, 1000, 10000, 100000, 1000000):
        powers = []
        for p in primes:
            power = p
            while power < target:
                power *= p
            powers.append(power)
        q = prod(powers)
        a0 = int(crt(powers, (0, 1, 1, pow(2, -1, powers[3])))[0])
        c0 = int(crt(powers, (1, 1, 0, 1))[0])
        point = Fraction(q+a0, 7*q+c0)
        a, c = point.numerator, point.denominator
        assert Fraction(1, 8) <= point <= Fraction(3, 7)
        for p, d, power in zip(primes, (a, a-c, c, 2*a-c), powers):
            cusp_layer = int(a*(c-a)*c % p == 0)
            assert p**valuation(d, p) >= power and d != 0
            assert p**(valuation(d, p)-cusp_layer)*p >= target
    print("Finite menu: simultaneous certified finite loss on four branches for 5 CRT points.")


def check_fibonacci():
    columns = 0
    for m in range(3, 27):
        a, b, lower = (int(fibonacci(j)) for j in (m, m+1, m-1))
        inverse = pow(a, -1, b)
        assert min(inverse, b-inverse) == lower
        assert abs(a*lower - b*int(fibonacci(m-2))) == 1
        minimum = b-a  # attained by (-1,1)
        for x in range(1, lower+1):
            y = (-a*x)//b
            for nearest in (y, y+1):
                d = abs(a*x + b*nearest)
                if d:
                    minimum = min(minimum, d*max(x, abs(nearest)))
            columns += 1
        assert minimum == lower
    print(f"Fibonacci: 24 rows, {columns} positive x, exact product and unit minima; (34,55) costs 21.")


NODES = (-2, -1, 0, 1, 2, 3)
DIFFERENCES = (-1, 5, -10, 10, -5, 1)
EDGES = ((0, 1), (1, 2), (2, 0))
TOP_VALUES = (72, 84, 89, 84, 72)


def top_value(s):
    return sum(comb(4, j)*coefficient*(1-s)**(4-j)*s**j
               for j, coefficient in enumerate(TOP_VALUES))


def check_curvature_coefficients():
    s = symbols('s')
    assert factor(top_value(s) - 6*(s+2)*(s+1)*(s-2)*(s-3)) == 0
    assert [top_value(m) for m in NODES] == [0, 0, 72, 72, 0, 0]
    assert gcd(*TOP_VALUES) == 1
    labels = symbols('e0:3')
    monomials = [(i, j, 4-i-j) for i in range(5) for j in range(5-i)]
    rows = []
    for i, j in EDGES:
        for m in (-2, -1, 2, 3):
            node = Poly(((1-m)*labels[i]+m*labels[j])**4, *labels)
            rows.append([node.coeff_monomial(exponents) for exponents in monomials])
    matrix = Matrix(rows)
    assert matrix.shape == (12, 15) and matrix.rank() == 11
    vertex_value = []
    for powers in monomials:
        positive = sorted(n for n in powers if n)
        vertex_value.append({(4,): 72, (1, 3): 84, (2, 2): 89}.get(tuple(positive), 0))
    assert matrix*Matrix(vertex_value) == Matrix.zeros(12, 1)
    endpoint = symbols('W0:3')
    total = 0
    for i, j in EDGES:
        nodes = list(symbols(f'Q{i}{j}_0:6'))
        nodes[2:4] = [endpoint[i], endpoint[j]]
        value = sum(b*top_value(m)*w for b, m, w in zip(DIFFERENCES, NODES, nodes))
        assert simplify(value - 720*(endpoint[j]-endpoint[i])) == 0
        total += value
    assert simplify(total) == 0
    marked = Matrix([[-9, 10], [10, -9]])
    assert marked.det() == -19 and gcd(*(int(v) for v in marked)) == 1
    left, right = endpoint[:2]
    pushed_edge = 720*(right-left)
    assert marked*Matrix([72*left, 72*right]) == Matrix([72*left+pushed_edge, 72*right-pushed_edge])
    rho, eta_log, w = symbols('rho eta_log w')
    assert Matrix([[1, rho], [eta_log, rho*eta_log + 72*w]]).det() == 72*w
    x, y = symbols('x y')
    for order in (1, 2, 5):
        actions = []
        for a, b in ((x, y+2*order*x), (x-2*order*y, y)):
            columns = []
            for j in range(5):
                polynomial = Poly(a**(4-j)*b**j, x, y)
                columns.append(Matrix([polynomial.coeff_monomial((4-k, k)) for k in range(5)]))
            actions.append(Matrix.hstack(*columns).T-eye(5))
        assert all(action.rank() == 4 for action in actions)
        assert Matrix.vstack(*actions).rank() == 5
    print("RA23: exact class pushout on formal node classes, rank 11/15 constraints, "
          "marked determinant 72w, endpoint Smith factors 1,19; transvections have no common fixed covector.")


@lru_cache(maxsize=None)
def sigma5(n):
    return int(divisor_sigma(n, 5))


def local_top_log(t, p, precision, odd_only=True):
    """RA17 series F_4, or H_4 on all indices, modulo p^precision."""
    assert t.numerator % p == 0 and t.denominator % p != 0
    modulus = p**precision
    value = 0
    # For the omitted n, n*v_p(t)-v_p(n) >= n/2 >= precision.
    for n in range(1, 2*precision+1, 2 if odd_only else 1):
        term = Fraction(sigma5(n), n)*t**n
        value += term.numerator*pow(term.denominator, -1, modulus)
    return value % modulus


def lambda_parameter(t, p, precision):
    """The Jacobi product for lambda on the width-two cusp; input in p Z_p."""
    modulus = p**precision
    ratio = 1
    for j in range(1, precision+1):
        numerator = 1 + pow(t, 2*j, modulus)
        denominator = 1 + pow(t, 2*j-1, modulus)
        ratio = ratio*numerator*pow(denominator, -1, modulus) % modulus
    return 16*t*pow(ratio, 8, modulus) % modulus


def check_rational_tate_parameters():
    # First two entries have one unit summand; only their local cusp parameter is tested.
    cases = [(50**2-1, 50**2, 7, 'zero'), (64**2-1, 64**2, 13, 'zero')]
    for n, p, cusp in ((1, 11, 'zero'), (3, 11, 'zero'), (4, 11, 'zero'),
                       (3, 7, 'one'), (1, 13, 'infinity'), (4, 23, 'infinity')):
        a = 11**n
        cases.append((a, 7*a+1, p, cusp))
    for a, c, p, cusp in cases:
        z = {'zero': Fraction(a, c), 'one': Fraction(c-a, c), 'infinity': Fraction(c, a)}[cusp]
        d = valuation(z.numerator, p)
        assert d >= 1 and z.denominator % p
        precision = d+4
        modulus = p**precision
        residue = z.numerator*pow(z.denominator, -1, modulus) % modulus
        t = 0
        # lambda'(t) = 16 mod p on p Z_p, so this step gains a p-adic digit.
        for _ in range(precision):
            t = (t+(residue-lambda_parameter(t, p, precision))*pow(16, -1, modulus)) % modulus
        assert lambda_parameter(t, p, precision) == residue and valuation(t, p) == d
        parameter = Fraction(t)
        selected = local_top_log(parameter, p, precision)
        even = 48*local_top_log(parameter**2, p, precision, odd_only=False)
        even -= 24*local_top_log(parameter**4, p, precision, odd_only=False)
        # Both unselected cusp label signs are allowed in the normalized RA17 formula.
        for log_value in (selected, selected+even, selected-even):
            assert valuation(72*log_value % modulus, p) == d
        if (a, c, p) == (11**3, 7*11**3+1, 7):
            print(f"Balanced unselected cusp at 7: z={z}, t={t} mod {modulus}, "
                  f"normalized determinant valuations={d} for both labels.")
    print(f"Rational Tate parameters: {len(cases)} marked reductions, all inverted modulo p^(d+4).")


def check_local_logs():
    cases = 0
    for p, d, alpha in product((7, 11, 13, 17), (1, 2, 4), (1, 2)):
        t, u = Fraction(p**d), Fraction(1+p**alpha)
        vertices = [t, t*u, t*u**2]
        precision = d+alpha+2
        modulus = p**precision
        endpoints = [local_top_log(vertex, p, precision) for vertex in vertices]
        observed = []
        for i, j in EDGES:
            values = [local_top_log(vertices[i]*(vertices[j]/vertices[i])**m, p, precision)
                      for m in NODES]
            pushed = sum(b*top_value(m)*w for b, m, w in zip(DIFFERENCES, NODES, values))
            assert (pushed-720*(endpoints[j]-endpoints[i])) % modulus == 0
            observed.append(pushed)
            if (i, j) == (0, 1):
                mixed = sum(b*4*(1-m)**3*m*w for b, m, w in zip(DIFFERENCES, NODES, values))
                assert valuation(mixed, p) == d+alpha
                assert (mixed+int(480*t*(u-1))) % p**(d+alpha+1) == 0
        assert sum(observed) % modulus == 0
        for w in endpoints:
            assert valuation(72*w, p) == d
            assert valuation(72*w, p) + 1 - d == 1
        cases += 1
    print(f"RA17/23: {cases} p-adic Tate triples; original mixed coefficient nonzero, "
          "projected curvature zero, endpoint determinants nonzero at certified precision.")


def check_dyadic():
    for m in range(2, 33):
        b, c = 2**m-1, 2**m+1
        discrepancy = 2+b**3-c**3  # exact f_s at s=2 on these odd units and on 2
        assert discrepancy == -6*2**(2*m) and valuation(discrepancy, 2) == 1+2*m
    a, b, c, ab, bc, abc = symbols('g_a g_b g_c g_ab g_bc g_abc')
    assert (a+b-ab) + (ab+c-abc) - (b+c-bc) - (a+bc-abc) == 0
    print("RA2/3: 31 shallow dyadic discrepancies and the additive coboundary identity.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to retain mathematical assertions.')
    check_selected_differential()
    check_specialization_and_gram()
    check_moving_poles()
    check_balanced()
    check_finite_menu()
    check_fibonacci()
    check_curvature_coefficients()
    check_local_logs()
    check_rational_tate_parameters()
    check_dyadic()
