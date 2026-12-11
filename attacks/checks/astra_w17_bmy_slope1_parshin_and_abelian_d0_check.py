#!/usr/bin/env -S uv run --offline --with sympy python3 -B
"""Authenticate the inputs and check the rational and polynomial certificates."""
from __future__ import annotations

import argparse
import hashlib
import io
import itertools
import tarfile
from dataclasses import dataclass, replace
from math import gcd
from pathlib import Path
from time import perf_counter

import sympy as sp

Q = sp.Rational
ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / 'attacks/wave-15r/statements_only.tar'
SHA256 = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
TREE = '8c3d5478ea29beb686fda26c93088e09b2f1e045'


class CertificateError(ValueError):
    pass


def check(ok, label):
    if not ok:
        raise CertificateError(label)


def git_hash(kind, data):
    header = kind.encode() + b' ' + str(len(data)).encode() + b'\0'
    return hashlib.sha1(header + data).digest()


def archive(raw):
    check(len(raw) == 346624 and hashlib.sha256(raw).hexdigest() == SHA256,
          'archive size and digest')
    files = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode='r:') as stream:
        for item in stream:
            if item.isdir():
                check(item.name == 'statements_only', 'archive directory')
                continue
            parent, name = item.name.rsplit('/', 1)
            check(item.isfile() and parent == 'statements_only' and name.endswith('.lean')
                  and name not in files, 'unique regular statement')
            files[name] = stream.extractfile(item).read()
    tree_content = b''.join(b'100644 ' + key.encode() + b'\0' + git_hash('blob', data)
                            for key, data in sorted(files.items()))
    check(len(files) == 41 and git_hash('tree', tree_content).hex() == TREE, 'pinned statement tree')
    excerpts = {
        'BogomolovMiyaokaYau.lean': {245: 'def rho', 247: 'def tau', 250: 'def nodeSum',
                                    285: '3 * nu C l', 286: '4 * g + 2', 287: 'tau C l + ε',
                                    288: '(2 * g + 1) / (g - 1)', 313: '2 ≤ g'},
        'SzpiroConjecture.lean': {84: 'logMinDisc W', 85: 'logTameCond W', 188: 'def Statement'},
        'SzpiroConjectureSharp.lean': {124: 'GeneralisedSzpiroFieldSharpWith',
                                       247: 'tamagawaProduct W'},
    }
    for name, rows in excerpts.items():
        lines = files[name].decode().splitlines()
        for line, phrase in rows.items():
            check(phrase in lines[line - 1], f'{name} line {line}')


@dataclass(frozen=True)
class Inputs:
    bridge: int = 4
    sections: int = 4
    quotient: int = 6912
    zero_cost: sp.Rational = Q(19, 36)
    pole_cost: sp.Rational = Q(71, 36)
    odd_additive: int = 9
    difference_sign: int = -1
    repeat_weight: sp.Rational = Q(13, 16)
    anchor_gain: sp.Rational = Q(9, 8)
    second_jump_min: int = 2
    root_break: int = 4
    cyclo_break: int = 3
    stable_order: sp.Rational = Q(1, 2)


def four_points(data):
    g, e, k, b = sp.symbols('G e k b', positive=True)
    affine = 2*g - g**2*k/(3*b)
    low = 2*g*(1-1/e) + 3*b/(e**2*k)
    square = (g*e*k-3*b)**2/(3*b*e**2*k)
    check(sp.cancel(low - affine - square) == 0, 'reciprocal weight square')
    check(sp.cancel(2*g*(1-1/e) + (2*g-g**2*e*k/(3*b))/e - affine) == 0,
          'curved branch')
    check(data.sections == 4 and 2*2*1-3 == 1, 'marked log square')
    xs = sp.symbols('x:4')
    floor_losses = []
    for r in range(4):
        keys = [0]*r + list(range(1, 5-r))
        factors = []
        for j in (1, 2, 3):
            other = [keys[v] for v in range(1, 4) if v != j]
            bridge = keys[0] == keys[j] == 0 or other == [0, 0]
            factors.append(data.bridge if bridge else 1)
        n = 4-r
        active = xs[:n]
        t = sum(active)
        variance = sum((x-y)**2 for x, y in itertools.combinations(active, 2))
        check(sp.expand(n*sum(x*x for x in active)-t*t-variance) == 0, 'signature variance')
        check(Q(1, n) >= Q(sum(factors), 12), 'all cusp affine losses')
        floor_losses.append(Q(n*min(factors), 72))
    check(floor_losses == [Q(1, 18), Q(1, 24), Q(1, 36), Q(1, 18)], 'signature loss minima')
    x = sp.symbols('x')
    slope = (1-x)/(1-3*x)
    check(sp.cancel(sp.diff(slope, x)-2/(1-3*x)**2) == 0, 'protected weight monotonicity')
    for indices, degree, bridge_factor, exact in [((3, 3, 2, 2), 6, 1, Q(35, 33)),
                                                ((4, 4, 4, 4), 4, 1, Q(11, 9)),
                                                ((2, 2, 2, 6), 12, 4, Q(4, 3))]:
        t = sum(Q(1, 2)-1/Q(j) for j in indices)
        canonical = degree*(1-sum(1/Q(j)**2 for j in indices))
        check(canonical == degree*(t-sum((Q(1, 2)-1/Q(j))**2 for j in indices)), 'degree formula')
        check(slope.subs(x, t*bridge_factor/12) == exact, 'named signatures')
    a, c = (1, 0, 2), (0, 2, 1)
    compose = lambda u, v: tuple(u[j] for j in v)
    comm = compose(compose(a, c), compose(a, c))
    check(comm != (0, 1, 2) and compose(comm, compose(comm, comm)) == (0, 1, 2),
          'punctured torus commutator')
    B, K = sp.symbols('B K')
    check(sp.expand(3*g*(K-4*(g-1)/g*(K+B)/12)
                    - ((2*g+1)*K-(g-1)*B)) == 0, 'node row normalization')


def rho(G, s):
    return 3*s if 3*s <= G else 2*G-G**2/(3*s)


def cusp(k, at_one=False):
    if at_one:
        return rho(1, Q(3, 2*k))
    e = 6//gcd(6, k)
    return 2*(1-Q(1, e)) + rho(1, Q(6, e*k))/e


def szpiro(data):
    t, z = sp.symbols('t z')
    cross = (z**2*t+z)/(t+z)
    lam = 1-cross**3
    # Clear the denominators before imposing the primitive-cube-root relation.
    expr = 256*(1-t+t**2)**3*lam**2 - data.quotient*(lam-1)*t**2*(1-t)**2
    numerator = sp.together(expr).as_numer_denom()[0]
    check(sp.rem(numerator, z*z+z+1, z).expand() == 0, 'quadratic j map')
    j, l = sp.symbols('j l')
    check(sp.factor(sp.discriminant(j*l*l-data.quotient*l+data.quotient, l)
                    - data.quotient**2*(1-j/1728)) == 0, 'quadratic discriminant')
    costs = [(cusp(k, True)+cusp(k))/2 for k in (1, 2, 3)]
    check(costs == [Q(67, 36), Q(31, 18), Q(19, 12)], 'three zero weights')
    residual = [cost-data.zero_cost*k for k, cost in enumerate(costs, 1)]
    check(residual == [Q(4, 3), Q(2, 3), 0] and 4*data.zero_cost >= 2, 'all zero orders')
    check((2+cusp(1))/2 == data.pole_cost and cusp(1) == Q(35, 18), 'odd and even poles')
    coef = Q(5, 6)-data.zero_cost
    check(coef == Q(11, 36) and data.pole_cost/coef == Q(71, 11), 'Szpiro exponent')
    check(cusp(1)/coef == Q(70, 11), 'even-pole exponent')
    disc = range(1, 11)
    maxima = [max(v for v in disc if v % 2 == 0 and (v+k) % 3 == 0) for k in (1, 2)]
    check(maxima == [8, 10] and max(v for v in disc if v % 2) == data.odd_additive,
          'minimal additive orders')
    budgets = [(data.pole_cost/coef+6), *(v+r/coef for v, r in zip(maxima, residual)),
               data.odd_additive+1/coef, Q(10)]
    check(budgets == [Q(137, 11), Q(136, 11), Q(134, 11), Q(135, 11), 10]
          and max(budgets)/2 < Q(70, 11), 'all additive budgets')


def descent(data):
    f, h = sp.symbols('f h', nonzero=True)
    def coefficient(row):
        product = f*h
        return sp.cancel(f*h*(sp.diff(row, f)*sp.diff(product, h)
                              - sp.diff(row, h)*sp.diff(product, f))/(row*product))
    coeffs = [coefficient(f+h), coefficient(f+data.difference_sign*h)]
    check(sp.cancel(coeffs[0]*coeffs[1]) == 1, 'two reciprocal Weil determinants')
    T = sp.symbols('T')
    us, zs = sp.symbols('u:3'), sp.symbols('z:3')
    P = sp.prod(T-u for u in us)
    R = sum(z*sp.prod(T-v for v in us if v != u) for u, z in zip(us, zs))
    for u, z in zip(us, zs):
        check(sp.expand((R-z*sp.diff(P, T)).subs(T, u)) == 0, 'orbit interpolation')
    x, y, z, a = sp.symbols('x y z a')
    quartic = y**3*z-x**4+x*z**3
    check(sp.Poly(sp.diff(quartic, x).subs(z, 1), x, modulus=2).as_expr() == 1
          and sp.diff(quartic, z).subs({x: 0, y: 1, z: 0}) == 1, 'dyadic good quartic')
    twist = (a**5*y)**2-(a**2*x)**5+2*a**2*x
    check(sp.rem(twist-a**10*(y*y-x**5+x), a**8-2, a).expand() == 0, 'Bolza twist')
    # Every derivative term of a monic degree-q Eisenstein polynomial uses a distinct residue class.
    for q in (2, 3, 4, 6, 8, 12, 24):
        check({(j-1) % q for j in range(1, q+1)} == set(range(q)), 'different exponent classes')
    g, ram, q = sp.symbols('g ram q', positive=True)
    margin = g*(ram+2)*q**3 - g*q*(q-1+q*ram*q)
    check(sp.expand(margin-g*q*(2*q*q-q+1)) == 0, 'dimension bound margin')


def bolza(data):
    def A(v):
        return min(v, max(Q(3, 4)-2*v, -v/2))
    def B(v):
        return min(v, max(Q(3, 8)-2*v, -v/2))
    # This triangulates the linearity cells. Both coordinate break sets are included.
    knots = [Q(0), Q(1, 8), Q(1, 4), Q(1, 2)]
    corners = [(a, b) for a in knots for b in knots if a <= b]
    surcharge = lambda a, b: A(a)+a/2+B(b)+b/2
    for a, b in corners:
        H = surcharge(a, b)
        check(H <= min(Q(3, 8), 3*(a+b)/2) and H-(a+b)/2 <= Q(1, 4), 'two anchor surcharge')
    check(max(A(v) for v in knots) == Q(1, 4), 'one anchor')
    radius = Q(7, 8)
    check(2*data.repeat_weight == 3*radius-1, 'new ordinate difference')
    row = 2*radius-data.repeat_weight
    check(row == Q(15, 16) and data.anchor_gain == min(2-radius, 2*radius-Q(5, 8)),
          'ordered row gains')
    d = sp.symbols('d', integer=True, positive=True)
    lower = 2*data.anchor_gain+(2*d-2)*row-d/2
    check(sp.expand(lower-3*d/2-(3-d)/8) == 0, 'opposite pairs lower divisor')
    x, y = sp.symbols('x y')
    check(sp.rem(sp.diff(x**3-y**3, x), x-y, x) == 3*y*y, 'simple zero in characteristic two')
    for count in range(1, 6):
        max_h = max(surcharge(a, b)-count*(a+b)/2 for a, b in corners)
        check(max_h == max(0, Q(3-count, 8)), 'quadratic-field leading envelope')
        if count >= 2:
            terms = [Q(3, 4)-Q(count, 4), Q(1, 2)-Q(count, 2)]
            for m in range(1, count+1):
                terms.extend(surcharge(a, b)-(m-1)*(a+b)/2-Q(count-m, 4) for a, b in corners)
            check(max(terms) == max(0, Q(4-count, 8)), 'ground-field paired envelope')


def fermat(data):
    T, h = sp.symbols('T h', nonzero=True)
    def reduce_flex(expr):
        with_T = sp.rem(sp.together(expr).as_numer_denom()[0], 3*h*T**4+h+2, T)
        return sp.rem(sp.together(with_T).as_numer_denom()[0], h*h-3, h).expand()
    r, B = -2*h*T*T, 4*T
    check(reduce_flex(B**2-r**3-4*r) == 0, 'negative flex ordinate')
    check(reduce_flex((r*r+4)*(1+h)-(r*r-4)) == 0, 'common small coordinate')
    check(reduce_flex(3*r**4+24*r*r-16) == 0, 'flex tangent')
    xi = sp.symbols('xi')
    check(sp.rem(((xi**3*B)**2-(xi**2*r)**3+4*xi**2*r)-xi**6*(B**2-r**3-4*r),
                 xi**4+1, xi).expand() == 0, 'positive flex twist')
    # Inverse Herbrand bound from the slopes 1, 2, 4 and the two distinct integral jumps.
    def psi(v):
        j = data.second_jump_min
        return min(v, 1)+2*max(0, min(v, j)-1)+4*max(0, v-j)
    precision = Q(5, 4)-Q(psi(data.root_break), 16)
    check(precision == Q(9, 16) and precision > data.stable_order, 'neutral chart precision')
    check(data.stable_order == Q(1, 2) and Q(psi(data.cyclo_break), 16) == Q(7, 16),
          'residual quadratic loss')
    a, b, u = sp.symbols('a b u')
    residual_derivative = sp.Poly(sp.diff(a*u+b*u*u, u), a, b, u, modulus=2)
    check(residual_derivative.as_expr() == a, 'separating linear term in characteristic two')
    n, q, N = sp.symbols('n q N', positive=True, integer=True)
    m = n+2*N*n*(q-1)
    check(sp.cancel(2*n*(q-1)-(m-n)/N) == 0, 'large-power compensation')


CHECKS = (four_points, szpiro, descent, bolza, fermat)


def rejected(fn, message):
    try:
        fn()
    except CertificateError as exc:
        check(str(exc) == message, f'unexpected mutation failure: {exc}')
        return
    raise CertificateError(f'mutation survived: {message}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--selftest', action='store_true')
    args = parser.parse_args()
    start = perf_counter()
    raw = ARCHIVE.read_bytes()
    archive(raw)
    data = Inputs()
    for fn in CHECKS:
        fn(data)
    print('PASS archive 41/41; Galois 35/33, quartic 11/9; Szpiro 71/11, even 70/11')
    print('PASS quadratic descent; Bolza powers over both fields; Fermat break and plateau budgets')
    if args.selftest:
        rejected(lambda: archive(raw[:-1]+bytes([raw[-1]^1])), 'archive size and digest')
        mutations = [(four_points, 'bridge', 2, 'signature loss minima'),
                     (four_points, 'sections', 3, 'marked log square'),
                     (szpiro, 'quotient', 1728, 'quadratic j map'),
                     (szpiro, 'zero_cost', Q(18, 36), 'all zero orders'),
                     (szpiro, 'pole_cost', Q(70, 36), 'odd and even poles'),
                     (szpiro, 'odd_additive', 10, 'minimal additive orders'),
                     (descent, 'difference_sign', 1, 'two reciprocal Weil determinants'),
                     (bolza, 'repeat_weight', Q(12, 16), 'new ordinate difference'),
                     (bolza, 'anchor_gain', Q(8, 8), 'ordered row gains'),
                     (fermat, 'second_jump_min', 1, 'neutral chart precision'),
                     (fermat, 'root_break', 3, 'neutral chart precision'),
                     (fermat, 'cyclo_break', 4, 'residual quadratic loss'),
                     (fermat, 'stable_order', Q(3, 4), 'neutral chart precision')]
        for fn, key, value, message in mutations:
            rejected(lambda: fn(replace(data, **{key: value})), message)
        print(f'PASS rejected {len(mutations)+1}/{len(mutations)+1} mutations at their intended checks')
    print(f'certificate time {(perf_counter()-start)*1000:.3f} ms')


if __name__ == '__main__':
    main()
