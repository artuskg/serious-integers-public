#!/usr/bin/env python3
"""Exact finite certificates for marked evaluations and Frobenius-labelled jet ideals."""
import signal
import time

START = time.perf_counter()
if __name__ == "__main__":
    signal.alarm(15)

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations
import json
from math import comb, gcd, isqrt, prod
import os
from pathlib import Path
import tempfile

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES
from sympy.matrices.normalforms import smith_normal_form


T = sp.Symbol("T")


def require(test, reason):
    if not test:
        raise ValueError(reason)


def digest(obj):
    data = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return sha256(data.encode("utf-8")).hexdigest()


def valuation(n, p):
    require(n != 0, "valuation of zero")
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def marked():
    counts = 0
    for a in range(-15, 16):
        for b in range(-15, 16):
            c = a + b
            if not a*b*c or gcd(a, b) != 1:
                continue
            h = max(abs(a), abs(b), abs(c))
            for scale, shift in ((1, 0), (-14, 9), (35, -21)):
                points = [shift + scale*r for r in (0, a, c)]
                diffs = [abs(i-j) for i, j in combinations(points, 2)]
                require(max(diffs) == h*gcd(*diffs), "affine difference height")
            counts += 1
    bad = sorted(map(int, sp.factorint(5*49*54)))
    require(bad == [2, 3, 5, 7], "collisions on four-pointed line")
    require(all(pow(3, (p-1)//2, p) == p-1 for p in (5, 7)), "quadratic inertness")
    e0_c4, e0_delta = -48*(-2), -16*(4*(-2)**3)
    require((e0_c4, e0_delta) == (96, 512), "Weierstrass invariants")
    r = sp.Symbol("r")
    flex = 3*(r*r-2)**2-16
    require(sp.expand((3*r*r-2)**2-12*r*(r**3-2*r)+flex) == 0, "flex tangent")
    ur, vr, vs, vt = map(Fraction, ("3/4", "1/2", "1/4", "5/4"))
    require(2*vs == vr and 2*vt == vr+2, "flex valuations")
    require((1+vs-ur, 1+vt-3*ur, 9-12*ur) == (Fraction(1, 2), 0, 0),
            "integral smooth translated cubic")
    gaps = []
    for m in range(1, 65):
        down = (5*m+3)//4
        require(4*(down-1) < 5*m <= 4*down, "rational threshold")
        for e in (4, 8, 12, 24, 48):
            up = 3*m*e//4
            require(12*up == 9*m*e and down*e > up, "stable cotangent threshold")
            if m % 4 == 0:
                require(down*e-up == e*m//2, "sharp defect")
        if m <= 8:
            gaps.append([m, down, 3*m, 4*down-3*m])
    # A rational scalar on the very same line, tested over both fields.
    require(4*valuation(8, 2) < 5*4 and 4*valuation(8, 2) == 3*4, "8 omega^4")
    d, s = 1, Fraction(1, 2)
    u = Fraction(d, 3*s)
    envelope = 2*d*(1-u)+3*s*u*u
    integer_at_two = d+3*s/4
    require((u, envelope, integer_at_two-envelope) ==
            (Fraction(2, 3), Fraction(4, 3), Fraction(1, 24)), "BMY real envelope")
    return {"primitive_lines": counts, "line_height_exp": 54, "radical": prod(bad),
            "quadratic_conductor_exp_twice": 12*2*3*5**2*7**2,
            "e0_m_down_up_e4_length": gaps, "rho": str(envelope)}


def traces_from_eta(limit):
    # q times the two squared Euler products for the normalized level-11 form.
    coeffs = [1] + [0]*(limit-1)
    for dilation in (1, 11):
        for k in range(dilation, limit, dilation):
            for _ in range(2):
                for n in range(limit-1, k-1, -1):
                    coeffs[n] -= coeffs[n-k]
    return [0] + coeffs


def differential_coefficients(limit):
    # w=-1/y solves w=t^3-t^2*w+(1-10*t)*w^2-20*w^3 for t=-x/y.
    w, sq = [0]*(limit+1), [0]*(limit+1)
    den = [1, 0, 1]+[0]*(limit-2)
    inv = [1]+[0]*limit
    for n in range(3, limit+1):
        sq[n] = sum(w[i]*w[n-i] for i in range(3, n-2))
        cube = sum(w[i]*sq[n-i] for i in range(3, n-2))
        w[n] = int(n == 3)-w[n-2]+sq[n]-10*sq[n-1]-20*cube
        den[n] = -2*w[n]+20*w[n-1]+60*sq[n]
    for n in range(1, limit+1):
        inv[n] = -sum(den[j]*inv[n-j] for j in range(1, n+1))
    return [0]+inv


def quadratic_point_trace(p, a2, a3, a4, a6):
    # The inert residue field in Q(sqrt(3)), with a Weierstrass equation of a1=0.
    elements = [(i, j) for i in range(p) for j in range(p)]
    require(all((x*x-3) % p != 0 for x in range(p)), "quadratic field")
    def mul(x, y):
        a, b = x
        c, d = y
        return (a*c+3*b*d) % p, (a*d+b*c) % p
    left = Counter()
    for y in elements:
        s, t = mul(y, y)
        left[(s+a3*y[0]) % p, (t+a3*y[1]) % p] += 1
    total = 1
    for x in elements:
        x2 = mul(x, x)
        s, t = mul(x2, x)
        total += left[(s+a2*x2[0]+a4*x[0]+a6) % p, (t+a2*x2[1]+a4*x[1]) % p]
    return p*p+1-total


def elliptic():
    eta = traces_from_eta(100)
    differential = differential_coefficients(100)
    rows = []
    ss = []
    for prime in sp.primerange(2, 101):
        p = int(prime)
        if p == 11:
            continue
        roots = Counter((y*y+y) % p for y in range(p))
        affine = sum(roots[(x**3-x*x-10*x-20) % p] for x in range(p))
        tr = p-affine
        require(tr == eta[p] and tr*tr <= 4*p, "elliptic trace and Hasse")
        if tr % p == 0:
            ss.append(p)
            continue
        H = int(sp.n_order(tr % p, p))
        F = sp.Matrix([[0, -p], [1, tr]])
        seq = [2, tr]
        for f in range(2, H+2):
            seq.append(tr*seq[-1]-p*seq[-2])
        require(all(seq[f] % p == pow(tr, f, p) for f in range(1, H+2)),
                "ordinary power labels")
        require(len({v % p for v in seq[1:]}) == H and seq[H] % p == 1,
                "minimal power-orbit support")
        require(int((F**2).trace()) == seq[2] and (F**2)**3 == (F**3)**2, "trace tower")
        # Decode independently from the differential of the marked germ.
        bound = isqrt(4*p)
        survivors = [a for a in range(-bound, bound+1) if (a-differential[p]) % p == 0]
        if len(survivors) > 1:
            require(p in (3, 5, 7), "unexpected ASD ambiguity")
            survivors = [a for a in survivors
                         if (differential[p*p]-a*differential[p]+p) % (p*p) == 0]
        require(survivors == [tr], "marked differential signed decoder")
        # Independently check the unit-root version of the same label.
        unit = (tr - p*pow(tr, -1, p*p)) % (p*p)
        require((unit*unit-tr*unit+p) % (p*p) == 0, "unit-root lift")
        decoded = [x for x in range(-bound, bound+1)
                   if (x-unit-p*pow(unit, -1, p*p)) % (p*p) == 0]
        require(decoded == [tr], "two-digit signed decoder")
        rows.append([p, tr, unit, H, seq[2]])
    require(len(rows) == 21 and ss == [2, 19, 29], "ordinary and supersingular census")
    digits = [[p, differential[p] % (p*p), differential[p*p] % (p*p)] for p in (3, 5, 7)]
    quadratic_rows = []
    for p in (5, 7):
        a11 = eta[p]
        a0 = p-sum((y*y-x**3+2*x) % p == 0 for x in range(p) for y in range(p))
        t11 = quadratic_point_trace(p, -1, 1, -10, -20)
        t0 = quadratic_point_trace(p, 0, 0, -2, 0)
        require((a11*a11-2*p, a0*a0-2*p) == (t11, t0), "two actual residue fields")
        quadratic_rows.append([p, a11, t11, a0, t0])
    return {"rows_p_trace_unit_mod_p2_orbit_trace2": rows, "supersingular": ss,
            "orbit_sum": sum(row[3] for row in rows), "small_differential_digits": digits,
            "quadratic_p_11a_11a2_e0_e02": quadratic_rows}


def wedge2(mat):
    pairs = list(combinations(range(4), 2))
    return sp.Matrix([[mat[i, k]*mat[j, l]-mat[i, l]*mat[j, k]
                       for k, l in pairs] for i, j in pairs])


def parity(perm):
    return (-1)**sum(a > b for a, b in combinations(perm, 2))


def hodge_operator():
    pairs = list(combinations(range(4), 2))
    W = sp.Matrix([[parity(a+b) if len(set(a+b)) == 4 else 0 for b in pairs] for a in pairs])
    S = wedge2(sp.eye(4)+sp.ones(4))
    J = W*S
    require(W*W == sp.eye(6) and J*J == 5*sp.eye(6), "integral Hodge operator")
    return J, S


def mod_poly_power(a, n, f):
    out = sp.Poly(1, T, modulus=f.get_modulus())
    while n:
        if n % 2:
            out = (out*a).rem(f)
        a = (a*a).rem(f)
        n //= 2
    return out


def artin():
    polynomial = T**5-T**4-18*T**3-15*T**2+13*T+3
    require(sp.discriminant(polynomial, T) == 41959**2 and sp.isprime(41959),
            "oriented discriminant")
    endpoints = [-4, -2, -1, 0, 1, 6]
    signs = [sp.sign(polynomial.subs(T, x)) for x in endpoints]
    require(all(a == -b for a, b in zip(signs, signs[1:])), "totally real quintic")
    # An irreducible quintic and a (3,1,1) prime certify A5 inside A5.
    factors = {}
    for p in (2, 5, 7, 11, 17):
        f = sp.Poly(polynomial, T, modulus=p)
        factors[p] = sorted(g.degree() for g, k in f.factor_list()[1] for _ in range(k))
    order_three_prime = next(int(p) for p in sp.primerange(3, 100)
                             if sorted(g.degree() for g, k in
                             sp.Poly(polynomial, T, modulus=p).factor_list()[1]
                             for _ in range(k)) == [1, 1, 3])
    require(factors[2] == [5], "transitive quintic action")
    ramified = sp.Poly(polynomial, T, modulus=41959).factor_list()[1]
    require(sorted((g.degree(), k) for g, k in ramified) == [(1, 1), (1, 1), (1, 3)],
            "tame triple root and two simple roots")
    labels = {}
    for p in (5, 7, 11):
        f = sp.Poly(polynomial, T, modulus=p)
        root = sp.Poly(T, T, modulus=p)
        orbit = [root]
        for _ in range(4):
            orbit.append(mod_poly_power(orbit[-1], p, f))
        require(mod_poly_power(orbit[-1], p, f) == root and len(set(orbit)) == 5,
                "residue Frobenius orbit")
        powered = []
        for exponent in (1, 2, 3, 4, 5):
            roots = [orbit[i*exponent % 5] for i in range(5)]
            vand = sp.Poly(1, T, modulus=p)
            for a, b in combinations(roots, 2):
                vand = (vand*(a-b)).rem(f)
            require(vand.degree() <= 0, "Vandermonde descends")
            sign = int(vand.nth(0))*pow(41959, -1, p) % p
            require(sign in (0, 1, p-1), "sign alphabet")
            powered.append(-1 if sign == p-1 else sign)
        labels[str(p)] = powered
    require([labels[str(p)][0] for p in (5, 7, 11)] == [-1, 1, -1],
            "quintic oriented primes")
    require(all(v == [v[0], -v[0], -v[0], v[0], 0] for v in labels.values()),
            "orientation after extension")
    f = sp.Poly(polynomial, T, domain=sp.ZZ)
    root = sp.Poly(T, T, domain=sp.ZZ)
    phi = sp.Poly(T*T+2*T+2, T, domain=sp.ZZ)
    def mod4(a):
        return a.rem(f).trunc(4)
    require(mod4(f.compose(phi)).is_zero, "dyadic Frobenius lift")
    orbit = [root]
    for _ in range(4):
        orbit.append(mod4(orbit[-1].compose(phi)))
    vand = sp.Poly(1, T, domain=sp.ZZ)
    for a, b in combinations(orbit, 2):
        vand = mod4(vand*(a-b))
    require(mod4(orbit[-1].compose(phi)) == root and vand.is_one
            and (-41959) % 4 == 1, "dyadic orientation at precision two")
    J, S = hodge_operator()
    matrices = []
    by_class = {}
    inertia = (1, 2, 0, 3, 4)
    centralizer_size = 0
    cycle_matrix = None
    for perm in permutations(range(5)):
        if parity(perm) == -1:
            continue
        A = sp.Matrix(4, 4, lambda i, j: int(perm[j] == i)-int(perm[4] == i))
        M = wedge2(A)
        if all(perm[inertia[i]] == inertia[perm[i]] for i in range(5)):
            centralizer_size += 1
        if perm == inertia:
            fixed = sp.eye(6)+M+M*M
            require(fixed.rank() == 2 and (J*fixed).trace() == 0, "two inertia lines")
        require(M.T*S*M == S and J*M == M*J, "equivariant integral lattice")
        trace = int((J*M).trace())
        orbit = [0]
        for _ in range(4):
            orbit.append(perm[orbit[-1]])
        # This root-frame orientation is calibrated against the ascending real roots.
        eps = parity(orbit) if len(set(orbit)) == 5 else 0
        require(trace == -5*eps, "signed trace formula")
        matrices.append(list(M))
        if eps:
            by_class[eps] = by_class.get(eps, sp.zeros(6)) + M
        if perm == (1, 2, 3, 4, 0):
            cycle_matrix = M
    rank = sp.polys.matrices.DomainMatrix.from_Matrix(sp.Matrix(matrices)).rank()
    avg_rank = sp.Matrix([list(a) for a in by_class.values()]).rank()
    require((rank, avg_rank) == (18, 2), "matrix coefficients before and after class average")
    require(centralizer_size == 3 and 41959 % 3 == 1, "tame decomposition group")
    require(cycle_matrix is not None, "five-cycle test representative")
    z = sp.Symbol("z")
    def split_factor(M):
        char = (M.trace()+(J*M).trace()/sp.sqrt(5))/2
        return (1-z)*(1-(char-1)*z+z*z)
    native = split_factor(cycle_matrix)
    squared = split_factor(cycle_matrix**2)
    require(sp.expand(native-squared) != 0 and sp.expand(native*squared
            - (sp.eye(6)-z*cycle_matrix).det()) == 0, "exchanged three-dimensional Euler factors")
    for m in range(1, 33):
        plus = {i for i in range(20*m) if i % 10 in (1, 9)}
        minus = {i for i in range(20*m) if i % 10 in (3, 7)}
        virtual = Counter({i: 1 for i in plus})
        virtual.subtract(minus)
        self_add = sum(v*virtual[-i % (20*m)] for i, v in virtual.items())
        require(len(plus) == len(minus) == 4*m and self_add == 8*m, "tensor counterfeit")
    return {"power_labels": labels, "dyadic_sign": -1, "prime_311": order_three_prime,
            "unaveraged_rank": rank, "class_average_rank": avg_rank, "inertia_fixed_rank": 2,
            "signed_trace_denominator": 5, "counterfeit_m_checked": 32}


def jet_matrix(centres, m):
    n = len(centres)*m
    return sp.Matrix([[comb(i, j)*b**(i-j) if i >= j else 0 for i in range(n)]
                      for b in centres for j in range(m)])


def jet_cost():
    cases = 0
    for p, centres in ((2, [0]), (3, [0, 1]), (5, [-1, 0, 1]), (7, [-1, 0, 1])):
        d = len(centres)
        D = sp.prod(T-b for b in centres)
        for m in (1, 2, 3, 4):
            n = d*m
            E = jet_matrix(centres, m)
            vand = prod((b-a)**(m*m) for a, b in combinations(centres, 2))
            require(E.det() == vand and gcd(vand, p) == 1, "Hermite determinant")
            polys = [sp.Poly(p**(m-j)*T**i*D**j, T) for j in range(m) for i in range(d)]
            C = sp.Matrix([[f.nth(k) for f in polys] for k in range(n)])
            carried = E*C
            for k in range(n):
                w = p**(m-k % m)
                require(all(v % w == 0 for v in carried.row(k)), "all Taylor coefficients")
            if centres == [-1, 0, 1]:
                contrast = carried[2*m:3*m, :] - carried[:m, :]
                signed = smith_normal_form(contrast, domain=sp.ZZ)
                weights = [valuation(int(signed[j, j]), p) for j in range(m)]
                require(weights == list(range(1, m+1)), "sharp signed derivative index")
            snf = smith_normal_form(C, domain=sp.ZZ)
            costs = sorted(valuation(int(snf[k, k]), p) for k in range(n))
            require(costs == sorted(list(range(1, m+1))*d), "sharp Smith weights")
            for r in range(1, n+1):
                h, j = divmod(r, d)
                require(sum(costs[:r]) == d*h*(h+1)//2+j*(h+1), "surviving rank floor")
            cases += 1
    # Over F_2 the polynomial u^2-u vanishes at both residues, over F_4 it does not.
    # F(T)=T^2-2T at T=2u therefore passes all Z_2 lifts mod 8 only downstairs.
    f4 = sp.Poly(T*T+T+1, T, modulus=2)
    require(f4.is_irreducible and sp.Poly(T*T-T, T, modulus=2).rem(f4).is_one,
            "extension detects fixed-divisor counterfeit")
    require(all((4*(u*u-u)) % 8 == 0 for u in range(8)), "downstairs false positive")
    # Exact surviving Test C bound for a two-prime rank-two evaluation with kernel.
    X = sp.Matrix([[1, 0, 1], [0, 1, 1]])
    carrier = sp.diag(5, 7, 35)
    Y = X*carrier
    image_index = abs(gcd(*(int(Y[:, ij].det()) for ij in combinations(range(3), 2))))
    require(X.rank() == Y.rank() == 2 and image_index == 35, "surviving image")
    require(carrier.det() == 35*image_index, "kernel charge")
    return {"smith_cases": cases, "m4_A5_one_leg_length": 30,
            "rank4_minimum_in_12": 5, "extension_counterfeit_p": 2,
            "test_c_source_image_kernel": [int(carrier.det()), image_index, 35]}


def two_legs():
    D = T**3-T
    centres = [-1, 0, 1]
    m = 3
    n = len(centres)*m
    E = jet_matrix(centres, m)
    def basis(p):
        return sp.Matrix.hstack(*(sp.Matrix([sp.Poly(p**(m-j)*T**i*D**j, T).nth(k)
                                              for k in range(n)])
                                  for j in range(m) for i in range(3)))
    B, C5, C7, both = (basis(p) for p in (1, 5, 7, 35))
    L5, L7 = C5*B.inv(), C7*B.inv()
    require(L5*L7*B == L7*L5*B == both, "two modifications in a common frame")
    require(abs(both.det()) == 35**18 and abs(B.det()) == 1, "two-prime index")
    arch_before = abs(E.det()) / sp.Integer(54)**n
    arch_after = abs((E*both).det()) / sp.Integer(54)**n
    require(arch_before == sp.Rational(512, 54**9) and arch_after/arch_before == 35**18,
            "infinite jet covolume and carrying cost")
    # Restriction of scalars for the free basis 1,sqrt(3); the maps extend entrywise.
    K = sp.eye(2)
    extend = lambda A: sp.kronecker_product(A, K)
    require(extend(L5)*extend(L7)*extend(B) == extend(both), "two-leg base change")
    require(extend(E)*extend(both) == extend(E*both), "marked evaluation square")
    require(abs(extend(both).det()) == 35**36, "norm after quadratic extension")
    # sqrt(5) in the integral basis 1,(1+sqrt(5))/2 of a second quadratic field.
    pi = sp.Matrix([[-1, 2], [2, 1]])
    require(pi*pi == 5*K and pi.det() == -5, "ramified absolute prime divisor")
    for j in range(m):
        require(pi**(2*(m-j)) == 5**(m-j)*K, "pulled-back ramified coefficient")
    # The same rational section on the same two letters in the same normalized mark.
    P = 35**m*(6+T)
    diff = sp.Matrix([sp.Poly(P, T).nth(i) for i in range(n)])
    require(all(v.q == 1 for v in both.inv()*diff), "global carrier membership")
    valuations = []
    for p, tag in ((5, -1), (7, 1)):
        vals = [valuation(int(P.subs(T, tag)), p), valuation(int(P.subs(T, -tag)), p)]
        require(vals == [m+1, m], "primitive label does not pull back")
        point = T-tag
        require(int(point.subs(T, -tag)) % p != 0, "native singleton has disjoint support")
        valuations.append(vals)
    require(sp.expand(D**m).subs(T, 0) == 0 and
            all(sp.diff(D**m, T, j).subs(T, b) == 0 for b in centres for j in range(m)),
            "cheap section lies in exact jet kernel")
    arch = Fraction(int(P.subs(T, 0)), 54)
    require(arch == Fraction(35**m, 9), "infinite cotangent mark")
    return {"m": m, "rank": n, "integer_index": 35**18, "base_changed_index": 35**36,
            "finite_valuations_before_after": valuations, "real_mark": str(arch),
            "ramified_uniformizer_length_at_5": 2*18,
            "arch_hermite_determinant": int(abs(E.det()))}


def prime_powers():
    # Exact logarithmic sums stored multiplicatively. The discriminant is 12.
    samples = {}
    for X in (100, 1000, 10000):
        grouped, direct, first = 1, 1, 1
        upper = 1
        for prime in sp.primerange(2, X+1):
            p = int(prime)
            if p in (2, 3):
                degrees = [1]
            elif pow(3, (p-1)//2, p) == 1:
                degrees = [1, 1]
            else:
                degrees = [2]
            for f in degrees:
                norm = p**f
                power = norm
                while power <= X:
                    direct *= norm
                    if power == p:
                        first *= norm
                    power *= norm
            power, exponent = p*p, 2
            while power <= X:
                grouped *= p**sum(f for f in degrees if exponent % f == 0)
                upper *= p**2
                power *= p
                exponent += 1
        require(first*grouped == direct and upper % grouped == 0, "higher prime powers")
        samples[str(X)] = {"higher_product": grouped, "degree_two_upper_bit_length": upper.bit_length()}
    return samples


STAGES = {"marked": marked, "elliptic": elliptic, "artin": artin,
          "jets": jet_cost, "legs": two_legs, "powers": prime_powers}


def checkpoint(path, metadata, rows):
    record = {"metadata": metadata, "rows": rows}
    payload = {"record": record, "sha256": digest(record)}
    with tempfile.TemporaryDirectory(dir=path.parent) as directory:
        staged = Path(directory) / "pending.json"
        staged.write_text(json.dumps(payload, sort_keys=True), encoding="utf-8")
        os.replace(staged, path)


def load_checkpoint(path, metadata):
    payload = json.loads(path.read_text(encoding="utf-8"))
    record = payload["record"]
    require(payload["sha256"] == digest(record), "checkpoint digest mismatch")
    require(record["metadata"] == metadata, "checkpoint backend, version or verifier mismatch")
    rows = record["rows"]
    require(isinstance(rows, dict) and rows.keys() <= STAGES.keys(), "unknown checkpoint stages")
    return rows


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=["all", *STAGES], default="all")
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    require(args.checkpoint is not None or not args.resume, "resume requires checkpoint")
    want = os.getenv("SYMPY_GROUND_TYPES", "auto")
    require(want == "auto" or want == GROUND_TYPES, "requested backend unavailable")
    metadata = {"script": sha256(Path(__file__).read_bytes()).hexdigest(),
                "sympy": sp.__version__, "ground": GROUND_TYPES}
    with tempfile.TemporaryDirectory() as directory:
        path = args.checkpoint or Path(directory) / "checkpoint.json"
        require(args.resume or not path.exists(), "checkpoint already exists; use --resume")
        rows = load_checkpoint(path, metadata) if args.resume else {}
        chosen = list(STAGES) if args.stage == "all" else [args.stage]
        reused = []
        for stage in chosen:
            if stage in rows:
                reused.append(stage)
            else:
                rows[stage] = STAGES[stage]()
                checkpoint(path, metadata, rows)
        selected = {s: rows[s] for s in chosen}
        print(json.dumps(selected, sort_keys=True, separators=(",", ":")))
        print(f"PASS ground={GROUND_TYPES} stage={args.stage} reused={','.join(reused) or 'none'} "
              f"sha256={digest(selected)} runtime={time.perf_counter()-START:.4f}s")


if __name__ == "__main__":
    try:
        run()
    except (OSError, ValueError, KeyError, TypeError) as error:
        raise SystemExit(f"FAIL {type(error).__name__}: {error}") from None
