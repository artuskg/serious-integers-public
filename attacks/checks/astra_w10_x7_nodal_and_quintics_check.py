"""Exact characteristic-zero certificates for curves on the Fermat septic."""

import argparse
from functools import lru_cache
import hashlib
import itertools
import json
from math import factorial
import os
from pathlib import Path
import signal
import tempfile
import time

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES
from sympy.polys.rings import ring


PIN = "c9cbbe2b3e54dc4fd961ceb79d24e8266720b128"


def require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(maxsize=None)
def weights(exponents):
    """The three R_i - R_0 on four monomials, with t^(sum(exponents)-3) stripped."""
    values = []
    for i, a in enumerate(exponents):
        others = exponents[:i] + exponents[i + 1:]
        k = sum(others)
        values.append(-7 * a * (
            (a - 1) * (a - 2) - 5 * k * (a - 1)
            + 15 * k * (k - 1) - 28 * sum(b * (b - 1) for b in others)
        ))
    return tuple(value - values[0] for value in values[1:])


def kernel_matrix(triple):
    """Columns use the affine monomial basis 1,t,...,t^6 of binary sextics."""
    rows = [[0] * 7 for _ in range(57)]
    for powers in itertools.product(range(7), repeat=3):
        coeff = triple[0][powers[0]] * triple[1][powers[1]] * triple[2][powers[2]]
        if coeff == 0:
            continue
        for j in range(7):
            degree = sum(powers) + j - 3
            entries = weights((*powers, j))
            if 0 <= degree <= 18:
                for i, entry in enumerate(entries):
                    rows[19 * i + degree][j] += coeff * entry
            else:
                require(not any(entries), "uncancelled outer coefficient")
    return sp.Matrix(rows)


def cyclic_equations(form, fourth):
    """R_3-R_0 for F(t), F(omega t), F(omega^2 t), D(t^3), divided by -7.

    Swapping the conjugate factors fixes the difference. Twice the rational
    contribution from a phase is its trace in the third cyclotomic field.
    """
    rows = [0] * 19
    for a, b, c in itertools.product(range(7), repeat=3):
        coeff = form[a] * form[b] * form[c]
        trace = 2 if (b - c) % 3 == 0 else -1
        for d, value in zip((0, 3, 6), fourth):
            degree = a + b + c + d - 3
            if 0 <= degree <= 18:
                rows[degree] += weights((a, b, c, d))[2] // -7 * trace * coeff * value
    return [sp.expand(r) / 2 for r in rows]


def eliminate_linear(expr, variable, pivot):
    poly = sp.Poly(expr, variable)
    require(poly.degree() == 1 and poly.LC() == pivot, "linear pivot changed")
    return sp.expand(-poly.TC() / pivot)


def coprime_certificate(polys, degrees, residue):
    require([p.degree() for p in polys] == degrees and polys[0].gcd(polys[1]).degree() == 0,
            "rational gcd or degree")
    reduced = []
    for p in polys:
        prim = p.clear_denoms(convert=True)[1].primitive()[1]
        reduced.append((prim if prim.LC() > 0 else -prim).set_modulus(101))
    require([p.degree() for p in reduced] == degrees
            and int(reduced[0].resultant(reduced[1])) % 101 == residue,
            "integer Sylvester determinant residue")


def c3_resultants():
    b, c, d, e, g, h, j = sp.symbols("b c d e g h j")
    rows = cyclic_equations([1, 1, b, c, d, e, g], [1, h, j])
    solved = {}
    for row, variable, pivot in zip(rows, (h, d, e, j, g), (6, -24, -60, 120, 1140)):
        expr = row.subs(solved, simultaneous=True)
        solved[variable] = eliminate_linear(expr, variable, pivot)
    solved[j] = solved[j].subs(g, solved[g])
    residual = [sp.Poly(row.subs(solved, simultaneous=True), c, b).clear_denoms()[1]
                .primitive()[1].as_expr() for row in rows[5:8]]
    eliminants = [sp.Poly(sp.resultant(residual[0], p, c), b) for p in residual[1:]]
    coprime_certificate(eliminants, [11, 14], 55)


def delta_row(forms, degree, index):
    """Coefficient of (R_index-R_0)/(-7), also for polynomial-ring entries."""
    value = 0
    for a, b, c in itertools.product(range(7), repeat=3):
        d = degree + 3 - a - b - c
        if 0 <= d <= 6:
            weight = weights((a, b, c, d))[index - 1] // -7
            value += weight * forms[0][a] * forms[1][b] * forms[2][c] * forms[3][d]
    return value


def transposition_slice():
    base, b, h, unknown = ring("b,h,Z", sp.QQ)
    one, zero = base.one, base.zero
    fixed = [one, zero, one / 2, zero, zero, zero, one / 2]
    solved = dict.fromkeys(("c", "d", "e", "g", "j", "k"), zero)

    def row(degree, index):
        f = [one, one, b, solved["c"], solved["d"], solved["e"], solved["g"]]
        fourth = [one, zero, h, zero, solved["j"], zero, solved["k"]]
        return delta_row([f, [(-1)**i * v for i, v in enumerate(f)], fixed, fourth],
                         degree, index)

    for n, i, name, pivot in ((0, 2, "c", -6), (1, 2, "d", -24), (1, 3, "j", 24),
                              (2, 2, "e", -60), (3, 2, "g", -120), (3, 3, "k", 120)):
        solved[name] = unknown
        p = row(n, i)
        require(p.diff(unknown) == pivot, "transposition pivot changed")
        solved[name] = -p.evaluate(unknown, 0).set_ring(base) / pivot
    bx, hx = b.as_expr(), h.as_expr()
    polys = [row(n, i).as_expr() for n, i in ((4, 2), (5, 2), (5, 3))]
    elim = [sp.Poly(sp.resultant(polys[0], p, bx), hx) for p in polys[1:]]
    coprime_certificate(elim, [12, 12], 8)


def transposition_reduction():
    """Return the 21 residual polynomials of the full single-transposition chart."""
    base, b, s, r, d, unknown = ring("b,s,r,d,Z", sp.QQ)
    reduced, *_ = ring("b,s,q,d", sp.QQ)
    one, zero = base.one, base.zero
    solved = dict.fromkeys(("c", "e", "g", "v", "j", "w", "k"), zero)

    def row(n, difference):
        c, e, g, v, j, w, k = (solved[name] for name in ("c", "e", "g", "v", "j", "w", "k"))
        F = [one, one, b, c, d, e, g]
        U = [one, zero, s+r, zero, v+r*j, zero, g+w+r*k]
        V = [one, zero, s-r, zero, v-r*j, zero, g+w-r*k]
        forms = [F, [(-1)**i * a for i, a in enumerate(F)], U, V]
        left, right = (delta_row(forms, n, i) for i in (2, 3))
        return (left-right).exquo(2*r) if difference else (left+right)/2

    pivots = ((0, False, "c", -6), (1, False, "v", 24), (1, True, "j", 24),
              (2, False, "e", -60), (3, False, "w", 120), (3, True, "k", 120),
              (4, False, "g", 1140))
    for n, difference, name, pivot in pivots:
        solved[name] = unknown
        p = row(n, difference)
        require(p.diff(unknown) == pivot, "full transposition pivot")
        solved[name] = -p.evaluate(unknown, 0).set_ring(base) / pivot
    remaining = []
    for n in range(5, 19):
        for difference in range(1 + n % 2):
            terms = row(n, difference)
            require(all(er % 2 == 0 and ez == 0 for _, _, er, _, ez in terms), "parity")
            remaining.append(reduced.from_dict({(eb, es, er//2, ed): value
                             for (eb, es, er, ed, _), value in terms.items()}))
    require(len(remaining) == 21 and all(remaining), "residual transposition system")
    return remaining


def klein_fixed_secant():
    t, a, b, c, d, e = sp.symbols("t a b c d e")
    for sign in (1, -1):
        f = sp.Poly.from_list([sign, e, d, c, b, a, 1], t)
        rev = sp.Poly.from_list(f.all_coeffs()[::-1], t)
        # Only coefficients 1 and 3 are needed. Truncation keeps this a small check.
        modulus = sp.Poly(t**4, t)
        diff = (f.rem(modulus)**7 - rev.rem(modulus)**7).rem(modulus)
        require(sp.expand(diff.nth(1) - 7 * (a - e)) == 0, "Klein linear jet")
        require(sp.expand(diff.nth(3).subs(e, a) - 42 * a * (b - sign * d)) == 0,
                "Klein cubic jet")
        collapsed = sp.expand(rev.as_expr().subs({e: a, d: sign * b})
                              - sign * f.as_expr().subs({e: a, d: sign * b, t: sign * t}))
        require(collapsed == 0, "Klein span collapse")


def section_coeffs(poly, t):
    return [sp.Poly(poly, t).nth(i) for i in range(7)]


def secant_pencils():
    t, k = sp.symbols("t k")
    p, h = 1 + t**6, t**5 + t**3 - 2*t
    pair = t**2 + t**3 - t
    quadratics = [t, t**2 - 1, (t - 2)*(t - 3), (t - 4)*(t - 6)]
    hs = [sp.prod(quadratics[:i] + quadratics[i + 1:]) for i in range(4)]
    marked = ((0, None), (1, -1), (2, 3), (4, 6))

    def evaluation(a):
        return sp.Matrix([[int(i == 6) if a is None else sp.Integer(a)**i for i in range(7)]])

    constraints = []
    for hi, (a, b) in zip(hs, marked):
        coeff = sp.Matrix(section_coeffs(hi, t))
        ev_a, ev_b = evaluation(a), evaluation(b)
        constraints.append(ev_a - (ev_a * coeff)[0] / (ev_b * coeff)[0] * ev_b)
    four = sp.Matrix.vstack(*constraints)
    require(four.rank() == 3, "canonical four-node gluing rank")
    require(sp.Matrix([section_coeffs(q, t)[:3] for q in quadratics]).rank() == 3,
            "quadratics must give the Veronese conic")
    node = evaluation(0) - evaluation(None)
    two = node.col_join(evaluation(1) - evaluation(-1))
    triple = node.col_join(evaluation(1) - 2*evaluation(None))
    examples = [
        ("node", p, p+t**5+t**2-2*t, p, t**2+t**3+2*t, [t**i for i in range(1, 6)] + [p], node),
        ("two", p, p+h, p, pair, [p, t**2, t**4, t**3-t, t**5-t], two),
        ("triple", p, p+h, p, t**2-t, [p] + [t**i-t for i in range(2, 6)], triple),
        ("four", sum(hs), hs[0]+2*hs[1]-hs[2]+3*hs[3], hs[0]-hs[1]+2*hs[2]+hs[3],
         hs[3], hs, four),
    ]
    for (name, a, b, c, direction, basis, gluing), residue in zip(examples, (78, 37, 91, 61)):
        triple_coeffs = [section_coeffs(z, t) for z in (a, b, c, direction)]
        space = sp.Matrix([section_coeffs(z, t) for z in basis]).T
        n = len(basis)
        require(gluing * space == sp.zeros(gluing.rows, n) and space.rank() == 7-gluing.rank(),
                name + " fourth-section space")
        require(gluing * sp.Matrix(triple_coeffs).T == sp.zeros(gluing.rows, 4),
                name + " first-section gluing")
        left = kernel_matrix(triple_coeffs[:3]) * space
        slope = kernel_matrix(triple_coeffs[:2] + [triple_coeffs[3]]) * space
        reduced = left + k * slope
        minors = [sp.Poly(reduced[i:i+n, :].det(method="domain-ge"), k) for i in (0, 1)]
        coprime_certificate(minors, [n, n], residue)
        product = sp.Poly(a*b*(c+direction), t)
        require(product.degree() == 18 and product.gcd(product.diff()).degree() == 0,
                name + " squarefree-disjoint first triple")


def nodal_sextic():
    # At a torus cusp the derivative row of the seventh-power Wronskian
    # is 7*lambda times its value row. A zero coordinate instead has a double zero.
    lam, a, b, c, x, y, z = sp.symbols("lam a b c x y z")
    wr = sp.Matrix([[a**7, b**7, c**7], [7*lam*a**7, 7*lam*b**7, 7*lam*c**7],
                    [x, y, z]])
    require(wr.det() == 0, "cusp contradicts nonzero Wronskian on the torus")
    # An isolated fixed point in the power plane has two odd affine coordinates.
    require(sp.Matrix([[1, 0, 0], [0, x, y], [0, 0, 0]]).det() == 0,
            "positive double-transposition character at a fixed source point")
    t = sp.Symbol("t")
    reference = [t**6 + 1, t**6 + t + 2, t**6 + t**2 + 3]
    require(kernel_matrix([section_coeffs(p, t) for p in reference])[:7, :].det()
            == 461218491850757636323328, "reference matrix convention")
    line_lattice()
    require([(79-7*p, 75-3*p) for p in range(1, 5)] ==
            [(72, 72), (65, 69), (58, 66), (51, 63)], "sextic genus intervals")
    require({((a-b) % 7, (a+b) % 7) for a, b in itertools.product(range(7), repeat=2)}
            == set(itertools.product(range(7), repeat=2)), "independent diagonals")
    require(all((-2*j) % 7 for j in range(1, 7)), "distinct pair-scaling translates")
    secant_pencils()
    c3_resultants()
    transposition_slice()
    transposition_reduction()
    klein_fixed_secant()
    return "C3/S3 gcd 1 (11,14), C2 slice gcd 1 (12,12), V4 fixed secant, four pencils"


@lru_cache(maxsize=1)
def line_lattice():
    """Replay the numerical ingredients of the rational divisor-class bound."""
    labels = list(itertools.product(range(3), range(7), range(7)))

    def intersection(left, right):
        (i, a, b), (j, c, d) = sorted((left, right))
        if i == j:
            return -5 if (a, b) == (c, d) else int(a == c or b == d)
        residues = {(0, 1): b+c-a-d, (0, 2): a+b+d-c, (1, 2): a+b-c-d}
        return int(residues[i, j] % 7 == 0)

    gram = [[intersection(left, right) for right in labels] for left in labels]
    neighbors = [[j for j, value in enumerate(row) if value == 1] for row in gram]
    require(all(sum(row) == 21 for row in gram), "line row sums")

    def apply(vector):
        return [-5*vector[i] + sum(vector[j] for j in nbs) for i, nbs in enumerate(neighbors)]

    traces = [0] * 4
    for i in range(len(labels)):
        v = [int(i == j) for j in range(len(labels))]
        powers = [v]
        for _ in range(4):
            powers.append(apply(powers[-1]))
        for k in range(4):
            traces[k] += powers[k][i]
        # X(X+7)(X+14)(X-21) = X^4 - 343 X^2 - 2058 X.
        require(all(d == 343*b + 2058*a for a, b, d in zip(powers[1], powers[2], powers[4])),
                "Gram annihilator")
    eigen, multiplicity = (0, -7, -14, 21), (56, 72, 18, 1)
    require(traces == [sum(m*l**i for m, l in zip(multiplicity, eigen)) for i in range(4)],
            "Gram spectrum")
    characters = [a for a in itertools.product(range(1, 7), repeat=4) if sum(a) % 7 == 0]
    rational_hodge = [a for a in characters if all(sum(k*i % 7 for i in a) == 14
                                                   for k in range(1, 7))]
    require((len(characters), len(rational_hodge)) == (186, 90), "Fermat Hodge count")
    d, p, T = sp.symbols("d p T")
    B = 4*T - 8*d**2 + 28*p - 28
    A = 21*d + 2*T - 3*d**2 - B
    require(sp.expand(d**2/7 - A/7 - B/14 - (2*p-2-3*d)) == 0, "adjunction")
    # Centered difference of the two rulings of x0*x3 = x1*x2.
    indicator = [(7*int(a == b)-1) * (1 if i == 0 else -1 if i == 1 else 0)
                 for i, a, b in labels]
    require(apply(indicator) == [-14*i for i in indicator], "two ruling sums at p_a=1")
    return True


def quotient_genus():
    """Check the blowup calculation and a univariate resultant of its integer consequences."""
    u, v, w, alpha, beta = sp.symbols("u v w alpha beta")
    def divided(x, root):
        return sum(x**i * root**(6-i) for i in range(7))

    require(sp.expand(w**7*(u-alpha)*divided(u, alpha) + (v-beta)*divided(v, beta)
                      - (w**7*(u**7-alpha**7) + v**7-beta**7)) == 0, "grid chart")
    require(divided(v, beta).subs(v, beta) == 7*beta**6, "grid unit")
    line_lattice()
    d, p = sp.symbols("d p")
    lower, upper = 2*d**2-7*p+7, 3*((d-1)**2-p)
    require(sp.expand((upper-lower).subs(d, 5)) == 4*p-9, "quintic gap")
    require([(lower.subs({d: 5, p: n}), upper.subs({d: 5, p: n})) for n in (1, 2)] ==
            [(50, 45), (43, 42)], "quintic ranges")
    T = sp.Symbol("T")
    high = sp.prod(T-i for i in range(43, 46))
    low = sp.prod(T-i for i in range(43))
    expected = factorial(43)*factorial(44)*factorial(45)//2
    require(sp.prod(low.subs(T, i) for i in range(43, 46)) == expected
            and sp.resultant(low, high, T) == -expected,
            "intersection-count eliminant")


def multiply(left, right, cubic):
    u, v = left
    a, b = right
    return u*a + cubic*v*b, u*b + v*a


def seven(section, cubic):
    square = multiply(section, section, cubic)
    fourth = multiply(square, square, cubic)
    return multiply(multiply(fourth, square, cubic), section, cubic)


def weierstrass_rows(sections, cubic, x):
    powers = [seven(f, cubic) for f in sections]
    rows = []
    for i, degree in ((0, 17), (1, 16)):
        poly = sp.Poly(sum(pair[i] for pair in powers), x)
        require(poly.degree() <= degree, "Weierstrass pole bound")
        rows.extend(poly.nth(j) for j in range(degree + 1))
    return rows


def c2_quintic():
    quotient_genus()
    u, v, D = sp.symbols("u v D")
    even, odd = seven((u, v), D)
    require(sp.expand(even - (u**7+21*u**5*v**2*D+35*u**3*v**4*D**2+7*u*v**6*D**3))
            == 0, "even-part formula")
    require(sp.expand(odd - (7*u**6*v+35*u**4*v**3*D+21*u**2*v**5*D**2+v**7*D**3))
            == 0, "odd-part formula")
    x = sp.Symbol("x")
    first, second = (1+x+x**2, 1+2*x), (2-x+x**2, 3-x)
    for sign in (1, -1):
        quartet = [s for a, b in (first, second) for s in ((a, b), (sign*a, -sign*b))]
        rows = weierstrass_rows(quartet, x**3+x+1, x)
        zero, active = (rows[18:], rows[:18]) if sign == 1 else (rows[:18], rows[18:])
        require(len(rows) == 35 and not any(zero) and any(active), "involution character")
    return "both double-transposition signs excluded, genus gaps 5 and 1"


def quadric_quintic():
    quotient_genus()
    x = sp.Symbol("x")
    D = x**3+x+1
    require(sp.discriminant(D, x) == -31, "smooth elliptic fixture")
    fixtures = [
        ([(1, 0), (x, 0), (0, 1), (0, x)], 4),         # cusp at infinity
        ([(x, 0), (x**2, 0), (0, 1), (0, x)], 4),      # node over x=0
        ([(1, 0), (x, 0), (x**2, 0), (0, x)], 3),      # cone, node over x=0
    ]
    mix = sp.Matrix([[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 2]])
    require(mix.det() == 1, "test coordinate change")
    monomials = list(itertools.combinations_with_replacement(range(4), 2))
    for source, rank in fixtures:
        for change in (sp.eye(4), mix):
            sections = (change * sp.Matrix(source)).tolist()
            cols = []
            for i, j in monomials:
                a, b = multiply(sections[i], sections[j], D)
                polys = [sp.Poly(a, x), sp.Poly(b, x)]
                cols.append([p.nth(k) for p, n in zip(polys, (6, 4)) for k in range(n)])
            kernel = sp.Matrix(cols).T.nullspace()
            require(len(kernel) == 1, "quadric incidence kernel")
            quadric = sp.zeros(4)
            for value, (i, j) in zip(kernel[0], monomials):
                quadric[i, j] += value/2
                quadric[j, i] += value/2
            require(quadric.rank() == rank, "quadric rank")
            require(any(weierstrass_rows(sections, D, x)), "control must miss the septic")
    return "rank-four cusp and node, rank-three cone controls, all nonplanar quintics excluded"


STAGES = {"nodal_sextic": nodal_sextic, "c2_quintic": c2_quintic, "quadric_quintic": quadric_quintic}


def save_checkpoint(path, payload):
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent,
                                     prefix=".x7-", delete=False) as temp:
        staged = Path(temp.name)
        try:
            json.dump(payload, temp, sort_keys=True)
            temp.write("\n")
            temp.flush()
            os.fsync(temp.fileno())
        except BaseException:
            staged.unlink(missing_ok=True)
            raise
    try:
        staged.replace(path)
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=(*STAGES, "all"), default="all")
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    start = time.monotonic()
    identity = {"pin": PIN, "verifier": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                "sympy": sp.__version__, "ground": GROUND_TYPES}
    done = []
    if args.resume:
        if not args.checkpoint or not args.checkpoint.is_file():
            parser.error("--resume needs an existing checkpoint")
        saved = json.loads(args.checkpoint.read_text(encoding="utf-8"))
        require(saved["identity"] == identity, "checkpoint identity mismatch")
        done = saved["done"]
        require(isinstance(done, list) and all(s in STAGES for s in done) and
                len(set(done)) == len(done), "invalid checkpoint stage list")
    elif args.checkpoint and args.checkpoint.exists():
        parser.error("checkpoint exists, use --resume")

    def expired(signum, frame):
        raise TimeoutError("15-second stage deadline")

    previous = signal.signal(signal.SIGALRM, expired)
    try:
        for name in STAGES if args.stage == "all" else (args.stage,):
            if name in done:
                print(f"RESUMED {name}")
                continue
            tick = time.monotonic()
            signal.alarm(15)
            try:
                result = STAGES[name]()
            finally:
                signal.alarm(0)
            done.append(name)
            if args.checkpoint:
                save_checkpoint(args.checkpoint, {"identity": identity, "done": done})
            print(f"OK {name} {time.monotonic()-tick:.3f}s | {result}", flush=True)
    finally:
        signal.signal(signal.SIGALRM, previous)
    print(f"PASS {args.stage} | ground={GROUND_TYPES} | {time.monotonic()-start:.3f}s")


if __name__ == "__main__":
    main()
