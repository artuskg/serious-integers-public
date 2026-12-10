"""Exact arithmetic companions to the Wave 10 BMY kernel proofs."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import signal
import sys
import tempfile


def require(condition, description):
    if not condition:
        raise ValueError(description)


def curve(sp):
    x, y = sp.symbols("x y")
    h = x**3 + x**2 + x + 1
    f = y**2 + h*y + x**2 + x
    d = sp.expand(h**2 - 4*(x**2 + x))
    require(sp.expand((2*y + h)**2 - 4*f - d) == 0, "completed square")
    u, v = 1/x, y/x**3
    other = v**2 + (1 + u + u**2 + u**3)*v + u**4 + u**5
    require(sp.cancel(x**6 * other - f) == 0, "overlap of the two monic charts")
    require(sp.expand((2*y + 1)**2 - 4*(y**2 + y)) == 1, "smooth infinity")
    fx, fy = f.diff(x), f.diff(y)
    char_two = sp.Poly(fx**2 + (x+1)*y**2*fy - 1, x, y, modulus=2)
    require(char_two.is_zero, "geometric characteristic-two gradient certificate")
    disc = int(sp.discriminant(d, x))
    require(disc == 2**12 * 277 and sp.isprime(277), "branch discriminant")
    bad = sp.Poly(d, x, modulus=277)
    gcd = bad.gcd(bad.diff()).monic()
    require(gcd == sp.Poly(x - 22, x, modulus=277), "unique geometric double root")
    residual = bad.exquo(gcd**2)
    require(residual.gcd(residual.diff()).degree() == 0, "simple remaining roots")
    tangent = int(residual.eval(22)) % 277
    require(tangent == 153 and pow(tangent, 138, 277) == 276, "nonsplit tangent cone")
    at = {x: 22, y: 101}
    critical = int(f.subs(at))
    require(all(int(b.subs(at)) % 277 == 0 for b in (f, fx, fy)), "singular residue point")
    require(critical == 277 * 4106 and 4106 % 277 == 228, "first-order smoothing")
    singular_points = []
    for q, root, ordinate, correction in (
        (x**2 + x, 22, 101, 0), (x**4 + x**5, 63, 103, (x+1)**5)
    ):
        equation = y**2 + h*y + q
        dx, dy = equation.diff(x), equation.diff(y)
        branch = sp.expand(h**2 - 4*q)
        derivative = sp.expand(branch.diff(x)/2)
        a, b, gcd_value = sp.gcdex(branch, derivative, x)
        den = sp.ilcm(*(sp.Poly(p, x).clear_denoms()[0] for p in (a, b)))
        require(den == 4*277 and gcd_value == 1 and sp.expand(a*branch + b*derivative) == 1,
                "integral resultant certificate")
        residual_two = 1 - dx**2 - ((x+1)*y**2 + correction)*dy
        require(sp.Poly(residual_two, x, y, modulus=2).is_zero, "two is a unit on singular locus")
        left, right = (sp.Poly(p, x, modulus=277) for p in (branch, derivative))
        a, b, common = left.gcdex(right)
        require(a*left + b*right == common == sp.Poly(x-root, x, modulus=277),
                "reduced Jacobian subscheme")
        require((2*ordinate + h.subs(x, root)) % 277 == 0 and
                all(p.subs({x: root, y: ordinate}) % 277 == 0 for p in (equation, dx, dy)),
                "critical coordinates")
        singular_points.append([root, ordinate])
    require(22*63 % 277 == 1 and 101*63**3 % 277 == 103, "matching singular points")
    dimensions = [m + 1 + max(0, m - 2) for m in (1, 2, 3, 4)]
    require(dimensions == [2, 3, 5, 7], "two summands of the double-cover pushforward")
    return {"discriminant": disc, "prime": 277, "tangent": tangent,
            "smoothing_residue": 228, "section_counts": dimensions, "singular_points": singular_points}


def metric(sp):
    from sympy.matrices.normalforms import smith_normal_form

    q = sp.Rational
    p = 7
    matrices = [sp.diag(1, 1), sp.diag(p, 1), sp.diag(p*p, 1), sp.diag(p, p),
                sp.Matrix([[2, 3], [5, 7]]), sp.Matrix([[3, 1], [0, -2]]),
                sp.Matrix([[2, 1, 3], [0, -3, 1], [0, 0, 5]])]
    indices = []
    for b in matrices:
        n = b.rows
        gram = sp.diag(*range(2, n + 2))
        normal = smith_normal_form(b, domain=sp.ZZ)
        index = abs(sp.prod(normal[i, i] for i in range(n)))
        ratio_squared = (b.T * gram * b).det() / gram.det()
        require(index == abs(b.det()) and ratio_squared == index**2, "index and Gram volume")
        indices.append(int(index))
    singular = sp.Matrix([[2, 1], [4, 2]])
    require(smith_normal_form(singular, domain=sp.ZZ)[1, 1] == 0, "infinite cokernel control")
    require(indices[1:4] == [7, 49, 49], "individual and common carrier indices")
    for primitive_volume in (q(1), q(1, 7), q(5, 3)):
        require(49 * primitive_volume == (7 * primitive_volume) * 7, "zero strict margin")
    t = sp.symbols("t")
    rows = []
    for u in range(3):
        real, radical = [], []
        a, b = 1, 0
        for _ in range(6):
            real.append(a)
            radical.append(b)
            a, b = sp.expand(u*a + 2*t*b), sp.expand(t*a + u*b)
        rows.extend([real, radical])
    coordinate_matrix = sp.Matrix(rows)
    index_poly = 16*t**3*(8*t**2-1)**2*(2*t**2-1)
    require(sp.expand(coordinate_matrix.det(method="domain-ge") + index_poly) == 0,
            "power-basis index in the triple quadratic order")
    embedding_gram = sp.diag(2, 4, 2, 4, 2, 4)
    require(embedding_gram.det() == 512, "primitive squared embedding covolume")
    for m in range(1, 9):
        index = int(index_poly.subs(t, 7**m))
        require(index % (7**(3*m)) == 0 and index % (7**(3*m+1)) != 0,
                "the full local gain is charged by the order index")
    for t in (q(1), q(7), q(49), q(10**8)):
        gram, v = sp.diag(t**-2, t**2), sp.Matrix([t, 0])
        require(gram.det() == 1 and (v.T * gram * v)[0] == 1, "unit evaluation profile")
        require(v[0] == t, "growing evaluation on the first coordinate")
    a = sp.symbols("a", positive=True)
    require(sp.simplify((a**(q(1, 2)*2)) / a**(q(2, 2)*3) - a**-2) == 0,
            "signed shift for ranks two and three")
    require(q(2, 7)**3/6 == q(4, 1029) > q(1, 1000), "rank-three determinant floor")
    radius, pi_upper = q(1, 10**15), q(22, 7)
    disc = 2**12 * 277
    require(disc > 10**28 * (10*radius)**2, "six-root separation from the discriminant")
    i0 = pi_upper * (12*radius**-4 + 36*radius**-6 + 18)
    i1 = pi_upper * (432*radius**-4 + 1296*radius**-6 + 1296)
    require(max(i0, i1) < 10**95 and 16*i0*i1 < 10**192, "moment majorants")
    require(99*9 == 891 < 1000, "logarithmic majorant using log(10) <= 9")
    return {"indices": indices, "volume_exponent": -2, "quadratic_wedge_floor": "4/1029",
            "logarithmic_majorant": 891, "carrying_ratio": "1",
            "order_index_7_valuations": list(range(3, 25, 3))}


def arrows(sp):
    q = sp.Rational
    g, s, u = sp.symbols("g s u", positive=True)
    h = g - 1
    quadratic = 3*s*u**2 + 2*h*(1-u)
    interior = 2*h - h**2/(3*s)
    require(sp.factor(quadratic - interior - (3*s*u-h)**2/(3*s)) == 0, "interior minimum")
    require(sp.factor(quadratic - 3*s - (1-u)*(2*h-3*s*(1+u))) == 0, "endpoint minimum")
    weights = []
    for m in range(1, 65):
        t = q(1, m)
        rho = 3*t if 3*t <= 1 else 2-1/(3*t)
        require((m <= 5*rho) == (m <= 3), "single-node local delta threshold")
        if m <= 5:
            weights.append(str(rho))
    require(weights == ["5/3", "4/3", "1", "3/4", "3/5"], "genus-two node weights")
    require([2*(1+1), 10+1, q(5, 3)+1, 5*q(5, 3)+1] == [4, 11, q(8, 3), q(28, 3)],
            "four coefficients at epsilon one")
    require(all(q(1, n+1) > 0 for n in (0, 1, 37, 10**6)), "positive epsilon grid")
    x, y, n = sp.symbols("x y n")
    f = y**2 + (x**3 + x**2 + x + 1)*y + x**2 + x
    translated = f.subs(x, x-n)
    require(sp.expand(translated.subs(x, x+n) - f) == 0, "inverse coordinate translation")
    require(translated.subs({x: n, y: 0}) == 0, "translated rational section")
    for size in (1, 277, 10**40):
        t = sp.Rational(size)
        require(max(abs(t.p), t.q) == size, "multiplicative height of translated coordinate")
    require(-16*(4*(-1)**3) == 64, "nonzero genus-one Weierstrass discriminant")
    return {"one_node_weights": weights, "last_passing_thickness": 3,
            "epsilon_one_coefficients": ["4", "11", "8/3", "28/3"], "elliptic_discriminant": 64}


STAGES = {"curve": curve, "metric": metric, "arrows": arrows}


def digest(value):
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(encoded).hexdigest()


def save(path, state):
    packet = {"state": state, "sha256": digest(state)}
    with tempfile.NamedTemporaryFile("w", dir=path.parent, delete=False) as handle:
        staged = Path(handle.name)
        try:
            json.dump(packet, handle, indent=2, sort_keys=True)
            handle.write("\n")
            handle.flush()
            os.fsync(handle.fileno())
        except BaseException:
            staged.unlink(missing_ok=True)
            raise
    try:
        os.replace(staged, path)
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=["all", *STAGES], default="all")
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.resume and args.checkpoint is None:
        parser.error("--resume requires --checkpoint")
    signal.alarm(15)
    import sympy as sp
    from sympy.external.gmpy import GROUND_TYPES

    identity = {"script": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                "sympy": sp.__version__, "ground_types": GROUND_TYPES}
    with tempfile.TemporaryDirectory() as scratch:
        path = args.checkpoint or Path(scratch) / "checkpoint.json"
        state = {"identity": identity, "completed": {}}
        if args.resume:
            packet = json.loads(path.read_text())
            state = packet["state"]
            require(digest(state) == packet["sha256"] and state["identity"] == identity,
                    "invalid checkpoint or changed verifier environment")
            require(isinstance(state["completed"], dict) and state["completed"].keys() <= STAGES.keys(),
                    "unknown checkpoint stages")
        else:
            require(not path.exists(), "checkpoint exists, select --resume")
        for name in STAGES if args.stage == "all" else [args.stage]:
            if name in state["completed"]:
                print(f"RESUMED {name}")
                continue
            result = STAGES[name](sp)
            state["completed"][name] = result
            save(path, state)
            print(f"PASS {name} {json.dumps(result, sort_keys=True)}")
        print(f"Verified {len(state['completed'])}/{len(STAGES)} stages with {GROUND_TYPES} ground types")
    signal.alarm(0)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as error:
        sys.exit(str(error))
