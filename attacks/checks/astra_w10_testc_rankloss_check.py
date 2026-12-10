#!/usr/bin/env python3
"""Exact Test C certificates. Each complete invocation has a 15-second budget."""
import argparse
from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations, product
import json
from math import gcd, lcm, prod
import os
from pathlib import Path
import signal
import tempfile
import time


def expired(_signum, _frame):
    raise TimeoutError("15-second verifier deadline")


if __name__ == "__main__":
    signal.signal(signal.SIGALRM, expired)
    signal.alarm(15)

import sympy as sp
from sympy import Matrix, Rational as Q
from sympy.external.gmpy import GROUND_TYPES
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_decomp


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def valuation(n, p):
    n = abs(int(n))
    check(n > 0 and sp.isprime(p), "invalid finite valuation")
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def gram(basis, metric):
    return (basis.T * metric * basis).det()


@dataclass
class Audit:
    factors: list
    kernel: Matrix
    denominator: int
    primitive_sq: object
    image_sq: object
    divisor: int

    @property
    def index(self):
        return prod(self.factors)

    def record(self):
        q_line = self.denominator**len(self.factors)
        cancelled = gcd(self.index, q_line)
        coefficient = Q(self.index, q_line)
        reduced_divisor = self.divisor // gcd(self.divisor, cancelled)
        check(coefficient.p % reduced_divisor == 0 and
              coefficient**2 * self.primitive_sq == self.image_sq, "reduced determinant line")
        return dict(smith=self.factors, rank_drop=self.kernel.cols, q=self.denominator,
                    index=self.index, divisor=self.divisor, primitive_sq=str(self.primitive_sq),
                    image_sq=str(self.image_sq), cleared_exp_margin=str(Q(self.divisor, self.index)),
                    line_coefficient=str(coefficient), reduced_divisor=reduced_divisor,
                    reduced_exp_margin=str(Q(reduced_divisor, coefficient.p)))


def audit(matrix, metric, divisor=None):
    """Recover the primitive support and integral kernel from a certified unimodular Smith split."""
    q = lcm(*(int(Q(a).q) for a in matrix))
    a = (q * matrix).to_DM().convert_to(sp.ZZ).to_Matrix()
    diag, left, right = smith_normal_decomp(a, domain=sp.ZZ)
    check(diag == left * a * right and abs(left.det()) == abs(right.det()) == 1,
          "Smith change of basis")
    factors = [abs(int(d)) for d in diag.diagonal() if d]
    r, index = len(factors), prod(factors)
    check(r == a.rank() and all(y % x == 0 for x, y in zip(factors, factors[1:])),
          "rank and invariant-factor chain")
    check(metric == metric.T and metric.shape == (a.rows, a.rows) and
          all(metric[:i, :i].det() > 0 for i in range(1, a.rows + 1)), "positive metric")
    primitive = left.inv()[:, :r]
    kernel = right[:, r:]
    image = hermite_normal_form(a)
    check(image.cols == r and a * kernel == sp.zeros(a.rows, a.cols - r), "image and kernel")
    minors = [int(a.extract(rows, cols).det()) for rows in combinations(range(a.rows), r)
              for cols in combinations(range(a.cols), r)]
    check(gcd(*minors) == index, "maximal determinantal divisor")
    check(sum(m * m for m in minors) ==
          index**2 * gram(primitive, sp.eye(a.rows)) * gram(kernel, sp.eye(a.cols)),
          "Euclidean image/kernel coarea")
    primitive_sq = gram(primitive, metric)
    image_sq = gram(image, metric) / q**(2*r)
    check(image_sq > 0 and image_sq * q**(2*r) == index**2 * primitive_sq,
          "image covolume with the rank-r clearing factor")
    d = index if divisor is None else divisor
    check(d > 0 and index % d == 0 and d**2 * primitive_sq <= image_sq * q**(2*r),
          "forced divisor and signed margin")
    return Audit(factors, kernel, q, primitive_sq, image_sq, d)


def cm_forcing(samples, xq):
    # Integral rows after the single row clearing diag(1,1,16). Compute the local
    # graph directly by elliptic addition modulo each split prime.
    x = next(iter(xq.free_symbols))
    rows = []
    for (a, _), scale in zip(samples, (1, 1, 16)):
        rows.append([scale, scale*a*a, sp.cancel(scale*2*sp.I*a*xq.subs(x, a))])
    matrix = Matrix(rows)
    for p in (5, 13, 17):
        i = next(j for j in range(p) if (j*j+1) % p == 0)
        for row, (point, scale) in enumerate(zip(samples, (1, 1, 16))):
            a, b = (int(Q(v).p)*pow(int(Q(v).q), -1, p) % p for v in point)
            slope = ((i-1)*b * pow(-2*a, -1, p)) % p
            x_image = slope*slope % p
            y_image = (slope*(a-x_image)-b) % p
            check((y_image**2-x_image**3+2*x_image) % p == 0 and
                  (int(matrix[row, 2])-scale*2*i*a*x_image) % p == 0, "reduced CM chord")
        check(all(int(z) % p == 0 for z in matrix*Matrix([2, -1, 1])), "local CM row relation")
    cofactors = [(-1)**j * matrix.minor_submatrix(j, 2).det() for j in range(3)]
    bound = sum(abs(c*matrix[j, 2]) for j, c in enumerate(cofactors))
    check(cofactors == [17, -65, 3] and bound == 294 < 5*13*17, "independent archimedean bound")
    supported = audit(matrix, sp.eye(3))
    check(matrix.det() == 0 and supported.factors == [1, 1], "old determinant and surviving index")
    return dict(top_divisor=1105, top_size_bound=int(bound), top_exp_margin=str(Q(1105, bound)),
                row_determinant_charge=16, supported=supported.record(),
                rational_support=audit(sp.diag(1, 1, Q(1, 16))*matrix, sp.eye(3)).record())


def cm():
    # In characteristic zero [i](x,y)=(-x,iy). The chord through P and [i]P gives [1+i]P.
    x = sp.symbols("x")
    cubic = x**3 - 2*x
    xq = -sp.I * (x*x - 2) / (2*x)
    y_ratio = -(1+sp.I) * (x*x + 2) / (4*x*x)
    slope_ratio = (1-sp.I) / (2*x)
    check(all(sp.cancel(v) == 0 for v in (slope_ratio**2*cubic - xq,
              slope_ratio*(x-xq)-1-y_ratio, cubic*y_ratio**2-xq**3+2*xq)),
          "CM chord and Weierstrass equation")
    samples = [(-1, 1), (2, 2), (Q(9, 4), Q(-21, 8)), (338, -6214)]
    rows = []
    for a, b in samples:
        check(b*b == a**3-2*a, "elliptic input")
        graph_value = sp.cancel(2*sp.I*a*xq.subs(x, a))
        check(graph_value == a*a-2, "global graph relation")
        rows.append([1, a*a, graph_value, (a**3-a)*(a**5-a)])
    graph = Matrix(rows)
    metric = sp.eye(4) + Matrix([1, -1, 2, 1])*Matrix([[1, -1, 2, 1]])
    on = audit(graph, metric, 15)
    off_graph = graph.copy()
    off_graph[1, 2] *= -1  # Replace Q by [i]Q at the second evaluation.
    off = audit(off_graph, metric, 15)
    check(len(on.factors) == 3 and len(off.factors) == 4, "actual CM graph rank drop")
    for p in (3, 5):
        check(on.denominator % p and all(int(on.denominator*z) % p == 0 for z in graph[:, 3]),
              "Fermat divisibility at both good primes")

    # In characteristic seven use (X,Y)=(R(x),-i*y*W(x)) over F_49, i²=-1.
    # Test identities in the rational function field, including the sign of the y-coordinate.
    field = sp.GF(7).frac_field("X")
    u, = field.gens

    def r(z):
        return 3*(z+4/(z-3))

    def w(z):
        return 1-4/(z-3)**2

    h = u**3-2*u
    double_x = (u*u+2)**2 / (4*h)
    minus_double_y_ratio = 1-(3*u*u-2)*(u-double_x)/(2*h)
    check(all(not z for z in (r(u)**3-2*r(u)+h*w(u)**2, r(r(u))-double_x,
                              -w(u)*w(r(u))-minus_double_y_ratio)), "geometric square is [-2]")
    residues = []
    point_count = 0
    for a in range(7):
        if a == 3:  # The pole at the isogeny kernel.
            continue
        inv = pow(a-3, -1, 7)
        x_image, w_image = 3*(a+4*inv) % 7, (1-4*inv**2) % 7
        ys = [(c, d) for c, d in product(range(7), repeat=2)
              if (c*c-d*d-a**3+2*a) % 7 == 0 and (2*c*d) % 7 == 0]
        check(ys, "F49 square root")
        for c, d in ys:
            e, f = d*w_image, -c*w_image
            check((e*e-f*f-x_image**3+2*x_image) % 7 == 0 and (2*e*f) % 7 == 0,
                  "finite graph point")
        point_count += len(ys)
        residues.append([1, a*(a-3) % 7, (a-3)*x_image % 7])
    lifted = Matrix(residues)
    k = Matrix([-12, -3, 1])
    check(all(v % 7 == 0 for v in lifted*k), "local graph congruence")
    small_lift = audit(lifted, sp.eye(lifted.rows), 7)
    exact_lift = lifted.copy()
    exact_lift[:, 2] = 12*lifted[:, 0] + 3*lifted[:, 1]
    integral_relation = audit(exact_lift, sp.eye(lifted.rows))
    check(len(small_lift.factors) == 3 and (exact_lift*k).is_zero_matrix and
          len(integral_relation.factors) == 2, "modular versus rational rank")
    return dict(forcing=cm_forcing(samples[:3], xq), graph=on.record(), off_graph=off.record(),
                char7_points=point_count,
                char7_least_residues=small_lift.record(), char7_relation_lift=integral_relation.record())


def different():
    # Coordinates of the trace functional Tr(z·) in the trace-dual basis of O.
    trace = sp.diag(2, 14)
    dual_metric = trace.inv()
    check(trace.det() == 28 and valuation(trace.det(), 7) == 1, "absolute different")
    full = audit(trace*Matrix([[1, 0, 1], [0, 1, 1]]), dual_metric, 7)
    examples = {}
    counted = 0
    for a, b in product(range(9), range(4)):
        if gcd(a, b) != 1:
            continue
        line = audit(trace*Matrix([a, b])*Matrix([[1, 2, -3]]), dual_metric)
        check(line.factors == [14 if a % 7 == 0 else 2], "different on a primitive line")
        if (a, b) in ((0, 1), (1, 1), (7, 2)):
            examples[f"{a},{b}"] = line.record()
        counted += 1

    s = sp.symbols("s")
    sections = [s, s**3, s**3]  # Third section is the pullback of t.
    jet_s = Matrix([sections, [sp.diff(f, s) for f in sections]])
    jet_t = sp.diag(1, 1/(3*s*s)) * jet_s
    pairs = list(combinations(range(3), 2))
    wr_s = [sp.expand(jet_s[:, pair].det()) for pair in pairs]
    wr_t = [sp.cancel(jet_t[:, pair].det()) for pair in pairs]
    check(wr_s == [2*s**3, 2*s**3, 0] and wr_t == [2*s/3, 2*s/3, 0], "rank-two jets")

    def trace_wedge(values):
        blocks = []
        for value in values:
            value = sp.expand(value.subs(s, sp.sqrt(7)))
            a, b = value.as_coeff_Add()[0], value.coeff(sp.sqrt(7))
            check(value == a+b*sp.sqrt(7), "quadratic coordinates")
            blocks.append(trace * Matrix([[a, 7*b], [b, a]]))
        return audit(Matrix.hstack(*blocks), dual_metric)

    ws, wt = trace_wedge(wr_s), trace_wedge(wr_t)
    check((ws.denominator, wt.denominator) == (1, 3) and (ws.index, wt.index) == (38416, 784),
          "one trace pairing after exterior power")
    check((ws.image_sq / wt.image_sq) == 441**2 and
          valuation(wt.index, 7) == valuation(trace.det(), 7) + valuation(28, 7),
          "parameter norm 441 and single different")
    return dict(trace_dual=full.record(), tested_lines=counted, lines=examples,
                ds=ws.record(), dt=wt.record())


def moving_order(offsets, q, d):
    # Columns are 1,T,...,T^5 evaluated in three copies of Z[sqrt(d)].
    pairs = []
    for u in offsets:
        a, b = 1, 0
        powers = []
        for _ in range(6):
            powers.append((a, b))
            a, b = u*a + q*d*b, q*a + u*b
        pairs.extend(zip(*powers))
    return Matrix(pairs)


def carrier_defect(matrix, carrier, metric):
    base, changed = audit(matrix, metric), audit(matrix * carrier, metric)
    k = base.kernel
    intersection = carrier * changed.kernel
    # This computes [K:K intersect L] from actual integral kernel bases.
    ratio_sq = gram(intersection, sp.eye(matrix.cols)) / gram(k, sp.eye(matrix.cols))
    b = sp.sqrt(ratio_sq)
    a, c = abs(int(carrier.det())), Q(changed.index, base.index)
    check(base.primitive_sq == changed.primitive_sq and base.denominator == changed.denominator == 1
          and b.is_Integer and c.is_Integer and a == b*c, "source/kernel/image index sequence")
    margin = Q(changed.index, a*base.index)
    check(margin == 1/b and margin <= 1, "full-source carrying penalty")
    return dict(source=a, kernel=int(b), image=int(c), exp_margin=str(margin))


def carrying():
    cases, witnesses = [], []
    for p, m in ((5, 1), (7, 1), (7, 2), (7, 5)):
        q, d = p**m, 2
        trace_metric = sp.diag(*([2, 2*d]*3))
        change = sp.diag(*([1, q]*3))
        for offsets in ((0, 1, 2), (0, 1, 1), (0, 0, 0)):
            a = moving_order(offsets, q, d)
            raw = audit(a, trace_metric)
            carried = audit(change.inv()*a, change.T*trace_metric*change)
            k = len(set(offsets))
            check(len(raw.factors) == 2*k and valuation(raw.index, p) == k*m and
                  raw.index == carried.index*q**k and valuation(carried.index, p) == 0,
                  "one moving direction per distinct conjugate pair")
            check(carried.image_sq == raw.image_sq and
                  carried.primitive_sq == raw.primitive_sq*q**(2*k), "same metric on the support")
            cases.append(dict(p=p, m=m, offsets=list(offsets), raw=raw.record(),
                              moving=carried.record()))
        # Integral rows for twist 1 or 2 must have respectively the first or second
        # coefficient divisible by q. Their intersection has both conditions.
        first, second, common = sp.diag(q, 1), sp.diag(1, q), sp.diag(q, q)
        check(first.inv()*common == second and second.inv()*common == first,
              "common carrier inclusions")
        coeff = Matrix([[0, 0], [q, q]])  # Irrational coefficient of two equal moving coordinates.
        triples = [carrier_defect(coeff, l, sp.diag(2, 2*d)) for l in (first, second, common)]
        check([(v["source"], v["kernel"], v["image"]) for v in triples] ==
              [(q, q, 1), (q, q, 1), (q*q, q, q)], "dependent versus common carrying loss")
        witnesses.append(dict(p=p, m=m, twists=triples))
    # Exact comparison past the stated endpoint, x=4 and m=5.
    lift_gap = Q(1, 5) + Q(5, 4) - Q(2, 2)
    check(lift_gap == Q((5-2)**2, 5*2**2) == Q(9, 20), "normalized two-term lift cost")
    empty = audit(sp.zeros(2, 3), sp.eye(2))
    check(empty.factors == [] and empty.index == empty.primitive_sq == empty.image_sq == 1,
          "rank-zero determinant line")
    return dict(moving=cases, carriers=witnesses, lift_gap=str(lift_gap), zero=empty.record())


STAGES = {"cm": cm, "different": different, "carrying": carrying}


def digest(data):
    return sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def run(args, checkpoint):
    identity = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                    sympy=sp.__version__, backend=GROUND_TYPES)
    saved = {}
    if args.resume:
        document = json.loads(checkpoint.read_text())
        saved = document["stages"]
        if (document["identity"] != identity or document["digest"] != digest(saved)
                or not set(saved) <= set(STAGES)):
            raise ValueError("incompatible or damaged checkpoint")
    for name in STAGES if args.stage == "all" else [args.stage]:
        if name in saved:
            print(f"{name} reused {digest(saved[name])}")
            continue
        start = time.perf_counter()
        result = STAGES[name]()
        saved[name] = result
        doc = dict(identity=identity, stages=saved, digest=digest(saved))
        with tempfile.TemporaryDirectory(dir=checkpoint.parent) as stage_dir:
            pending = Path(stage_dir) / "checkpoint.json"
            pending.write_text(json.dumps(doc, sort_keys=True, indent=2) + "\n")
            os.replace(pending, checkpoint)
        print(f"{name} passed {time.perf_counter()-start:.3f}s {digest(result)}")
    print(f"PASS backend={GROUND_TYPES} sympy={sp.__version__} stages={','.join(saved)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=["all", *STAGES], default="all")
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.resume and args.checkpoint is None:
        parser.error("--resume requires --checkpoint")
    if args.checkpoint is not None:
        args.checkpoint.parent.mkdir(parents=True, exist_ok=True)
        run(args, args.checkpoint)
    else:
        with tempfile.TemporaryDirectory() as directory:
            run(args, Path(directory) / "checkpoint.json")


if __name__ == "__main__":
    main()
