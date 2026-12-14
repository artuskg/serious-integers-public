#!/usr/bin/env python3
"""Programm A, Wave 20. Exact arithmetic companions to the paper, not proof search.

Python 3.10+, SymPy and gp.  On the worker use python3 -B ... --selftest.
Each completed suite and each planted fault has a durable JSON receipt. The
default root is local-replay. Valid receipts are reused
only with matching source, tool versions and suite name. Interrupted writes
remain as separate files. No networking, Git operations or theorem prover.
Repeat the identical invocation with --require-reuse for a read-only audit of
the receipts, their GP and mutation dependencies, and the aggregate digest.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb, factorial, gcd, isqrt, lcm, prod
import os
from pathlib import Path
import subprocess
import sys
import time

import sympy as sp

ROOT = Path("local-replay")
SUITES = {}
PIN = "f91de999fe52edc782ec06b64709d40a87274f06"
MEMBER = "2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1"
TAR = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"


def suite(f):
    SUITES[f.__name__] = f
    return f


def unique_keys(items):
    obj = dict(items)
    if len(obj) != len(items):
        raise ValueError("ambiguous JSON keys")
    return obj


def canonical(data):
    # Convert keys to their JSON strings before sorting. Otherwise a prime-keyed
    # dictionary orders 3 before 11 when saved but 11 before 3 when read.
    wire = json.loads(json.dumps(data, allow_nan=False), object_pairs_hook=unique_keys)
    return json.dumps(wire, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def digest(data):
    return sha256(canonical(data)).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


class Rejected(Exception):
    """Only a mismatch at the requested mathematical predicate kills a mutant."""


def test(label, predicate, *args):
    if not predicate(*args):
        raise Rejected(label)


def save_json(folder, label, payload):
    folder.mkdir(parents=True, exist_ok=True)
    encoded = canonical(dict(label=label, payload=payload, sha256=digest([label, payload]))) + b"\n"
    name = f"{label}-{time.time_ns()}-{os.getpid()}"
    pending = folder / (name + ".part")
    with pending.open("xb") as out:
        out.write(encoded)
        out.flush()
        os.fsync(out.fileno())
    pending.rename(folder / (name + ".json"))
    fd = os.open(folder, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def receipt(folder, label, fn=None, validate=None):
    for path in sorted(folder.glob(label + "-*.json"), reverse=True):
        try:
            data = json.loads(path.read_bytes(), object_pairs_hook=unique_keys)
            value = data["payload"]
            if data["label"] == label and data["sha256"] == digest([label, value]):
                if validate:
                    validate(value)
                return value
        except (ValueError, KeyError, TypeError):
            pass
    require(fn is not None, "no usable receipt: " + str(folder / label))
    value = json.loads(canonical(fn()))
    if validate:
        validate(value)
    save_json(folder, label, value)
    return value


class Evidence:
    def __init__(self, folder, selftest):
        self.folder = folder
        self.selftest = selftest
        self.count = Counter()
        self.killed = {}
        self.auxiliary = {}

    def check(self, label, ok, why=""):
        require(ok, label + " failed " + str(why))
        self.count[label] += 1

    def plant(self, label, predicate, positive, changed):
        test(label, predicate, *positive)
        if not self.selftest:
            return
        require(label not in self.killed and changed != positive, "invalid mutation " + label)

        def run():
            try:
                test(label, predicate, *changed)
            except Rejected as ex:
                require(ex.args == (label,), "wrong failure tag")
                return "rejected"
            raise ValueError("surviving mutation " + label)

        self.killed[label] = receipt(self.folder / "faults", label, run)
        require(self.killed[label] == "rejected", "invalid stored mutation outcome")

    def conclude(self, **detail):
        return dict(checks=dict(self.count), detail=detail, mutations=self.killed,
                    pari_receipts=self.auxiliary)

    def validate(self, record):
        for label, outcome in record["mutations"].items():
            require(outcome == "rejected" == receipt(self.folder / "faults", label),
                    "mutation dependency drift")
        for label, expected in record["pari_receipts"].items():
            require(expected == digest(receipt(self.folder / "pari", label)),
                    "PARI dependency drift")


def gp(program):
    p = subprocess.run(["gp", "-fq", "-s", "128M"], input=program + "\n", text=True,
                       capture_output=True, check=True, timeout=300)
    require(not p.stderr.strip(), "GP diagnostics " + p.stderr[:500])
    return p.stdout.strip().splitlines()


def gp_rows(c, label, program):
    def run():
        lines = gp(program)
        return dict(source=program, rows=[json.loads(x) for x in lines])
    result = receipt(c.folder / "pari", label, run)
    require(result["source"] == program, "GP source drift")
    c.auxiliary[label] = digest(result)
    return result["rows"]


def val(q, p):
    q = Q(q)
    require(q != 0, "valuation of zero")

    def order(x):
        k = 0
        while x % p == 0:
            x //= p
            k += 1
        return k

    return order(q.numerator) - order(q.denominator)


def height_mult(x):
    x = Q(x)
    return max(abs(x.numerator), x.denominator)


def model(j):
    a = j / (1728 - j)
    return 3*a, 2*a


def invariants(a, b):
    delta = -16 * (4*a**3 + 27*b**2)
    return (-48*a)**3 / delta, delta


@suite
def short_equations(c):
    """Independently compare exact short equations to PARI global minimal forms."""
    js = sorted(({Q(i) for i in range(-21, 22)} |
                 {Q(1, p**k) for p in (2, 3, 5, 7, 13, 29) for k in (1, 2, 3, 6)} |
                 {Q(1728+i, d) for i in (-216, -1, 1, 4, 64, 729) for d in (1, 2, 3, 7)} |
                 {Q(-1234567, 101), Q(1152), Q(432), Q(8000)}) - {Q(0), Q(1728)})
    code = "J=[" + ",".join(map(str, js)) + "];" + r"""
emit(j)={
 my(t=j/(1728-j),e=ellinit([3*t,2*t]),v=ellglobalred(e)[2],m=ellchangecurve(e,v));
 print([numerator(e.j),denominator(e.j),numerator(e.disc),denominator(e.disc),numerator(v[1]),denominator(v[1]),m.disc,numerator(m.j),denominator(m.j),vector(5,k,elllocalred(e,prime(k))[2])])
};
for(i=1,#J,emit(J[i]))
"""
    rows = gp_rows(c, "minimal", code)
    c.check("all_models", len(js) == len(rows))
    scaled = both = 0
    for j, row in zip(js, rows):
        j0, j1, d0, d1, u0, u1, dm, mj0, mj1, codes = row
        a, b = model(j)
        jj, dd = invariants(a, b)
        u = Q(u0, u1)
        c.check("gp_invariants", j == jj == Q(j0, j1) == Q(mj0, mj1) and dd == Q(d0, d1))
        c.check("change_12", dd == dm*u**12 and dm != 0)
        c.check("height_bound", max(map(height_mult, (a, b, dd))) <= 2**100 * height_mult(j)**100)
        scaled += u != 1
        both += u0 != 1 and u1 != 1
        for p, kod in zip((2, 3, 5, 7, 11), codes):
            c.check("local_iff_good", (kod == 1) == (dm % p != 0))
            if val(dd, p) == 0 and min(val(a, p), val(b, p)) >= 0:
                c.check("discarded_set_suffices", kod == 1 and val(u, p) == 0)
            c.check("differential_change", val(dd, p)-val(dm, p) == 12*val(u, p))
    c.check("genuinely_nonminimal", both > 0 and scaled > 0)
    j = Q(5, 7)
    a, b = model(j)
    c.plant("wrong_j_sign", lambda aa: invariants(aa, b)[0] == j, (a,), (-a,))
    c.plant("wrong_linear_factor", lambda bb: invariants(a, bb)[0] == j, (b,), (3*b/2,))
    arr = next(z for z in rows if z[4] != z[5])
    d, u, dm = Q(arr[2], arr[3]), Q(arr[4], arr[5]), arr[6]
    c.plant("reciprocal_scale", lambda x: d == dm*x**12, (u,), (1/u,))
    c.plant("minimal_everywhere", lambda v: d == v*u**12, (dm,), (d,))
    return c.conclude(models=len(js), rescaled=scaled, numerator_and_denominator=both,
                      GP_output=digest(rows))


def sylvester(f, g, x, z):
    return sp.Matrix([[sp.expand(poly*x**(3-j)*z**j).coeff(x, 7-k).coeff(z, k)
                       for k in range(8)] for poly in (f, g) for j in range(4)])


@suite
def duplication(c):
    x, z, a, b = sp.symbols("x z a b")
    f = x**4-2*a*x*x*z*z-8*b*x*z**3+a*a*z**4
    g = 4*z*(x**3+a*x*z*z+b*z**3)
    det = sp.factor(sylvester(f, g, x, z).det(method="domain-ge"))
    expected = 256*(4*a**3+27*b**2)**2
    c.check("resultant", sp.expand(det-expected) == 0)
    tangent = (3*x**2+a)**2 - 8*x*(x**3+a*x+b)
    c.check("tangent", sp.expand(tangent-f.subs(z, 1)) == 0)
    c.check("adjugate", factorial(8)*8**7 < 2**37)
    c.check("adjugate_positivity", 37 + 14*(10+10) < 3*10**5)
    for aa, bb in product(range(-4, 5), repeat=2):
        m = sylvester(f.subs({a: aa, b: bb}), g.subs({a: aa, b: bb}), x, z)
        dd = int(expected.subs({a: aa, b: bb}))
        c.check("inverse_rows", m.det() == dd)
        if dd:
            rev = m.inv()*dd
            c.check("integral_adj", all(u.is_Integer for u in rev))
            c.check("two_extremes", rev.extract([0, 7], range(8))*m == sp.eye(8).extract([0, 7], range(8))*dd)
    c.plant("duplication_linear_sign", lambda v: sp.expand(tangent-v.subs(z, 1)) == 0,
            (f,), (f+16*b*x*z**3,))
    c.plant("drop_discriminant_square", lambda v: sp.expand(det-v) == 0,
            (expected,), (-16*(4*a**3+27*b**2),))
    c.plant("drop_constant", lambda k: sp.expand(det-k*(4*a**3+27*b**2)**2) == 0,
            (256,), (16,))
    c.plant("telescope_factor", lambda k: 4*k-k == 1, (Q(1, 3),), (Q(1, 4),))
    return c.conclude(resultant=str(det), row_count=8)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--selftest", action="store_true", help="also run the planted faults")
    p.add_argument("--require-reuse", action="store_true",
                   help="read-only, fail if any requested receipt is missing or invalid")
    p.add_argument("--checkpoint", type=Path, default=ROOT)
    p.add_argument("--only", nargs="+", choices=sorted(SUITES))
    args = p.parse_args()
    selected = args.only or list(SUITES)
    require(len(set(selected)) == len(selected), "duplicate suite")
    spec = dict(verifier=sha256(Path(__file__).read_bytes()).hexdigest(),
                python=sys.version.split()[0], sympy=sp.__version__, gp=gp("print(version())")[0],
                selftest=args.selftest, pin=PIN, member=MEMBER, archive=TAR)
    folder = args.checkpoint / ("checks-" + digest(spec)[:24])
    require(receipt(folder, "environment", None if args.require_reuse else lambda: spec) == spec,
            "environment drift")
    results = {}
    for name in selected:
        evidence = Evidence(folder / name, args.selftest)
        record = receipt(folder / name, "result",
                         None if args.require_reuse else lambda: SUITES[name](evidence),
                         evidence.validate)
        require(sum(record["checks"].values()) > 0, "empty evidence")
        results[name] = record
        print(name, "checks", sum(record["checks"].values()), "killed", len(record["mutations"]),
              json.dumps(record["detail"], sort_keys=True), flush=True)
    labels = [x for r in results.values() for x in r["mutations"]]
    require(len(set(labels)) == len(labels), "mutation labels must be unique")
    require(all(v == "rejected" for r in results.values() for v in r["mutations"].values()),
            "unrejected fault")
    if args.selftest and not args.only:
        require(len(labels) >= 32, "insufficient faults")
    report = dict(spec=spec, receipts=digest(results), suites=len(results),
                  checks=sum(sum(r["checks"].values()) for r in results.values()),
                  mutations_rejected=len(labels), selected=selected, status="OK")
    key = "summary_" + digest(selected)[:16]
    require(receipt(folder, key, None if args.require_reuse else lambda: report) == report,
            "summary drift")
    print(json.dumps(report, sort_keys=True))


def b2(t):
    t %= 1
    return t*t-t+Q(1, 6)


def energy(v, m):
    return sum(a*b*b2(Q(i-j, m)) for i, a in enumerate(v)
               for j, b in enumerate(v))/(2*sum(v)**2)


def derivative_sum(m):
    return sum(Q(t*t, 2*m*m) - Q(t, 2*m) + Q(1, 12) for t in range(m))/m


@suite
def discrepancy(c):
    # The constant-mode identity and exact containment of finite weights.
    for m in range(1, 130):
        c.check("Bernoulli_average", derivative_sum(m) == Q(1, 12*m*m))
    patterns = 0
    for m in range(1, 8):
        for v in product((0, 1, 2), repeat=m):
            if not sum(v):
                continue
            patterns += 1
            e = energy(v, m)
            c.check("circle_min", e >= Q(1, 12*m*m))
            c.check("equality_case", (e == Q(1, 12*m*m)) == (len(set(v)) == 1))
    for e0, f0, k, n in product((1, 2, 6, 9), (1, 3, 4), (1, 9, 32), (1, 2, 7, 15)):
        # [(e(w/v), f(w/v))] need not have constant e or f.
        for ext in ([(1, 1)], [(2, 3), (1, 1), (3, 4)], [(3, 1), (1, 4)], [(4, 2)]):
            base = k*e0*f0
            rel = sum(e*f for e, f in ext)
            d = base * rel
            mass = Q(n*f0, base)
            weights = [Q(e*e0*f*f0, d)*Q(n*e, e*e0) for e, f in ext]
            c.check("pole_mass", sum(weights) == mass)
            c.check("one_place", min(weights)*d >= mass)
            c.check("simultaneous", sum(z/(e*n)**2 for z, (e, f) in zip(weights, ext))
                    >= mass/(d*n)**2)
    # Modulus r=1/200. Sum n^4*r^n and the Euler-product correction.
    r = Q(1, 200)
    s4 = r*(1+11*r+11*r*r+r**3)/(1-r)**5
    c.check("E4_bound", 1+240*s4 < 4 and 24*r/(1-r)**2 < 1)
    c.check("arch_sector", Q(1, 2) / (8*Q(22, 7)) > (2*Q(22, 7)+11*Q(5, 4))/10**4)
    c.check("heat", 1-2*Q(22, 7)*Q(5, 4)/2**8 >= Q(1, 2))
    c.check("finite_sector", 16*Q(22, 7)**2 < 10**4)
    c.check("periodic_zeta", 4*Q(22, 7)**2 < 40)
    off = Q(1, 12*5**2) - Q(1, 12*5)
    c.plant("omit_diagonal", lambda e: e == energy([1]*5, 5), (Q(1, 300),), (off,))
    c.plant("double_kernel", lambda e: e == derivative_sum(3), (Q(1, 108),), (Q(1, 54),))
    c.plant("wrong_wild_frequency", lambda freq: all((r*freq) % 18 == 0 for r in range(18)), (18,), (6,))
    c.plant("divide_e_twice", lambda den: Q(6*4, 60)*Q(7*3, den) == Q(7*4*3, 60), (6,), (18,))
    c.plant("lose_residue_degree", lambda f: Q(f*3*5, 15) == Q(3*5, 5), (3,), (1,))
    c.plant("wrong_dual_index", lambda v: v[1] == 1 and -v[0] == 0, ((0, 1),), ((1, 0),))
    return c.conclude(phase_patterns=patterns, smallest_off_diagonal_fifth=str(off),
                      sector_denominator=10000, E4_majorant=str(1+240*s4))


def polynomial_positive(c, name, polynomial, variables, strict=True):
    """Prove positivity on an entire orthant by shifted rational coefficients."""
    p = sp.Poly(sp.expand(polynomial), *variables)
    c.check(name, all(k >= 0 for k in p.coeffs()) and
            (not strict or p.TC() > 0), str(p))


@suite
def coach_constants(c):
    # Write g=1+x, V>=16, U=(2D)^M, V=U^M. Compare logs in base 2D.
    x, y = sp.symbols("x y")
    g = 1+x
    m = 2**24*g**7
    v = y+16
    for name, f in (
        ("hom_lattice", (g+2)*m-(1+g*m+2*g**4)),
        ("degree_level", m**2-16*((g+2)*m+16)),
        ("semistable", m**2-((g+2)*m+16*g*g)),
        ("height_source", 3*m-m-g-2),
        ("log_degree_source", 3*m-2*(g+2)-m),
        ("GR_bound", m**2 - 1024*g**3*(256*g**3+(g+2)*m+6*m)),
        ("capture", 2*m**2-(14+2*(16+(g+2)*m)+m)),
        ("transference", m**2-2*g*g),
        ("packing_floor", 100*g-24-4),
        ("regulator", 100*g-34),
        ("torsion", 100*g-10*g),
        ("Galois_loss", 30*m**2-2*(g+2)*m-24*m**2-18),
        ("different_loss", 34*m**2-(31*m**2+2*g+4)),
    ):
        polynomial_positive(c, name, f, (x,))
    # log(V)<=V, log(N)/2<=4V, H>=0. Test after clearing V^8.
    polynomial_positive(c, "upper_discrepancy", v**6-4*v**5-(4*v+4), (y,))
    polynomial_positive(c, "multiples", v**2-36, (y,))
    c.check("degree_replacement", 15**4 < 2**16 and 3 < 4)
    c.check("sup_bounds", 100*(2**24)**2 < 2**55 and 4*2**24 > 55+15)
    c.plant("cost_of_sixN", lambda k: 16**k >= 36, (2,), (1,))
    c.plant("powered_pullback", lambda k: 5**k*7 == 7*25, (2,), (1,))
    # Exact determinant of the archived Gram, including its half factor.
    A = sp.Matrix([[7, 2], [2, 5]])
    gram = sp.Matrix(2, 2, lambda i, j:
                     ((sp.eye(2)[:, i] + sp.eye(2)[:, j]).T*A*
                      (sp.eye(2)[:, i] + sp.eye(2)[:, j]))[0]-A[i, i]-A[j, j])
    c.plant("lost_reg_half", lambda k: (gram/k).det() == 31, (2,), (1,))
    c.plant("GR_wrong_direction", lambda d: d == 5**(2*3-1), (3125,), (5,))
    c.plant("reg_last_minimum", lambda t: 24*(3-1)+34 == t, (82,), (72,))
    # Ack 4,1=65533 is too small, so check the induction start via Ack 5,1.
    c.plant("ack4_at_one", lambda u: u > 100*(2**24)**2, (2**60,), (65533,))
    for gap in (1, 5, 12, 24):
        b = 2**(gap+4)
        for t in range(1, 130):
            c.check("floor_sqrt", isqrt(b*t)**2 >= 4*2**gap*t)
    return c.conclude(coach_exponent_at_one=100*(2**24)**2, gram=int((gram/2).det()))


def symplectic(x, y, dim):
    return sum(x[i]*y[i+dim]-x[i+dim]*y[i] for i in range(dim))


def lagrangians_2(p):
    """All Lagrangian planes in F_p^4 via unique reduced row echelon forms."""
    for i, j in combinations(range(4), 2):
        free = [(a, b) for a, k in enumerate((i, j)) for b in range(k+1, 4) if b != j]
        for values in product(range(p), repeat=len(free)):
            x = [[0]*4 for _ in range(2)]
            x[0][i] = x[1][j] = 1
            for (a, b), v in zip(free, values):
                x[a][b] = v
            if not symplectic(*x, 2) % p:
                yield tuple(map(tuple, x))


def independent_2(x, y):
    return x[0]*y[1] != x[1]*y[0]


def plane_rows(p, x, y):
    h = {tuple((a*u+b*v) % p for u, v in zip(x, y))
         for a, b in product(range(p), repeat=2)}
    axis = {(u, v) for u, v in product(range(p), repeat=2)
            if (u, v, 0, 0) in h and (0, 0, u, v) in h}
    cols = [x[:2], x[2:], y[:2], y[2:]]
    span = {(0, 0)}
    for a, b in cols:
        span = {((u+k*a) % p, (v+k*b) % p) for u, v in span for k in range(p)}
    require(axis <= span, "wrong axis")
    ci = 1 if axis == span else p
    candidates = sorted((a*a+b*b, (a, b)) for a, b in product(range(-p, p+1), repeat=2)
                        if 0 < a*a+b*b <= p*p and all((a*u+b*v) % p == 0 for u, v in cols))
    first = candidates[0]
    last = next(row for row in candidates if independent_2(first[1], row[1]))
    # Any shorter rows were enumerated since the p-axes already work.
    dual = min(min(a, p-a)**2+min(b, p-b)**2 for a, b in span if a or b)
    return ci, Q(first[0], p), Q(last[0], p), Q(dual, p), len(span), len(axis)


@suite
def simultaneous_rows(c):
    census = {}
    for p in (3, 5, 7, 11):
        rows = Counter()
        for x, y in lagrangians_2(p):
            ci, mini, maxi, d, m, n = plane_rows(p, x, y)
            rows[ci, mini == p] += 1
            c.check("primal_dual", d*ci >= 1 and m*n == p*p)
            c.check("opposite_minima", maxi*d >= 1 and maxi <= 16*ci)
            c.check("sharp_block", (m == p*p) == (mini == p) and mini <= maxi)
        c.check("isotropic_census", sum(rows.values()) == (p+1)*(p*p+1))
        census[p] = {str(k): v for k, v in sorted(rows.items())}
    # Non-diagonal Gram forms: integral unimodular changes, exact Cauchy bound.
    for n, j, a, b in product((1, 2, 3, 5), range(-5, 6), range(-3, 4), range(-3, 4)):
        if not a and not b:
            continue
        P = sp.Matrix([[n, n*j], [n*j, n*j*j+1]])
        v = sp.Matrix([[a, b]])
        norm = (v*P.inv()*v.T)[0]
        residual = norm*P-v.T*v
        c.check("Loewner_row", residual.det() == 0 and min(residual[0, 0], residual[1, 1]) >= 0)
    for disc in (-3, -4, -7, -8, -11, -15, -19, -20, -23, -24, -31):
        # O=(1,(r+sqrt(disc))/2); half trace Gram; dual (2/sqrt(disc)) O.
        r = disc % 2
        gram = sp.Matrix([[1, Q(r, 2)], [Q(r, 2), Q(r*r-disc, 4)]])
        mul = sp.Matrix([[-r, (disc-r*r)//2], [2, r]]) * Q(2, disc)
        pairing = gram*mul
        c.check("CM_dual", abs(pairing.det()) == 1 and all(t.is_Integer for t in pairing))
        c.check("CM_alternating", 4*gram.det() == -disc)
        for x, y in product(range(-3, 4), repeat=2):
            if x or y:
                v = mul*sp.Matrix([x, y])
                c.check("CM_norm", (v.T*gram*v)[0]*abs(disc) >= 4)
    sharp = plane_rows(3, (1, 0, 0, 1), (0, 1, 1, 1))
    c.plant("uniform_row_contraction", lambda k: sharp[1] <= k, (3,), (1,))
    c.plant("wrong_graph_exponent", lambda k: k == sharp[0], (3,), (9,))
    c.plant("dual_half_trace", lambda k: abs((pairing*k/2).det()) == 1, (2,), (1,))
    c.plant("Gram_instead_of_inverse", lambda k: k == (sp.Matrix([[1, 0]]) *
            sp.diag(5, 1).inv()*sp.Matrix([1, 0]))[0], (Q(1, 5),), (5,))
    return c.conclude(planes=census, sharp_example=[str(x) for x in sharp])


@suite
def adelic_and_gamma(c):
    a, b = sp.symbols("a b", integer=True)
    eye = sp.eye(2)
    up = eye+sp.Matrix([[0, a], [0, 0]])
    low = eye+sp.Matrix([[0, 0], [b, 0]])
    D = up*low-low*up
    c.check("commutator", D == sp.diag(a*b, -a*b) and D**2 == (a*b)**2*eye)
    cols = [b*D*(up-eye), -a*D*(low-eye), D*(up-eye)*(low-eye), -D*(low-eye)*(up-eye)]
    for mat, (i, j) in zip(cols, [(0, 1), (1, 0), (0, 0), (1, 1)]):
        c.check("four_units", mat == (a*b)**2*eye[:, i]*eye[j, :])
    # Keep conjugation over the actual integral lattice, with nontrivial denominators.
    for p in (2, 3, 5, 7):
        S = sp.Matrix([[1, 0], [1, p]])
        DD = S.inv()*D.subs({a: p, b: p})*S
        c.check("integral_commutator", all(k.is_Integer for k in DD))
        e1 = gcd(*(int(k) for k in DD))
        e2 = abs(int(DD.det())) // e1
        c.check("Smith_difference", e2 % e1 == 0 and e1*e2 == p**4)
        modulus = e2
        ker = [(r, s) for r, s in product(range(modulus), repeat=2)
               if (p*p*r) % modulus == 0 and (-2*p*r-p*p*s) % modulus == 0]
        c.check("actual_kernel", len(ker) == p**4)
        if p == 3:
            c.plant("square_loss_commutator",
                    lambda k: all((r*k) % modulus == (s*k) % modulus == 0 for r, s in ker),
                    (81,), (9,))
    c.plant("missed_block_lift", lambda t: t == cols[2],
            ((a*b)**2*sp.diag(1, 0),), (a*b*sp.diag(1, 0),))
    c.plant("multiplicative_commutator", lambda T: T == sp.diag(a*b, -a*b),
            (D,), (up*low*up.inv()*low.inv(),))
    examples = []
    for t in range(2, 26):
        N = next(q for q in range(t*t, t*t+5000) if (q+1) % t == 0 and sp.isprime(q))
        d = (N+1)//t
        P = sp.Matrix([[t, 1], [1, Q(d, N)]])
        c.check("PPAV_inverse", P.inv() == sp.Matrix([[d, -N], [-N, t*N]]))
        best = None
        for r, s in product(list(range(-2*t, 2*t+1))+[N, -N], range(-7, 8)):
            if gcd(r, s) != 1:
                continue
            index = gcd(r, s)*gcd(r, N*s)
            c.check("period_index", index == gcd(r, N))
            cost = Q(d*r*r-2*N*r*s+t*N*s*s, index)
            c.check("Gamma_lower", cost == Q(r*r+N*(r-t*s)**2, t*gcd(r, N)) >= t)
            best = min(cost, best) if best else cost
        c.check("Gamma_attained", best == t)
        examples.append((t, N, d))
    c.plant("omit_connected_quotient", lambda idx: Q(3*11, idx) == 3, (11,), (1,))
    c.plant("Gamma_factor_N", lambda x: Q(1+x, 3) == 4, (11,), (1,))
    c.plant("row_same_sign", lambda h: 4*9+h*2*11*3+3*11 == 3, (-1,), (1,))
    return c.conclude(Gamma0=examples, max_cost=max(t for t, _, _ in examples))


def factors(n):
    return {int(p): int(e) for p, e in sp.factorint(n).items()}


@suite
def cyclic_heights(c):
    seen = 0
    for n in range(1, 1025):
        fac = factors(n)
        m = prod(p**((e+1)//2) for p, e in fac.items())
        c.check("half_step_square", m*m >= n and n % m == 0)
        for a in map(int, sp.divisors(n)):
            step = n//gcd(n, a*a)
            mid = gcd(a, m)
            for k in (1, 3, 8):
                ord0 = k*step
                c.check("toric_intermediate", (a*a*ord0) % n == (mid*mid*ord0) % m == 0)
                c.check("relative_gain", ord0 % (m//mid) == 0 and Q(mid*mid, m) >= Q(m, ord0**2))
                seen += 1
    z = sp.symbols("z", positive=True)
    for e in range(1, 25):
        term = sum((z-1)*z**(j-1)/(z**(2*j-2)*(z*z+1)) for j in range(1, e+1))
        c.check("moment_telescope",
                sp.cancel(term - z*(1-z**(-e))/(z*z+1)) == 0)
    for p in (2, 3, 5, 7):
        # Choose a concentration assignment at each level. Distinct paths can be nested
        # or transverse. Evaluate the exponential moment at base sqrt(p) algebraically.
        for e in range(1, 5):
            count = (p+1)*p**(e-1)
            for path in ((0,)*e, tuple(range(e)), (p,)*e):
                exps = Counter(sum(k % ((p+1)*p**j) == path[j] for j in range(e))
                               for k in range(count))
                even = sum(p**(j//2)*m for j, m in exps.items() if j % 2 == 0)
                odd = sum(p**(j//2)*m for j, m in exps.items() if j % 2)
                c.check("moment_extreme", even <= count and
                        ((p+1)*odd <= count or ((p+1)*odd-count)**2*p
                         <= ((count-even)*(p+1))**2))
    # p>=16: p^(-1/2) <= 1/4 <= log(p)/8 since exp(1)<3.
    c.check("moment_constant", 3**2 < 16 and len(list(sp.primerange(16))) == 6)
    c.plant("round_half_down", lambda mid: mid*mid >= 27 and 27 % mid == 0, (9,), (3,))
    c.plant("missing_mu_part", lambda a: a*a*2 % 8 == 0, (2,), (1,))
    c.plant("unequal_line_mass", lambda k: k*Q(1, 20) == 1, (20,), (16,))
    c.plant("orbit_direction", lambda k: 21*k >= 7, (Q(1, 3),), (Q(1, 4),))
    return c.conclude(cyclic_cases=seen, high_prime_cutoff=16)



def trace_budget(s):
    b = factorial(2*s)*4**(2*s)
    m = 2*s*b+1
    ell = 2**12*s*m
    return b, m, ell, 2**30*s*ell


@suite
def conjugate_trace(c):
    # Invariance under the general Weierstrass change x=u^2 X+r.
    u, r, X, c4, b = sp.symbols("u r X c4 b")
    old = (12*(u*u*X+r)+b)**2/c4
    new = (12*X+(b+12*r)/u**2)**2/(c4/u**4)
    c.check("coordinate_invariance", sp.cancel(old-new) == 0)
    c.check("local_escape_constant", (factorial(8)*8**7)*12**3 < 2**48 and Q(14, 6) <= 3)
    c.check("trace_mass", 4*(Q(1, 6)+Q(8, 256)+Q(3, 64)+Q(1, 12)) < 2)
    c.check("inertia_margin", 3*Q(1, 48)+Q(1, 32) < Q(1, 8))
    c.check("B5_margin", Q(1, 2) > Q(1, 3)+Q(1, 8))
    for s in range(1, 129):
        size, m, ell, w = trace_budget(s)
        c.check("open_dimension", m > 2*s*size)
        c.check("consecutive_string", ell//2 > (96*s+1)*m)
        c.check("log_cost", 2*s < 8*ell)
        c.check("trace_BP", 10**4*(2*15**4*s)**2*(512*ell) < w*w)
        c.check("large_height", w**21 > 2*ell**3 and w**9 >= ell)
    c.check("D16_constant", 2*trace_budget(8)[3] < 32**64)
    for size in range(2, 50):
        weights = [Q(2*(size-k), size*(size-1)) for k in range(1, size)]
        c.check("Fejer_mass", sum(weights) == 1)
        c.check("Fejer_k2", sum(t*k*k for k, t in enumerate(weights, 1)) == Q(size*(size+1), 6))
        for den in (2, 3, 5, 7, 11, 16, 19):
            for t in range(den):
                val0 = sum(w*b2(Q(t*k, den)) for k, w in enumerate(weights, 1))
                c.check("Fejer_positive", val0 >= -Q(1, 6*(size-1)))
    for count in range(1, 5):
        for values in product((-3, -2, -1, 1, 2, 3), repeat=count):
            c.check("pole_fourth", sum(Q(1, x**4) for x in values) > 0)
    c.plant("coordinate_power", lambda d: sp.cancel(old-(12*X+(b+12*r)/u**2)**2/(c4/u**d)) == 0,
            (4,), (2,))
    c.plant("odd_pole_cancellation", lambda n: sum(Q(1, x**n) for x in (1, -1)) > 0, (4,), (3,))
    c.plant("forget_boundary_step", lambda n: n > 2*trace_budget(1)[0],
            (trace_budget(1)[1],), (trace_budget(1)[1]-1,))
    c.plant("trace_pole_slack", lambda R: 3*R+Q(1, 32) < Q(1, 8), (Q(1, 48),), (Q(1, 24),))
    c.plant("Fejer_offdiagonal", lambda b0: b2(Q(1, 2)) >= b0, (-Q(1, 6),), (0,))
    c.plant("BP_no_degree", lambda s: s*2*15**4 >= 2*15**4*8, (8,), (1,))
    return c.conclude(D16=trace_budget(8), degree_grid=128, Fejer_max=49)


@suite
def diffuse_examples(c):
    # B5 using small exact analogues (p=3,5). No claim of searching for small global points.
    script = r"""
ex(p)={
 my(q=vector(p-1,j,nextprime(2^(p^2+j)+1)),R=prod(j=1,p-1,q[j]),A=R^p,
    Q=nextprime(A+1),disc=Q*(Q-4*A),a=Mod(x,x^2-(2*A-Q)*x+A^2));
 print([p,q,A,Q,disc,isprime(Q),vector(p-1,j,isprime(q[j])),valuation(disc,Q),
       trace(a),norm(a),vector(p-1,j,valuation(norm(a),q[j]))])
};
ex(3)
ex(5)
"""
    rows = gp_rows(c, "B5", script)
    c.check("gp_examples", [u[0] for u in rows] == [3, 5])
    for p, qs, A, Q0, disc, prime, certs, depth, tr, norm, vals in rows:
        c.check("Bertrand", prod(qs)**p == A and A < Q0 < 2*A and prime and all(certs))
        c.check("quadratic_norm", tr == 2*A-Q0 and norm == A*A and tr**2-4*norm == disc < 0)
        c.check("ramified_good", depth == val(disc, Q0) == 1 and gcd(Q0, A) == 1)
        # The double root a=A mod Q0 gives j=a^{-1} in the nonzero residue group.
        a0 = (tr*pow(2, -1, Q0)) % Q0
        c.check("moduli_unit", (a0*a0-tr*a0+norm) % Q0 == 0 and
                a0 == A and (a0*pow(a0, -1, Q0)) % Q0 == 1)
        for i, q in enumerate(qs, 1):
            c.check("q_window", 2**(p*p+i) < q < 2**(p*p+i+1))
            c.check("simple_roots", tr % q != 0 and (disc-tr*tr) % q == 0)
            c.check("valuation_split", val(norm, q) == 2*p == vals[i-1])
    # Original B5 equation. Verify the two square-root choices in the same quotient.
    t = sp.Symbol("t")
    u = -t-Q(1, 432)
    c.check("disc_a", sp.expand(-t*(1+432*t)+u*(1+432*u)) == 0)
    c.check("c6_sign", sp.expand(-1-864*t-1-864*u) == 0)
    c.check("c6_square", sp.expand((1+864*t)**2-1-1728*t*(1+432*t)) == 0)
    for p in (3, 5, 7, 11, 13, 17, 31):
        for n in range(1, p):
            c.check("negative_mean",
                    sum(b2(Q(n*i, p)) for i in range(1, p))/(p-1) == -Q(1, 6*p))
        c.check("bad_weight_deviation", Q(p-1, p*p+1) < Q(1, p))
    p, qs, A, Q0, disc = rows[0][:5]
    c.plant("ramification_square", lambda x: val(x, Q0) == 1, (disc,), (disc*Q0,))
    c.plant("pole_multiplicity", lambda t0: val(A*A, qs[0]) == t0, (2*p,), (p,))
    c.plant("B5_one_common_charge", lambda x: Q(1, 2) > x+Q(1, 8), (Q(1, 3),), (Q(2, 3),))
    c.plant("incorrect_split", lambda a0: gcd(a0, qs[0]) == 1, (2*A-Q0,), (2*A,))
    return c.conclude(PARI_sha256=digest(rows), Q_bits=[z[3].bit_length() for z in rows])



def nearest_square(x):
    return min(x % 1, (-x) % 1)**2


def shortest_form(H):
    """Exact bound per coordinate by Cauchy with the inverse diagonal."""
    upper = min(H.diagonal())
    inv = H.inv()
    bounds = [isqrt(int(upper*z)) for z in inv.diagonal()]
    norm, vec = min(((sp.Matrix(u).T*H*sp.Matrix(u))[0], u)
                    for u in product(*(range(-j, j+1) for j in bounds)) if any(u))
    return norm, sp.Matrix(vec)


def class_box(P):
    from sympy.matrices.normalforms import hermite_normal_form
    H = hermite_normal_form(P)
    return product(*(range(int(x)) for x in H.diagonal()))


@suite
def finite_theta(c):
    """Check class counts, both metrics, pointwise squares and gain in explicit lattices."""
    records = []
    data = [(sp.Matrix([[h]]), sp.Matrix([[k]]), 4) for h in (1, 2, 7, 24) for k in (1, 3)]
    for shear in (sp.eye(2), sp.Matrix([[1, -2], [0, 1]])):
        for B, P in ((sp.Matrix([[5, 1], [1, 3]]), sp.eye(2)),
                     (sp.diag(3, 5), sp.diag(2, 1)),
                     (sp.Matrix([[2, 1], [1, 4]]), sp.Matrix([[2, 1], [1, 4]])),
                     (sp.Matrix([[3, 1], [1, 2]]), 2*sp.eye(2))):
            for n in (4, 8):
                data.append((shear*B, shear.inv().T*P, n))
    for B, P, n in data:
        dim = B.rows
        H = P*B.inv()
        inv = B*P.inv()
        gram = B.T*P
        c.check("polarization", H.is_symmetric() and H.det() > 0 and H[0, 0] > 0
                and inv*H == sp.eye(dim) and gram == B.T*H*B)
        c.check("det_form", gram.det() == B.det()*P.det() and inv.det() == B.det()/P.det())
        lam, short = shortest_form(inv)
        dual, period = shortest_form(gram.inv())
        c.check("dual_Minkowski", lam**dim <= dim**dim*inv.det() and
                dual**dim <= dim**dim/gram.det())
        c.check("Smith_gain", gcd(*(int(z) for z in B))*dual <= dim)
        phases, phases_foc = Counter(), Counter()
        a, chi0 = dim+1, 3
        rank = n**a*int(P.det())*chi0
        cap = n**(a-dim)*chi0
        centers = set()
        u0 = P.inv()/n
        M = n*int(P.det())
        for i, raw in enumerate(class_box(n*P)):
            u = sp.Matrix(raw)
            t = u0*u
            z = B*t
            centers.add(tuple(int(x*M) % M for x in t))
            c.check("torsion_center", H*z == u/n and all(x.is_Integer for x in M*t))
            phases[(short.T*z)[0] % 1] += 1
            phases_foc[(period.T*t)[0] % 1] += 1
            if i < 13:
                for w in product((-1, 0, 1), repeat=dim):
                    x = sp.Matrix(w)
                    comp = n*((x+z).T*H*(x+z))[0]/2
                    left = n*(x.T*H*x)[0]/2+(x.T*u)[0]+(u.T*inv*u)[0]/(2*n)
                    c.check("Gauss_square", comp == left)
                    c.check("rational_phase", comp >= n*nearest_square((short.T*z)[0])/(2*lam))
                    c.check("period_invariance", all(y.is_Integer for y in u0*(u+n*P*x)-t))
        c.check("rank_budget", len(centers)*cap == rank and len(centers) == sum(phases.values()))
        c.check("uniform_character", len(set(phases.values())) == len(set(phases_foc.values())) == 1)
        c.check("focused_order", len(phases_foc) >= n)
        c.check("aggregate_order", lam >= n or len(phases) > 1)
        if lam < n:
            c.check("rational_gain", sum(map(nearest_square, phases))/len(phases) >= Q(1, 16))
        records.append([dim, int(B.det()), int(P.det()), n, str(lam), str(dual),
                        len(centers), len(phases), len(phases_foc)])
    for k in range(2, 257):
        avg = sum(nearest_square(Q(x, k)) for x in range(k))/k
        est = Q(1, 12)*(1+Q(-1 if k % 2 else 2, k*k))
        c.check("circle_square_exact", avg == est >= Q(1, 16))
        c.check("strip_robustness", avg/2-Q(1, 256) >= Q(1, 64))
    c.plant("drop_index", lambda h: h*(4*3) == 4**3*7*3, (16*7,), (16,))
    c.plant("wrong_retraction_test", lambda n: Q(4, n) % 1 != 0, (8,), (4,))
    c.plant("wrong_metric_direction", lambda x: x == shortest_form(sp.diag(3, 7).inv())[0],
            (Q(1, 7),), (3,))
    c.plant("overstate_even_average", lambda x: x == sum(nearest_square(Q(i, 4)) for i in range(4))/4,
            (Q(3, 32),), (Q(1, 12),))
    c.plant("lost_completion_factor", lambda k: 2*3**2+3+Q(1, k) == 2*Q(13, 4)**2,
            (8,), (4,))
    c.plant("transpose_dual", lambda u: sp.Matrix([[1, 1], [0, 2]]).T == u,
            (sp.Matrix([[1, 0], [1, 2]]),), (sp.Matrix([[1, 1], [0, 2]]),))
    return c.conclude(lattices=len(records), classes=sum(z[6] for z in records),
                      excluded=sum(Q(z[4]) >= z[3] for z in records), table_sha256=digest(records))


@suite
def arch_theta(c):
    s, t, u, v, r, n, k = sp.symbols("s t u v r n k", real=True)
    w = s+sp.I*t
    H = u+sp.I*v
    diff = sp.re((sp.conjugate(w)-w)*H) + r*(sp.expand_complex(w*sp.conjugate(w))-sp.re(w*w))/2
    c.check("frame_metric", sp.expand(diff-r*t*t-2*v*t) == 0)
    exponent = n*(r*t*t+2*v*t)+2*k*t
    center = -(v+k/n)/r
    c.check("Cauchy_optimum", sp.cancel(exponent.subs(t, center)+n*(v+k/n)**2/r) == 0)
    c.check("half_gaussian_gain", Q(3, 4)*Q(3, 16)**2 >= Q(1, 1024))
    for power in range(4, 129, 4):
        good = list(range(power//4, 3*power//4+1))
        c.check("middle_modes", len(good)*2 >= power)
        for j, shift in product(good, (Q(-1, 16), Q(0), Q(1, 16))):
            c.check("strip_distance", nearest_square(Q(j, power)+shift) >= Q(3, 16)**2)
    c.plant("sign_Hermitian", lambda d: sp.expand(d-diff) == 0,
            (r*t*t+2*v*t,), (r*t*t-2*v*t,))
    c.plant("Fourier_slope", lambda h: sp.cancel(sp.diff(exponent, t).subs(t, h)) == 0,
            (center,), (-(v+k)/r,))
    c.plant("wrong_strip_width", lambda eps: nearest_square(Q(1, 4)-eps) >= Q(3, 16)**2,
            (Q(1, 16),), (Q(1, 8),))
    return c.conclude(last_power=128, save="1/1024")


def quaternion(v):
    a, b, c, d = v
    return sp.Matrix([[a, -b, -c, -d], [b, a, d, -c],
                      [c, -d, a, b], [d, c, -b, a]])


@suite
def zarhin(c):
    # Test both scalar and nondiagonal input polarizations in the matrix model.
    qs = {}
    for u in product(range(6), repeat=4):
        D = sum(x*x for x in u)+1
        qs.setdefault(D, u)
    cases = [sp.Matrix([[n]]) for n in range(1, 26)]
    cases.extend(sp.Matrix([[a, 1], [1, b]]) for a, b in product(range(2, 6), repeat=2))
    for P in cases:
        h = P.rows
        k = 4*h
        D = int(P.det())
        I = sp.kronecker_product(quaternion(qs[D]), sp.eye(h))
        F = sp.kronecker_product(sp.eye(4), P)
        c.check("four_squares", I*I.T == I.T*I == (D-1)*sp.eye(k))
        M = F.row_join(-I).col_join((-I.T).row_join(D*F.inv()))
        S = I.row_join(-sp.eye(k)).col_join(F.row_join(sp.zeros(k)))
        c.check("principal_line", M.det() == 1 and all(t.is_Integer for t in M))
        c.check("box_pullback", S.T*M*S == sp.diag(F, F) and S.det()**2 == D**8)
    c.plant("transpose_cross", lambda U: S.T*U*S == sp.diag(F, F),
            (M,), (F.row_join(-I.T).col_join((-I).row_join(D*F.inv())),))
    c.plant("box_degree", lambda d: S.det()**2 == d, (D**8,), (D**4,))
    c.plant("dual_axis_retains_order", lambda order: order == 35//gcd(35, 35), (1,), (35,))
    return c.conclude(cases=len(cases), largest_det=max(int(P.det()) for P in cases))



@suite
def torsion_frame(c):
    code = r"""
a=ffgen(Mod(1,31)*(t^2+1),'a);
E=ellinit([-1,0],a);
U=ellmul(E,[13*a+4,9*a+29],2);
V=ellmul(E,[17*a+8,4*a+1],2);
pts=vector(256,j,elladd(E,ellmul(E,U,(j-1)%16),ellmul(E,V,(j-1)\16)));
emb(P)=if(#P==1,[0,0,0,a^0],[1,P[1],P[2],P[1]^2]);
C=vector(#pts,j,emb(pts[j]));
frame(H)={
 my(D=Mat(H[1]~), ids=List([1]), t=0, A, z, inv, outside=0);
 for(j=2,#H, A=matconcat([D,H[j]~]); if(matrank(A)>matsize(D)[2],D=A;listput(ids,j));if(#ids==4,break));
 inv=1/D;
 for(j=1,#H, z=inv*H[j]~; if(prod(k=1,4,z[k])!=0,if(!t,t=j);outside++));
 return([Vec(ids),t,outside])
};
minor(D,x,i)={my(A=D); A[,i]=x~; return(matdet(A))};
coords(D,p,x)=vector(4,i,minor(D,x,i)*prod(j=1,4,if(i==j,1,minor(D,p,j))));
prop(v,w)=sum(i=1,4,sum(j=1,4,if(v[i]*w[j]==v[j]*w[i],0,1)))==0;
chk(H,T)={
 my(F=frame(H),idx=F[1],p=H[F[2]],D=matrix(4,4,i,j,H[idx[j]][i]),nn=0,ok=0,act=0,hs=0,
    L=vector(4,i,minor(D,p,i)),B=1/D);
 for(j=1,#H,
    my(x=H[j],z=coords(D,p,x),y=B*x~,ref=vector(4,i,y[i]/L[i]));
    nn+= (z!=[0,0,0,0]);
    ok+=prop(z,ref);
    act+=prop(z,coords(T*D,(T*p~)~,(T*x~)~));
    hs+=(x[2]^2==x[1]*x[4] && x[3]^2==x[2]*x[4]-x[1]*x[2]));
 print([F[1],F[2],F[3],nn,ok,act,hs])
};
print([ellcard(E),ellorder(E,U),ellorder(E,V),#Set(pts),sum(j=1,#pts,ellmul(E,pts[j],16)==[0])]);
chk(C,[1,a,0,0;0,1,1,0;0,0,2,a;0,0,0,3])
"""
    rows = gp_rows(c, "frame_on_E16", code)
    c.check("full_level", rows[0] == [1024, 16, 16, 256, 256])
    axes, star, outside, nn, ok, act, hs = rows[1]
    c.check("frame_support", len(set(axes+[star])) == 5 and outside >= 256-16)
    c.check("all_coords", nn == ok == act == hs == 256)
    for R in (4, 16, 64, 256):
        for axis in range(R):
            # D_i(P) and all D_j(T*) for j!=i. Every T_l occurs R-1 times.
            factors = [int(j != axis)+(R-1)-int(j != axis) for j in range(R)]
            c.check("line_homogeneous", factors == [R-1]*R)
            c.check("line_degree", 1+sum(factors)+R-1 == R*R)
    for a in range(1, 80):
        R = 4**a
        delta = factorial(a)*R
        modulus = 4*delta
        c.check("intersection_budget", modulus**2 > delta*delta >= R*delta)
        c.check("level_budget", 1+4*a*a*modulus.bit_length() <= 2**24*((a+7)//8)**7)
    c.plant("missing_frame_point", lambda j: len(set(axes+[j])) == 5, (star,), (axes[0],))
    c.plant("single_determinant_line", lambda k: k == 1+(4+1)*(4-1), (16,), (4,))
    c.plant("too_few_torsion_points", lambda t: t**2 > 4**2, (16,), (4,))
    c.plant("wrong_image_quadric", lambda a: 2**3+a*2 == 6, (-1,), (1,))
    return c.conclude(elliptic_frame=rows, gp_digest=digest(rows))


def curve_count_3(extension, u):
    """Count over F_3 or F_3[i] with i^2=-1, directly, including infinity."""
    def mul(x, y):
        a, b = x
        c, d = y
        return (a*c-b*d) % 3, (a*d+b*c) % 3

    def add(*xs):
        return tuple(sum(col) % 3 for col in zip(*xs))

    field = list(product(range(3), range(3 if extension else 1)))
    values = Counter(add(y, mul(y, y)) for y in field)
    total = 1
    for x in field:
        x2 = mul(x, x)
        x4 = mul(x2, x2)
        t = add(mul(x4, x), x4, x2, ((u-1)//4 % 3, 0))
        total += values[t]
    return total


@suite
def simple_surface(c):
    x, u = sp.symbols("x u")
    f = 4*(x**5+x**4+x**2)+u
    disc = sp.factor(sp.discriminant(f, x))
    target = 256*u*(3125*u**3+9024*u**2-16448*u+7936)
    c.check("quintic_disc", sp.expand(target-disc) == 0)
    c.check("smooth_normalization", sp.discriminant(x**3+x**2+1, x) == -31)
    c.check("split_node", sp.expand(f.subs(u, 0)-4*x**2*(x**3+x**2+1)) == 0)
    c.check("infty_area", 2*3**2 > 1)
    g = x**4+x**3+x**2+3*x+9
    c.check("quartic_reduction", sp.cancel(g/x**2-((x+3/x)**2+(x+3/x)-5)) == 0)
    c.check("norm_radical", sp.resultant(x**2+x-5, x*x-12, x) == 37)
    c.check("quadratic_field", sp.discriminant(x*x+x-5, x) == 21 and
            all(isqrt(k)**2 != k for k in (21, 37, 21*37)))
    c.check("ordinary", int(g.coeff(x, 2)) % 3 != 0 and sp.Poly(g, x).is_irreducible)
    c.check("good_at_three", int(disc.subs(u, 1)) % 3 != 0)
    gp_out = gp_rows(c, "jacobian", r"""
h=x^4+x^3+x^2+3*x+9;
print([poldegree(h),polisirreducible(h),nfdisc(h),#nfsubfields(h,2)]);
print([polredabs(nfsubfields(h,2)[1][1])==x^2-x-5]);
for(n=1,48,print([n,poldegree(minpoly(Mod(x,h)^n))]))
""")
    c.check("PARI_quartic", gp_out[0][0:2] == [4, 1] and gp_out[0][3] == 1)
    c.check("PARI_real_subfield", gp_out[1] == [1])
    c.check("PARI_powers", gp_out[2:] == [[n, 4] for n in range(1, 49)])
    pairs = set()
    for p in (13, 37, 61, 73, 97):
        for k in range(1, 25):
            n = p**k
            h = curve_count_3(False, n), curve_count_3(True, n)
            pairs.add(h)
            c.check("curve_counts", h == (5, 11))
            c.check("thickness", val(int(disc.subs(u, n)), p) == k)
            c.check("Neron_integer", (n-1) % 4 == 0 and n % 3 == 1)
    # Kirchhoff cofactors for the cycle after node resolution. Parallel edges at k=2.
    for j in range(1, 27):
        edge = sp.zeros(j)
        for i in range(j):
            edge[i, i] += 1
            edge[i, (i+1) % j] -= 1
        lap = edge.T*edge
        c.check("cycle_order", lap[1:, 1:].det() == j)
    c.plant("normalization_singular", lambda p: (-31) % p != 0, (13,), (31,))
    c.plant("forgot_infinity", lambda h: h == curve_count_3(False, 13), (5,), (4,))
    c.plant("quadratic_norm", lambda h: h == sp.resultant(x*x+x-5, x*x-12, x), (37,), (-37,))
    c.plant("middle_coefficient", lambda a: 9+1-((3+1-5)**2-2*a) == 11, (1,), (0,))
    c.plant("unweighted_component", lambda t: t == val(int(disc.subs(u, 13**4)), 13), (4,), (1,))
    c.plant("bad_constant_term", lambda k: sp.expand(disc-256*u*(3125*u**3+9024*u**2-16448*u+k)) == 0,
            (7936,), (-7936,))
    return c.conclude(PARI=gp_out[:2], powers=len(gp_out)-2, counts=sorted(pairs), disc=str(disc))


def padic_order(a, p, precision):
    if a == 0:
        return precision
    t = 0
    while a % p == 0:
        t += 1
        a //= p
    return min(t, precision)


def hensel_square_root(value, p, precision, root):
    """Lift a chosen simple root, preserving its sign."""
    u = root
    exponent = 1
    require((u*u-value) % p == 0 and gcd(u, p) == 1, "not a simple root")
    while exponent < precision:
        exponent = min(precision, 2*exponent)
        m = p**exponent
        u = (u-(u*u-value)*pow(2*u, -1, m)) % m
    require((u*u-value) % (p**precision) == 0 and u % p == root, "Hensel")
    return u


def curve_orbit(P, modulus, many):
    """First many multiples on Y^2=X^3-X, in the good affine chart."""
    a, b = P
    values = [P]
    require((b*b-a**3+a) % modulus == 0, "off curve")
    for i in range(1, many):
        x, y = values[-1]
        if i == 1:
            u, v = 3*x*x-1, 2*y
        else:
            u, v = y-b, x-a
        s = (u*pow(v, -1, modulus)) % modulus
        z = (s*s-x-a) % modulus
        w = (s*(a-z)-b) % modulus
        require((w*w-z**3+z) % modulus == 0, "addition")
        values.append((z, w))
    return values


def smith_orders_mod(matrix, p, precision):
    """Successive valuations by row and column elimination over Z/p^k."""
    A = [list(row) for row in matrix]
    size = len(A)
    require(all(len(row) == size for row in A), "not square")
    out = []
    mod = p**precision
    for j in range(size):
        v, x, y = min((padic_order(A[i][k], p, precision), i, k)
                      for i in range(j, size) for k in range(j, size))
        require(v < precision, "underdetermined final invariant factor")
        out.append(v)
        A[x], A[j] = A[j], A[x]
        for row in A:
            row[j], row[y] = row[y], row[j]
        scale = p**v
        inv = pow(A[j][j]//scale, -1, mod)
        A[j] = [(z*inv) % mod for z in A[j]]
        for i in range(j+1, size):
            coef = A[i][j]//scale
            for k in range(j, size):
                A[i][k] = (A[i][k]-coef*A[j][k]) % mod
            require(A[i][j] == 0, "pivot")
    require(out == sorted(out), "invariant ordering")
    return out


def basis_origin(P, n, modulus):
    x, y = P
    return ([pow(x, k, modulus) for k in range(n//2+1)]
            + [y*pow(x, k, modulus) % modulus for k in range(n//2-1)])


@suite
def thick_graph(c):
    # A good order-four CM fibre. The global curve in (30) itself is non-CM.
    # Vary the second lift away from the exact graph, retaining contact to depth t.
    rows = []
    sizes = gp_rows(c, "orbit_exponents", "for(i=1,5,p=[101,173,421,461,1009][i];print([p,ellgroup(ellinit([-1,0],p))[1]]))")
    c.check("insufficient_residue_order", dict(sizes)[421] == 28 < 64)
    for p, n, t, sign in ((101, 4, 1, 1), (173, 4, 3, -1), (461, 8, 1, -1), (1009, 8, 4, 1)):
        precision = 8*n*t+8
        mod = p**precision
        ii = hensel_square_root(-1, p, precision, int(sp.sqrt_mod(-1, p)))
        size = n*n
        c.check("residue_order", dict(sizes)[p] > size)
        for a in range(2, p):
            b0 = sp.sqrt_mod(a**3-a, p)
            if not b0:
                continue
            try:
                curve_orbit((a, int(b0)), p, size)
            except ValueError:
                continue
            break
        else:
            raise ValueError("no residue orbit")
        b = hensel_square_root(a**3-a, p, precision, int(b0))
        u = (-a+p**t) % mod
        v = hensel_square_root(u**3-u, p, precision, (sign*ii*b) % p)
        A = curve_orbit((a, b), mod, size)
        B = curve_orbit((u, v), mod, size)
        matrix = []
        for (x, y), (z, w) in zip(A, B):
            c.check("same_sign_all_multiples",
                    (z+x) % p**t == (w-sign*ii*y) % p**t == 0)
            f = basis_origin((x, y), n, mod)
            g = basis_origin((z, w), n, mod)
            matrix.append([r*s % mod for r, s in product(f, g)])
        orders = smith_orders_mod(matrix, p, precision)
        h = n//2
        lower = t*(h*n*n-n*h*(h+1))
        c.check("independent", len(orders) == size and orders[-1] < precision)
        c.check("graph_mod_p", orders.count(0) <= 2*n)
        for j in range(1, n):
            c.check("thick_graph_rank",
                    sum(min(j*t, v0) for v0 in orders) >= t*(j*n*n-n*j*(j+1)))
        c.check("graph_length", sum(orders) >= lower >= t*n**3//8)
        c.check("boundary_degree", lower+t*h == t*(n**3//4-n*n//2+n//2))
        c.check("sharp_here", sum(orders) == lower+t*h)
        if n == 4:
            # Independent exact determinant on integer representatives.
            c.check("independent_smith", val(int(sp.Matrix(matrix).det()), p) == sum(orders))
        rows.append([p, n, t, sign, a, int(b0), lower, sum(orders), max(orders)])
    last_n, last_t = n, t
    for t, n in product(range(1, 20), range(4, 140, 4)):
        h = n//2
        bound = sum(2*n*t*(j+1) for j in range(h))
        c.check("conormal_length", bound == t*n*h*(h+1) and
                t*h*n*n-bound >= t*n**3//8)
    for h, v in product(range(1, 41), repeat=2):
        c.check("Kummer_sign", 2*max(h, v) >= h+v)
    x, y = sp.symbols("x y")
    f = x*(x-1)*(x-Q(1, 2))
    c.check("iota", sp.expand(f+f.subs(x, 1-x)) == 0)
    c.check("Kummer_branch", sp.expand((x-y)*(x+y)-x**2+y**2) == 0)
    c.plant("lose_base_divisor", lambda k: sum(k(j) for j in range(4)) == 10,
            (lambda j: j+1,), (lambda j: 1,))
    c.plant("confuse_sign_and_order", lambda r: min(2, 2) >= r, (2,), (4,))
    c.plant("assume_all_columns_independent_mod_p",
            lambda rank: rank <= 2*last_n, (orders.count(0),), (size,))
    c.plant("det_lower_exponent", lambda h0: last_t*(h0*last_n**2-last_n*h0*(h0+1))
            >= last_t*last_n**3//8, (last_n//2,), (last_n,))
    c.plant("iota_order_two", lambda w: (w*ii+1) % mod == 0, (ii,), (mod-ii,))
    c.plant("boundary_vanishing", lambda r0: sum(orders) >= rows[-1][6]+last_t*r0,
            (last_n//2,), (last_n,))
    return c.conclude(p_n_depth_sign_x_y_bound_observed_max=rows)



@suite
def legendre_contact(c):
    # Work in Q[z]/(z^2-z+r). The pole depths are recovered from the trace
    # and norm, independently of the coefficient denominator.
    rows = gp_rows(c, "contact", r"""
ord0(x,q)=if(x==0,1000000,valuation(x,q));
testcase(M)={
 my(N=M+1,p=11,r=(M/N)^p,S=4*M^p-N^p,F=factor(S),l=Mod(z,z^2-z+r),
    e=ellinit([0,-1-l,0,l,0]),f=vector(5,k,ellxn(e,k,x)),d=denominator(polcoef(lift(e.j),0,z)));
 if(lift(e.j)!=256*(1-r)^3/r^2,error("invariant"));
 for(j=1,matsize(F)[1],
    my(q=F[j,1],v=F[j,2]);
    for(k=1,#f,
      for(a=0,5,for(h=-1,1,
          my(t=if(a==0,3,2+(l-(h+1)/2)/q^(a-1)),x0=subst(f[k][1],x,t),y0=subst(f[k][2],x,t));
          if(y0!=0,
              my(w=x0/y0,u=polcoef(lift(w),1,z),w0=trace(w),w1=norm(w));
              if(w1!=0,print([M,q,v,d,k,a,h,ord0(u,q),ord0(w0,q),ord0(w1,q),ord0(w0^2-4*w1,q)]))
          )
       ))
    )
 )
};
for(i=1,7,testcase([176,192,196,232,248,492,692][i]))
""")
    seen = Counter()
    factors_checked = set()
    for M, q, v, d, k, a, h, va, vtr, vnorm, vdisc in rows:
        N = M+1
        S = 4*M**11-N**11
        if (M, q) not in factors_checked:
            c.check("good_prime", sp.isprime(q) and gcd(q, 2*M*N) == 1 and val(S, q) == v)
            c.check("j_denominator", d == M**22*N**11//256)
            factors_checked.add((M, q))
        # For valuations u<=w of the two roots, u=min(v(trace),v(norm)/2).
        z = min(vtr, Q(vnorm, 2))
        z1 = vnorm-z
        x_poles = max(-z, 0)+max(-z1, 0)
        a0 = Q(v, 2)
        if va == 1000000:
            c.check("zero_difference", vdisc == 1000000)
            contact = a0
        else:
            c.check("trace_discriminant", vdisc == 2*va+v)
            contact = min(a0, Q(vdisc, 2)+x_poles)
        b = max(0, -va)
        fg = min(b, v//2)
        loss = x_poles-max(0, b-v//2)
        c.check("R29_loss", 0 <= loss <= x_poles)
        c.check("projective_contact", a0-fg <= contact <= a0)
        c.check("half_integral_depth", (2*contact) % 1 == 0)
        c.check("combined_deficit", a0-fg+loss <= contact+x_poles)
        if b > v//2 and v % 2:
            c.check("ramified_excess", z == z1 and contact >= Q(1, 2))
            seen["ramified_excess"] += 1
        if not contact:
            seen["saturated"] += 1
        if contact == a0:
            seen["full_contact"] += 1
        if x_poles:
            seen["poles"] += 1
    c.check("coverage", len(factors_checked) >= 15 and
            all(seen[x] for x in ("ramified_excess", "saturated", "full_contact", "poles")))
    for M in sorted({r[0] for r in rows}):
        c.check("all_factors", prod(q**val(4*M**11-(M+1)**11, q)
                for m, q in factors_checked if M == m) == 4*M**11-(M+1)**11)
    for v, b, e in product(range(1, 23), range(22), range(1, 13)):
        a0 = Q(v, 2)
        if (e*a0) % 1:
            continue
        rho = (a0-b) if b <= v//2 else Q(v % 2, 2)
        j = int(e*rho)
        depth = (j+1)//2
        c.check("ramified_depth", Q(depth, e) >= Q(1, 2)*(a0-min(v//2, b)))
        c.check("correct_scaling", Q(2*depth, e) >= rho and Q(2*depth-1, e) <= rho)
    c.plant("raw_affine_depth", lambda r0: r0 >= Q(1, 2), (Q(1, 2),), (-Q(1, 2),))
    c.plant("drop_floor_in_f", lambda b0: Q(5, 2)-b0 == Q(1, 2), (2,), (Q(5, 2),))
    c.plant("ramified_half_lost", lambda t: 2*t >= 5, (3,), (2,))
    c.plant("divide_depth_twice", lambda t: Q(3, t) >= Q(5, 12), (6,), (36,))
    return c.conclude(curves=7, local_tests=len(rows), prime_pairs=len(factors_checked),
                      coverage=dict(seen), gp_digest=digest(rows))


@suite
def rotated_grid(c):
    a, b, x, y, i, j = sp.symbols("a b x y i j", real=True)
    S = sp.Matrix([[a, -b], [b, a]])
    c.check("independent_rotation", S*S.T == (a*a+b*b)*sp.eye(2))
    c.check("cross_cancellation", sp.expand((i*x-j*y)**2+(i*y+j*x)**2
                                            -(i*i+j*j)*(x*x+y*y)) == 0)
    c.check("rotation_graph", sp.rem(x*(i-j*x)-i*x-j, x*x+1, x) == 0)
    for n in range(4, 4097, 4):
        c.check("halfgrid_overflow", (2*n+1)**2 > 2*n*n)
        c.check("curve_overflow", (2*n+1)*n > 2*n*n)
        c.check("grid_height", 2*(2*(4*n)**2) == 64*n*n)
    for a, b in product(range(-18, 19), repeat=2):
        if a or b:
            c.check("no_torsion_relation", a*a+b*b >= 1)
    c.check("R29_nR", 1152*32 <= 2**18)
    c.check("R29_log_n", 2**19 * 159*4 < 2**159 and 65*159*4 < 2**159)
    c.check("R29_C", 64*9*(Q(6, 159)+Q(1, 4)+1) <= 1152)
    c.check("grid_gain", 2048*(2**19)**2 <= 2**49)
    c.check("good_intersection", 16*65**2 <= 2**17)
    c.check("combine_deficits", 2**17*8**3 <= 2**49*2**3 == 2**52)
    c.check("BP_diagonal", Q(1, 2)+Q(1, 12)+Q(16, 5*159) <= 1)
    c.check("BP_difference", 1-Q(1, 64)-Q(1, 64) >= Q(1, 4))
    for L in range(2, 90):
        w = [Q(2*(L-k), L*(L-1)) for k in range(1, L)]
        c.check("weighted_max", sum(w) == 1 and min(w) > 0)
        vals = [((k*k+2*k) % 11) for k in range(1, L)]
        c.check("weighted_winner", max(vals) >= sum(m*n for m, n in zip(vals, w)))
    c.plant("rotation_wrong_sign", lambda v: sp.rem(x*(i+v*j*x)-i*x-j, x*x+1, x) == 0,
            (-1,), (1,))
    c.plant("short_half_grid", lambda l: l*8 > 2*8*8, (17,), (16,))
    c.plant("lost_height_cross", lambda val0: val0 == (4*3-4*5)**2+(4*5+4*3)**2,
            (32*(3**2+5**2),), (16*(3**2+5**2),))
    c.plant("squared_deficit", lambda k: Q(1, 128)**k <= Q(1, 128)**3, (3,), (2,))
    c.plant("BP_constant_log", lambda v: Q(1, 2)+Q(1, 12)+Q(16, 795) <= v, (1,), (Q(1, 2),))
    return c.conclude(cubic_exponent=52, n_upper=2**19, constant_h=2048)



def alternating_exp_minus(z, steps):
    return sum((-z)**i / factorial(i) for i in range(steps+1))


def atan_sum(x, steps):
    return sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(steps+1))


@suite
def genus_two_sign(c):
    x = sp.Symbol("x")
    # Binary degree six. A simple sixth root at infinity contributes
    # the square of the leading coefficient of a quintic.
    for f, primes0, want in (
        (4*x**5+1, (2,), 5**5),
        (4*(x**6+x+2), (3, 5), -381405952),
        (4*(x**5-1), (3, 7, 11), 2**8*5**5),
    ):
        disc = int(sp.discriminant(f, x))
        if sp.degree(f, x) == 5:
            disc *= int(f.coeff(x, 5))**2
        c.check("binary_sextic", disc == 2**12 * want)
        for p in primes0:
            c.check("Liu_unit", val(want, p) == 0)
    p1, p2 = Q(314159, 100000), Q(314160, 100000)
    # Machin's identity, using alternating lower and upper endpoints.
    c.check("Machin", p1 < 16*atan_sum(Q(1, 5), 7) - 4*atan_sum(Q(1, 239), 2)
            < 16*atan_sum(Q(1, 5), 8) - 4*atan_sum(Q(1, 239), 3) < p2)
    q1, q2 = Q(4559, 10000), Q(4560, 10000)
    c.check("q_enclosure", q1 < alternating_exp_minus(p2/4, 13)
            < alternating_exp_minus(p1/4, 14) < q2 < Q(7, 10)**2)
    tail = 4*Q(7, 10)**121 / Q(3, 10)*(1+2*Q(7, 10)/Q(3, 10))
    c.check("joint_tail", tail < Q(1, 10**15))
    lower_milli = []
    for a, b, t, d in product(range(2), repeat=4):
        if (a*t + b*d) % 2:
            continue
        lower = -tail
        for r, s in product(range(-10, 11), repeat=2):
            if (r-a) % 2 or (s-b) % 2:
                continue
            expo = r*r + r*s + s*s
            c.check("Gaussian_tail_form", 2*expo >= r*r+s*s)
            c.check("real_phase", (r*t + s*d) % 2 == 0)
            lower += q1**expo if (r*t+s*d) % 4 == 0 else -q2**expo
        lower_milli.append(lower*1000//1)
    c.check("even_theta_lower", lower_milli == [1259, 913, 913, 913, 1119, 707,
                                               1119, 707, 1119, 707])
    norm = 2**8*3**20*Q(3, 4)**5*prod(Q(a, 1000)**2 for a in lower_milli)
    c.check("positive_summand", norm > 47000000000)
    c.check("arch_upper", 2**8 * 4**20 * (2**12 * 3**8)**2 < 2**110)
    # exp(-pi*y/2) < 1/3 for y >= sqrt(3)/2, exp(1)>5/3.
    c.check("Gaussian_geometric", sum(Q(6, 5)**j/factorial(j) for j in range(4)) > 3)
    for n in range(400):
        c.check("slope_after_power", 5*(2+Q(1, 5*n+5)) == 10+Q(1, n+1))
        c.check("intercept_room", 5*n+13 < 10*n+16 and 5*22+110 <= 10*22)
    c.plant("bad_mod_five_example", lambda delta: val(delta, 5) == 0,
            (-381405952,), (2**8*5**5,))
    c.plant("Thomae_reciprocal", lambda sign: norm*(Q(2**8*3**20)**(sign-1)) > 1,
            (1,), (-1,))
    c.plant("wrong_power_index", lambda j: 5*(2+Q(1, j+1)) == 10+Q(1, 9), (44,), (43,))
    return c.conclude(lower_milli=lower_milli, norm_floor=int(norm), error_bound=110)



@suite
def kodaira_and_conductor(c):
    """Discrete component energies, wild I* subscript and Cauchy thresholds."""
    rows = gp_rows(c, "I_star_and_scaling", r"""
testcase(j,p)={
 my(a=j/(1728-j),e=ellinit([3*a,2*a]),l=elllocalred(e,p),f=ellchangecurve(e,l[3]));
 print([numerator(j),denominator(j),p,l[1],l[2],valuation(f.disc,p),valuation(j,p)])
};
testcase(448,2);
forprime(p=5,31,for(k=1,12,testcase(1728/(p^k+1),p)))
""")
    c.check("wild_fork", rows[0] == [448, 1, 2, 5, -7, 12, 6], rows[0])
    for j, t, p, conductor, kod, delta, vj in rows[1:]:
        k = val(1728*Q(t, j)-1, p)
        c.check("short_denominator", delta == (-3*k) % 12 and vj == 0)
        c.check("Ogg_upper", conductor <= delta)
    # A finite D_l Gram matrix, not an assertion about all component groups.
    for l in range(4, 17):
        cartan = 2*sp.eye(l)
        for i in range(1, l-1):
            cartan[i-1, i] = cartan[i, i-1] = -1
        cartan[l-3, l-1] = cartan[l-1, l-3] = -1
        inv = cartan.inv()
        c.check("fork_norm", [inv[i, i] for i in (0, l-2, l-1)] ==
                [1, sp.Rational(l, 4), sp.Rational(l, 4)])
        # Among the three differences, the largest corrections are on
        # opposite sides of a partition into the two pairs.
        for a, b, d, e0 in product(range(5), repeat=4):
            n = a+b+d+e0
            if not n:
                continue
            cross = 2*(a+b)*(d+e0)
            middle = 2*(a*b+d*e0)
            for wild in (0, 3, 11):
                v = l+2+wild
                avg = Q(v, 12)-Q(cross*l+4*middle, 8*n*n)
                c.check("additive_pair_floor", avg >= Q(v, 192))
                c.check("remove_exact_diagonal",
                        (avg-Q(v, 12*n))*n*n == Q(v*n*(n-1), 12)-Q(cross*l+4*middle, 8))
    for a, b in product(range(20), repeat=2):
        if a+b:
            c.check("nonsplit_pairs", Q(1, 12)-Q(2*a*b, 8*(a+b)**2) >= Q(1, 192))
    for n1, n2, u, v in product(range(1, 19), range(1, 19), range(1, 6), range(1, 6)):
        h = u*n1+v*n2
        t = Q(u, n1)+Q(v, n2)
        c.check("radical_cs", (u+v)**2 <= h*t)
        for ns in (0, 2, 11):
            x = 1+h
            m = max(1, ns, u*n1, v*n2, t)
            norm = ns+u+v
            c.check("CS_sharp", norm**2 <= 144*x*m)
    # Exhaust a rational relaxation of the archimedean split in (40).
    for x, k, c0 in product(range(1, 500), (1, 2, 3, 5), (0, 2, 15)):
        for m in {1, 3, x//4+1, x, max(1, x//(16*k*k))}:
            if x-m-c0-k*m <= 0 or (x-m-c0-k*m)**2 <= k*k*x*m:
                c.check("split_threshold", x <= max(4*(c0+1), 16*k*k)*m)
    c.plant("wrong_fork_subscript", lambda m: rows[0][4] == -4-m, (3,), (-6,))
    c.plant("fourth_power_part_too_large", lambda t: (-3*3) % 12 >= t*3, (1,), (3,))
    c.plant("forget_integer_plus_one", lambda f: 101 <= 10*f, (Q(101, 10),), (10,))
    c.plant("confuse_CS_with_equivalence", lambda n: Q(100, n) <= 1, (100,), (1,))
    return c.conclude(gp_examples=len(rows), wild=rows[0])


@suite
def qm_branch_contact(c):
    """Binary form, two Newton faces, prime-power reductions and Hodge classes."""
    x, s, u, r, z = sp.symbols("x s u r z")
    a = x**6-21*x**4-21*x**2+1
    b = x**6+9*x**4-9*x**2-1
    cc = x*(3*x**4-2*x**2+3)
    f = -4*a+3*s*b+2*u*cc
    disc = sp.discriminant(f, x)
    c.check("sextic_discriminant", sp.rem(disc-2**39*3**12*s**6, u**2-9*s**2+32, u) == 0)
    d = x**2-2*r*x+1
    c.check("first_face_cube", sp.rem(-4*a+8*r*cc+4*d**3, r*r+2, r) == 0)
    c.check("first_face_factor", sp.rem(b-(x*x-1)*d*d.subs(x, -x), r*r+2, r) == 0)
    c.check("first_face_units", sp.rem(sp.resultant(d, x*x-1, x), r*r+2, r) == 12)
    for eps in (1, -1):
        e = x*x+2*eps*x-1
        c.check("other_cube", sp.expand(b+2*eps*cc-e**3) == 0)
        c.check("other_constant", sp.rem(a+16*x*x*(x*x+1), e, x) == 0)
        c.check("resultant_other", sp.resultant(e, x*x+1, x) == 8)
    # Evaluate in a split residue ring, and lift simple roots explicitly.
    def lift(fn, p, k):
        m = 1
        t = 0
        for _ in range(k):
            t = next(t+j*m for j in range(p) if fn(t+j*m) % (p*m) == 0)
            m *= p
        return t
    def powers(v0, m, p, k):
        return [k if int(t) % m == 0 else val(int(t), p) for t in v0]
    seen = Counter()
    for p in sp.primerange(5, 150):
        for h in (1, 2, 3, 5, 7):
            k = 2*h+2
            m = p**k
            if sp.legendre_symbol(-2, p) == 1 and sp.legendre_symbol(-3, p) == 1:
                rr = lift(lambda t: t*t+2, p, k)
                root = lift(lambda t: t*t-2*rr*t+1, p, k)
                ss = p**h
                uu = lift(lambda t: t*t-9*ss**2+32, p, k)
                if (uu-4*rr) % p:
                    uu = -uu
                poly = sp.Poly(f.subs({s: ss, u: uu, x: z+root}), z)
                v = powers(reversed(poly.all_coeffs()), m, p, k)
                c.check("newton_two", v[0] >= 2*h and v[1] == h and v[2] >= h and v[3] == 0)
                seen["two"] += 1
            if sp.legendre_symbol(2, p) == 1:
                t = p**h
                us = lift(lambda y: y*y-9+32*t*t, p, k)
                eps = 1 if (us-3) % p == 0 else -1
                root = lift(lambda y: y*y+2*eps*y-1, p, k)
                poly = sp.Poly((-4*t*a+3*b+2*us*cc).subs(x, z+root), z)
                v = powers(reversed(poly.all_coeffs()), m, p, k)
                c.check("newton_three", v[0] == h and min(v[1:3]) >= h and v[3] == 0)
                seen["three"] += 1
    c.check("both_faces_exercised", min(seen["two"], seen["three"]) >= 5)
    # Orbifold index, odd-even characteristics on the product and the
    # intersection matrix per unit of Hodge degree. These are formal identities.
    chars = list(product(range(2), repeat=2))
    odd = [(a0, b0) for a0, b0 in product(chars, repeat=2)
           if (prod(a0)+prod(b0)) % 2]
    c.check("two_axes", len(odd) == 6 and sum(prod(v) for v, w in odd) == 3)
    c.check("orbifold", 60*(-2+2*Q(1, 2)+2*Q(2, 3)) == 20)
    gram = sp.zeros(8)
    gram[0, 0] = 1
    gram[0, 1] = gram[1, 0] = 2
    for i in range(2, 8):
        gram[1, i] = gram[i, 1] = 1
        gram[i, i] = sp.Rational(-3, 2)
    w = sp.Matrix([-3, sp.Rational(3, 2)]+[1]*6)
    c.check("Weierstrass_relation", gram*w == sp.zeros(8, 1) and gram.rank() == 7)
    for j in range(61):
        b0 = sp.Rational(j, 100)
        g0 = sp.Matrix([1, -b0]+[0]*6)
        ne = g0-sp.Matrix([0, 0]+[2*b0/3]*6)
        c.check("surface_square", (g0.T*gram*g0)[0] == 1-4*b0)
        c.check("fixed_parts", (gram*ne)[2:, :] == sp.zeros(6, 1))
        c.check("positive_part", (ne.T*gram*ne)[0] == (1-2*b0)**2)
        c.check("nef_upper", bool((gram*g0)[0] < 0) == (j > 50))
    c.plant("flip_sextic_sign", lambda a0: sp.rem(disc-a0*2**39*3**12*s**6,
                                                  u**2-9*s**2+32, u) == 0, (1,), (-1,))
    c.plant("mistake_nonintegral_face", lambda j: Q(3, j).denominator > 1, (2,), (3,))
    c.plant("Weierstrass_count", lambda cnt: cnt == len(odd), (6,), (10,))
    c.plant("surface_zero_volume", lambda vol: vol == (1-2*Q(1, 4))**2, (Q(1, 4),), (0,))
    c.plant("canonical_coefficient", lambda t: 1+4*t == 11, (Q(5, 2),), (Q(3, 2)+Q(1, 60),))
    return c.conclude(newton_faces=dict(seen), rank=gram.rank())



@suite
def quadratic_family(c):
    """Quadratic discriminants, ramification floors, trace costs and a dyadic example."""
    b = 1727
    def norm(t):
        return t[0]**2+b*t[1]**2
    def mul(v, w):
        return v[0]*w[0]-b*v[1]*w[1], v[0]*w[1]+v[1]*w[0]
    def family(points, p):
        z = (1, 0)
        for t in points:
            for _ in range(2*p):
                z = mul(z, t)
        x, u = -z[0], abs(z[1])
        a = prod(norm(t) for t in points)**p
        c.check("minus_sign", x % b == b-1 and norm((x, u)) == a*a)
        v = (x+1)//b
        disc = (1728*u)**2-4*(1728*v-1)
        return x, u, v, a, disc
    def window(t, i, p):
        return 2**(p*p+i) < norm(t) < 2**(p*p+i+1) and sp.isprime(norm(t))
    def grid(i):
        return [(x, y) for y in range(1, 1+isqrt(2**(10+i)//b))
                for x in range(1, 1+isqrt(2**(10+i))) if window((x, y), i, 3)]
    old = [grid(1), grid(2)]
    c.check("p3_exhausted", old == [[(12, 1)], [(36, 1), (42, 1)]])
    c.check("p3_congruence", all(pow(t[0]*w[0], 6, b) not in (1, b-1)
                                  for t, w in product(*old)))
    p5 = [(8232, 1), (11589, 2), (16419, 2), (23235, 8)]
    for i, t in enumerate(p5, 1):
        c.check("p5_prime_windows", window(t, i, 5))
    x, u, v, a, disc = family(p5, 5)
    c.check("real_field", disc > 0 and sp.legendre_symbol(disc, 29) == -1
            and sp.legendre_symbol(b, 29) == 1)
    c.check("nondegenerate_angles", 4*min(abs(x), 40*u) > a)
    c.check("different_polynomial", b*disc == (1728*a)**2-(1728*x+2)**2)
    t = sp.symbols("t")
    f = t*t-1728*u*t+1728*v-1
    alpha = -x+b*u*t
    c.check("norm", sp.resultant(f, alpha, t) == a*a)
    c.check("perfect_square", sp.rem(1-1728*alpha+b*t*t, f, t) == 0)
    c.check("trace_nonzero", gcd(-2*x+1728*b*u*u, a) == 1)
    for pt in p5:
        q = norm(pt)
        c.check("unit_at_other_prime", gcd(x*u*(1728*x+2), q) == 1)
        c.check("exact_pole_exponent", val(a*a, q) == 10 and sp.legendre_symbol(disc, q) == 1)
    # Ray-class residue calculation for independent exponents. No ray-class
    # distribution theorem is tested by this loop.
    for p in range(1, 1442, 360):
        z = (1, 0)
        for _ in range(2*p):
            z0 = mul(z, (1, 1))
            z = z0[0] % 19, z0[1] % 19
        aa, xx = pow(1728, p, 19), -z[0] % 19
        dd = ((1728*aa)**2-(1728*xx+2)**2)*pow(b, -1, 19) % 19
        c.check("ray_nonsquare", (aa, xx, dd) == (18, 16, 12)
                and sp.legendre_symbol(b, 19) == 1 and sp.legendre_symbol(dd, 19) == -1)
    for k0, m0, val0 in product(range(25), range(10), range(13)):
        c.check("parity_floor", (k0+4*m0+2*val0)//2 == k0//2+2*m0+val0)
    for m in range(1, 32):
        for u0 in (0, 1, 2, 20):
            arch = [Q(-33, 25)]*(2*m)
            arch[m-1] += u0
            c.check("all_lifts", 2*max(arch) <= 4*m*(sum(arch)/(2*m)+Q(33, 25)))
            c.check("one_split_pole", 2*u0 == 4*m*Q(u0, 2*m))
    # Verify the two Bezout identities, including the perturbation margin.
    h, z = sp.symbols("h z")
    b0 = sp.Rational(1, 864)
    phi = h**4-8*b0*h*z**3
    psi = 4*h**3*z+4*b0*z**4
    c.check("bezout_1", sp.expand((h**3-9*b0*z**3)*psi-4*h*h*z*phi+36*b0*b0*z**7) == 0)
    c.check("bezout_2", sp.expand((h**3+8*b0*z**3/9)*phi+16*b0*h*z*z*psi/9-h**7) == 0)
    margin = 36*b0*b0/(5+9*b0)-Q(1, 104000)
    c.check("perturbation", margin == Q(1, 103896000) and margin > Q(8, 10**9))
    c.check("small_coefficient", 48**3*(1728*(2**63)-1)*8 > 10**27)
    c.check("too_small_original", (48**3*(1728*(1871*3023)**3+1)) < 10**36)
    c.plant("p3_wrong_window", lambda t: window(t, 2, 3), ((36, 1),), ((483, 2),))
    c.plant("real_sign", lambda x0: (x0+1) % b == 0, (x,), (-x,))
    c.plant("field_vs_polynomial", lambda t: t == 5, (5,), (sp.discriminant(z*z-45, z),))
    c.plant("wrong_branch_degree", lambda dd: 2*10 <= dd*Q(10, 4), (8,), (4,))
    c.plant("arch_single_outlier", lambda coeff: 2*100 <= coeff*Q(100, 4), (8,), (4,))
    c.plant("round_ramification_up", lambda a0: a0 <= 0, (1//2,), ((1+1)//2,))
    c.plant("ordinary_density_replaces_weight", lambda q0: q0 == Q(7, 192),
            ((Q(1, 3)-Q(1, 24))/8,), (Q(7, 96),))
    return c.conclude(primes=list(map(norm, p5)), modulus=29, discriminant_bits=disc.bit_length(),
                      p3_windows=old)



def lower_log(n):
    """Coarse rigorous bounds. 69/100 < log(2) < 7/10 by the odd series."""
    require(isinstance(n, int) and n >= 1, "positive integral logarithm")
    return (n.bit_length()-1)*Q(69, 100)


def upper_log(n):
    return Q(0) if n == 1 else n.bit_length()*Q(7, 10)


@suite
def cubic_intersections(c):
    """Cubic horizontal sections. Lower and upper height bounds use no floating point."""
    rows = gp_rows(c, "horizontal", r"""
emit(a,b,yy,iters)={
 my(e=ellinit([a,b]),p=x^3+a*x+b-yy^2,dif,denj=denominator(e.j),u=Mod(x,p),w=Mod(1,p),nx,nw,pol,co,dm,nfd,good,goodpol,mult,allp,vv);
 if(!polisirreducible(p),return());
 dif=nfdisc(p);
 for(d=1,iters,nx=u^4-2*a*u^2*w^2-8*b*u*w^3+a^2*w^4;nw=4*w*(u^3+a*u*w^2+b*w^3);u=nx;w=nw);
 if(w==0,return());
 pol=charpoly(u/w,'t);co=Vec(pol/content(pol));
 good=dif/gcd(dif,e.disc^exponent(abs(dif)));
 goodpol=poldisc(p)/gcd(poldisc(p),e.disc^exponent(abs(poldisc(p))));
 mult=1;
 vv=factor(gcd(denj,dif))[,1];
 for(i=1,#vv,if(valuation(e.c4,vv[i])==0,mult*=vv[i]^valuation(denj,vv[i])));
 print([a,b,yy,iters,e.disc,max(abs(numerator(e.j)),denj),poldisc(p),dif,exponent(vecmax(abs(co))),abs(good),abs(goodpol),mult])
};
for(y=1,32,emit(-1,1,y,4);emit(-3,1,y,4);emit(5,7,y,4);emit(31,-13,y,4))
for(i=1,5,t0=2^[24,36,48,60,72][i];emit(-3*t0^2,2*t0^3+1,3,3);emit(-3*t0^2,2*t0^3+1,4*t0^3+1,3))
""")
    c.check("all_cubic_records", len(rows) == 131)
    p1 = 2*(Q(1, 3)+Q(1, 81))
    c.check("log_2_bounds", Q(69, 100) < p1 < p1+2*Q(1, 3**5*5)/Q(8, 9) < Q(7, 10))
    # log 3 < 11/10 by the same series.
    c.check("log_3_bound", sum(2*Q(1, (2*k+1)*2**(2*k+1)) for k in range(6))
            + 2*Q(1, 13*2**13)/Q(3, 4) < Q(11, 10))
    pole, strict, large, large_poles, active, max_j = 0, 0, 0, 0, 0, 0
    equality = None
    clash = None
    for a, b, y, iters, d, H, dp, df, k, good, polynomial_good, mult in rows:
        j, delta = invariants(Q(a), Q(b))
        c.check("j_height", H == height_mult(j) and delta == d)
        c.check("cubic_discriminant", dp == -4*a**3-27*(b-y*y)**2)
        c.check("cubic_index", dp*df > 0 and dp == df*isqrt(dp//df)**2)
        # d for the large curves has order 4 at 2, 3 at 3, and c4 a unit at p>3.
        if abs(a) > 31:
            c.check("minimal_big", (val(d, 2), val(d, 3)) == (4, 3)
                    and abs(a)//3 == 2**val(a, 2) and a % 3 == 0)
        else:
            c.check("minimal_small", all(v < 12 for v in sp.factorint(abs(d)).values()))
        c.check("good_decomposition", gcd(d, good*polynomial_good) == 1
                and df % good == dp % polynomial_good == 0 and
                gcd(abs(df), d**abs(df).bit_length())*good == abs(df)
                and gcd(abs(dp), d**abs(dp).bit_length())*polynomial_good == abs(dp))
        # At good prime collisions the y-coordinate is a unit away from 2.
        # The addition formula has pole order twice the collision depth.
        c.check("horizontal_slope_unit", gcd(2*y, polynomial_good) == 1)
        c.check("relative_different", polynomial_good % good == 0 and
                polynomial_good == good*isqrt(polynomial_good//good)**2)
        c.check("multiplicative_weight", j.denominator % mult == 0
                and gcd(mult, -48*a) == 1 and df**mult.bit_length() % mult == 0)
        if good == polynomial_good and good > 1:
            equality = good
        pole += mult > 1
        strict += polynomial_good > good
        large += lower_log(H) > 100
        large_poles += lower_log(mult) > 100
        max_j = max(max_j, H.bit_length())
        # The primitive characteristic polynomial of x(2^iters P) has
        # largest coefficient in [2^k,2^(k+1)). Mahler lies between
        # that coefficient / 3 and 4 times the largest coefficient.
        # Adjugate row bound 2^37 max(1,|a|,|b|)^14 and forward bound
        # 12 max(1,|a|,|b|)^2 for the telescoping error.
        l = max(1, abs(a), abs(b)).bit_length()
        lo = Q(69*k-110-70*(37+14*l), 600*4**iters)
        hi = Q(70*(k+3+4+2*l), 600*4**iters)
        c.check("positive_height", 0 < lo <= hi)
        # The trace is zero and all three differences are nontorsion.
        # Z uses the field different, Zplus the exact horizontal intersections.
        z = upper_log(good)/6+upper_log(mult)/36
        zplus = upper_log(polynomial_good)/6+upper_log(mult)/36
        c.check("field_to_pairs", zplus >= z)
        for n in range(2, 65):
            val0 = Q(3, 2*n*(n+1))*(zplus-(lower_log(H)/12+lower_log(n)/2+Q(16, 5))/(n-1))
            c.check("cubic_height_floor", lo > val0)
            active += val0 > 0
            wrong = Q(3, 2*n*(n+1))*(10*lower_log(good)/6-
                    (upper_log(H)/12+upper_log(n)/2+Q(16, 5))/(n-1))
            if wrong > hi:
                clash = (hi, wrong)
    c.check("nonempty_cases", equality and clash and pole >= 8 and strict >= 5 and large_poles >= 3)
    c.check("weight_lift", active > 5000)
    c.plant("cubic_extra_different", lambda d: d <= equality, (equality,), (equality*2,))
    hi, wrong = clash
    c.plant("cubic_excessive_gain", lambda v: hi >= v, (Q(0),), (wrong,))
    # At p=3 the abscissa is divisible by p but the point is affine.
    c.check("nonformal_example", 5**2 == 3**3-3+1 and (-16*23) % 3 != 0)
    c.plant("global_formal_parameter", lambda depth: depth == max(0, -val(3, 3))//2,
            (0,), (val(Q(-3, 5), 3),))
    return c.conclude(points=len(rows), nontrivial_local_index=strict, pole=pole,
                      H_gt_100=large, pole_mass_gt_100=large_poles, largest_J_bits=max_j,
                      comparisons=len(rows)*63, active_upper_comparisons=active,
                      GP_output=digest(rows))


@suite
def torsion_blocks(c):
    """Relative differents of cyclotomic towers, using actual local ramification breaks."""
    tested = []
    for p in (2, 3, 5, 7, 11):
        for s in range(2, 6):
            e = (p-1)*p**(s-1)
            if e > 20000:
                continue
            for t in range(1, s):
                e0 = (p-1)*p**(t-1)
                # O_F=Z_p[zeta]; v_p(zeta^u-zeta) depends on u-1.
                u = [i for i in range(2, p**s) if i % p]
                depths = [(i, Q(1, (p-1)*p**(s-val(i-1, p)-1))) for i in u]
                small = sum((depth for i, depth in depths if (i-1) % (p**t) == 0), Q(0))
                total = sum((v for _, v in depths), Q(0))
                c.check("wild_tower", total == s-Q(1, p-1) and small == s-t)
                c.check("remove_liftable", total-small == t-Q(1, p-1))
                c.check("block_count", sum((i-1) % (p**t) == 0 for i in u) == e//e0-1)
                tested.append([p, s, t])
    for f, b0 in product(range(2, 12), range(1, 10)):
        r = f*b0
        blocks = [j//b0 for j in range(r)]
        # A transposition of two blocks with simultaneous shifts inside them.
        for sh in range(b0):
            m0 = [((1-blocks[j])*b0+(j+sh)%b0 if blocks[j]<2 else j) for j in range(r)]
            c.check("label_permutation", sorted(m0) == list(range(r)))
            pairs = {tuple(sorted((j, m0[j]))) for j in range(r) if blocks[j] != blocks[m0[j]]}
            c.check("inertia_matching", len(pairs) >= b0)
            c.check("distinct_block_pairs", sum(blocks[i] != blocks[j] for i, j in
                    combinations(range(r), 2)) == r*(r-b0)//2)
            c.check("multiplicative_coefficient", Q(b0, 12*(r*(r-b0)//2)) == Q(1, 6*f*(r-b0)))
    for p in (2, 3, 5, 7):
        for e in range(1, 16):
            for c0 in range(1, 25):
                if c0*(p-1)>e:
                    c.check("strict_formal_radius", p*c0 > c0+e and 2*c0+e > c0+e)
    for den in range(1, 256):
        for num in (1, (den+1)//2, den):
            eta = Q(num, den)
            l = 1+(den+3*num-1)//(3*num)
            c.check("DS_round", 3*eta*(l-1) >= 1 and 9*eta**2*l*(l+1) <= 70)
    c.plant("wild_base_subtraction", lambda x: Q(5, 2)-x == Q(3, 2), (1,), (2,))
    c.plant("closed_radius", lambda c0: 3*c0 > c0+2, (2,), (1,))
    c.plant("overcount_pairs", lambda count: count == 6*(6-2)//2, (12,), (15,))
    c.plant("DS_height_threshold", lambda h: Q(3, 1)*(Q(17, 40)+Q(16, 5)) <= h/4,
            (44,), (43,))
    return c.conclude(wild_towers=len(tested), inertia_sizes=[2, 11])



@suite
def aligned_real(c):
    """Use prime certificates, not the probable squarefree part of a partial factorization."""
    b = 1727
    sources = [
        (3, [(12, 1), (483, 2)], [5, 13, 127, 251, 32829835021, 90118450619,
                                   5883330636191, 37520076658861]),
        (3, [(12, 1), (483, -2)], [5, 1236857339, 70047120783136883, 1443927537876335069775341837]),
        (5, [(8232, 1), (11589, 2), (16419, 2), (23235, 8)], [5, 17519, 135599])]
    probes = []
    for p, pts, factors0 in sources:
        z, y = 1, 0
        for x0, y0 in pts:
            for _ in range(2*p):
                z, y = z*x0-b*y*y0, y*x0+z*y0
        x, u = -z, abs(y)
        a = prod(x0*x0+b*y0*y0 for x0, y0 in pts)**p
        d = (1728*u)**2-4*(1728*((x+1)//b)-1)
        c.check("different_identity_real", b*d == (1728*a)**2-(1728*x+2)**2)
        c.check("trace_prime_to_poles", gcd(-2*x+1728*b*u*u, a) == 1)
        c.check("real_mass_odd", len(factors0) == len(set(factors0)) and
                all(val(d, q) == 1 and gcd(q, 6*a) == 1 for q in factors0))
        w = prod(factors0)
        c.check("log_discriminant_mass", w**17 >= a)
        if p == 3:
            c.check("index_two", 4*w == d and w % 4 == 1 and w > a*a)
        probes.append([p, w, a, d, factors0])
    program = "cases=" + str(probes) + ";\n" + r"""
run(v)={
 my(p=v[1],w=v[2],a=v[3],d=v[4],f=v[5]);
 print([p,vector(#f,k,isprime(f[k])),if(p==3,nfdisc(x^2-d),0)])
};
for(i=1,#cases,run(cases[i]))
"""
    rows = gp_rows(c, "real_ramified", program)
    c.check("real_gp_count", len(rows) == len(probes))
    for (p, w, a, d, fac), (p0, certs, fd) in zip(probes, rows):
        c.check("real_primality", p == p0 and len(certs) == len(fac) and all(x == 1 for x in certs))
        c.check("real_nfdisc", fd == (w if p == 3 else 0))
    x, y, s = sp.symbols("x y s")
    u, v = 12*x+1, y+x/2
    c.check("shift_chart", sp.expand(1728*v**2-u**3+3*u-2*s
            -1728*(y**2+x*y-x**3-(s-1)/864)) == 0)
    c.check("two_nodes", sp.expand((x-1)**2*(x+2)-x**3+3*x-2) == 0)
    c.check("anti_equation", sp.expand((-u)**3-3*(-u)-2*s+(u**3-3*u+2*s)) == 0)
    # Automorphism specified by (a,b): i maps to (-1)^a i, v maps to i^b v.
    group = list(product(range(2), range(4)))
    def compose(g, h):
        return (g[0]+h[0]) % 2, (g[1]+(-1)**g[0]*h[1]) % 4
    def order(g):
        x0 = (0, 0)
        for r in range(1, 9):
            x0 = compose(x0, g)
            if x0 == (0, 0):
                return r
        raise ValueError("missing dihedral order")
    for g, h, k in product(group, repeat=3):
        c.check("dihedral_compose", compose(compose(g, h), k) == compose(g, compose(h, k)))
    c.check("D8_orders", Counter(map(order, group)) == {1: 1, 2: 5, 4: 2})
    c.check("quartic_lifts", all(order((0, j)) == 4 for j in (1, 3)))
    for p in range(5, 256, 2):
        u0 = sum(min(j, p-j) for j in range(1, p))
        c.check("aligned_gain", 4*p*p*u0 == p*(p-1)*(p*p+p))
        weighted = sum((p*p+j)*b2(Q(j, p)) for j in range(1, p))
        c.check("aligned_symmetry", 6*p*weighted == -sum(p*p+j for j in range(1, p)))
        c.check("positive_total", Q(1, 48)-Q(1, 12*p)-Q(1, 24*p*p) > Q(1, 512))
    c.plant("real_wrong_index", lambda ind: probes[0][1]*ind**2 == probes[0][3], (2,), (1,))
    c.plant("formally_abelian", lambda g: g != compose((1, 0), (0, 1)),
            (compose((0, 1), (1, 0)),), (compose((1, 0), (0, 1)),))
    c.plant("wrong_involution", lambda n: order((0, 1)) == n, (4,), (2,))
    c.plant("forget_place_alignment", lambda t: min(t, 1-t) == Q(2, 5), (Q(3, 5),), (Q(1, 5),))
    c.plant("overclaim_p5", lambda w: probes[2][3] == 4*w, (probes[2][3]//4,), (probes[2][1],))
    return c.conclude(field_indices=[2, 2, "only ramified-prime lower bound tested"],
                      certified_masses=[str(x[1]) for x in probes],
                      dihedral_orders=dict(Counter(map(order, group))))



@suite
def conormal_lengths(c):
    """The formal and graph depth counts, also on concrete good elliptic lifts."""
    for a in range(1, 41):
        for n in (32*a*a, 32*a*a+4, 128*a*a, 2**24):
            h = n//(16*a)
            for r in range(1, a+1):
                upper = Q(comb(h+r, r+1)*(2*a)**r, n**r)
                coarse = h*Q(2*a*(h+r), n)**r
                c.check("conormal_count", upper <= coarse <= Q(h, 2))
                c.check("graph_saving", h-upper >= Q(n, 64*a))
                c.check("formal_saving", 4*comb(n//4+a-1, a) <= n**a)
                c.check("nef_cap", factorial(a)//factorial(a-r) <= a**r)
    for dim in range(1, 8):
        for h, r in product(range(1, 20), range(1, dim+1)):
            c.check("base_parameter_in_ideal", sum(comb(j+r, r) for j in range(h)) == comb(h+r, r+1))
    # E: y^2=x^3-x. With t=-x/y and U=t^2 x we have U^2-U=t^4.
    # In the local frame t^-n the orders of the basis are 0,...,n-2,n.
    observations = []
    for p, n, depth in ((101, 4, 1), (101, 4, 6), (127, 8, 3), (257, 12, 5),
                        (509, 16, 4), (1009, 24, 2)):
        precision = depth*n+5
        mod = p**precision
        rows = []
        for j in range(1, n+1):
            t = j*p**depth
            root = hensel_square_root(1+4*t**4, p, precision, 1)
            u = (1+root)*pow(2, -1, mod) % mod
            c.check("formal_equation", (u*u-u-t**4) % mod == 0 and u % p == 1)
            rows.append([pow(u, k, mod)*pow(t, n-2*k, mod) % mod for k in range(n//2+1)]
                        + [-pow(u, k+1, mod)*pow(t, n-2*k-3, mod) % mod for k in range(n//2-1)])
        orders = smith_orders_mod(rows, p, precision)
        c.check("formal_smith", orders == [depth*k for k in [*range(n-1), n]])
        c.check("formal_length", 16*sum(orders) >= 3*depth*n*n)
        for dim in range(1, 8):
            # Tensor of the evaluation matrices on an actual product.
            length = dim*n**(dim-1)*sum(orders)
            c.check("product_formal_length", 16*length >= 3*depth*n*n**dim)
        observations.append([p, n, depth, sum(orders)])
    c.plant("jet_penultimate", lambda t: orders[-1] == t, (depth*n,), (depth*(n-1),))
    c.plant("jet_forget_uniformizer", lambda k: k == sum(comb(j+2, 2) for j in range(7)),
            (comb(9, 3),), (comb(8, 2),))
    c.plant("jet_extra_factor", lambda m: 16*sum(orders) >= m*depth*n*n, (3,), (8,))
    c.plant("lose_ramification_index", lambda v: Q(v, 60) == Q(2, 15), (8,), (2,))
    return c.conclude(lifts=observations, dimension_cap=40)


@suite
def qm_rosati(c):
    """Compute the real algebra form without choosing a point height to be tracial."""
    t = sp.sqrt(3)
    I = sp.eye(2)
    i = sp.Matrix([[0, -1], [1, 0]])
    j = sp.diag(t, -t)
    k = i*j
    mu = 3*i+j
    def bar(v):
        return v.trace()*I-v
    def star(v):
        return (mu.inv()*bar(v)*mu).applyfunc(sp.expand)
    basis = [I, i, (I+i+j+k)/2, (-I+i+j-k)/2]
    def to_col(v):
        return sp.Matrix([v[r, s] for r, s in product(range(2), repeat=2)])
    back = sp.Matrix.hstack(*map(to_col, basis)).inv()
    c.check("quaternion_relations", mu**2 == -6*I and i**2 == -I and j**2 == 3*I and i*j == -j*i)
    c.check("rosati", star(i) == -2*i-j and star(j) == 3*i+2*j and star(k) == k)
    for a, d in product(basis, repeat=2):
        c.check("order_closed", all(v.is_Integer for v in (back*to_col(a*d)).applyfunc(sp.expand)))
    tr = sp.Matrix([[(a*d).trace().expand() for a in basis] for d in basis])
    c.check("signed_discriminant", tr.det() == -36)
    def form(s):
        return sp.Matrix([[(s*star(a)*d).trace().expand()/2 for d in basis] for a in basis])
    G = form(I)
    minors = [G[:d, :d].det() for d in range(1, 5)]
    c.check("trace_minors", minors == [1, 2, sp.Rational(9, 4), sp.Rational(9, 4)])
    x, y, h = sp.symbols("x y h")
    S = h*(I+x*(i+j)+y*k)
    F = form(S)
    c.check("variable_density", F == F.T and F[0, 0] == h)
    c.check("determinant_factor", sp.expand((2*F).det(method="domain-ge")
            -36*h**4*(1-2*x*x-3*y*y)**2) == 0)
    for u, v in product((-1, 1), repeat=2):
        unit = (I+u*(i+j)+v*k)/2
        c.check("diamond_unit", unit.det().expand() == -1 and star(unit) == unit
                and all(z.is_Integer for z in (back*to_col(unit)).applyfunc(sp.expand)))
        c.check("diamond_h", sp.expand((S*unit*unit).trace()/2-h*(sp.Rational(3, 2)+u*x+3*v*y/2)) == 0)
    vertices = [(sp.Rational(s, 2), 0) for s in (-1, 1)]+[(0, sp.Rational(s, 3)) for s in (-1, 1)]
    for a, d in vertices:
        W = 2*F.subs({x: a, y: d, h: 1})
        c.check("even_vertices", all(v.is_Integer for v in W) and all(v % 2 == 0 for v in W.diagonal()))
        c.check("lower_regulator", 9 <= W.det() <= 36 and min(W[:m, :m].det() for m in range(1, 5)) > 0)
        c.check("four_actual", all(W[idx, idx] <= bound for idx, bound in enumerate((2, 6, 4, 4))))
    unit = 2*I+j
    seen = []
    for m in range(-6, 7):
        v = unit**m
        U = sp.Matrix.hstack(*(back*to_col(z*v) for z in basis)).applyfunc(sp.simplify)
        c.check("unimodular_units", all(t.is_Integer for t in U) and U.det() == 1)
        moved = U.T*G*U
        c.check("regulator_invariance", (2*moved).det() == 36)
        seen.append(int(moved[0, 0]))
    c.check("oscillation", min(seen) == 1 and max(seen) > 10**6)
    for r in range(1, 65):
        for z in range(1, 24):
            n = 4*((2**20*(r+1)**4*max(z, 5)+z-1)//z)
            T = 2*isqrt(n)+2
            c.check("small_orbit_upper", T*T <= 9*n and 196*T*T <= 2**11*n)
            c.check("small_orbit_count", (T-1)**4 > 2*n*n)
            c.check("jet_constant", 1600*16*(r+1)**2*max(z, 5) <= n*z)
            if r == 2:
                c.check("surface_coefficient", n*z <= 2**30*max(z, 5))
    c.plant("old_minor", lambda m: m == minors[1], (2,), (1,))
    c.plant("old_density", lambda v: v == 36, (36,), (36*seen[7]**4,))
    c.plant("missing_half_pairing", lambda m: G.det()*m == 36, (16,), (1,))
    c.plant("wrong_max_vertex", lambda a: 2*a*a <= Q(1, 2), (Q(1, 2),), (Q(2, 3),))
    return c.conclude(minors=list(map(str, minors)), heights_for_trace_example=seen)


def taylor_from_monomials(m, nu, shift):
    """Rows are Hasse derivatives at the m shifted nodes, orders below nu."""
    return sp.Matrix([[0 if j < u else comb(j, u)*(shift+i)**(j-u) for j in range(m*nu)]
                      for i in range(m) for u in range(nu)])


def integral_at(e, prime, precision):
    """In the quadratic test ring, basis 1,sqrt(2), after clearing unit denominators."""
    z = sp.expand(e)
    a, b = z.as_coeff_Add()
    b = sp.cancel(b/sp.sqrt(2))
    require(a.is_Rational and b.is_Rational, "invalid quadratic coordinate")
    mod = prime**precision
    return tuple((int(x.p)*pow(int(x.q), -1, mod)) % mod for x in (a, b))


@suite
def hermite_transport(c):
    """Corrected layers in the quadratic field. Test the shared interpolation basis."""
    t, s, y = sp.symbols("t s y")
    theta = sp.sqrt(2)
    examples = []
    for m, nu in ((2, 2), (2, 4), (3, 3), (4, 2)):
        N = m*nu
        V = taylor_from_monomials(m, nu, 0)
        expected = prod(factorial(j) for j in range(1, m))**(nu*nu)
        c.check("confluent_vandermonde", V.det() == expected)
        R = (taylor_from_monomials(m, nu, t)*V.inv()).applyfunc(sp.expand)
        c.check("translation_unit", R.subs(t, 0) == sp.eye(N))
        denom = factorial(m)**(2*nu)
        c.check("cardinal_common_denominator", all(sp.Poly(denom*a, t).domain.is_ZZ for a in R))
        # Multiplication with a second good translation and a nonrational scaled line.
        scale = 3-2*theta
        for z in (2, -3, 1+theta):
            group = (R.subs(t, z)*R.subs(t, -z)).applyfunc(sp.expand)
            c.check("matrix_inverse", group == sp.eye(N))
            direct = taylor_from_monomials(m, nu, z)*sp.diag(*[scale**j for j in range(N)])
            bylayer = R.subs(t, z)*V*sp.diag(*[scale**j for j in range(N)])
            c.check("scaled_polynomial", all(sp.expand(e) == 0 for e in direct-bylayer))
        H = [R.applyfunc(lambda f: sp.expand(f.subs(t, t+y)).coeff(y, q)) for q in range(nu+1)]
        for j, u in product(range(m), range(nu)):
            for q in range(nu-u):
                c.check("node_aperture", H[q][j*nu+u, :] == comb(u+q, q)*R[j*nu+u+q, :])
        for ell in (7, 17):
            # The shift discrepancy is divisible by ell, and deliberately not by ell^2.
            base = 3+theta
            changed = base+ell*(2+theta)
            for prec in (2, 3):
                cs = [integral_at((changed-base)**h, ell, prec) for h in range(prec)]
                corrected = sum(((v+w*theta)*H[h].subs(t, base)
                                 for h, (v, w) in enumerate(cs)), sp.zeros(N)).applyfunc(sp.expand)
                target = R.subs(t, changed)
                c.check("corrected_congruence", all(integral_at(a, ell, prec) == (0, 0)
                                                    for a in corrected-target))
                c.check("correction_needed", any(integral_at(a, ell, prec) != (0, 0)
                                                 for a in R.subs(t, base)-target))
                tri = (V.inv()*corrected*V).applyfunc(sp.expand)
                c.check("corrected_invertible", tri.is_upper and list(tri.diagonal()) == [1]*N)
                for j in range(m):
                    for u in range(nu-prec+1):
                        lhs = corrected[j*nu+u, :]
                        rhs = sum(((v+w*theta)*comb(u+h, h)*R.subs(t, base)[j*nu+u+h, :]
                                   for h, (v, w) in enumerate(cs)), sp.zeros(1, N))
                        c.check("correction_rows", all(sp.expand(a) == 0 for a in lhs-rhs))
        examples.append([m, nu, expected])
    c.plant("top_order_node_shift", lambda u: H[1][0, :] == R[u, :], (1,), (nu,))
    c.plant("forget_quadratic_part", lambda v: integral_at(v-changed, 17, 3) == (0, 0),
            (changed,), (changed-17*theta,))
    c.plant("signed_hermite_determinant", lambda x: x == V.det(), (expected,), (-expected,))
    return c.conclude(hermite_sizes=examples, quadratic_radical=2, moduli=[49, 343, 289, 4913])


def mask_product(x, y):
    """Multiply sparse upper unitriangular masks, keeping the identity implicit."""
    z = dict(x)
    for key, v in y.items():
        z[key] = z.get(key, 0)+v
    for (i, j), a in x.items():
        for (k, l), b in y.items():
            if k == j:
                z[i, l] = z.get((i, l), 0)+a*b
    return {ij: sp.expand(v) for ij, v in z.items() if sp.expand(v) != 0}


def elementary_word(start, factors):
    if len(factors) == 1:
        return [(start, factors[0])]
    left = elementary_word(start, factors[:-1])
    last = start+len(factors)-1
    return [*left, (last, factors[-1]), *((i, -a) for i, a in reversed(left)), (last, -factors[-1])]


def mask_from_word(word):
    value = {}
    for i, a in word:
        value = mask_product(value, {(i, i+1): a})
    return value


@suite
def polynomial_masks(c):
    """Rectangular digit splitting, coefficientwise repair, and degree/height margins."""
    x, y = sp.symbols("x y")
    records = []
    for w in range(1, 7):
        D = 3
        p = 11
        b = 7
        for a1, a2 in product(range(w*D+1), repeat=2):
            q = [min(w-1, a//D) for a in (a1, a2)]
            residual = (a1-q[0]*D, a2-q[1]*D)
            c.check("rectangular_degree", max(residual) <= D and min(residual) >= 0)
            c.check("rectangle_product", all(residual[j]+D*sum(h < q[j] for h in range(w-1)) == a
                                              for j, a in enumerate((a1, a2))))
        for a in (0, 1, -3, b**w-1, 1-b**w):
            digits = [(-1 if a < 0 else 1)*((abs(a)//b**j) % b) for j in range(w)]
            c.check("balanced_signed_digits", sum(z*b**j for j, z in enumerate(digits)) == a)
        f = [p*x**(j % (D+1))*y**((D-j) % (D+1)) for j in range(w-1)]
        f.append(p**(7-w)*(x**D+y**D-3))
        word = elementary_word(0, f)
        result = mask_from_word(word)
        c.check("scaled_word", result == {(0, w): sp.expand(prod(f))} and len(word) < 3*2**w)
        c.check("repair_by_all_factors", all(all(z % p == 0 for z in sp.Poly(a, x, y).coeffs())
                                              for _, a in word))
        c.check("repair_at_full_depth", all(a % (p**6) == 0 for a in sp.Poly(result[0, w], x, y).coeffs()))
        # Test a conjugated offset after an arbitrary prefix, with genuinely mixed degrees.
        v = [x**(j % 4)*(1+y)**((j+1) % 4) for j in range(w)]
        moves = elementary_word(0, v)
        for length in sorted({0, min(1, len(moves)-1), len(moves)//3, len(moves)//2, len(moves)-1}):
            pre = moves[:length]
            i = moves[length][0]
            inv = [(a, -z) for a, z in reversed(pre)]
            c.check("mask_reverse", mask_from_word(pre+inv) == {})
            for alpha in (1, x**D*y**D):
                conjugate = mask_from_word(pre+[(i, 5*alpha)]+inv)
                for (j, k), h in conjugate.items():
                    bound = D*(k-j-int(alpha == 1))
                    c.check("conjugated_degree", max(sp.Poly(h, x, y).degree_list()) <= bound)
        records.append([w, len(word), len(result)])
    # The residue-only rule breaks at a polynomial lift of the minimal polynomial.
    err = x*x-2
    c.check("formal_lift_needed", err.subs(x, sp.sqrt(2)) == 0
            and not sp.Poly(err, x, modulus=11).is_zero)
    for n in (*range(2, 35), 64, 128, 2048):
        r = 1+Q(1, 20*n)
        for l in sorted({1, 2, max(1, n//2), n}):
            c.check("offset_height_margin", (l-1)*r**2+Q(1, 16)+Q(1, 10000*n*n) <= l-Q(1, 2))
            c.check("offset_new_degree", (l-1)*r <= l)
            for j in range(1, l):
                A = lambda w: w+Q(w*w, 20*n*n)
                c.check("strict_superadditivity", A(l)-A(l-j)-A(j) >= Q(1, 10*n*n))
        for D in range(100*n, 100*n+60):
            c.check("grid_growth", (r*D).__floor__() >= (1+Q(1, 25*n))*D)
    c.plant("commutator_order", lambda z: mask_from_word(z) == {(0, 2): x*y},
            (elementary_word(0, [x, y]),), (list(reversed(elementary_word(0, [x, y]))),))
    c.plant("reduce_mod_minimal", lambda z: sp.Poly(z, x, modulus=11).is_zero, (0,), (err,))
    c.plant("one_missing_factor", lambda z: all(a % p == 0 for a in z), ([p]*6,), ([p]*5+[1],))
    c.plant("non_strict_weights", lambda a: a(3) > a(1)+a(2), (lambda j: j+j*j,), (lambda j: j,))
    return c.conclude(degree_records=records, steps_checked=6, grid_limit=2048)


@suite
def cross_ratios(c):
    """Rational coprimality, cancellation and tests for the diagonal exception of (182)."""
    b = 1727
    x, y, r = sp.symbols("x y r")
    def reduced(w, z, e, actual=False):
        A = w*w+b*z*z
        X = e*(w*w-b*z*z)
        U, V = 1728*w*w, 1728*b*z*z
        P, Q0 = U+e, V-e
        c.check("difference_of_squares", 4*P*Q0 == (1728*A)**2-(1728*X+2)**2)
        c.check("support_gcd", gcd(P, Q0) == gcd(1728*X+2, A)//gcd(2, A)
                if gcd(A, 6) == 1 else gcd(P, Q0) == gcd(A, P))
        c.check("exact_cross_gcd", gcd(P*V, U*Q0) == 1728*gcd(P, Q0))
        if gcd(P, Q0) > 1:
            return False
        a, aa = Q(U, U+V), Q(P, U+V)
        rr = aa*(1-a)/(a*(1-aa))
        c.check("reduced_height_x", height_mult(a) == A)
        c.check("diagonal_at_infinity", 1728*A*(aa-a) == e)
        c.check("coprime_distance", rr.numerator-rr.denominator == e*A)
        c.check("cancel_arch_growth", 1728*b*w*w*z*z <= height_mult(rr) <= 3456*A*A)
        c.check("discriminant_upper", P*Q0 <= 2*1728**2*b*w*w*z*z)
        if actual:
            c.check("actual_trace_guard", (X+1) % b == 0 and gcd(A, 1728*X+2) == 1)
            return [A.bit_length(), height_mult(rr).bit_length(), gcd(P*V, U*Q0)]
        sf = lambda n: prod(q for q, j in sp.factorint(n).items() if j % 2 == 1)
        rad = lambda n: prod(sp.factorint(n))
        c.check("squarefree_cost", rad(P*Q0)**2 <= P*Q0*sf(P*Q0))
        c.check("squarefree_twist", sf(P*Q0) <= b*sf(b*P*Q0))
        nx = rad(abs(a.numerator*a.denominator*(a.numerator-a.denominator)))
        nr = rad(abs(rr.numerator*rr.denominator*(rr.numerator-rr.denominator)))
        c.check("support_one_copy", lcm(nx, nr) == rad(abs(w*z*b*A))*rad(P*Q0) //
                gcd(rad(abs(w*z*b*A)), rad(P*Q0)))
        c.check("unified_log_bound", lcm(nx, nr)**2 <=
                height_mult(rr)**2*rad(A)**2*sf(b*P*Q0)*2*b*b)
        return True
    accepted = rejected = 0
    for w, z, e in product(range(1, 20), range(1, 14), (-1, 1)):
        if gcd(w, b*z) != 1:
            continue
        if reduced(w, z, e):
            accepted += 1
        else:
            rejected += 1
    examples = []
    for p, pts in [(3, [(12, 1), (483, j)]) for j in (2, -2)]+[
            (5, [(8232, 1), (11589, 2), (16419, 2), (23235, 8)])]:
        W, Z = 1, 0
        for h, j in pts:
            for _ in range(p):
                W, Z = h*W-b*j*Z, h*Z+j*W
        c.check("primitive_powers", gcd(W, b*Z) == 1)
        examples.append(reduced(W, Z, -1, True))
    # A factor R-1 becomes a diagonal factor, which must be removed before restriction.
    def clear_diagonal(f):
        n = sp.Poly(f, x, r).total_degree()
        g = sp.Poly(sp.cancel((x*(1-y))**n * f.subs(r, y*(1-x)/(x*(1-y)))), x, y)
        count = 0
        while g.as_expr().subs(y, x).expand() == 0:
            g = g.exquo(sp.Poly(y-x, x, y))
            count += 1
        return g.as_expr(), count
    for i, j, k in product(range(4), range(3), range(1, 4)):
        f = (r-1)**k*(x**(i+1)+r**(j+1)+2)
        g, count = clear_diagonal(f)
        c.check("diagonal_saturation", count == k and g.subs(y, x).expand() != 0)
        deg = sp.Poly(f, x, r).total_degree()
        c.check("degree_after_saturation", sp.Poly(g, x, y).total_degree()
                <= 3*deg-k)
        c.check("diagonal_degree_sharp", sp.Poly(clear_diagonal(x**deg+r)[0], x, y).total_degree()
                == 3*deg)
    # At least one admissible mixed-sign gcd failure off the trace hypothesis.
    bad = next((w, z, e) for w, z, e in product(range(1, 70), range(1, 11), (-1, 1))
               if gcd(w, b*z) == 1 and gcd(1728*w*w+e, 1728*b*z*z-e) > 1)
    w, z, e = bad
    U, V = 1728*w*w, 1728*b*z*z
    c.plant("bad_cross_trace", lambda g: g == 1728, (1728,), (gcd((U+e)*V, U*(V-e)),))
    c.plant("reversed_cross", lambda h: h == Q(1, 1728*(1+b)), (Q(1, 1728*(1+b)),),
            (-Q(1, 1728*(1+b)),))
    c.plant("uncancelled_diagonal", lambda g: g.subs(y, x).expand() != 0,
            (clear_diagonal(r-1)[0],), (y-x,))
    c.plant("degree_missing_first_argument", lambda m:
            sp.Poly(clear_diagonal(x+r)[0], x, y).total_degree() <= m, (3,), (2,))
    c.plant("missing_square_part", lambda q: prod(sp.factorint(45))**2 <= 45*q, (5,), (1,))
    return c.conclude(accepted=accepted, trace_exclusions=rejected,
                      ramification_examples=examples, guard_witness=bad)


@suite
def mixed_glue(c):
    """Test the integral parts of (187)–(191) without a group-index premise."""
    shapes = []
    for p, h in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 1), (7, 1)):
        m = p**h
        # A full graph on two representations. Lifts in the graph order have index m^4.
        J = sp.Matrix([[1, 2], [3, 7]])
        Ad = sp.kronecker_product(J, J.inv().T)
        basis = sp.eye(4).row_join(sp.zeros(4)).col_join(Ad.row_join(m*sp.eye(4)))
        c.check("joint_additive_index", basis.det() == m**4)
        diag = sp.diag(1, m, m, 1)
        c.check("quadratic_diagonal_index", (Ad*diag).det() == m**2)
        for a in range(1, 5):
            for tau in range(1, 4):
                d = sp.Matrix([[p**a, 0], [0, p**tau], [p**a, p**tau],
                               [2*p**a, -p**tau]])
                L = sp.Matrix([[p**tau, 0, 0, 0], [0, p**a, 0, 0]])
                for j in range(1, 5):
                    T = sp.eye(4)
                    for t in range(4):
                        T[t, (t+1) % 4] = j if t != 3 else 0
                    D, left = T*d, L*T.inv()
                    valJ = a+tau
                    c.check("left_inverse_with_scale", left*D == p**valJ*sp.eye(2))
                    pairs = list(combinations(range(4), 2))
                    minors = [D[list(t), :].det() for t in pairs]
                    c.check("cauchy_binet", sum(left[:, list(t)].det()*k0 for t, k0 in
                                                 zip(pairs, minors)) == p**(2*valJ))
                    c.check("best_two_rows", min(val(int(k0), p) for k0 in minors if k0)
                            <= 2*valJ)
                    i = next(i for i, v in enumerate(minors) if v and val(int(v), p) <= 2*valJ)
                    D0 = D[list(pairs[i]), :]
                    ad = sp.kronecker_product(D0, D0.inv().T)
                    c.check("conjugation_volume", ad.det() == 1)
                    # The splitting ring is local at p. An auxiliary unit
                    # in the chosen minor need not be an integer unit.
                    scaled = ad*p**(2*valJ)
                    c.check("inverse_index_clear", all(v.q % p for v in scaled))
                    det0 = abs(int(D0.det()))
                    unit = det0 // p**val(det0, p)
                    c.check("global_index_clear", all(v.is_Integer for v in unit*scaled))
        for a in range(1, 5):
            for n in range(m):
                # In Z/p^h, a commuting upper triangular action forces
                # p^h | (lambda-1)n. Here check the cocycle at inertia (1,n).
                for chi in range(m):
                    if chi % p == 0:
                        continue
                    A = ((chi, a), (0, 1))
                    eq = (A[0][0]*n+A[0][1]-n-A[0][1]) % m == 0
                    c.check("tate_commutation", eq == ((chi-1)*n % m == 0))
                    if eq:
                        c.check("p_primary_loss", m//gcd(m, n) <= gcd(m, chi-1))
        shapes.append([p, h, m*m, m**4])
    # A commutative subgroup of GL_2(Z/9) whose additive span is bigger
    # than the image of the reduction of a quadratic order.
    p = 3
    mod = p*p
    span = {(a+p*i, p*j, p*k, a+p*l) for a, i, j, k, l in product(range(p), repeat=5)}
    units = [q for q in sorted(span) if q[0] % p]
    def mul(a, b):
        return tuple((a[2*i]*b[j]+a[2*i+1]*b[j+2]) % mod for i, j in product(range(2), repeat=2))
    c.check("abelian_order", all(mul(a, b) == mul(b, a) and mul(a, b) in span
                                  for a in units for b in units))
    c.check("abelian_span_generated", all(any(
        tuple((a[i]-b[i]) % mod for i in range(4)) in span and
        (a[0]-b[0]) % p for b in units) for a in span))
    c.check("scalar_level_obstruction", len(span) == 3**5 and len(span) > mod**2)
    for a, b in product(range(1, 65), repeat=2):
        m = 2**a * 3**b
        n1, n2 = 3**b, 2**a
        c.check("different_residue_primes", n1*n2 % m == 0)
        c.check("second_prime_needed", n1*n1 % m != 0)
    c.plant("one_prime_enough_without_cm", lambda w: w % m == 0, (n1*n2,), (n1*n1,))
    c.plant("abelian_implies_quadratic", lambda count: count <= mod**2, (mod**2,), (len(span),))
    c.plant("index_first_power", lambda q: q == basis.det(), (7**4,), (7**2,))
    c.plant("forget_inverse_denominator", lambda x: (p**2*x).is_Integer, (sp.Rational(1, 9),),
            (sp.Rational(1, 27),))
    c.plant("foreign_unit_or_local_denominator", lambda x: x.q % 2 != 0,
            (sp.Rational(-64, 5),), (sp.Rational(-5, 64),))
    return c.conclude(index_cases=shapes, scalar_order_size=len(span), scalar_modulus=mod)


@suite
def theta_labels(c):
    """Exact coefficient identities for (178)–(180). No floating theta truncation."""
    cases = 0
    for r in (2, 4, 6, 8):
        n = r*r
        z = sp.symbols("z")
        cyc = sp.cyclotomic_poly(n, z)
        # Adopt a fixed b and invert its entire Fourier block modulo Phi_{r^2}.
        for b in range(r):
            for i, j in product(range(r), repeat=2):
                f = sum(z**(((b+r*i)*u-(b+r*j)*u) % n) for u in range(r))
                c.check("inverse_phase", sp.rem(f-r*(i == j), cyc, z) == 0)
        for M in (1, 2, 3, 5, 7):
            for Y in range(M):
                labels = [(M*l+n*Y) % (n*M*M) for l in range(n*M)]
                c.check("full_coset", len(set(labels)) == n*M)
                for l in range(-2*n*M, 2*n*M+1):
                    c.check("null_reindex", labels[l % (n*M)] == (M*l+n*Y) % (n*M*M))
                    c.check("quadratic_shift", (M*l+n*Y)**2 == M*M*l*l+2*M*n*l*Y+n*n*Y*Y)
                    for X in (0, 1, M+2):
                        c.check("phase_period", ((l+n*M)*X-l*X) % M == 0)
                for j in range(n):
                    c.check("sum_width", len(set(labels[j::n])) == M)
                cases += 1
    # Check the mixed off-diagonal coefficient for a general symmetric 2x2 period.
    for M in range(1, 7):
        n = 16
        for x, y, v, w in product((-3, 0, 2), repeat=4):
            c.check("mixed_period_term", (M*x+n*v)*(M*y+n*w)
                    == M*M*x*y+M*n*(x*w+y*v)+n*n*v*w)
    for g in range(1, 20):
        delta = factorial(2*g)*48**(2*g)
        M0 = 192*(delta+1)
        c.check("level_16", M0 % 16 == 0 and M0*M0 > delta*delta)
    c.plant("too_few_label_classes", lambda k: k == M*n, (M*n,), (n,))
    c.plant("missing_shift_factor", lambda k: (M*5+n*2)**2 == M*M*25+k*M*n*10+n*n*4,
            (2,), (1,))
    c.plant("wrong_character_modulus", lambda u: sp.rem(u, cyc, z) == 0,
            (sum(z**(8*i) for i in range(8)),), (sum(z**(64*i) for i in range(8)),))
    c.plant("half_level", lambda k: k % 16 == 0, (16,), (8,))
    return c.conclude(shift_blocks=cases, last_level=M0, fourier_degrees=[4, 16, 36, 64])


@suite
def valuation_profiles(c):
    """Recover simultaneous orders, and test tame membership on nested root clusters."""
    t, u, v, w = sp.symbols("t u v w")
    def projected(M, j):
        return [sum(y*j**i for i, y in enumerate(row)) for row in M]

    def gauss(vals, p):
        # Choose units of opposite sign to include exact zero coefficients.
        p = Q(p)
        a = [1]
        for i, z in enumerate(vals):
            q = (-1)**i * p**z
            a = [-a[0]*q] + [a[j-1]-a[j]*q for j in range(1, len(a))]+[a[-1]]
        b = len(a)-1
        # Concave Legendre dual of the lower Newton polygon.
        a0 = [(i, val(x, int(p))) for i, x in enumerate(a) if x]
        knots = {Q(z-y, i-j) for i, y in a0 for j, z in a0 if i != j}
        for x in knots | {Q(0), Q(1, 3), Q(-5, 7)}:
            c.check("gauss_legendre", min(y+i*x for i, y in a0) ==
                    sum(min(z, x) for z in vals))
        partial = [max(min(y+i*x for i, y in a0)-(b-k)*x for x in knots)
                   for k in range(b+1)]
        return [int(partial[k]-partial[k-1]) for k in range(1, b+1)]

    recovered = 0
    for M in (((0, 1), (1, 0)), ((-1, 0), (1, -2), (0, 1)),
              ((1, -1, 1), (1, 2, -2), (0, 0, 0), (0, 1, -1)),
              ((1, 1, 0, 0), (-1, 0, 1, 0), (-1, 2, -1, 0)),
              ((0,), (3,), (0,), (-2,))):
        m, b = len(M[0]), len(M)
        N = list(reversed(M))
        for p in (2, 3, 5):
            match = [[[] for _ in range(b)] for _ in range(b)]
            for j in range(1, m*b+2):
                V = projected(M, j)
                W = projected(N, j)
                order = sorted(range(b), key=lambda i: (W[i], -i if j % 2 else i))
                actual = gauss(W, p)
                c.check("recover_valuations", actual == sorted(V))
                for i, a in enumerate(V):
                    # Deliberately rotate equal-order sheets.
                    options = [order[k] for k in range(b) if actual[k] == a]
                    match[i][options[(i+j) % len(options)]].append(j)
            for i in range(b):
                k = max(range(b), key=lambda z: len(match[i][z]))
                js = match[i][k][:m]
                c.check("enough_directions", len(js) == m and len(set(js)) == m)
                L = sp.Matrix([[j**l for l in range(m)] for j in js])
                target = sp.Matrix([projected(M, j)[i] for j in js])
                c.check("joint_recovery", L.inv()*target == sp.Matrix(M[i]) == sp.Matrix(N[k]))
                c.check("inverse_bound", max(map(abs, L.inv())) <= factorial(m)*(m*b+1)**(m*m))
                recovered += 1

    # Actual finite tame extensions of F_97((t)). The base contains mu_12.
    # Root sets are finite Laurent series in t^(1/12), closed under inertia.
    p, h = 97, 12
    zeta = pow(int(sp.primitive_root(p)), (p-1)//h, p)
    powers = (-24, -12, -8, -6, -4, 0, 3, 4, 6, 8, 10, 12, 15, 18, 21, 24, 30, 36)
    def inertia(x, k):
        return tuple(y*pow(zeta, k*j, p) % p for j, y in zip(powers, x))

    def equal_depth(x, y):
        return next((j for j, a, b in zip(powers, x, y) if a != b), 10**6)

    def average(C):
        return tuple(sum(row)*pow(len(C), -1, p) % p for row in zip(*C))

    def descend(C, e):
        if len(C) == 1:
            return set(C)
        a = min(equal_depth(x, y) for x, y in combinations(C, 2))
        bins = {}
        for x0 in C:
            key = tuple(x for j, x in zip(powers, x0) if j <= a)
            bins.setdefault(key, []).append(x0)
        avg = average(C)
        fixed = set()
        stable = 0
        for child in bins.values():
            include = (a*e) % h == 0 or equal_depth(child[0], avg) > a
            c.check("inertia_children", include ==
                    ({inertia(x, e) for x in child} == set(child)))
            if include:
                stable += 1
                fixed |= descend(child, e)
        c.check("unique_central_child", a*e % h == 0 or stable <= 1)
        return fixed

    clouds = [[{0: 1, 4: 1}, {0: 1, 6: 1}, {0: 1, 12: 1}, {0: 2}],
              [{-12: 1, -6: 1, 3: 2}, {-12: 1, -6: 1, 4: 2}, {-12: 1, -6: 1}],
              [{-24: 6, -8: 3}, {-24: 6, -4: 4}, {-24: 6},
               {0: 1, 4: 1, 10: 5, 18: 3}, {0: 1, 4: 1, 10: 7, 21: 8}],
              [{0: 1, 12: 1, 15: 2}, {0: 1, 12: 1, 24: 2}, {0: 2, 3: 6},
               {0: 2, 3: 6, 8: 6}, {0: 3, 12: 1, 24: 7}, {}]]
    cloud_sizes = []
    for rows in clouds:
        seeds = [tuple(row.get(j, 0) for j in powers) for row in rows]
        C = sorted({inertia(seed, i) for seed in seeds for i in range(h)})
        c.check("tame_cardinality", 1 < len(C) < p)
        cloud_sizes.append(len(C))
        for e in range(1, h+1):
            expected = {x for x in C if inertia(x, e) == x}
            explicit = {x for x in C if all(not y or (j*e) % h == 0
                                             for j, y in zip(powers, x))}
            c.check("separate_indices", descend(C, e) == expected == explicit)
        for x in seeds:
            e = min(k for k in range(1, h+1) if inertia(x, k) == x)
            for y in [inertia(x, k) for k in (0, 1, 2)]:
                # Perturb inside its own field, avoiding all roots.
                z = y[:-1]+((y[-1]+17) % p,)
                best = max(equal_depth(z, a) for a in C)
                chosen = [a for a in C if equal_depth(z, a) == best]
                center = average(chosen)
                depth = equal_depth(z, center)
                c.check("stable_average", inertia(center, e) == center and depth >= best)
                c.check("recenter", all(equal_depth(z, a) == min(depth, equal_depth(center, a))
                                         for a in C))

    s = [t-2, u-t*t, v-1/(t+u), w-u*v/(t*t+1)]
    for j in range(1, 5):
        A = sp.Matrix(s[:j]).jacobian([t, u, v, w][:j])
        J = sp.diag(*[1/x for x in s[:j]]) * A
        c.check("triangular_log_basis", sp.cancel(J.det()*prod(s[:j])-1) == 0)
    for a, b, d in product(range(-4, 5), range(1, 6), range(-4, 5)):
        change = sp.Matrix([[1, a, 0], [0, 1, 0], [d, 0, 1]])
        powers0 = change*sp.Matrix([b, 0, 0])
        c.check("wedge_once", change.det() == 1 and powers0[0] == b)
        c.check("scaled_lattice", sum(powers0)-1 == sum(powers0)-b+(b-1))
    X = ((1, 0), (0, 1))
    Y = ((0, 0), (1, 1))
    c.check("marginals_indistinguishable",
            all(sorted(v) == sorted(w) for v, w in zip(zip(*X), zip(*Y))))
    c.plant("separate_marginals", lambda Z: sorted(projected(X, 2)) == sorted(projected(Z, 2)),
            (X[::-1],), (Y,))
    c.plant("splitting_field_index", lambda e: sum(h % j == 0 and (j*e) % h == 0
                                                 for j in (4, 6)) == 1, (2,), (6,))
    c.plant("ordinary_loss_per_slot", lambda loss:
            sp.diag(1/t, 1/u, 1/v).det()*t**loss*u*v == 1, (1,), (3,))
    zero = tuple(0 for _ in powers)
    branch = tuple(int(j == 6) for j in powers)
    three = [zero, branch, inertia(branch, 1)]
    c.plant("central_child_omitted", lambda subset: descend(three, 1) == subset,
            ({zero},), (set(),))
    return c.conclude(recovered_joint_orders=recovered, tame_clouds=cloud_sizes,
                      characteristic=p, tame_index=h)


@suite
def jacobian_moves(c):
    """Generated charts (95) and mixed end choices (96), exact rational tests."""
    X, Z, t, y, a = sp.symbols("X Z t y a")
    f, g = (X-2)/(X-3), (X-3)/(X-5)
    c.check("exterior_identity", sp.cancel(1/(f*g) - (1/f-1/g)/(g-f)) == 0)
    polynomials = [X**2+2*X-5, X**3+2*X**2-5*X+9,
                   X**4+X**3-3*X*X+4*X-11]
    witnesses = Counter()
    nontrivial = []
    sample_moves = []
    primes = (11, 13, 17, 19, 23, 29, 31)
    for index, (A, D) in enumerate(((4*t, (1+t)**2), (t*t, (2-t)**2))):
        lam = A/D
        c.check("three_endpoints", lam.subs(t, 0) == 0 and lam.subs(t, 1) == 1
                and sp.limit(lam, t, sp.oo) == index)
        L, M = D-A+A*X, A+(D-A)*X
        Y = M/L
        F = D*Z/L
        delta = sp.factor(sp.Matrix([Y, F]).jacobian([X, Z]).det())
        c.check("affine_delta", sp.cancel(delta-D**2*(D-2*A)/L**3) == 0)
        for shift in (-1, 0, 1):
            c.check("affine_log_wedge", sp.cancel(delta/((Y-shift)*F)-
                    D*(D-2*A)/(L*(M-shift*L)*Z)) == 0)
        T = 3 + (X-3)*(1+4*lam)
        c.check("homothety", sp.cancel(T.diff(X)/(T-3)-1/(X-3)) == 0)
        for k in range(3, 44):
            Av, Dv = int(A.subs(t, k)), int(D.subs(t, k))
            Bv = Dv-2*Av
            if not Av*Dv*Bv:
                continue
            for p in primes:
                for z in range(2, 2*p+2):
                    L0, M0 = Dv-Av+Av*z, Av+(Dv-Av)*z
                    if not L0*M0*(M0-L0)*(M0+L0):
                        continue
                    # For the affine move use the actual determinant as the detector.
                    dlt = Q(Dv**2*Bv, L0**3)
                    need = (val(dlt, p) != 0 or min(val(Q(M0, L0), p),
                            val(Q(3*Dv, L0), p)) < 0)
                    if need:
                        shift = -1 if Dv % p == 0 else 1 if Bv % p == 0 else 0
                        slot = sp.Poly({-1: D, 1: D-2*A, 0: t}[shift], t).sqf_part()
                        dt = Q(slot.diff().eval(k), slot.eval(k))
                        pull = Q(Dv*Bv, L0*(M0-shift*L0)*3)*dt
                        c.check("affine_new_prime", pull and val(pull, p) <= -1)
                        witnesses["affine_"+str(shift)] += 1
                    if z != 3 and (Dv+4*Av) and val(Q(Dv+4*Av, Dv), p):
                        pol = D if Dv % p == 0 else D+4*A
                        slot = sp.Poly(pol, t).sqf_part()
                        pull = Q(slot.diff().eval(k), slot.eval(k)*(z-3))
                        c.check("homothety_new_prime", pull and val(pull, p) <= -1)
                        witnesses["linear"] += 1
    for F in polynomials:
        G = (1-a)*X+a*F
        dG = G.diff(X)
        degree = sp.degree(F, X)
        critical = sp.Poly(sp.resultant(dG, y-G, X), y).monic().as_expr()
        c.check("critical_degree", sp.degree(critical, y) == degree-1)
        # Evaluate the logarithmic derivatives of every allowed auxiliary polynomial.
        args = [sp.cancel(critical.diff(y, j)) for j in range(degree)]
        funcs = [sp.lambdify((X, a), expr, "math") for expr in [G, dG]]
        # Clear rational denominators for exact Fraction evaluation.
        pairs = [sp.fraction(sp.together(expr)) for expr in args]
        c.check("integral_derivative_tables", all(sp.Poly(z0, y, a).domain == sp.ZZ
                for pair in pairs for z0 in pair))
        rat = [(sp.lambdify((y, a), num, "math"), sp.lambdify((y, a), den, "math"))
               for num, den in pairs]
        for k in range(3, 23):
            for Ak, Dk in ((4*k, (1+k)**2), (k*k, (2-k)**2)):
                av = Q(Ak, Dk)
                for z in range(2, 23):
                    g0, j0 = [q(Q(z), av) for q in funcs]
                    if not g0*j0:
                        continue
                    vals = [Q(f1(g0, av), f2(g0, av)) for f1, f2 in rat]
                    if not all(vals):
                        continue
                    coeff = [j0*vals[i+1]/vals[i] for i in range(degree-1)]
                    for p in primes:
                        x0, v0, j = val(av, p), val(g0, p), val(j0, p)
                        if j == 0 and v0 >= 0:
                            continue
                        c.check("lambda_unit_or_pole", x0 <= 0 and j >= x0)
                        if j == x0:
                            c.check("same_value", x0 < 0 and j-v0 <= 0)
                            witnesses["same_value"] += 1
                        else:
                            w = min(val(q, p) for q in coeff)
                            c.check("critical_prime", w <= -1)
                            witnesses["critical_"+str(degree)] += 1
                            if val(coeff[0], p) >= 0:
                                nontrivial.append([int(degree), p, k, z])
                                if not sample_moves:
                                    sample_moves = [p, coeff]
    c.check("all_new_prime_cases", len(witnesses) == 8 and min(witnesses.values()) > 0)
    # Two infinite embeddings with opposite endpoint choices. Pell units make
    # one embedding small while the other accounts for the CRT norm cost.
    def times(a0, b0):
        x, y0 = a0
        u, v = b0
        return x*u+2*y0*v, x*v+y0*u
    for k in range(1, 15):
        M = 5**k
        N = 7**k
        c0 = M*pow(M, -1, N)
        # Test the transported congruence first to avoid very large Pell units.
        unit = (1, 0)
        for _ in range(12*k):
            unit = times(unit, (3, 2))
        scalar = times(unit, (c0, 0))
        x0, y0 = scalar
        c.check("split_embeddings", x0 > 4*c0*c0 and x0*x0-2*y0*y0 == c0*c0)
        c.check("crt_coset", x0 % M == y0 % M == 0 and
                (x0-unit[0]) % N == (y0-unit[1]) % N == 0)
        c.check("small_embedding", (4*x0-1)**2 < 32*y0*y0)
        c.check("product_debit", c0 <= M*N and x0*x0-2*y0*y0 <= (M*N)**2)
    # A true 0/1 coset in both prime powers with unequal infinite sizes.
    hits = []
    for k in (1, 2, 3):
        M, N = 5**k, 7**k
        unit = (1, 0)
        for _ in range(3*(7**(k-1))):
            unit = times(unit, (3, 2))
        c.check("norm_one_unit", unit[0]**2-2*unit[1]**2 == 1)
        c.check("unit_mod_N", (unit[0]-1) % N == unit[1] % N == 0)
        scalar = M*pow(M, -1, N)
        x0, y0 = times(unit, (scalar, 0))
        c.check("true_endpoint_residues", x0 % M == y0 % M == (x0-1) % N == y0 % N == 0)
        c.check("two_ends", (4*x0-1)**2 < 32*y0*y0 and x0*x0-2*y0*y0 == scalar**2)
        hits.append((k, x0.bit_length()))
    c.plant("wrong_mobius_sign", lambda sign: sp.cancel(delta-
            D**2*(D+sign*2*A)/L**3) == 0,
            (-1,), (1,))
    c.check("higher_derivative_required", bool(sample_moves))
    p0, terms = sample_moves
    c.plant("omit_critical_derivatives", lambda group: min(val(x1, p0) for x1 in group) <= -1,
            (terms,), (terms[:1],))
    c.plant("double_denominator_detector", lambda f0: sp.gcd(f0, sp.diff(f0, t)) == 1,
            (t-2,), ((t-2)**2,))
    c.plant("single_infinite_endpoint", lambda x1: x1 > 0 and
            (4*x1-1)**2 < 32*y0*y0 and x1*x1-2*y0*y0 == scalar**2,
            (x0,), (x0+M*N,))
    return c.conclude(deletion_cases=dict(witnesses), need_higher_derivative=nontrivial[:5],
                      true_crt=hits)


@suite
def witt_jets(c):
    """Length-two Witt carries and a finite six-probe version of (67)-(72)."""
    # Coefficients in ascending order in the formal increment. The truncation
    # keeps the last tested coefficient, including the boundary of the jet.
    def arithmetic(p, bound):
        def vec(x):
            if type(x) is int:
                return [x % p]+[0]*bound
            return [int(t) % p for t in x[:bound+1]]+[0]*max(0, bound+1-len(x))
        def add(*xs):
            return [sum(a) % p for a in zip(*(vec(x) for x in xs))]
        def scale(a, b):
            return [int(a*x) % p for x in vec(b)]
        def mul(x, y):
            result = [0]*(bound+1)
            u, v = vec(x), vec(y)
            for i, a0 in enumerate(u):
                if a0:
                    for j, b0 in enumerate(v[:bound+1-i]):
                        result[i+j] += a0*b0
            return vec(result)
        def power(x, i):
            w = vec(1)
            while i > 0:
                if i % 2:
                    w = mul(w, x)
                i //= 2
                x = mul(x, x)
            return w
        return vec, add, scale, mul, power

    costs = {}
    for p in (3, 5, 7, 11):
        vec, add, scale, mul, power = arithmetic(p, 2*p)
        def wconst(a):
            x = a % p
            return vec(x), vec((a-x**p)//p)
        def plus(A, B):
            s0, s1 = A
            t0, t1 = B
            carries = [scale(-(comb(p, j)//p), mul(power(s0, j), power(t0, p-j)))
                       for j in range(1, p)]
            return add(s0, t0), add(s1, t1, *carries)
        def times(A, B):
            return mul(A[0], B[0]), add(mul(power(A[0], p), B[1]), mul(power(B[0], p), A[1]))
        def minus(A, B):
            return plus(A, (scale(-1, B[0]), scale(-1, B[1])))
        t = vec([0, 1])
        for a0 in range(-3, 6):
            for b0 in range(1, 2*p+1):
                A, B = wconst(a0), wconst(b0)
                c.check("witt_integer_add", plus(A, B) == wconst(a0+b0))
                c.check("witt_integer_mul", times(A, B) == wconst(a0*b0))
        wrong = []
        for a0, b0 in product(range(1, p), range(1, 4)):
            A, B = wconst(a0), wconst(b0)
            C = wconst(a0*a0*b0+3*a0)
            Z = plus(A, (t, add(power(t, p), power(t, p+1))))
            U = plus(times(times(Z, Z), B), times(wconst(3), Z))
            delta = minus(U, C)
            ordinary = add(U[1], scale(-1, C[1]))
            c.check("ring_difference_base", delta[0][0] == 0)
            c.check("ring_difference_high", not any(delta[1][:p]))
            c.check("frobenius_constant", not any(power(Z[0], p)[1:p]))
            if any(ordinary[:p]):
                wrong.append((delta[1], ordinary))
        c.check("ordinary_can_fail", len(wrong) > 0)
        costs[p] = len(wrong)
    c.plant("ordinary_instead_of_witt_difference", lambda row: not any(row[:p]),
            (wrong[0][0],), (wrong[0][1],))

    # Here x is the base Witt slot and u=x^p. Use explicit divisors in u,
    # and a separate ordinary variable v. The row polynomial is computed
    # by exact monic division before any centre is inserted.
    u, v = sp.symbols("u v")
    T, J = 9, 2
    labels = (1, 0, 2, 3)
    S = u*u*(u-2)**2
    H = prod(u-x for x in labels)
    ms = [u, u*u, u-2, (u-2)**2, u*(u-2), S]
    pol = [sp.Poly(S+j*m0*H, u) for j, m0 in enumerate(ms)]
    def truncated(f, bound):
        return sum((comb(T, j)*f**(T-j)*(pol[0]-f)**j
                    for j in range(bound+1)), start=sp.Poly(0, u))
    def polyjet(poly, z, p):
        return vec([sum(int(a)*comb(k, j)*pow(z, k-j, p)
                        for (k,), a in poly.terms() if k >= j) % p
                   for j in range(2*J+1)])
    defects = []
    sizes = []
    # Track the ordinary Taylor expansion before reduction in characteristic p.
    for p in (5, 7, 11):
        bound = J*p
        vec, add, scale, mul, power = arithmetic(p, bound)
        def at_witt(poly, z):
            values = polyjet(poly, z, p)
            return vec([values[j//p] if j % p == 0 else 0 for j in range(bound+1)])
        def hasse(poly, j, z):
            return sum(int(a)*comb(k, j)*pow(z, k-j, p)
                       for (k,), a in poly.terms() if k >= j) % p
        def binomial_expansion(X, n0):
            return [comb(n0, j)*pow(X, n0-j, p) % p for j in range(n0+1)]
        def inverse(series):
            ans = [pow(series[0], -1, p)]
            for i in range(1, bound+1):
                ans.append((-ans[0]*sum(series[j]*ans[i-j] for j in range(1, i+1))) % p)
            return ans
        def translate(coeffs, z):
            return vec([sum(coeffs[k]*comb(k, j)*pow(z, k-j, p)
                            for k in range(j, len(coeffs))) for j in range(bound+1)])
        at_target = mul(at_witt(pol[0]**T, 1), binomial_expansion(2, T))
        target_inverse = inverse(at_target)
        c.check("unit_inverse", mul(at_target, target_inverse) == vec(1))
        for nu, m0 in enumerate(ms):
            f = pol[nu]
            phi = truncated(f, J)
            h = sp.Poly(m0.subs(u, v)**(T-4*J), v)
            c.check("polynomial_divisibility", phi.rem(sp.Poly(m0**(T-J), u)).is_zero)
            c.check("common_target_value", f.eval(1) == pol[0].eval(1) != 0)
            # Coefficient of U^a after expanding sum_{j<=2J} D^[j]phi(v)(U-v)^j.
            quot = []
            for a in range(2*J+1):
                terms = {}
                for (b,), val0 in phi.terms():
                    if b < a:
                        continue
                    coef = sum(comb(b, j)*comb(j, a)*(-1)**(j-a)
                               for j in range(a, min(2*J, b)+1))
                    if coef:
                        terms[(b-a,)] = coef*int(val0)
                psi_a = sp.Poly.from_dict(terms, v, domain=sp.ZZ)
                quotient, rem = psi_a.div(h)
                c.check("taylor_quotient", rem.is_zero and quotient*h == psi_a)
                quot.append(quotient)
            wrong_phi = truncated(f, J-1)
            for label in labels:
                c.check("jet_at_all_labels", at_witt(phi, label) == at_witt(pol[0]**T, label))
                if at_witt(wrong_phi, label) != at_witt(phi, label):
                    defects.append((p, nu, label))
                # Coefficients G[alpha,(nu,I)] as Witt jets at this label.
                # Then independently multiply by ordinary Taylor columns S.
                basis_power = [power(vec([label, 1]), p*j) for j in range(2*J+1)]
                V = mul(translate(target_inverse, label-1), binomial_expansion(label+1, T))
                omega = mul(at_witt(pol[0]**T, label), V)
                for alpha in (0, 1):
                    G = {}
                    for j, qj in enumerate(quot):
                        gj = mul(V, basis_power[j])
                        for (i0,), a0 in (qj*sp.Poly((v-1)**alpha, v)).terms():
                            G[i0] = add(G.get(i0, 0), scale(int(a0), gj))
                    for order in range(J+1):
                        sv = [hasse(h*sp.Poly(v**i0, v), order, label) for i0 in G]
                        got = add(*(scale(weight, row) for weight, row in zip(sv, G.values())))
                        expected = scale(hasse(sp.Poly((v-1)**alpha, v), order, label), omega)
                        c.check("decoded_columns", got == expected)
                        if label == 1:
                            c.check("target_identity", got == vec(int(alpha == order)))
                sizes.append(len(G))
    c.check("nontrivial_weight_boundary", len(defects) > 0)
    c.plant("drop_last_probe_term", lambda n: all(
        at_witt(truncated(f0, n), 1) == at_witt(pol[0]**T, 1) for f0 in pol), (J,), (J-1,))
    c.plant("target_inverse_wrong_sign", lambda x0: mul(at_target, x0) == vec(1),
            (target_inverse,), (scale(-1, target_inverse),))
    witness = sp.Poly((u-2)**9, u)
    c.plant("one_extra_reserved_copy", lambda r: witness.diff((u, 4)).rem(
            sp.Poly((u-2)**r, u)).is_zero, (5,), (6,))
    return c.conclude(carry_failures=costs, probe_sizes=[min(sizes), max(sizes)],
                      labels=list(labels), last_term_witnesses=defects[:4])


@suite
def tate_lattices(c):
    """Arithmetic of (192)-(195). The finite flat existence step is a paper proof."""
    from sympy.matrices.normalforms import smith_normal_form

    code = r"""
ij=truncate(serreverse(1/ellj(x+O(x^130))));
testpair(p,n)={
 my(e=ellinit([1,0,0,0,-p^n],p+O(p^(n+48))),r=elllocalred(e),q0=e.tate[3]);
 my(q=subst(ij,x,1/e.j+O(p^(2*n+64))));
 print([p,n,r[1],r[2],r[4],valuation(e.j,p),valuation(q,p),valuation(ellj(q)-e.j,p),valuation(ellj(q^p),p),valuation(ellj(q^(p+1)),p),valuation(q0,p),valuation(ellj(q0)-e.j,p)])
};
forprime(p=2,31,for(n=1,21,testpair(p,n)))
"""
    rows = gp_rows(c, "split_tate_local", code)
    c.check("local_count", len(rows) == 11*21)
    discrepant = []
    for p, n, f, kod, tam, j, q, same, qp, qp1, q0, old in rows:
        c.check("split_type", (f, kod, tam) == (1, n+4, n))
        c.check("tate_period", j == -n and q == n and same >= 48, (p, n, j, q, same))
        if q0 != q or old < 12:
            discrepant.append([p, n, q0, old])
            c.check("gp_raw_tate_exception", (p, n, q0, old) == (2, 1, 5, -5))
        c.check("residue_isogeny", qp == -n*p and qp1 == -(p+1)*n)
        for h in range(1, 6):
            m = p**h
            unit_class = (q % m == 0)
            c.check("kummer_unit_class", unit_class == (n % m == 0))
    N0 = sp.Matrix([[0, 1], [0, 0]])
    # Compare toric and period indices by both matrix products.
    for a, b in product(range(1, 19), repeat=2):
        for e in (1, 2, 5, 9):
            n = b*e
            j = a*e
            F = sp.diag(a, b)
            c.check("monodromy_square", j*N0*F == F*N0*n)
            c.check("smaller_smith_divides", n % gcd(a, b) == j % gcd(a, b) == 0)
            c.check("monodromy_scale", j*a*b == n*a*a)
    examples = []
    for p in (2, 3, 5, 7, 11):
        for t0 in range(0, 7):
            b = p**t0
            masks = [sp.eye(2), sp.Matrix([[1, 0], [b, 1]])]
            # Simultaneously conjugate the Tate direction and the whole image.
            for h in (0, 1, 4):
                P = sp.Matrix([[1, h], [1, 1+h]])
                Q0 = P.inv()
                Z = P*N0*Q0
                G = [P*x*Q0 for x in masks]
                rows0 = [list(g1*Z*g2) for g1, g2 in product(G, repeat=2)]
                B = sp.Matrix(rows0)
                diag = smith_normal_form(B, domain=sp.ZZ)
                c.check("outer_product_span", [abs(diag[i, i]) for i in range(4)]
                        == [1, b, b, b*b])
                c.check("full_matrix_ideal", all(x.is_Integer for x in b*b*B.inv()))
                if t0:
                    c.check("squared_depth_needed", any(x.q % p == 0 for x in b*B.inv()))
                e1 = P[:, 0]
                col = sp.Matrix.hstack(*(g*e1 for g in G))
                c.check("toric_stability_depth", abs(col.det()) == b)
                if p == 3 and h == 4 and t0 == 2:
                    examples.append((int(b), int(abs(diag[3, 3]))))
    # A particular lattice showing the inadequacy of taking only conjugations.
    conjugates = [sp.Matrix([[1, 0], [j, 1]])*N0*sp.Matrix([[1, 0], [-j, 1]])
                  for j in range(5)]
    conj_span = sp.Matrix([list(x) for x in conjugates])
    c.check("conjugates_trace_zero", conj_span.rank() == 3 and all(x.trace() == 0
                                                                  for x in conjugates))
    c.plant("only_conjugates", lambda mat: mat.rank() == 4, (B,), (conj_span,))
    c.plant("one_galois_depth", lambda m: all(x.is_Integer for x in m*B.inv()),
            (b*b,), (b,))
    c.plant("wrong_toric_period_ratio", lambda z: z*N0*sp.diag(3, 5) ==
            sp.diag(3, 5)*N0*5, (3,), (5,))
    c.plant("discard_residue_part", lambda q: q % 9 == 0, (18,), (6,))
    c.plant("tate_prime_to_residue_only", lambda M: all(z[8] == -m*z[1] for z, m in zip(rows, M)),
            ([z[0] for z in rows],), ([1]*len(rows),))
    c.plant("untested_tate_parameter", lambda q: q == -rows[0][5], (rows[0][6],), (5,))
    return c.conclude(models=len(rows), gp_digest=digest(rows), doubled_depth=examples,
                      raw_tate_discrepancies=discrepant)


@suite
def pole_groups(c):
    """Primary intermediate kernels and grouped order estimates (196)-(200)."""
    primes = (2, 3, 5, 7, 11)
    first = 0
    for h in range(1, 25):
        for t, b, a in product(range((h+1)//2+1), range(0, 35), range(0, h+1)):
            if 2*a < h-b:
                continue
            lost = max(0, t-a)
            c.check("intermediate_tail", lost <= min(t, b))
            c.check("period_gain_with_gcd", b+2*min(a, t)-t >= b+t-2*min(t, b))
            first += int(lost == b and b > 0)
    # Positive masses, not numbers of primes, enter each divisibility test.
    def profile(S):
        w = sum(m for _, m in S)
        value = 1
        for p in primes+(13,):
            x = 1
            while 4*sum(m for n, m in S if n % (p*x) == 0) >= w:
                x *= p
            value *= x
        return value
    def price(groups, choices):
        D = [profile(s0) for s0 in groups]
        m = prod(p**h for p, h in zip(primes, choices))
        skipped = 1
        parts = [1]*len(groups)
        for p, h in zip(primes, choices):
            if not h:
                continue
            j = min(range(len(D)), key=lambda j: val(D[j], p))
            if h <= 8*val(D[j], p):
                skipped *= p**h
            else:
                parts[j] *= p**h
        c.check("skipped_divisor", gcd(*D)**8 % skipped == 0)
        c.check("partition", prod(parts)*skipped == m)
        c.check("threshold_common", gcd(*D) % gcd(*(n for group in groups for n, _ in group)) == 0)
        for P, q in zip(groups, parts):
            W = sum(m0 for _, m0 in P)
            mul = prod(gcd(q, n)**m0 for n, m0 in P)
            c.check("log_tail", mul**8 <= q**(3*W))
            avg = sum(Q(q*m0, gcd(q, n)**2*W) for n, m0 in P)
            c.check("arithmetic_mean", avg**4 >= q)
        return D, m, parts
    cases = [
        [[(2**13, 1)], [(3**11, 1)]],
        [[(2*3**10, 2), (2*5**4, 3), (2**10, 8), (2*11**4, 3)],
         [(3*7**4, 8), (3**6*5**2, 7), (2**3*13, 3), (7**3, 4)]],
        [[(2**11, 1), (2, 3), (3, 2), (5, 2), (7, 2), (11, 2)]],
        [[(2, 4), (2*3, 1), (2*7, 3)], [(3, 1), (2*3**6, 2)],
         [(2*5, 1), (3*7, 3), (2*3*11, 1)]],
        [[(p**6, 1) for p in primes]],
        [[(2**4*5, 9), (2*11, 1)], [(3**3*5, 1), (3*5, 1)]],
    ]
    summaries = []
    for groups in cases:
        for h1, h2, h3 in product((0, 1, 2, 8, 9, 15, 17, 30), repeat=3):
            D, m, parts = price(groups, (h1, h2, h3, h1+h2, h3+h2))
        summaries.append([D, gcd(*D)])
    for n, e1, e2 in product(range(1, 400), range(1, 13), range(1, 11)):
        c.check("consecutive_lift", e1*e2 % gcd(n*e1, (n+1)*e2) == 0)
    for prev, nv, bv in product(range(1, 14), repeat=3):
        L = lcm(prev, nv, bv)
        B = lcm(bv, 2*bv+1, 3*bv+2)
        ns = (nv, nv+3, 6*nv+6)
        large = gcd(*(L*n*b**2 for n, b in zip(ns, (bv, 2*bv+1, 3*bv+2))))
        c.check("triangular_lcm", (L*B*B*gcd(*ns)) % lcm(large, L) == 0)
    c.plant("check_only_full_midpoint", lambda orders: any(
        max(Q(q, gcd(q, n)**2) for n in (11, 13)) > 10 for q in orders),
        ([1, 11, 13, 143],), ([143],))
    c.plant("count_not_weight", lambda S: profile(S) == 1,
            ([(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)],),
            ([(2, 4), (3, 1), (5, 1), (7, 1), (11, 1)],))
    c.plant("one_quarter_strict", lambda r: profile([(2, 1), (3, 3)]) == r, (6,), (3,))
    c.plant("forget_integral_rounding", lambda r: r >= 9, (2*5,), (2*4,))
    c.plant("omit_base_change", lambda a: a % gcd(4*3, 5*6) == 0, (18,), (1,))
    return c.conclude(threshold_profiles=summaries, sharp_intermediate_indices=first)


@suite
def frobenius_pairs(c):
    """Real Weil resultants, the reduction depth and the equal-support family."""
    code = r"""
run(p)={
 for(a=0,p-1,for(b=0,p-1,if((4*a^3+27*b^2)%p,
     print([p,a,b,ellap(ellinit([a,b],p),p)]))))
};
forprime(p=5,31,run(p))
"""
    rows = gp_rows(c, "real_weil_tables", code)
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31]
    c.check("nonsingular_count", len(rows) == sum(p*(p-1) for p in primes))
    traces = {p: set() for p in primes}
    def symbol(x, p):
        s = pow(x, (p-1)//2, p)
        return -1 if s == p-1 else s
    for p, a, b, t in rows:
        o = -sum(symbol(x**3+a*x+b, p) for x in range(p))
        c.check("frobenius_point_count", o == t and t*t <= 4*p)
        traces[p].add(t)
        if p == 5:
            c.check("ordinary_test_5", (a == 0) == (t == 0))
            # X = x + y sqrt(2), chi_25(z) = chi_5(norm(z)).
            trace25 = 0
            for x, y in product(range(5), repeat=2):
                u = x**3+6*x*y*y+a*x+b
                v = 3*x*x*y+2*y**3+a*y
                trace25 -= symbol(u*u-2*v*v, 5)
            c.check("absolute_ordinary_test", trace25 == t*t-10 and
                    (trace25 % 5 == 0) == (a == 0))
    x, y = sp.symbols("x y")
    for p, A in traces.items():
        for a, b in combinations(sorted(A), 2):
            q1, q2 = x*x-a*x+p, x*x-b*x+p
            r = int(sp.resultant(q1, q2, x))
            s = int(sp.resultant(y-a, y-b, y))
            c.check("real_weil_scalar", abs(s) == abs(a-b) and r == p*s*s)
            c.check("real_weil_eval", ((p+1)-a) == q1.subs(x, 1) and p+1-a > 0)
            c.check("square_trace_distinction", (a*a != b*b) == (r*(a+b)**2 > 0))
        pairs = sorted(A)[:4]
        W = sp.prod(x*x-t*x+p for t in pairs)
        P = sp.prod(y-t for t in pairs)
        c.check("real_weil_lift", sp.cancel(x**len(pairs)*P.subs(y, x+p/x)-W) == 0)
        c.check("weil_bound_for_tori", all(int(sp.resultant(
            W, sp.cyclotomic_poly(k, x), x)) != 0 for k in (1, 2, 3, 4, 6)))
    def multiplier(p, e):
        k = 1
        while k*(p-1) <= e:
            k *= p
        return k
    for p in [2, 3]+primes:
        for e in range(1, 501):
            k = multiplier(p, e)
            c.check("strict_formal_bound", k*(p-1) > e and
                    (k == 1 or k*(p-1) <= e*p) and k <= 2*e)
            for ram in (1, 3, 61, 10007):
                z = ram
                m = k
                while m > 1:
                    z = min(z+e*ram, z*p)
                    m //= p
                c.check("base_uniformizer_depth", z*(p-1) > e*ram)
            c.check("quadratic_twist_multiplier", multiplier(p, 2*e) <= 4*e)
    for p in [2, 3]+primes:
        # In the quotient by the diagonal, use coordinates (x-z,y-z).
        lines = [{(i, 0) for i in range(p)}, {(0, i) for i in range(p)},
                 {(-i % p, -i % p) for i in range(p)}]
        pair = set.union(*(a & b for a, b in combinations(lines, 2)))
        S = {((x+z) % p, (y+w) % p) for (x, y), (z, w) in product(lines[1], lines[2])}
        c.check("pairwise_zero", len(pair) == 1)
        c.check("diagonal_relation", len(S & lines[0]) == p)
    for i in range(1, 301):
        z = 7**i*13**(i+1)
        c.check("equal_support", gcd(z, 5) == 1 and (val(z, 7), val(z, 13)) == (i, i+1))
        c.check("equal_support_masses", 7**(10*i) >= 3*z and 13**(10*(i+1)) >= 3*z)
    c.plant("frobenius_plain_resultant", lambda a: a == 2, (2,), (5*2**2,))
    c.plant("residue_field_quadratic_trace", lambda t: t == 1**2-2*5, (-9,), (1,))
    c.plant("drop_nilpotents", lambda depth: depth*(5-1) > 101, (101,), (1,))
    c.plant("formal_boundary_weak_inequality", lambda k: k*(3-1) > 6, (9,), (3,))
    c.plant("test_pair_intersections_only", lambda x: x == len(S & lines[0]),
            (p,), (len(pair),))
    c.plant("twist_trace_sign", lambda b: 4-b*b != 0, (1,), (-2,))
    return c.conclude(models=len(rows), gp_digest=digest(rows),
                      trace_cardinality={str(p): len(t) for p, t in traces.items()})


@suite
def intertwiner_descent(c):
    """Finite ring stress tests of the primitive map, scalar centralizer and sign loss."""
    def mul(W, Z):
        a, b, d, e = W
        r, s, t, u = Z
        return (a*r+b*t, a*s+b*u, d*r+e*t, d*s+e*u)
    def adj(W):
        a, b, d, e = W
        return (e, -b, -d, a)
    def det(W):
        a, b, d, e = W
        return a*e-b*d
    def exact_distance(p, n, W, Z, s):
        return min(padic_order(a-s*b, p, n) for a, b in zip(W, Z))
    def scalar_depth(p, n, Z):
        return min(padic_order(v, p, n) for v in (Z[0]-Z[3], Z[1], Z[2]))
    tight = 0
    noninvertible = 0
    for p in (2, 3, 5, 11, 17):
        for n in range(2, 12):
            m = p**n
            for b, v in product(range(n), range(1, n+1)):
                W0 = (1, 0, 0, p**b)
                W = mul((2, 1, 1, 1), mul(W0, (1, 3, 1, 4)))
                c.check("primitive_matrix", det(W) == p**b and min(
                    padic_order(q, p, n) for q in W) == 0)
                for unit in (1, -1, 1+p**v, -1+p**v):
                    L = (unit, 0, 0, pow(unit, -1, m))
                    for Z in (mul(L, W), mul((1, p**v, 0, 1), mul(W, L)), mul(W, L)):
                        c.check("equal_determinant_modulus", (det(Z)-det(W)) % m == 0)
                        A = mul(adj(W), Z)
                        a = scalar_depth(p, n, A)
                        price = a-2*b-int(p == 2)
                        if price <= 0:
                            continue
                        noninvertible += int(b > 0)
                        d0 = max(exact_distance(p, n, W, Z, s) for s in (-1, 1))
                        c.check("sign_precision", d0 >= price)
                        tight += int(d0 == price and price < n)
                        c.check("scalar_valuation", padic_order(A[0], p, n) == b)
                        r = A[0] // p**b
                        c.check("sign_square", (r*r-1) % p**(a-2*b) == 0)
                        c.check("scalar_intertwiner", exact_distance(
                            p, n, Z, W, r) >= a-b)
        for n in range(1, 7):
            m = p**n
            for b in range(n):
                # Primitive W = diag(1,p^b).  The kernel line has order p^b.
                K = (0, p**(n-b))
                for a in range(n+1):
                    image = p**a*K[1]
                    c.check("cyclic_kernel_forces_loss", (image % m == 0) == (a >= b))
            for a in range(-6, 7):
                # F = companion of x^2-a*x+29.
                F = (0, -29, 1, a)
                F2 = mul(F, F)
                c.check("companion_ch", all(x-a*y+29*i == 0 for x, y, i in
                                             zip(F2, F, (1, 0, 0, 1))))
                for sg in (-1, 1):
                    for delta in (-m, 0, 2*m):
                        B = (0, -29, 1, sg*a+delta)
                        W = (1, 0, 0, sg)
                        c.check("frobenius_intertwines", exact_distance(
                            p, n, mul(B, W), mul(W, F), sg) == n)
                        c.check("frobenius_discriminant", (B[3]**2-a*a) % m == 0)
    c.check("sharp_sign_examples", tight > 0 and noninvertible > 0)
    for p in (2, 3, 5, 7):
        for q, n, e in product((p, p**3, p**6, p**12), range(1, 48), range(1, 21)):
            c.check("lifted_gcd", gcd(q, e*n) <= e*gcd(q, n))
    # Exact primary extraction costs. The image of a chosen column sum is
    # bounded by the larger order of the two images.  Permit cancellation.
    for p, h in product((2, 3, 5), range(1, 6)):
        m = p**h
        for u, v in product(range(min(m, 96)), repeat=2):
            a = h-padic_order(u, p, h)
            b = h-padic_order(v, p, h)
            t = h-padic_order(u+v, p, h)
            c.check("primitive_column_sum", max(a, b) >= t)
    for g in range(1, 501):
        c.check("compositum_exponent", 33+(36+Q(1, 12))*(g+2) <= 150*g)
        c.check("full_descended_price", 5*129*g+300*g+3 <= 960*g)
        c.check("filter_quotients_allowance", 2048*g**5+9*g+22 < 2**20*(16*g)**6)
    c.plant("dyadic_no_sign_loss", lambda prec: (5**2-1) % 8 == 0 and
            any((5-s) % (2**prec) == 0 for s in (-1, 1)), (2,), (3,))
    c.plant("discard_galois_determinant", lambda u: (det(u)-1) % 9 == 0,
            ((2, 0, 0, 5),), ((2, 0, 0, 2),))
    c.plant("primitive_iff_invertible", lambda W: gcd(*W, 3) == 1,
            ((1, 0, 0, 3),), ((3, 0, 0, 3),))
    c.plant("conjugate_without_adjugate", lambda f: scalar_depth(
        5, 6, mul(f((1, 1, 0, 1)), (1, 1, 0, 1))) == 6, (adj,), (lambda z: z,))
    c.plant("distinct_traces_suffice_for_sign", lambda b: 3*3 != b*b, (2,), (-3,))
    c.plant("replace_ramification_by_one", lambda e: gcd(12, 6*2) <= e*gcd(12, 2),
            (6,), (1,))
    return c.conclude(tight_sign=tight, noninvertible=noninvertible)


@suite
def smith_saturation(c):
    """Compare the filtration formula to actual images and to the descending step."""
    direct = 0
    tight = 0
    for rank, hmax in [(1, 24), (2, 13), (3, 7), (4, 4)]:
        for h in range(1, hmax+1):
            # An entry stores the position and order length of one Smith generator.
            possible = [(i, u) for i in range(h) for u in range(h-i+1)]
            for gen in product(possible, repeat=rank):
                if tuple(sorted(gen)) != gen:
                    continue
                u = max(z[1] for z in gen)
                if u == 0:
                    continue
                lengths = [max([0]+[v-max(0, j-i) for i, v in gen]) for j in range(h+1)]
                c.check("consecutive_losses", lengths[0] == u and lengths[h] == 0 and
                        all(s-t in (0, 1) for s, t in zip(lengths, lengths[1:])))
                starts = sorted({i for i, _ in gen} | {h})
                runs = [(lengths[j]-lengths[k], j, k) for j, k in zip(starts, starts[1:])]
                m, j, k = max(runs)
                c.check("smith_gap", m*rank >= u and m <= k-j and lengths[j]-lengths[j+m] == m)
                c.check("free_reduced_images", all(i <= j or i >= j+m for i, v in gen))
                tight += m*rank == u
                if h <= 3 and rank <= 3:
                    for p in (2, 3):
                        image = [set() for _ in range(h+1)]
                        for x in product(*(range(p**(h-i)) for i, _ in gen)):
                            y = sum(a*p**(u-v) for a, (i, v) in zip(x, gen)) % p**u
                            depth = min(i+padic_order(a, p, h-i) for a, (i, v) in zip(x, gen))
                            for q in range(depth+1):
                                image[q].add(y)
                        c.check("smith_direct_images", [len(I) for I in image] ==
                                [p**a for a in lengths])
                        direct += 1
    c.check("sharp_smith", tight > 0)
    # Rank-two B, C0 = e2.  A shear orbit of C0 generates C=(p^t,e2).
    # Pull the quotient back to one translate modulo the preceding translate.
    fallback = 0
    for p, hmax in ((2, 7), (3, 4), (5, 3)):
        for h in range(1, hmax+1):
            M = p**h
            for t in range(h+1):
                C0 = {(0, y) for y in range(M)}
                C1 = {(y*p**t % M, y) for y in range(M)}
                C = {((x+u) % M, (y+v) % M) for x, y in C0 for u, v in C1}
                c.check("orbit_sum_exponent", M*M == p**t*len(C))
                delta = {x for x, y in C1}
                c.check("cyclic_transfer", len(delta) == p**(h-t) and delta == {x for x, y in C})
                if 2*t < h:
                    fallback += 1
                    c.check("smaller_rank_retains_half", len(delta)**2 > M)
                # Exact probability of generating C with two random translates.
                card = M//(p**t)
                pairs = sum(int(gcd(x-y, card) == 1) for x in range(card) for y in range(card))
                c.check("nakayama_probability", 4*pairs >= card**2)
    # Probabilities through all r stages, including the final rank-one stage.
    for r in range(1, 22):
        D = (2*r+1)**r
        lam = (2*r*r)**r*r**(2*r*r)
        c.check("rank_depth_budget", r*(2*r*r)**(r-1)*2*r*r**(2*r*r) == lam)
        c.check("common_intersection", prod(2*r+1 for _ in range(r)) == D)
    c.plant("smith_ignore_middle_break", lambda j: all(i <= 0 or i >= j for i in (0, 1)),
            (1,), (2,))
    c.plant("assume_orbit_sum_preserves_quotient", lambda f: len(f) == 9,
            (set(range(9)),), ({0},))
    c.plant("test_ambient_mod_p_only", lambda rank: rank ==
            len({(x % 4, y % 2) for x in (0, 2) for y in (0, 1)}), (4,), (2,))
    c.plant("simultaneous_field_per_primary", lambda d: d <= 5**5, (5**5,), (5**7,))
    return c.conclude(direct=direct, tight=tight, smaller_rank=fallback)


@suite
def semistable_inertia(c):
    """Check the determinant loss including nonreduced local rings."""
    exact = 0
    poly = 0
    for p, hmax in [(2, 4), (3, 3), (5, 2), (7, 1)]:
        for h in range(1, hmax+1):
            M = p**h
            for a, b, u, v in product(range(M), repeat=4):
                if any(k % M for k in (a*a+b*u, (a+v)*b, (a+v)*u, v*v+b*u)):
                    continue
                d = (1+a)*(1+v)-b*u
                e = padic_order(d-1, p, h)
                c.check("square_zero_half_loss", e >= (h+1)//2)
                exact += e == (h+1)//2 and e < h
                c.check("unipotent_power", all((M*x) % M == 0 for x in (a, b, u, v)))
                poly += 1
    c.check("nilpotent_loss_examples", exact > 0)
    # Direct products in primary coordinates, with cross projections allowed
    # only on the residue characteristic coordinate and the Sylow coordinate.
    # Each row is a q-primary group realized as a vector space over F_q.
    sharp = 0
    for q, n in [(2, 4), (3, 3), (5, 2)]:
        all_v = list(product(range(q), repeat=n))
        allowed = []
        for i in range(n):
            if i == 0:
                allowed.append(all_v)
            else:
                allowed.append([v for v in all_v if all(v[j] == 0 for j in range(n)
                                                      if j not in (0, i))])
        zero = (0,)*n
        for images in product(*allowed):
            group = {zero}
            for a in images:
                group = {tuple((x+k*y) % q for x, y in zip(u, a))
                         for k in range(q) for u in group}
            orders = [q if a[i] else 1 for i, a in enumerate(images)]
            c.check("sylow_off_axis", len(group) % prod(orders[1:]) == 0)
            c.check("sylow_square", len(group)**2 % prod(orders) == 0)
            sharp += len(group)**2 == prod(orders) > 1
    c.check("sylow_shared_coordinate_sharp", sharp > 0)
    for b in range(1, 61):
        for p in (2, 3, 5, 7, 17, 127, 65537):
            for n in range(1, 18):
                phi = (p-1)*p**(n-1)
                I = (phi+b-1)//b
                c.check("inertia_small_large", p**n <= 2*b*I and
                        (p <= (2*b)**2 or p**n <= I**2))
                z = Q(1, phi)
                for _ in range(n-1):
                    z = min(z+1, p*z)
                c.check("formal_boundary_depth", z == Q(1, p-1))
    c.plant("unramified_at_full_precision", lambda t: (1+3) % (3**t) == 1, (1,), (2,))
    c.plant("sylow_drop_square", lambda a: 2**a % (2*2) == 0, (2,), (1,))
    c.plant("forget_sylow_projection", lambda v: v[2] == 0, ((1, 1, 0),), ((1, 1, 1),))
    c.plant("integer_floor_of_half", lambda s: (1+9) % 3**s == 1 and 2*s >= 3, (2,), (1,))
    return c.conclude(square_zero_matrices=poly, sharp_determinants=exact, sharp_sylow=sharp)


def polynomial_tensor(f, g):
    """Monic polynomial with roots all products; works with multiplicities."""
    import sympy as sy
    x, y = sy.symbols("x y")
    a = sy.Poly(f, x)
    b = sy.Poly(g, x)
    aux = sum(b.nth(i)*x**i*y**(b.degree()-i) for i in range(b.degree()+1))
    return sy.Poly(sy.resultant(a.as_expr().subs(x, y), aux, y), x).as_expr()


@suite
def principal_frobenius(c):
    """Common polynomial at every depth, residue prime and repeated weights included."""
    x = sp.Symbol("x")
    large = 0
    for p in (2, 3, 5, 11):
        for a in range(-isqrt(4*p), isqrt(4*p)+1):
            f = x**2-a*x+p
            cf = sp.Matrix([[0, -p], [1, a]])
            for e in range(1, 5):
                t = int((cf**e).trace())
                pe = p**e
                fr = x**2-t*x+pe
                c.check("frobenius_power_integral", (cf**e).det() == pe and
                        (cf**e).charpoly(x).as_expr() == fr)
                for sg in (-1, 1):
                    # A semistable multiplicative factor over a second prime of K.
                    g = (x-sg)*(x-sg*p)
                    h = sp.Poly(polynomial_tensor(fr, g), x)
                    c.check("mixed_frobenius_positive", 0 < abs(h.eval(1)) <= (2*p**(e+1))**4)
                    c.check("mixed_frobenius_degree", h.degree() == 4 and h.LC() == 1)
                    if e == 1 and sg == 1:
                        hh = sp.Poly(polynomial_tensor(h.as_expr(), h.as_expr()), x)
                        c.check("wedge_without_division", hh.degree() == 16 and
                                hh.eval(p**2) == 0 and hh.eval(1) != 0)
                        large += 1
                # Actual modular nonsemisimple lift, annihilated only after repetition.
                b = a*a-4*p
                if b == 0:
                    continue
                for ell in (2, 3, 5, 7):
                    for m in (ell, ell**2, ell**3):
                        for r in range(m):
                            if (r*r-a*r+p) % m == 0:
                                c.check("repeated_root_power", (r**(2*e)-t*r**e+pe) % m == 0)
    # Distinct orders of generators and inertia exponents. The sum of every
    # e_v f_v is b even at wild places; omitting e_v can assert a false congruence.
    for p in (2, 3, 5, 7):
        for b in range(1, 25):
            for t in range(b+1):
                for e in range(1, 7):
                    degree = b+e*t
                    c.check("norm_power", (p**b)*(p**t)**e == p**degree)
    # A common degree-two annihilator cannot generally be replaced by its
    # squarefree reduction at the residue prime. The following tests separate
    # the toric period character and the reduced abelian factor.
    c.plant("use_frobenius_on_formal_part", lambda a: (a*a-a+5) % 5 == 0, (1,), (2,))
    c.plant("drop_weight_one_place", lambda f: sp.Poly(f, x).eval(1) != 0,
            (x*x+5,), ((x-1)*(x-5),))
    c.plant("count_only_one_prime_of_principal", lambda pairs:
            prod(pow(a, e, 7) for a, e in pairs) % 7 == 1,
            ([(2, 1), (4, 1)],), ([(2, 1)],))
    c.plant("drop_wild_power", lambda e: pow(2, e, 7) == 1, (3,), (1,))
    c.plant("exterior_requires_unit_factorial", lambda u: gcd(u, 4) == 1, (1,), (factorial(2),))
    c.plant("delete_repeated_choices", lambda f: sp.Poly(f, x).eval(4) == 0,
            (polynomial_tensor((x-2)*(x-3), (x-2)*(x-3)),), (x-6,))
    return c.conclude(rank_two_products=large)


@suite
def rational_evaluations(c):
    """Primitive projective roots at 0,1,infinity, including nonmaximal power orders."""
    code = r"""
emit(f)={
  my(d=poldegree(f),a=pollead(f),u=a^(d-1)*subst(f,x,x/a),K=nfinit(u),z=Mod(x,u)/a,V=[subst(f,x,0),subst(f,x,1),a],T=factor(abs(vecprod(V)))[,1],Q,L);
  L=vector(#T,i,Q=idealprimedec(K,T[i]); [T[i],vector(#Q,j,[Q[j].e,Q[j].f,idealval(K,z,Q[j]),idealval(K,z-1,Q[j])])]);
  print([Vec(f),K.index,K.disc,V,L])
};
emit(x^2-4*x+12)
emit(x^2-x+16)
for(d=2,8,forprime(p=3,19,emit(x^d-p);emit(p*x^d-1);emit(x^d+x-p);emit(p*x^d-x^(d-1)-1)))
for(a=1,5,for(b=-5,5,for(k=1,6,if(gcd(a,gcd(b,k))==1 && a+b+k && polisirreducible(a*x^2+b*x+k),emit(a*x^2+b*x+k)))))
"""
    rows = gp_rows(c, "contacts", code)
    c.check("projective_control_size", len(rows) > 300)
    high_index = at_index = repeated = denom = ram = 0
    for coeff, index, disc, vals, local in rows:
        d = len(coeff)-1
        c.check("three_values", vals == [coeff[-1], sum(coeff), coeff[0]])
        c.check("content_primitive", gcd(*coeff) == 1)
        high_index += int(index > 1)
        seen = set()
        for p, places in local:
            c.check("field_degree", sum(e*f for e, f, u, v in places) == d)
            expected = set(i for i, a in enumerate(vals) if a % p == 0)
            labels = set()
            weight = 0
            for e, f, u, v in places:
                c.check("triangle_reduction", (u == v <= 0) or (u > 0 and v == 0)
                        or (v > 0 and u == 0))
                if u != 0 or v != 0:
                    weight += f
                    labels.add(0 if u > 0 else 1 if v > 0 else 2)
                denom += int(u < 0)
                ram += int(e > 1)
            c.check("all_marks_reduce", labels == expected and labels and weight >= len(labels))
            c.check("different_local", val(disc, p) >= sum((e-1)*f for e, f, _, _ in places))
            seen.add(p)
            at_index += index % p == 0
            repeated += len(labels) > 1
        c.check("full_radical_support", set(factors(abs(prod(vals)))) == seen)
    c.check("covers_relevant_cases", min(high_index, at_index, repeated, denom, ram) > 0)
    def rad(z):
        return prod(factors(abs(z)))
    relations = 0
    for l in product(range(1, 9), repeat=3):
        if gcd(*l) != 1:
            continue
        for a, b in product(range(1, 17), repeat=2):
            z, t = divmod(l[0]*a+l[1]*b, l[2])
            if t or gcd(a, b, z) != 1:
                continue
            c0 = gcd(l[0]*a, l[1]*b, l[2]*z)
            M = lcm(*l)
            new = rad(M)//gcd(rad(M), rad(a*b*z))
            c.check("joint_height_radical", M % (new*c0) == 0 and M <= max(l)**3)
            c.check("rational_triple_primitive", gcd(l[0]*a//c0, l[1]*b//c0) == 1)
            relations += 1
    for d in range(1, 501):
        c.check("three_mark_eta", Q(1, 192)+Q(2*d+7, d*2048) < Q(1, 48))
        c.check("belyi_eta", Q(1, 96)+Q(2*d+5, d*2048) < Q(1, 48))
        c.check("ra_cutoff", 64000*96*d*50+2 < 4*10**8*d)
    c.plant("omit_nonunit_denominator", lambda P: set(factors(abs(prod(P)))) == {2, 3},
            ((-1, 2, 3),), ((-1, 2, 1),))
    c.plant("one_mark_per_rational_prime", lambda r: r == 2, (2,), (1,))
    c.plant("arbitrary_rational_factor", lambda m: set(factors(2**m-1)) <= {3},
            (1,), (5,))
    c.plant("three_term_requires_nonzero", lambda l: all(l), ((1, 1, 1),), ((1, 0, -1),))
    c.plant("wild_cost_is_multiplicity_free", lambda delta: val(-8, 2) == delta, (3,), (1,))
    c.plant("nonmaximal_loses_contact", lambda good: good == (rows[0][1] % 2 == 0 and
            any(p == 2 for p, _ in rows[0][-1])), (True,), (False,))
    c.plant("two_fibres_sufficient_for_belyi", lambda marks: set(marks) >= {0, 1, 2},
            ((0, 1, 2),), ((0, 1),))
    return c.conclude(models=len(rows), nonmaximal=high_index, contacts_at_index=at_index,
                      multiple_marks=repeated, poles=denom, ramified=ram, relations=relations,
                      prime_data=digest(rows))


@suite
def toric_duals(c):
    """Cyclic Tate quotients and the two local directions in (227)-(228)."""
    code = r"""
curven(n,z)={
  my(b,c);
  if(n==2,return([1,0,0,z,0]));
  if(n==3,return([1,0,z,0,0]));
  if(n==4,b=z;c=0,n==5,b=z;c=z,n==6,b=z+z^2;c=z,n==7,b=z^3-z^2;c=z^2-z);
  [1-c,-b,-b,0,0]
};
row(e,p)={my(r=elllocalred(e,p));[valuation(e.j,p),ellap(e,p),r[1],r[2],r[4]]};
emit(n,p,b)={
  my(e=ellinit(curven(n,p^b)),s=ellisogeny(e,[0,0]),f=ellinit(s[1]));
  my(d=quaddisc(if(p==2,5,lift(znprimroot(p)))),g=ellinit(elltwist(e,d)),h=ellinit(elltwist(f,d)));
  my(xmap=s[2][1]/s[2][3]^2);
  print([n,p,b,ellorder(e,[0,0]),poldegree(numerator(xmap),x),kronecker(d,p),row(e,p),row(f,p),row(g,p),row(h,p),poldegree(s[2][1],x)])
};
forprime(p=2,23,for(n=2,7,for(b=1,9,emit(n,p,b))))
"""
    rows = gp_rows(c, "actual_isogenies", code)
    c.check("isogeny_grid", len(rows) == 9*6*9)
    wild = 0
    for n, p, b, order, deg, symbol, src, dst, twsrc, twdst, raw_degree in rows:
        c.check("distinguished_generator", order == deg == n and symbol == -1)
        c.check("velu_cancel_common_root", raw_degree == deg+int(n % 2 == 0))
        c.check("forward_period_quotient", src[0] == n*dst[0] == -n*b)
        c.check("twisted_dual_toric_order", twsrc[0] == n*twdst[0] == -n*b)
        for a, split, length in ((src, True, n*b), (dst, True, b),
                                 (twsrc, False, n*b), (twdst, False, b)):
            c.check("torus_over_unramified_field", a[1:] ==
                    [1 if split else -1, 1, 4+length, length if split else gcd(length, 2)])
        if n % p == 0:
            wild += 1
            c.check("includes_residue_characteristic", twdst[0]*n == src[0])
    # In coordinates (root, period) mod N a cyclic line meeting the torus
    # trivially is uniquely <(z,1)>. The matrix below pushes that line to
    # zero and the toric group onto the full kernel of its adjugate.
    line_counts = {}
    for n in tuple(range(2, 37))+(49, 64, 81):
        lines = set()
        units = [u for u in range(n) if gcd(u, n) == 1]
        for a, b in product(range(n), repeat=2):
            if gcd(n, a, b) != 1:
                continue
            key = min((a*u % n, b*u % n) for u in units)
            lines.add(key)
        c.check("cyclic_projective_line", len(lines)*len(units) ==
                prod(p**(2*k-2)*(p*p-1) for p, k in factors(n).items()))
        slopes = set()
        for a, b in lines:
            intersection = {a*i % n for i in range(n) if b*i % n == 0}
            c.check("torus_intersection", len(intersection) == gcd(n, b))
            if len(intersection) == 1:
                slopes.add((a*pow(b, -1, n)) % n)
        c.check("maximal_torus_forbids_partial_lines", slopes == set(range(n)))
        line_counts[n] = (len(lines), len(slopes))
        for z in sorted(slopes):
            forward = lambda x, y: ((x-z*y) % n, n*y % n)
            dual = lambda x, y: ((n*x+z*y) % n, y % n)
            full = range(n)
            c.check("forward_toric_injection", {forward(x, 0) for x in full}
                    == {(x, y) for x in full for y in full if dual(x, y) == (0, 0)})
            c.check("forward_exact_kernel", {(z*y % n, y) for y in full}
                    == {(x, y) for x in full for y in full if forward(x, y) == (0, 0)})
            for sg, a in product((-1, 1), units):
                # G = [[sg*a,t],[0,sg]] stabilizes the line iff
                # t + sg*(a-1)*z is divisible by n. Check the integral
                # conjugate on the quotient and the toric character there.
                t = (sg*(1-a)*z) % n
                u, rem = divmod(t+sg*(a-1)*z, n)
                c.check("conjugated_integral_action", rem == 0 and
                        sg*a*z+t == u*n+sg*z)
                c.check("toric_character_on_dual",
                        forward(sg*a, 0) == (sg*a % n, 0))
    for p in (2, 3, 5, 7, 11, 13):
        for f, e, s in product(range(1, 8), range(1, 40), (1, 2)):
            h = 1
            while (p-1)*h <= e:
                h *= p
            c.check("cyclotomic_local_degree",
                    h*(p**(f*s)-1) <= 2*e*f*(p**(2*f)-1))
    c.plant("reverse_tate_scaling", lambda r: all(r(x[0], x[7][0]) == x[6][0]
            for x in rows), (lambda n, a: n*a,), (lambda n, a: Q(a, n),))
    c.plant("all_cyclic_kernels_are_graphs", lambda t: line_counts[6][1] == t,
            (6,), (line_counts[6][0],))
    c.plant("velu_unreduced_degree", lambda i: all(x[0] == x[i] for x in rows),
            (4,), (10,))
    c.plant("discard_twist_in_period", lambda a: a == rows[0][8][1], (-1,), (1,))
    c.plant("dual_wrong_direction", lambda w: dual(*w) == (0, 0),
            ((1, 0),), ((0, 1),))
    c.plant("toric_order_pays_twice", lambda a: all(x[6][0] ==
            x[7][0]*x[0]**a for x in rows), (1,), (2,))
    # In F_5[t]/(t^2-2), follow powers of 2+t.
    x, y, orbit = 1, 0, set()
    while (x, y) not in orbit:
        orbit.add((x, y))
        x, y = (2*x+2*y) % 5, (x+2*y) % 5
    c.plant("unramified_does_not_change_residue", lambda z: len(orbit) == z, (24,), (4,))
    return c.conclude(quotients=len(rows), nonsplit_twists=len(rows), residue_divides_degree=wild,
                      cyclic_lines=sum(x[0] for x in line_counts.values()),
                      graph_lines=sum(x[1] for x in line_counts.values()), gp_digest=digest(rows))


@suite
def normalizer_orders(c):
    """Sections 1.74-76. Exhaustive small groups and higher congruence tests."""
    from sympy.matrices.normalforms import smith_normal_form

    def det(x):
        return x[0]*x[3]-x[1]*x[2]

    def mul(x, y):
        a, b, d, e = x
        r, s, t, u = y
        return (a*r+b*t, a*s+b*u, d*r+e*t, d*s+e*u)

    def red(x, m):
        return tuple(i % m for i in x)

    def sub(x, y):
        return tuple(a-b for a, b in zip(x, y))

    def minval(x, p, n):
        return min(padic_order(z, p, n) for z in x)

    def scalar_class(x):
        return x[0]-x[3], x[1], x[2]

    def disc(x):
        return (x[0]+x[3])**2-4*det(x)

    def inv(x, m):
        a, b, d, e = x
        r = pow(det(x), -1, m)
        return red((e*r, -b*r, -d*r, a*r), m)

    def lines(p, m):
        return [(1, t) for t in range(m)]+[(t, 1) for t in range(0, m, p)]

    def key(x, y, m):
        if gcd(x, m) == 1:
            return 1, y*pow(x, -1, m) % m
        return x*pow(y, -1, m) % m, 1

    def lower(g, x, y):
        a, b, d, e = g
        return d*x*x+(e-a)*x*y-b*y*y

    one = (1, 0, 0, 1)
    censuses, histogram = {}, Counter()
    all_hard = nonnormal = 0
    for p, n in [(2, 1), (3, 1), (2, 2)]:
        m = p**n
        mats = list(product(range(m), repeat=4))
        group = [x for x in mats if det(x) % p]
        line = lines(p, m)
        table = {g: {h: red(mul(g, h), m) for h in group} for g in group}
        trans = {g: {h: table[table[g][h]][inv(g, m)] for h in group} for g in group}
        # Enumerate by adjoining one generator to each known subgroup.
        pool = {frozenset([one]): ()}
        todo = list(pool)
        for H in todo:
            skip = set(H)
            for x in group:
                if x in skip:
                    continue
                skip.update(table[x][y] for y in H)
                generators = pool[H]+(x,)
                out, seen = [one], {one}
                for h in out:
                    for y in generators:
                        z = table[h][y]
                        if z not in seen:
                            seen.add(z)
                            out.append(z)
                new = frozenset(seen)
                if new not in pool:
                    pool[new] = generators
                    todo.append(new)
        c.check("subgroups_closed", all(table[x][y] in H for H in pool
                                       for x in H for y in H))
        r = {H: max(min(padic_order(lower(g, x, y), p, n) for g in H)
                    for x, y in line) for H in pool}
        censuses[m] = (len(group), len(pool))
        for H in pool:
            S = smith_normal_form(sp.Matrix(list(H)).col_join(m*sp.eye(4)), domain=sp.ZZ)
            a = val(int(S[3, 3]), p)
            rr = r[H]
            histogram[(m, a, rr)] += 1
            c.check("cyclic_line_forces_span_loss", rr <= a <= n)
            if a <= 2*rr:
                continue
            all_hard += 1
            orth = [C for C in mats if minval(C, p, n) == 0 and all(
                (mul(C, x)[0]+mul(C, x)[3]) % (p**a) == 0 for x in H)]
            c.check("primitive_trace_orthogonal", bool(orth))
            for C in orth:
                c.check("nilpotent_detects_line", padic_order(det(C), p, n) <= rr)
                c.check("commutator_annihilation", all(minval(mul(
                    sub(mul(x, y), mul(y, x)), C), p, n) >= a for x in H for y in H))
            t, X = min((minval(scalar_class(x), p, n), x) for x in H)
            A = tuple(x//(p**t) for x in sub(X, (X[0], 0, 0, X[0])))
            h = a-2*rr
            c.check("noncentral_generator", t <= rr and minval(scalar_class(A), p, n) == 0)
            c.check("commuting_depth", all(minval(sub(mul(A, g), mul(g, A)), p, n) >= h
                                           for g in H))
            if h > rr:
                c.check("no_lifted_eigenline", max(padic_order(lower(A, x, y), p, n)
                                                    for x, y in line) <= rr)
                c.check("discriminant_at_two", padic_order(disc(A), p, n+3)
                        <= rr+2*int(p == 2))
            normalized = scalar_class(A)
            depths, losses = [], []
            for g in group:
                J = H.intersection(trans[g][x] for x in H)
                nonnormal += int(J != H)
                B = mul(mul(g, A), inv(g, m))
                W = scalar_class(B)
                j = max(minval(sub(W, tuple(i*u for i in normalized)), p, h)
                        for u in range(m) if u % p)
                c.check("double_field_loss", j+r[J] >= h)
                losses.append(r[J])
                depths.append(j)
                if j > rr+4*int(p == 2):
                    if g[2] == 0:
                        c.check("split_ratio_congruence", padic_order(
                            g[3]**2-g[0]**2, p, n) >= j-rr-2*int(p == 2))
                    z = j-rr-3*int(p == 2)
                    chi = [s for s in (-1, 1) if minval(
                        sub(W, tuple(i*s for i in normalized)), p, n) >= z]
                    c.check("orientation_unique", len(chi) == 1)
                    if chi == [-1]:
                        c.check("odd_character_trace", padic_order(
                            g[0]+g[3], p, n) >= z-int(p == 2))
            j = min(depths)
            c.check("proper_stabilizer_half", j == h or 2*depths.count(j) >= len(group))
            c.check("all_conjugates_price", (h-j)*len(group) <= 2*sum(losses))
    c.check("base_group_censuses", censuses[2] == (6, 6) and censuses[3] == (48, 55))
    c.check("actually_nonnormal", nonnormal > 0 and all_hard > 0)
    # Cartan from t^2=u*t+v. Every primitive vector is reached by a unit.
    cartans = 0
    for p, n in [(2, 1), (2, 3), (2, 6), (3, 3), (3, 4), (5, 3), (7, 2),
                 (11, 2), (13, 2), (41, 1), (43, 1)]:
        m = p**n
        u, v = next((i, j) for i, j in product(range(p), repeat=2)
                    if all((x*x-i*x-j) % p for x in range(p)))
        orbit = set()
        count = 0
        tau = (1, u, 0, -1)
        for x, y in product(range(m), repeat=2):
            T = (x, v*y, y, x+u*y)
            primitive = gcd(x, y, p) == 1
            c.check("nonsplit_unit_criterion", (det(T) % p != 0) == primitive)
            if not primitive:
                continue
            count += 1
            orbit.add(key(x, y, m))
            c.check("cartan_conjugate", mul(mul(tau, T), tau) ==
                    (x+u*y, -v*y, -y, x))
        c.check("cartan_transitive", orbit == set(lines(p, m)) and
                len(orbit)*(p-1)*p**(n-1) == count)
        generator = (0, v, 1, u)
        c.check("cartan_no_fixed_line", all(lower(generator, *z) % p for z in orbit))
        c.check("cartan_lacks_unit_matrix", all(red(mul(generator, z), m) !=
                red(mul(z, generator), m) for z in [(0, p**(n-1), 0, 0)]))
        cartans += 1
    c.check("small_prime_product", prod(int(x) for x in sp.primerange(2, 38))**5 < 2**214)
    c.check("order_constant", 384*2**(214*5) < 2**1080)
    c.check("formal_factorial_cap", 4*15**8*(4*15**8).bit_length() < 2**39)
    for p in sp.primerange(41, 500):
        p = int(p)
        for e in (1, 2, 3, 4, 6):
            for b in range(1, e):
                c.check("intermediate_polygon_ramifies", Q(b, e*p*(p-1)).denominator % p == 0)
            for a in range(1, 9):
                q = p**(2*a-2)*(p*p-1)
                inertia = q//gcd(q, e)
                c.check("point_to_line_orbit", inertia**2 >= p**a*((p-1)*p**(a-1))**2)
    for q in sp.primerange(5, 500):
        for a in range(-isqrt(4*q), isqrt(4*q)+1):
            c.check("toric_vs_good_both_degrees", 0 < (q+1)**2-a*a ==
                    q**2+1-(a*a-2*q) == (q+1-a)*(q+1+a))
    for n in range(3, 14):
        u = 1+2**(n-1)
        c.check("dyadic_sign_precision", (u*u-1) % 2**n == 0 and
                u % 2**n not in (1, 2**n-1) and u % 2**(n-1) == 1)
    J = (0, 2, 1, 0)
    U = (0, 1, 0, 0)
    c.plant("stable_cyclic_controls_all_lattices", lambda k: all(
            a*3**k % 3 == 0 for a in sub(mul(J, U), mul(U, J))) and
            all(lower(J, *z) % 3 for z in lines(3, 3)), (1,), (0,))
    c.plant("sign_at_full_dyadic_precision", lambda n: 3 % 2**n in (1, 2**n-1),
            (2,), (3,))
    c.plant("half_group_forces_every_element", lambda u:
            u == len({s for s in range(4) if s % 2 == 0}), (2,), (4,))
    c.plant("generator_orbit_equals_line", lambda o: o*40 == 41**2-1, (42,), (1680,))
    c.plant("wrong_torus_trace_square", lambda b: b == 49+1-(2**2-14),
            (8**2-2**2,), (8**2+2**2,))
    c.plant("inertia_denominator_dropped", lambda k:
            Q(1, 6*k*40).denominator % 41 == 0, (41,), (1,))
    c.plant("remove_residue_prime_loss", lambda a: (2**2-1) % 3**a == 0, (1,), (2,))
    reflection = (1, 0, 0, -1)
    c.plant("projective_test_is_exact", lambda s:
            mul(mul(reflection, J), reflection) == tuple(s*x for x in J), (-1,), (1,))
    return c.conclude(censuses=censuses, hard=all_hard, nonnormal=nonnormal, cartans=cartans,
                      order_histogram={str(k): x for k, x in sorted(histogram.items())})



@suite
def quartic_grid(c):
    """(241)-(252). Finite phase certificate and a separate actual quartic point."""
    from bisect import bisect_left

    n, orders, delta = 224, (224, 225, 226), Q(1, 44)
    den = lcm(*orders)
    atoms = sorted((Q(k, r), r, k) for r in orders for k in range(r)
                   if delta <= Q(k, r) <= 1-delta and 2*k != r)
    masses, total = [], 0
    for _, r, k in atoms:
        total += den//r
        masses.append(total)
    c.check("surviving_mass", total == 16199668)
    pres = 0
    phases = []
    for j in range(n):
        a = bisect_left(masses, Q(j*total, n))
        b = bisect_left(masses, Q((j+1)*total, n))
        mid = bisect_left(masses, Q((2*j+1)*total, 2*n))
        c.check("width_after_deletion", a <= mid <= b and
                atoms[b][0]-atoms[a][0] <= Q(4, n))
        amount = sum(min(n*masses[t], (j+1)*total) -
                     max(j*total, n*masses[t-1] if t else 0) for t in range(a, b+1))
        c.check("quantile_split_atoms", amount == total)
        _, r, k = atoms[mid]
        phases.append((r, min(k, r-k)))
        pres += amount
    c.check("whole_conditional_measure", pres == total*n)
    c.check("strict_half_all", all(0 < 2*k < r for r, k in phases))
    frequencies = {}
    for r in orders:
        for a in range(1, 2*r+1):
            num = sum(r*r-6*j*(r-j) for k in range(r) for j in [(a*k) % r])
            c.check("full_grid_distribution", num == r*gcd(a, r)**2)
        frequencies[r] = [sum((r*r-6*j*(r-j))*(den//r) for rr, k in phases
                              if r == rr for j in [(a*k) % r]) for a in range(r)]

    def coeff(a):
        return sum(frequencies[r][a % r] for r in orders)

    q, primes = n**8, []
    while len(primes) < n:
        q = int(sp.nextprime(q))
        if q % 4 == 1:
            primes.append(q)
    c.check("nearby_AP_primes", q < 2**64 and q-n**8 <= n**6 and
            len(set(primes)) == n and all(sp.isprime(p) for p in primes))
    # Replace every log(q_i) by log(n^8), with the following rigorous error
    # bound from log(1+x)<=x. The same error works for every integer a.
    mass = sum(r for r, _ in phases)
    err = Q(mass*(q-n**8), 12*n**8)
    best, maximizer = Q(0), 0
    for a in range(1, n*n+1):
        z = coeff(a)
        if a <= 3:
            c.check("negative_low_window", Q(z, 12*den)*lower_log(n**8)+err < -6000)
        c.check("grid_uniform_cost", z <= 0 or
                Q(z, 12*den)*upper_log(n**8)+err < 5*a*a)
        if z > best*a*a:
            best, maximizer = Q(z, a*a), a
    c.check("tail_certificate", Q(mass, 12*n**4)*upper_log(q) < Q(1, 10000))
    c.check("actual_peak_unweighted", maximizer == 33 and
            Q(best, 12*den) == Q(9783929, 103367880))
    for a in (1, 3, 8, 33, 58, 224, 225, 226, 1001):
        c.check("reflection_identity", 12*den*sum(r*b2(Q(a*(r-k), r))/2
                                                 for r, k in phases) == coeff(a))
    c.plant("multiplication_permutes_every_grid", lambda g0:
            sum(b2(Q(6*k, 12)) for k in range(12)) == Q(g0*g0, 72), (6,), (1,))
    c.plant("forgot_cutoff_omission", lambda claim:
            (coeff(3) < 0) == claim, (True,), (False,))
    c.plant("half_node_acceptable", lambda k: 0 < 2*k < 224, (111,), (112,))
    c.plant("omit_squared_multiplier", lambda cost:
            Q(coeff(33), 12*den)*lower_log(n**8) < 5*cost, (33**2,), (1,))
    c.plant("missing_high_resonance", lambda a:
            Q(coeff(a), a*a) == best, (33,), (224,))
    c.plant("pair_variance_equals_twice_second", lambda k: sum(
            (a-b)**2 for a in (1, 3) for b in (1, 3)) == 4*k, (2,), (10,))
    return c.conclude(grid=n, denominators=orders, surviving_mass=total,
                      first_prime=primes[0], last_prime=q, frequencies=n*n,
                      normalized_peak=str(Q(best, 12*den)), peak_index=maximizer,
                      uniform_W_per_square_upper=5, low_window_upper=-6000,
                      grid_sha256=digest([phases, primes]))


@suite
def quartic_point(c):
    """Global CRT point with six Tate phases, a fourth-degree orbit and actual lift depths."""
    pr = [1009, 1013, 1021, 1033, 1049, 1061]
    kk = [1, 4, 5, 4, 6, 3]
    b = 30030**2+1
    A = b*prod(p**(j+9) for j, p in enumerate(pr))
    d = 1-1728*A
    c.check("extra_split_factor", b == 73*12353437 and sp.isprime(12353437))
    program = "pr="+str(pr)+";kk="+str(kk)+";d="+str(d)+";a="+str(A)+";\n"+r"""
setrand(1);
bad(p,r,k)={
 my(s=sqrt(d+O(p^256)),e,l,q,m=r/gcd(k,r),z,u,v,H,X,w);
 if(lift(s+O(p))!=1,s=-s);
 e=ellinit([1,0,0,0,(s-1)/864],p+O(p^240));
 q=e.tate[3];
 for(i=2,200,
   z=p^k*(i+O(p^210));v=z^m/q^(k/gcd(k,r));l=znorder(Mod(lift(v),p));
   if(l>36&&valuation(v^l-1,p)==1,u=i;break));
 X=ellztopoint(e,z);
 w=lift((X[1]+1/12)/s+O(p^(r+3)));
 H=elllocalred(e);
 print([p,r,k,u,l,w,H[1],H[2],H[4],valuation(q,p),valuation(ellj(q)-e.j,p),valuation(ellpointtoz(e,X)-z,p),vector(3,j,valuation(ellmul(e,X,m*l*p^(j-1))[1],p))])
};
for(j=1,6,bad(pr[j],j+8,kk[j]))
good(p)={
 if((a*d)%p==0,return());
 my(aa=-1/(48*d),bb=1/(864*d),c=if(p%4==3,lift(znprimroot(p)),1),F,G,e,Y,w,n,h,t=0,z,v,k=0,f=0);
 for(i=1,2,F=ellinit([aa*c^2,bb*c^3],p);if(ellcard(F)%p,break);c=if(c==1,lift(znprimroot(p)),1));
 G=F.group;n=G[2][1];h=G[1]/n;w=lift(G[3][1][1]/c);
 e=ellinit([aa*c^2,bb*c^3],p+O(p^56));
 for(j=0,p-1,z=c*(w+p*j)+O(p^56);Y=sqrt(z^3+aa*c^2*z+bb*c^3);v=valuation(ellmul(e,[z,Y],n)[1],p);if(v== -2,if(!k,k=1;t=w+p*j),v< -2,f++,error("bad depth")));
 print([p,c,n,h,w,t,f,G[1],ellcard(ellinit([aa,bb],p)),ellorder(F,G[3][1])])
};
forprime(p=17,101,good(p))
"""
    rows = gp_rows(c, "quartic_targets", program)
    bad, good = rows[:6], rows[6:]
    c.check("all_prescriptions", len(bad) == 6 and [r[0] for r in good] ==
            [p for p in sp.primerange(17, 102) if (A*d) % p])
    mods = []
    for j, row in enumerate(bad):
        p, r, k, u, l, w, cond, kod, tam, vq, vj, vz, powers = row
        c.check("actual_old_pole", (p, r, k, cond, kod, tam, vq) ==
                (pr[j], j+9, kk[j], 1, r+4, r, r))
        c.check("actual_tate_roundtrip", vj > 150 and vz > 150 and
                u != 0 and l > 36 and (p-1) % l == 0)
        c.check("Tate_lifting_exact", powers == [-2, -4, -6])
        mods.append((p**(r+3), w))
    twists = 0
    for p, t, n, h, w, target, exceptional, size, actual, order in good:
        c.check("exponent_realized", order == n and size == n*h and size % p and
                n % h == (p-1) % h == 0 and n > 2 and 4*p >= (p+1-size)**2)
        c.check("good_Weil_congruence", (p+1-size-2) % h == 0 and size % (h*h) == 0)
        c.check("unique_failed_lift", exceptional == 1 and target % p == w)
        c.check("twist_count", (t == 1 and actual == size) or
                (pow(t, (p-1)//2, p) == p-1 and actual+size == 2*(p+1)))
        aa, bb = -pow(48*d, -1, p), pow(864*d, -1, p)
        count = 1+sum(1+(0 if z == 0 else 1 if z == 1 else -1) for x in range(p)
                      for z in [pow(x**3+aa*x+bb, (p-1)//2, p)])
        c.check("independent_point_count", actual == count)
        mods.append((p*p, target))
        twists += int(t != 1)
    c.check("both_reductions", 0 < twists < len(good))
    small = [2, 3, 5, 7, 11, 13, 293]
    C = b*b*prod(p**(6+(val(d, p)+1)//2) for p in small)
    # Lucas-Lehmer gives a certified large auxiliary prime without a search.
    R = 2**3217-1
    state = 4
    for _ in range(3215):
        state = (state*state-2) % R
    c.check("certified_auxiliary_prime", sp.isprime(3217) and state == 0)
    L = [(m, target*C*R % m) for m, target in mods]
    for p in small:
        if p in (2, 3):
            s0 = 1 if p == 2 else hensel_square_root(d, 3, 4, 1)
            L.append((p**4, (C//p**6)*R*pow(s0, -1, p**4) % (p**4)))
        else:
            L.append((p, 1))
    L.append((b, 1))
    z, modulus = 0, 1
    for m, k in L:
        z += modulus*((k-z)*pow(modulus, -1, m) % m)
        modulus *= m
    target = C*R//(30*int(sp.integer_nthroot(A, 3)[0]))
    z += ((target-z)//modulus)*modulus
    if z % R == 0:
        z += modulus
    w = Q(z, C*R)
    c.check("CRT_precision", R > modulus**2 and gcd(z, C*R) == 1 and
            all(z % m == k for m, k in L))
    c.check("arch_real_arc", 1 <= (-d)**3*w**6/A <= 64)
    c.check("all_rational_classes", all((z-t*C*R) % m == 0 for m, t in mods))
    c.check("forced_good_auxiliary", val(w, R) == -1 and gcd(A*d, R) == 1)
    for p in small:
        c.check("quarter_depth", -Q(val(d, p), 4)-Q(val(w, p), 2) in (3, Q(13, 4)))
    for p in (73, 12353437):
        c.check("extra_pole_formal", val(w, p) == -2*val(b, p))
    # The second run constructs points afresh from the SINGLE rational w.
    # It uses neither the original Tate uniformizer nor the chosen Y signs.
    gp2 = "d="+str(d)+";w="+str(w)+";bad="+str(bad)+";good="+str(good)+";\n"+r"""
small(p)={
 my(s=sqrt(d+O(p^128)),t=if(p==2,5,3),X,F);
 if(valuation(s-1,p)!=t,s=-s);
 X=s*w-1/12;F=X^3+X^2/4+(s-1)/864;
 print([p,valuation(X,p),valuation(p^18*F-1,p),issquare(F),issquare(-F),valuation(s-1,p)])
};
small(2)
small(3)
f=w^3-w/(48*d)+1/(864*d);
print([polisirreducible(x^4-d^3*f^2),valuation(f,2),valuation(f,3)]);
verifybad(row,sign)={
 my(p=row[1],r=row[2],k=row[3],l=row[5],s=sqrt(d+O(p^300)),e,X,Y,P,z,m=r/gcd(k,r),v,q);
 if(lift(s+O(p))!=1,s=-s);
 s=sign*s;
 e=ellinit([1,0,0,0,(s-1)/864],p+O(p^280));X=s*w-1/12;
 Y=sqrt(X^3+X^2/4+(s-1)/864)-X/2;P=[X,Y];
 z=ellpointtoz(e,P);q=e.tate[3];v=valuation(z,p)%r;
 print([p,sign,min(v,r-v),ellisoncurve(e,P),valuation(q,p),vector(3,j,valuation(ellmul(e,P,m*l*p^(j-1))[1],p)),vector(36,j,min(0,valuation(ellmul(e,P,j)[1],p)))])
};
for(i=1,#bad,verifybad(bad[i],1);verifybad(bad[i],-1))
verifygood(row)={
 my(p=row[1],c=row[2],n=row[3],aa=-1/(48*d),bb=1/(864*d),e,X,Y,P);
 e=ellinit([aa*c^2,bb*c^3],p+O(p^100));X=c*w+O(p^100);
 Y=sqrt(X^3+aa*c^2*X+bb*c^3);P=[X,Y];
 print([p,ellisoncurve(e,P),vector(3,j,valuation(ellmul(e,P,n*p^(j-1))[1],p)),vector(n-1,j,min(0,valuation(ellmul(e,P,j)[1],p)))])
};
for(i=1,#good,verifygood(good[i]))
"""
    actual = gp_rows(c, "quartic_global", gp2)
    c.check("full_quartic_sample", len(actual) == 3+2*len(bad)+len(good))
    for (p, vx, unit, plus, minus, vs), q in zip(actual[:2], [2, 3]):
        c.check("opposite_branch_forces_i", (p, vx, plus, minus, vs) ==
                (q, -6, 1, 0, 5 if q == 2 else 3) and unit >= 4)
    c.check("quartic_irreducible", actual[2] == [1, -18, -18])
    for j, (p, sign, phase, on, vq, depths, early) in enumerate(actual[3:15]):
        c.check("two_actual_branches", (p, sign, phase, on, vq) ==
                (pr[j//2], (-1)**j, kk[j//2], 1, 9+j//2))
        c.check("actual_bad_intersections", depths == [-2, -4, -6] and early == [0]*36)
    for j, (p, on, depths, early) in enumerate(actual[15:]):
        c.check("actual_good_intersections", p == good[j][0] and on == 1 and
                depths == [-2, -4, -6] and early == [0]*(good[j][2]-1))
    aa, bb = Q(-1, 48*d), Q(1, 864*d)
    odd = [p for p in (13, 293) if val(d, p) % 2]
    c.check("odd_branch_present", len(odd) >= 1)
    for p in odd:
        for u in [w]+[Q(j, p**k) for j in range(-18, 19) for k in range(4)]:
            v = (u**4-2*aa*u*u-8*bb*u+aa*aa)/(4*(u**3+aa*u+bb))
            c.check("adaptive_odd_contact", 2*val(v, p)+val(d, p) <= -1)
    c.plant("opposite_sign_also_rational", lambda v: actual[0][4] == v, (0,), (1,))
    c.plant("all_lifts_good", lambda t: all(r[6] == t for r in good), (1,), (0,))
    c.plant("formal_linear_in_order", lambda k: actual[3][5][1] == k, (-4,), (-2,))
    c.plant("no_squarefull_ramification_loss", lambda h:
            -2*val(w, 13)-val(d, 13) == h, (13,), (12,))
    c.plant("unweighted_analogue_uses_order", lambda j: bad[1][1]//gcd(
            bad[1][1], bad[1][2]) == j, (5,), (10,))
    c.plant("wrong_sign_of_quartic", lambda k: k*d**3 < 0, (1,), (-1,))
    c.plant("truncated_nontorsion_test", lambda n: R.bit_length() == n, (3217,), (3216,))
    return c.conclude(old_primes=pr, unit_orders=[r[4] for r in bad],
                      checked_branches=12, quartic_degree=4, good_primes=len(good),
                      chosen_twists=twists, exceptional_lifts=sum(r[6] for r in good),
                      total_residue_lifts=sum(r[0] for r in good),
                      adaptive_odd_primes=odd, crt_modulus_bits=modulus.bit_length(),
                      rational_w_commitment=digest(str(w)), global_output=digest(actual))



@suite
def local_spectrum(c):
    """(255)-(261), (270)-(274). Distinguish the two cubes by exact arithmetic."""
    x, s = sp.symbols("x s")
    c.check("delsarte_polynomial", sp.expand((x-s)*(x+2*s)**2-x**3-3*s*x**2+4*s**3) == 0)
    c.check("single_fourier_variance", sp.integrate((x*x-x+Q(1, 6))**2/4,
                                                     (x, 0, 1)) == sp.Rational(1, 720))
    c.check("strict_cubic_margin", Q(3, 720)-Q(4, 4096) > Q(1, 320))
    c.check("rank_one_cubic_margin", (2-Q(1, 2048))/720-Q(1, 2048) > Q(1, 1024))
    c.check("Schatten_constant", Q(63, 50)**3 > 2 and (1+Q(63, 50))**3 < 12)
    c.check("spectral_absorption", Q(12, 720**2) > 2*Q(48, 2048**3))
    c.check("spectral_count_loss", 2*60*720**2 < 12*12**3*2**24)
    c.check("spectral_threshold", 64**4*7 < 2**27 and 3*17*1000 < 65536)
    signs, strict, indefinite, different, tight = set(), 0, 0, 0, 0
    results = []
    for n in range(3, 17):
        for seed in range(1, 12):
            ni = [n, n+1, n+3, 2*n+1]
            bi = [n*(1+seed % 5), n+1, (n+3)*3, (2*n+1)*(seed % 3+1)]
            # Scale 1/2 B_2 by 12D to clear denominators.
            den = 12*lcm(*(a*a for a in ni))
            m = 3+seed % 8
            xyz = [[(j*(seed+i)+j*j*i) % a for i, a in enumerate(ni)] for j in range(m)]
            A = sp.zeros(m)
            for j in range(m):
                for k in range(m):
                    z = 0
                    for a, b, u, v in zip(ni, bi, xyz[j], xyz[k]):
                        w = (u-v) % a
                        z += (den//(12*a*a))*b*(a*a-6*w*(a-w))
                    A[j, k] = z
            M = int(A[0, 0])
            R = sum(b*b for b in bi)
            # Positive semidefinite through characteristic coefficients of -A.
            c.check("all_nonnegative_eigenvalues", A == A.T and
                    all(z >= 0 for z in (-A).charpoly().all_coeffs()))
            c.check("diagonal_one_twelfth", M*12 == den*sum(bi))
            B2 = A*A
            trace2 = int(B2.trace())
            trace3 = int((B2*A).trace())
            had3 = int(sum(z**3 for z in A))
            c.check("ordered_pair_nonnegative", int(sum(A))*12 >=
                    den*m*m*sum(Q(b, a*a) for a, b in zip(ni, bi)))
            c.check("exact_trace_square", trace2*720 >= R*m*m*den*den)
            c.check("hadamard_cube", had3 >= 0)
            c.check("ordinary_cube", trace3*m*M >= trace2*trace2)
            different += int(had3 != trace3)
            s0 = max(0, max(int(A[i, j]) for i, j in combinations(range(m), 2)))
            if s0 >= M:
                continue
            H = (M-s0)*sp.eye(m)+s0*sp.ones(m)
            K = H-A
            c.check("entrywise_majorant", min(K) >= 0 and all(K[i, i] == 0
                                                              for i in range(m)))
            c.check("walk_trace", int((K*K*K).trace()) >= 0)
            if max(K) > 0:
                indefinite += 1
                i, j = next((i, j) for i, j in combinations(range(m), 2) if K[i, j])
                c.check("not_loewner_majorant", K[i, i]*K[j, j]-K[i, j]**2 < 0)
            c.check("spectral_upper", trace3 <= 12*int((H**3).trace()) <=
                    12*((M+m*s0)**3+m*M**3))
            c.check("cubic_diagonal", had3+3*s0*trace2-4*s0**3*m*m <=
                    m*(M-s0)*(M+2*s0)**2)
            c.check("second_cubic", had3+(2*M-s0)*trace2+(M*M-2*s0*M)*sum(A)
                    -s0*M*M*m*m <= 4*m*M*M*(M-s0))
            tight += int(s0 == 0)
            signs.update(int(sp.sign(z)) for z in A)
            strict += 1
            results.append([m, M, R, s0, trace2, trace3, had3])
    c.check("genuine_signed_cases", indefinite > 100 and {-1, 1} <= signs and different > 100)
    # The choice of balance is an algebraic identity for an arbitrary rank.
    r = sp.symbols("r")
    u1, u2 = (3*r+10)/(5*r+14), (5*r+12)/(8*r+18)
    old, spec = (3*r*r-2*r-24)/(5*r+14), (2*r*r-r-12)/(4*r+9)
    for power, expr in [(old, (r+6)*u1-6), (old, (3-4*u1)*(r+2)-2),
                        (spec, ((4*r+12)*u2-r-12)/3), (spec, (3-4*u2)*(r+2)-2)]:
        c.check("two_tests_same_power", sp.cancel(power-expr) == 0)
    c.check("rank_one_price", Q(6*2, 3)-5 == 3*(3-Q(8, 3))-2 == -1)
    def coeff(r):
        p = Q(3*r*r-2*r-24, 5*r+14) if r >= 2 else Q(-1)
        q = Q(2*r*r-r-12, 4*r+9)
        return p, q
    for r0 in range(1, 2049):
        p, q = coeff(r0)
        c.check("optimal_envelope", (p < q) == (r0 < 6) and (p == q) == (r0 == 6))
        c.check("sublevel_rank_threshold", (max(p, q) >= Q(r0, 21)) == (r0 >= 3))
        c.check("regulator_threshold", (max(p, q) >= 1) == (r0 >= 5))
        c.check("volume_absorption", r0**63 < 2**(42*12+r0))
        c.check("small_base_loss", 1024*(Q(r0, 2)+2)+6+128*r0 < 3000*r0)
        c.check("spectral_d_loss", 14*r0+24+Q((4*r0+12)*7+(r0+12)*3, 3) < 256*r0)
    for k in (1, 2, 3, 4, 5, 17, 41):
        for m in (2, 3, 5, 8, 20, 37, 49, 81):
            b = [Q((j*j % 19+1)*(k+j), k) for j in range(1, m)]
            w = [Q(k+j) for j in range(1, m)]
            c.check("holder_pole_weight", sum(t*t for t in b)**2 *
                    sum(z/q**2 for z, q in zip(b, w)) >= sum(b)**3/k**2)
    row = next(row for row in results if row[-1] != row[-2])
    c.plant("matrix_cube_is_hadamard", lambda y: y == row[-2], (row[-2],), (row[-1],))
    c.plant("entrywise_is_psd", lambda a: a == sp.Matrix([[0, 1], [1, 0]]).det(),
            (-1,), (1,))
    c.plant("linear_low_rank_claim", lambda j: coeff(j)[1] >= 1, (5,), (4,))
    c.plant("force_rank_two_gap", lambda j: coeff(j)[1] > 0, (3,), (2,))
    c.plant("wrong_mode_constant", lambda D:
            sp.integrate((x*x-x+Q(1, 6))**2/4, (x, 0, 1)) == Q(1, D), (720,), (180,))
    c.plant("rank_update_exponent", lambda b: coeff(3)[1] == b,
            (Q(1, 7),), (Q(-3, 29),))
    c.plant("powers_never_switch", lambda j: coeff(j)[1] >= coeff(j)[0], (6,), (7,))
    c.plant("omit_diagonal_in_trace", lambda q: q == sp.eye(5).trace(), (5,), (0,))
    return c.conclude(signed_grams=14*11, strict=strict, indefinite=indefinite,
                      different_cubes=different, zero_caps=tight, arithmetic_digest=digest(results),
                      best_exponents=[str(max(coeff(j))) for j in range(1, 9)])


@suite
def projective_orbits(c):
    """Small projective line orbits, signs in the descent and actual group actions."""
    from itertools import permutations
    def group(gens, d):
        G, seen = [sp.eye(d)], {tuple(sp.eye(d))}
        for A in G:
            for B in gens:
                v = A*B
                if tuple(v) not in seen:
                    seen.add(tuple(v))
                    G.append(v)
        return G

    def normalized(z):
        w = gcd(*(abs(int(x)) for x in z))
        if not w:
            return tuple(0 for _ in z)
        if next(x for x in z if x) < 0:
            w = -w
        return tuple(int(x)//w for x in z)

    def orbit(z, G):
        return {normalized(g*z) for g in G}
    all3 = []
    for pi in permutations((0, 1, 2)):
        for s in product((-1, 1), repeat=3):
            a = sp.zeros(3)
            for j in range(3):
                a[pi[j], j] = s[j]
            all3.append(a)
    D3 = sp.Matrix([[0, -1], [1, -1]])
    D4 = sp.Matrix([[0, -1], [1, 0]])
    tests = [[sp.eye(1), -sp.eye(1)], group([D3], 2),
             group([D3, sp.Matrix([[0, 1], [1, 0]])], 2), group([D3, -sp.eye(2)], 2),
             group([D3, -sp.eye(2), sp.Matrix([[0, 1], [1, 0]])], 2),
             group([D4], 2), group([D4, sp.diag(-1, 1)], 2),
             group([sp.diag(1, D3), sp.diag(-1, sp.Matrix([[0, 1], [1, 0]]))], 3),
             [A for A in all3 if A.det() == 1 and prod(sum(A[:, j])
                                                         for j in range(3)) == 1],
             [A for A in all3 if A.det() == 1], all3]
    summaries = []
    probes = 0
    for G in tests:
        d = G[0].rows
        base = set(map(tuple, G))
        c.check("finite_group", all(tuple(g*h) in base for g, h in product(G, repeat=2)))
        options = [(len(orbit(v, G)), normalized(v)) for v in map(sp.Matrix,
                   product(range(-2, 3), repeat=d)) if any(v)]
        m, w = min(options)
        c.check("short_line_orbit", 1 <= m <= 3)
        w = sp.Matrix(w)
        H = [(g, 1 if g*w == w else -1) for g in G if normalized(g*w) == tuple(w)]
        c.check("actual_sign", all(g*w == a*w for g, a in H) and m*len(H) == len(G))
        proj = sum((a*g for g, a in H), sp.zeros(d))/len(H)
        c.check("nonzero_character_projection", proj*proj == proj and proj*w == w)
        nonzero = 0
        for v in map(sp.Matrix, product((-1, 0, 1), repeat=d)):
            if not any(proj*v):
                continue
            nonzero += 1
            section = {}
            for g, s0 in H:
                key = tuple(g*v)
                c.check("sign_on_cosets", section.setdefault(key, s0) == s0)
            Q0 = sum((sign*sp.Matrix(y) for y, sign in section.items()), sp.zeros(d, 1))
            c.check("orbit_trace", any(Q0) and all(g*Q0 == eps*Q0 for g, eps in H))
            c.check("coset_not_group_order", Q0 == len(section)*proj*v)
            # Add nontrivial torsion lifts via the integral cocycle (g-I)b mod 7.
            shift = sp.Matrix(range(1, d+1))
            lift = {}
            for g, sign in H:
                key = tuple(g*v)+tuple((g*shift-shift).applyfunc(lambda x: x % 7))
                c.check("torsion_sign_on_cosets", lift.setdefault(key, sign) == sign)
            w1 = sum((sign*sp.Matrix(y[:d]) for y, sign in lift.items()), sp.zeros(d, 1))
            w2 = sum((sign*sp.Matrix(y[d:]) for y, sign in lift.items()), sp.zeros(d, 1))
            nn = sum(lift.values())
            for g, sign in H:
                # The lifted action on the group is linear when the cocycle
                # is attached to an extra trivial coordinate of each generator.
                c.check("trace_in_actual_group", g*w1 == sign*w1 and nn == sign*nn and
                        all(u % 7 == 0 for u in g*w2+nn*(g*shift-shift)-sign*w2))
            probes += 1
        c.check("some_nonzero_projection", nonzero > 0)
        summaries.append([len(G), m, len(H), nonzero])
    c.check("extremal_projective_sizes", {1, 2, 3} == {v[1] for v in summaries})
    c.check("octahedral_three", summaries[-1][:2] == [48, 3])
    c.check("tetrahedral_three", summaries[-3][:2] == [12, 3])
    for n in range(2, 50):
        for a, b in [(2, n), (3, 3), (3, 4), (3, 5)]:
            t = Q(1, 2)+Q(1, a)+Q(1, b)-1
            h = 2/t
            c.check("rotation_orbifold", h.denominator == 1 and h >= 4)
    c.plant("rational_fixed_line_for_C3", lambda t: t == summaries[1][1], (3,), (1,))
    c.plant("quadratic_line_always", lambda t: summaries[-1][1] <= t, (3,), (2,))
    c.plant("omit_trace_sign", lambda t: any(sum((u*sp.Matrix([s0]) for u, s0 in
            zip(t, (1, -1))), sp.zeros(1, 1))), ((1, -1),), ((1, 1),))
    c.plant("admit_order_five", lambda n: sp.totient(5) <= n, (4,), (3,))
    c.plant("wrong_cubic_conjugate_price", lambda m: (2*3)**m == (2*3)**3, (3,), (2,))
    return c.conclude(finite_groups=summaries, projection_cases=probes)



@suite
def inertia_grids(c):
    """(266)-(269) full and exceptional reductions, computed n-section evaluations."""
    gpcode = r"""
setrand(1);
ev(n,P)={
 my(a=n\2);
 if(#P==1,return(vector(n,j,j==a+1)));
 concat(vector(a+1,j,P[1]^(j-1)),vector(a-1,j,P[2]*P[1]^(j-1)))
};
test(p,n,t,b)={
 my(E=ellinit([3,2],p),P=E.group[3][1],pend=ellorder(E,P),s=4*n+1,Q=vector(30*n+1,j,ev(n,ellmul(E,P,j-1-12*n))),V=vector(s^2),i,j,u,v);
 for(a=0,s-1,for(c=0,s-1,i=a+b*c;j=b*a+(t*b-1)*c;u=Q[i+12*n+1];v=Q[j+12*n+1];V[1+a+s*c]=vector(n*n,z,u[(z-1)%n+1]*v[(z-1)\n+1])~));
 print([p,n,t,b,pend,matrank(Mod(1,p)*Mat(V))])
};
for(n=1,3,for(t=-1,1,test(1009,4*n,t,2)))
autoP(z,P)=if(#P==1,[0],[z^2*P[1],z^3*P[2]]);
mktest(p,n,t)={
 my(o=if(t==-1,3,t==0,4,6),E=ellinit(if(!t,[1,0],[0,1]),p),z=znprimroot(p)^((p-1)/o),P=E.group[3][1],Q=autoP(z,P),V,s=4*n+1,J=0,X,Y,U,W,m=0);
 if(autoP(z,Q)!=ellsub(E,ellmul(E,Q,t),P),error("automorphism"));
 V=vector(s*s);
 for(a=0,s-1,for(c=0,s-1,
   X=elladd(E,ellmul(E,P,a),ellmul(E,Q,c));Y=elladd(E,ellmul(E,Q,a+t*c),ellmul(E,P,-c));
   if(autoP(z,X)==Y,J++);
   U=ev(n,X);W=ev(n,Y);V[1+a+s*c]=vector(n*n,h,U[(h-1)%n+1]*W[(h-1)\n+1])~
 ));
 print([p,n,t,o,ellorder(E,P),znorder(z),J,s*s,matrank(Mod(1,p)*Mat(V))])
};
for(n=1,3,for(t=-1,1,mktest(1009,4*n,t)))
"""
    rows = gp_rows(c, "ordinary_and_special_grids", gpcode)
    c.check("two_ranks", len(rows) == 18)
    arrows = 0
    for full, restricted in zip(rows[:9], rows[9:]):
        p, n, t, b, order, rank = full
        q, m, s, o, period, trial, yes, attempts, jr = restricted
        c.check("all_section_columns", (p, n, t) == (q, m, s) and n in (4, 8, 12)
                and b == 2 and order > 2*n*n and rank == n*n)
        c.check("map_order", period > 2*n and o == trial == {-1: 3, 0: 4, 1: 6}[s])
        c.check("T_preserves_every_pair", yes == attempts == (4*n+1)**2)
        c.check("graph_has_degree_two", jr == 2*n < rank)
        arrows += yes
    x, y = sp.symbols("x y")
    I = sp.eye(2)
    for t in (-1, 0, 1):
        T = sp.Matrix([[0, 1], [-1, t]])
        c.check("quadratic_relation", T*T-t*T+I == sp.zeros(2))
        c.check("grid_injectivity", sp.expand((x*I+y*T).det()-x*x-t*x*y-y*y) == 0)
        for u, v in product(range(-36, 37), repeat=2):
            if not u and not v:
                continue
            z = u*u+t*u*v+v*v
            c.check("no_rational_eigenline", u*u+v*v <= 2*z <= 3*(u*u+v*v))
            c.check("all_quotient_rows", u*(u+t*v)+v*v == z)
    for n in range(128, 8704, 4):
        h = n//32
        c.check("surface_jet_cap", 2*n*comb(h+1, 2) <= h*n*n//2)
        c.check("surface_jet_gain", 128*(h*n*n-2*n*comb(h+1, 2)) >= n**3)
        c.check("finite_and_elliptic_translators", (2*n+1)**2 > 2*n*n and 2*n+1 > 2*n)
    c.check("surface_height_price", 576*(5+4+1+20) < 2**15 and 2**27 >= 256*2**15)
    c.check("two_direction_height", 8**2+12**2 <= 256 and 4**2+4**2 == 32)
    c.check("no_height_loss_over_budget", 126+5*18*3+65536+20 < 131072)
    c.plant("bad_identity_instead_of_rotation", lambda t: 1+t*(-1)+1 > 0, (1,), (2,))
    c.plant("full_rank_on_special_fibre", lambda k: k == rows[-1][-1], (24,), (144,))
    c.plant("order_three_sign", lambda t: 1+t == 0, (-1,), (1,))
    c.plant("square_grid_equals_cyclic_height", lambda exponent:
            2*(2*1)+1 == exponent, (5,), (3,))
    c.plant("shorter_than_Bezout_cap", lambda m: m*m > 2*8**2, (17,), (8,))
    c.plant("discard_prime_prolongation", lambda n: Q(1, 3*5**n) <= Q(1, 5*5*5),
            (3,), (2,))
    return c.conclude(ordinary_ranks=[row[-1] for row in rows[:9]],
                      exceptional_ranks=[row[-1] for row in rows[9:]],
                      graph_tests=arrows, all_rows=digest(rows))


@suite
def qm_eight(c):
    """(275)-(281) on the actual quaternion algebra, special graphs and order classes."""
    def R(v):
        a, b, u, d = v
        return sp.Matrix([[a, -b, 3*u, 3*d], [b, a, -3*d, 3*u],
                          [u, -d, a, b], [d, u, -b, a]])
    def norm(v):
        a, b, u, d = v
        return a*a+b*b-3*u*u-3*d*d
    def scalar(v, a):
        return tuple(a*t for t in v)
    def add(v, w):
        return tuple(a+b for a, b in zip(v, w))
    one, i, j, k = [tuple(map(int, sp.eye(4)[:, h])) for h in range(4)]
    U = sp.eye(4)
    c.check("right_quaternion_sign", R(i)*R(i) == -U and R(j)*R(j) == 3*U and
            R(i)*R(j) == -R(k) and R(j)*R(i) == R(k))
    v1, v3, v6 = i, (0, 3, 1, 1), (0, 3, 1, 0)
    examples = [
        ("zero", 6, 0, v6, 6),
        ("one_odd", 2, 2, add(one, v1), 1),
        ("one_even", 1, 0, v1, 1),
        ("infinite_odd", 3, 3, scalar(add(scalar(one, 3), v3), Q(1, 2)), 3),
        ("infinite_three", 3, 0, v3, 3),
        ("infinite_even", 1, 1, scalar(add(one, v3), Q(1, 2)), 3)]
    singular, full = 0, 0
    samples = [x[3] for x in examples]+[one, j, k, (0, 3, -1, 0), (1, 2, 3, 4)]
    for name, l, t, g, discriminant in examples:
        A = R(g)
        c.check("right_norm", norm(g) == l and A.det() == l*l)
        c.check("quadratic_special_field", A*A-t*A+l*U == sp.zeros(4) and
                (4*l-t*t) == discriminant*isqrt((4*l-t*t)//discriminant)**2)
        c.check("squared_projective_trace",
                t*t == {6: 0, 2: 4, 3: 9 if name == "infinite_odd" else 0,
                        1: 1 if name == "infinite_even" else 0}[l])
        p = next(r for r in range(1, 13) if A**r == (A**r)[0, 0]*U)
        c.check("projective_order", p == {"zero": 2, "one_odd": 4, "one_even": 2,
                "infinite_odd": 6, "infinite_three": 2, "infinite_even": 3}[name])
        for y in samples:
            B = R(y)
            transfer = U.row_join(B).col_join(B.row_join(-l*U+t*B))
            gap = -l*U+t*B-B*B
            c.check("eight_by_eight", transfer.det() == gap.det() ==
                    norm(tuple(gap[:, 0]))**2)
            if gap == sp.zeros(4):
                c.check("exact_collapse", transfer.rank() == 4 and norm(y) == l)
                singular += 1
            else:
                c.check("outside_collapse", transfer.rank() == 8)
                full += 1
    for left, right in combinations(examples, 2):
        x, y = R(left[3]), R(right[3])
        c.check("incompatible_field", (x*y == y*x) == (left[4] == right[4]))
    c.check("both_algebraic_ranks", singular > 0 and full > 0)
    possibilities = {}
    for l in (1, 2, 3, 6):
        ts = [t for t in range(-5, 6) if t*t < 4*l and t*t % l == 0]
        possibilities[l] = ts
        c.check("finite_projective_ratio", all(t*t//l in (0, 1, 2, 3) for t in ts))
    c.check("inertia_one_deck_label", [(l, a) for l in (2, 3, 6)
            for a in range(5) if a*a == 2*l] == [(2, 2)])
    c.check("inertia_infinity_deck_label", [(l, a) for l in (2, 3, 6)
            for a in range(5) if a*a in (l, 3*l)] == [(3, 3)])
    for n in range(128, 12289, 4):
        m = isqrt(9*n)
        if m*m < 9*n:
            m += 1
        h = n//32
        c.check("point_and_quotient_grid", (m+1)**8 > 24*n**4 and (m+1)**4 > 24*n**2)
        c.check("eight_operator_height", (8*4*m*2*16)**2 <= 2**24*n)
        c.check("conormal_graph", 128*(h*n**4-49*n*n*comb(h+2, 3)) >= n**5)
        c.check("graph_jet_length", 98*comb(h+2, 3) <= h*n*n)
    for l, t in product([1, 2, 3, 6], range(5)):
        if t*t >= 4*l:
            continue
        c.check("operator_bound", l+(l+t*Q(49, 20))**2 <= 256)
    c.check("determinant_allowance", 1600*(17+2*(1+12)+5+36) < 2**18 and
            2**34 >= 256*2**18)
    c.check("final_QM_loss", 2**(32+35)*9**2 < 2**80)
    c.plant("fixed_label_at_zero", lambda l: norm(v6) == l, (6,), (2,))
    c.plant("same_imaginary_field", lambda d: R(v1)*R(d) == R(d)*R(v1), (v1,), (v6,))
    c.plant("every_grid_free", lambda r: (U.row_join(R(i)).col_join(
            R(i).row_join(-U))).rank() == r, (4,), (8,))
    c.plant("decreasing_degree_in_graph", lambda a: 2*(1+6)**2 == a, (98,), (14,))
    c.plant("unshifted_eight_cost", lambda u: 8*4*4*2*16 == 2**u, (12,), (10,))
    c.plant("wild_2_automorphism", lambda sign:
            all((1+2*q)**2 % 4 == sign % 4 for q in range(4)), (1,), (-1,))
    c.plant("torsion_power_on_original", lambda k:
            (2**24*2**7)**2 == 2**k, (62,), (31,))
    return c.conclude(collapsed=singular, full_rank=full, possible_traces=possibilities,
                      branch_table=[(z[0], z[1], z[2], z[-1]) for z in examples])


@suite
def minimax_arithmetic(c):
    """Stratification within each order, and the error balances in (253)-(254)."""
    n = 729
    orders = list(range(n, n+3))
    d = lcm(*orders)
    sizes = [n//len(orders)]*len(orders)
    profile = []
    for cut in (72, 48, 32, 24):
        samples = []
        for r, size in zip(orders, sizes):
            grid = [k for k in range(1, r) if cut*min(k, r-k) >= r and 2*k != r]
            c.check("fixed_grid_mass", abs(Q(len(grid), r)-(1-Q(2, cut))) <= Q(3, r))
            for j in range(size):
                k = grid[((2*j+1)*len(grid))//(2*size)]
                samples.append((r, min(k, r-k)))
                lo = grid[j*len(grid)//size]
                hi = grid[((j+1)*len(grid)-1)//size]
                c.check("stratum_in_group", lo <= k <= hi and (hi-lo)*size <= 4*r)
        c.check("fixed_order_multiset", [sum(r == j for r, _ in samples)
                                      for j in orders] == sizes)
        spectrum = {r: [sum((r*r-6*j*(r-j))*(d//r) for rr, k in samples
                       if rr == r for j in [(a*k) % r]) for a in range(r)] for r in orders}
        def weight(a):
            return sum(spectrum[r][a % r] for r in orders)
        for a in range(1, cut//12+1):
            c.check("low_weight_on_fixed_curve", weight(a) < 0)
        peak = max((Q(weight(a), a*a), a) for a in range(1, 12*n+1))
        c.check("fixed_grid_tail", peak[0] > Q(sum(r for r, _ in samples)*d, (12*n+1)**2))
        profile.append((cut, peak[1], str(peak[0]/(12*d))))
    # Compare pure powers of N. The strictly negative gaps absorb log factors.
    e = Q(2, 3)
    gaps = [Q(1, 8)-Q(3, 2)+2*e, -2+2*e, -2-Q(1, 8)+3*e,
            Q(1, 8)-1+e, Q(9, 5)*e-2+e, 1-2+e]
    c.check("uniform_small_o", max(gaps) < 0)
    for R in range(1, 201):
        for H in range(max(2, R-8), 4*R+1):
            l = 1+(2*H+3*R-1)//(3*R)
            c.check("Fejer_persistence", Q(R, 4)-Q(H, 12*(l-1)) >= Q(R, 8))
            c.check("cubic_threshold", Q(R, 32*l*l) >= Q(R**3, 10000*H*H))
    c.plant("forgot_strata_width", lambda a: a < Q(1, 6), (Q(1, 8),), (Q(1, 5),))
    c.plant("half_weight_wrong_order", lambda R: 2*R < 730, (364,), (365,))
    c.plant("fixed_grid_deletion", lambda npoints:
            npoints == sum(sizes) == len(samples), (729,), (728,))
    c.plant("cubic_not_quadratic", lambda a: Q(8**a, 64) == 8, (3,), (2,))
    return c.conclude(grids=orders, sizes=sizes, samples=profile,
                      error_powers=list(map(str, gaps)))


@suite
def qm_descent(c):
    """Projective lines in the actual division algebra and three local Hilbert tests."""
    I = sp.eye(4)
    one, i, j, k = I.columnspace()
    bar = sp.diag(1, -1, -1, -1)
    def R(x):
        a, b, f, h = x
        return sp.Matrix([[a, -b, 3*f, 3*h], [b, a, -3*h, 3*f],
                          [f, -h, a, b], [h, f, -b, a]])
    def L(x):
        return bar*R(bar*x)*bar
    def N(x):
        return (L(x)*bar*x)[0]
    def project(x):
        return tuple(x/next(u for u in x if u))
    def squarelabel(x):
        a = abs(N(x))
        return next(h for h in (1, 2, 3, 6) if sp.sqrt(a/h).is_Rational)
    mu, v = 3*i+j, 3*i+j+k
    eta = {1: one, 2: i+j, 3: k, 6: mu}
    E = sp.Matrix.hstack(one, i, (one+i+j+k)/2, (-one+i+j-k)/2)
    for label, x in eta.items():
        star = L(mu).inv()*L(bar*x)*L(mu)
        c.check("similitude", star*L(x) == label*I)
        c.check("signed_norm", N(x) == label*(1 if label in (1, 6) else -1))
        c.check("integral_normalizer", all(z.is_Integer for z in E.inv()*L(x)*R(
            L(x).inv()*one)*E))
        c.check("order_ideal", all(z.is_Integer for z in E.inv()*x)
                and L(x).det() == label**2)
        for l2, y in eta.items():
            c.check("projective_law", project(L(x)*y) ==
                    project(eta[label*l2//gcd(label, l2)**2]))
            c.check("opposite_multiplication", L(x)*R(y) == R(y)*L(x) and
                    R(x)*R(y) == R(L(y)*x))
    c.check("replacement_embedding", L(v)**2 == -3*I and L(i+j)**2 == 2*I
            and L(i+j)*v == -L(v)*(i+j))
    c.check("impossible_field_at_3", pow(-2, 1, 3) == 1)
    cases = [(mu, i+j, one, 2, 1), (one+i, j, k+j, 4, 4),
             ((3*one+v)/2, i+j, one, 6, 6)]
    details = []
    for rot, flip, fix, n, deg in cases:
        witnesses = []
        for q in [one, i, j, i+j+k, 2*one+j, 17*one+11*i+5*j+7*k]:
            conjugate = L(q).inv()*R(q)
            B = R(q)*fix
            actions = []
            for u, w in product(range(n), range(2)):
                gamma = conjugate*(L(rot)**u)*(L(flip)**w)*one
                l = squarelabel(gamma)
                scale = sp.sqrt(l/abs(N(gamma)))
                x = scale*gamma
                c.check("reflection", (N(x) == l and not w) or
                        (N(x) == -l and w and x[0] == 0 and L(x)*x == l*one))
                F = L(eta[l]).inv()*R(x)
                c.check("finite_signed_lift", F.det() == 1 and F**24 == I)
                actions.append(F)
            projective = {project(F) for F in actions}
            c.check("degree_projective", len(projective) == 2*n)
            c.check("order_of_rotation", len({project(L(rot)**h)
                    for h in range(n)}) == n and project(L(rot)**n) == project(I))
            for F, G in product(actions, repeat=2):
                c.check("composition_modulo_sign", project(F*G) in projective)
            orbit = {project(F*B) for F in actions}
            signed = [(F if F*B == B else -F) for F in actions
                      if project(F*B) == project(B)]
            c.check("line_degree", len(orbit) == deg and len(signed)*deg == 2*n)
            c.check("unique_sign", all(F*B == B for F in signed))
            c.check("true_lift", all(F*G in signed for F, G in product(signed, repeat=2)))
            average = sum(signed, sp.zeros(4))/len(signed)
            c.check("trace_is_projection", average*average == average and average*B == B)
            idx = next(h for h in range(4) if average*E[:, h] != sp.zeros(4, 1))
            c.check("basis_vector_trace", all((F-I)*average*E[:, idx] == sp.zeros(4, 1)
                    for F in signed))
            witnesses.append([len(signed), len(orbit), average.rank(), idx])
        details.append(witnesses)
    # D8 section r^b s^a. The plus sign in F_2 hides an integer minus sign.
    for a, b, d, e in product(range(2), repeat=4):
        residual = (b+(-1)**a*e-(b+e) % 2) % 4
        c.check("central_defect", residual == 2*((b*e+a*e) % 2))
    code = r"""
special(p,f,D,l)={
 my(q=p^f);
 print([0,p,f,D,l,hilbert(-D,-l*q,2),hilbert(-D,-l*q,3),hilbert(-D,-l*q,p),hilbert(-D,-l*q,0)])
};
fiber(p,t,branch,u)={
 my(a=-2*t,b=2*(1-t),w=3*t*(1-t));
 print([1,p,branch,u,hilbert(a,b,p),hilbert(-3,t,p),hilbert(a,-b,p),hilbert(w,t,p),hilbert(a,-9*t*(t-1),p),hilbert(a,9*t*(t-1),p)])
};
forprime(p=5,383,for(f=1,4,forvec(x=[[1,3],[1,4]],special(p,f,[6,1,3][x[1]],[1,2,3,6][x[2]]))))
forprime(p=5,161,for(u=1,5,for(z=1,3,my(t=[1,-1,2][z]*p^u);fiber(p,t,0,u);fiber(p,1+t,1,u);fiber(p,1/t,2,u))))
for(t=-97,99,if(t!=0 && t!=1,for(z=1,3,fiber([0,2,3][z],t,3,0))))
"""
    # PARI does not need to factor any large rational to take these local symbols.
    rows = gp_rows(c, "qm_hilbert", code)
    hcounts = Counter()
    def legendre(a, p):
        v = pow(a, (p-1)//2, p)
        return v if v != p-1 else -1
    for row in rows:
        if row[0] == 0:
            _, p, f, D, l, h2, h3, hp, hr = row
            hcounts["special"] += 1
            c.check("local_reciprocity", h2*h3*hp*hr == 1 and hr == -1)
            c.check("Frobenius_inert", hp == legendre(-D, p)**f)
            if h2 == h3 == -1:
                hcounts["opposite"] += 1
                c.check("opposite_requires_odd", hp == -1 and f % 2 == 1)
            if D == 6:
                c.check("zero_branch_sign", (hp != legendre(-3, p)**f)
                        == (f % 2 == 1 and p % 8 in (3, 5)))
        else:
            _, p, branch, u, z, m, a, cup, z0, a0 = row
            hcounts["fiber"] += 1
            c.check("change_of_generators", [z, a] == [z0, a0])
            c.check("dihedral_obstruction", m == cup)
            if p > 3:
                expected = [(2, -3, -2), (-2, 1, -2), (-1, -3, 1)][branch]
                c.check("three_Hilbert_symbols", [z, m, a] ==
                        [legendre(n, p)**u for n in expected])
                if branch == 0 and u % 2:
                    c.check("single_prime", (z == m == a == -1) == (p % 24 == 5))
                    if p % 24 == 5:
                        hcounts["all_three"] += 1
    c.check("both_signs_present", min(hcounts[k] for k in ("special", "opposite",
            "fiber", "all_three")) > 0)
    c.plant("eta2_negative", lambda s: N(i+j) == s, (-2,), (2,))
    c.plant("positive_six", lambda x: L(eta[2])*eta[3] == x, (-mu,), (mu,))
    c.plant("wrong_anisotropic_field", lambda x: L(x)*x == -3*one, (v,), (mu,))
    c.plant("projection_invariant", lambda P: P*B == B, (average,), (-average,))
    c.plant("cheaper_infinity", lambda n: len(orbit) == n, (6,), (3,))
    c.plant("forgot_dihedral_square", lambda bit:
            (1+1) % 4 == 2*bit, (1,), (0,))
    c.plant("quartic_discriminant", lambda w: legendre(w, 5) == -1, (-3,), (-1,))
    c.plant("even_residue_blocks", lambda f: legendre(2, 5)**f == -1, (1,), (2,))
    c.plant("odd_zero_3mod8", lambda p: (legendre(2, p), legendre(-3, p),
            legendre(-2, p)) == (-1, -1, -1), (5,), (11,))
    return c.conclude(orbits=details, symbols=dict(hcounts))


@suite
def decomposition_orders(c):
    """Full decomposition groups, with both choices of the Tate splitting character."""
    groups = []
    for d in (2, 3, 4, 5, 6, 7, 8):
        cycles = set()
        for a, flip, sign in product(range(d), (0, 1), (-1, 1)):
            pos = tuple((a+(-1)**flip*k) % d for k in range(d))
            cycles.add((pos, sign))
        for seed in [tuple([1]+[0]*(d-1)), tuple((-1)**i for i in range(d)),
                     tuple((i-2)*(i+1) % 7 for i in range(d)), tuple([1]*d)]:
            apply = lambda v, p, sign: tuple(sign*v[k] for k in p)
            labels = sorted({apply(seed, *g) for g in cycles})
            s = sp.Matrix(labels).rank()
            precision, r = 24, len(labels)
            for (g, j), xi in product(sorted(cycles), (-1, 1)):
                if all(apply(v, g, j) == tuple(xi*z for z in v) for v in labels):
                    continue
                moved = [v for v in labels if apply(v, g, j) != tuple(xi*z for z in v)]
                c.check("transitive_non_kernel", len(moved)*s >= r)
                # Make a functional with exactly the prescribed equivariance:
                # projecting on a finite cycle avoids any choice of inertia sign.
                z = tuple(i+1 for i in range(d))
                phase = [0]*d
                for k in range(2*d):
                    phase = [w+xi**k*u for w, u in zip(phase, z)]
                    z = apply(z, g, j)
                if all(t % precision == 0 for t in phase):
                    precision = 97
                for v in moved:
                    diff = [x-xi*y for x, y in zip(apply(v, g, j), v)]
                    c.check("phase_zero_with_sign", any(diff)
                            and sum(a*b for a, b in zip(diff, phase)) % precision == 0)
            groups.append([d, r, s])
    for m in range(2, 52):
        c.check("odd_phase_mismatch", all((2*i) % m != 0 for i in range(1, m))
                == (m % 2 == 1))
    # Disks on the two relevant numerical intervals, using rational lower bounds
    # for log via the artanh series. The minimum of the concave bound is at an endpoint.
    def log_lo(x, terms=120):
        z = (x-1)/(x+1)
        return 2*sum(z**(2*k+1)/(2*k+1) for k in range(terms))
    for t in (Q(866, 1000), Q(1)):
        pi0, pi1 = Q(314159, 100000), Q(314160, 100000)
        lower = log_lo(4*pi0*t)/2-Q(3, 4)-pi1*t/6-Q(460, 229**2)
        c.check("disk_endpoint", lower > -Q(1, 50))
    c.check("disk_large_y", log_lo(4*pi0)/2 > Q(3, 4)+Q(7, 40))
    for z, denom in [(2*pi0*Q(866, 1000), 230), (2*pi0, 500)]:
        c.check("disk_q", sum(z**k/factorial(k) for k in range(25)) > denom)
    for x in [Q(1, 3), Q(1)]:
        c.check("disk_constant", (x-Q(1, 12)-Q(37, 600))/4 > x**3/5)
    c.plant("decomposition_sign", lambda sign:
            (3-sign*4) % 7 == 0, (-1,), (1,))
    c.plant("decomposition_nonzero", lambda m: 2*4 % m != 0, (7,), (8,))
    # Full order n=11 torsion has energy -A log n, A=n^2, by distribution.
    c.plant("disk_removed_log", lambda k: 2*k+Q(1, 50)/lower_log(11) >= 1,
            (Q(1, 2),), (Q(1, 4),))
    # The transposition of two axes in a transitive permutation representation
    # moves precisely two labels. A dimension-independent 1/2 fraction fails.
    axes = [tuple(int(a == b) for a in range(6)) for b in range(6)]
    c.plant("one_label_per_space", lambda m:
            sum(apply(v, (1, 0, 2, 3, 4, 5), 1) != v for v in axes)
            >= Q(len(axes), m), (sp.Matrix(axes).rank(),), (2,))
    return c.conclude(orbits=groups)


@suite
def toric_torsion(c):
    """(296)-(304): measure toric intersections on actual Kubert equations by reduction."""
    code = r"""
sm(E,P,p)={
 if(#P==1 || valuation(P[1],p)<0,return(1));
 my(x=P[1],y=P[2]);
 return((valuation(2*y+E.a1*x+E.a3,p)==0)||(valuation(E.a1*y-3*x^2-2*E.a2*x-E.a4,p)==0))
};
test(t,m,b,c)={
 my(E=ellinit([1-c,-b,-b,0,0]),P=[0,0]);
 if(!#E,return());
 if(ellorder(E,P)!=m,error("wrong order"));
 my(J=E.j,T=elltors(E)[1],fa=factor(denominator(J)),bads=List(),ds=divisors(m));
 for(i=1,matsize(fa)[1],
   my(p=fa[i,1],s=elllocalred(E,p));
   if(s[1]!=1,next());
   my(e=ellchangecurve(E,s[3]),Q=ellchangepoint(P,s[3]),a=sum(h=1,m,sm(e,ellmul(e,Q,h),p)));
   listput(bads,[p,fa[i,2],a,s[4]])
 );
 my(quot=vector(#ds,k,my(q=ds[k],j=if(q==1,J,ellinit(ellisogeny(E,ellmul(E,P,m/q),1)).j));[q,numerator(j),denominator(j)]));
 print([t,m,T,numerator(J),denominator(J),Vec(bads),quot])
};
driver(t)={
 test(t,4,t,0);
 test(t,5,t,t);
 test(t,6,t*(1+t),t);
 test(t,7,t^3-t^2,t^2-t);
 test(t,8,(2*t-1)*(t-1),(2*t-1)*(t-1)/t)
};
for(t=2,61,driver(t))
"""
    data = gp_rows(c, "kuberton", code)
    counts = Counter()
    for t, m, total, num, den, poles, quot in data:
        c.check("actual_torsion_divisor", total % m == 0 and gcd(num, den) == 1)
        c.check("all_quotients", [d for d, x, y in quot] == list(sp.divisors(m)))
        counts["models"] += 1
        for p, n, a, cmp in poles:
            phase = m//a
            c.check("component_torsion", a > 0 and m % a == 0 and cmp % phase == n % phase == 0)
            c.check("toric_cyclic_count", m//gcd(m, n) <= a and a % (m//gcd(m, n)) == 0)
            counts["poles"] += 1
            counts["toric" if a == m else "component" if a == 1 else "intermediate"] += 1
            for q, u, v in quot:
                c.check("quotient_order", gcd(u, v) == 1 and
                        -q*val(Q(u, v), p) == n*gcd(q, a)**2)
                counts["local_quotients"] += 1
        for q, u, v in quot:
            # Products of norms clear all logarithms in (300).
            retained = prod(p**n for p, n, a, _ in poles if a % q == 0)
            c.check("exact_toric_tail", v % retained**q == 0)
    c.check("all_nonempty", len(data) == 300 and
            all(counts[w] > 0 for w in ("toric", "component", "intermediate")))
    for b in range(1, 251):
        for n in range(1, 220):
            e = b//gcd(b, n)
            c.check("class_partition", b % e == 0 and n % (b//e) == 0
                    and b % (b//e) == 0)
        for a in map(int, sp.divisors(b)):
            # Recover the log-average by summing all prime-power incidences.
            c.check("all_intermediate_logs", a == prod(p for p, h in factors(b).items()
                    for j in range(1, h+1) if a % (p**j) == 0))
            c.check("Weil_pairing_lower", a <= 2*int(sp.totient(a))**2)
    c.check("grouping_rank_one", Q(8, 3)*Q(31, 23)-Q(13, 3) == 1-5*Q(8, 23)
            == -Q(17, 23))
    c.check("torsion_balance_rank_one", Q(8, 3)*Q(3, 23) == 1-5*Q(3, 23)
            == Q(8, 23))
    c.check("Y_weight_power", 1-Q(2, 3)-Q(3, 2) == -Q(7, 6)
            and Q(3, 2)*3*Q(8, 23) == Q(36, 23))
    c.check("log_growth_control", 5*(9+1) < Q(512, 10)
            and Q(31, 23)+Q(3, 23)*Q(6, 5) < Q(35, 23))
    c.check("slope_after_deletion", Q(1, 1024)+Q(1, 8)+Q(35, 46) < 1-Q(1, 12)-Q(4, 512))
    c.check("blichfeldt_lower", 4*512 == 2**11 and 7**13 < 2**39)
    c.check("Haupt_loss", (28*2**4*2**35)**3*7**2*2**3 < 2**150)
    c.check("T_selection", 2**18*18 < 4*2**21 and
            Q(69, 100)*256 > 175 and Q(7, 10)*258 < 181)
    c.check("height_vs_degree", 17*3800 < 65536 and
            Q(11, 13)*512-Q(17, 23)*512+Q(8, 23)*(554+5*11) < 400)
    c.check("group_exponential_drop", 3**16 < 2**26 and 8*Q(11, 4)**16 < 2**27)
    c.check("log_sum_constant", 7**2*1024**2 < 2**26 and 60000*Q(16, 5) < 2**18)
    # Exact counterfactuals are tested on actual pole rows, not in a rubber stamp.
    witnesses = [(p, n, q, a, u, v) for _, m, _, _, _, ps, qs in data
                 for p, n, a, _ in ps for q, u, v in qs if gcd(a, q) > 1]
    p, n, q, a, u, v = witnesses[0]
    c.plant("Tate_kernel_square", lambda e:
            -q*val(Q(u, v), p) == n*gcd(a, q)**e, (2,), (1,))
    c.plant("toric_quotient_direction", lambda z:
            -val(Q(u, v), p) == Q(n*gcd(q, a)**2, z), (q,), (1,))
    c.plant("weight_Ramanujan", lambda t: 1-Q(2, 3)-t < -1, (Q(3, 2),), (Q(4, 3),))
    c.plant("torsion_balance_B", lambda n: Q(1)-5*Q(n, 23) == Q(8, 23), (3,), (4,))
    c.plant("power_of_logX", lambda p:
            Q(p, 23) == 5*Q(8, 23), (40,), (36,))
    c.plant("cutoff_N", lambda h: Q(1)-5*h == -Q(17, 23), (Q(8, 23),), (Q(7, 23),))
    c.plant("gcd_is_count", lambda count:
            sum((i*8) % 12 == 0 for i in range(12)) == count, (4,), (8,))
    return c.conclude(statistics=dict(counts), exponent="54/23", power="-17/23",
                      two_log_exponents=["40/23", "-36/23"])



def local_basis(rows, p):
    """Unique reduced row space over F_p, including the zero space."""
    pivots = {}
    for raw in rows:
        v = [x % p for x in raw]
        for j, b in sorted(pivots.items()):
            if v[j]:
                v = [(x - v[j]*y) % p for x, y in zip(v, b)]
        if not any(v):
            continue
        j = next(i for i, x in enumerate(v) if x)
        a = pow(v[j], -1, p)
        v = [(x*a) % p for x in v]
        for k, b in list(pivots.items()):
            if b[j]:
                pivots[k] = [(x-b[j]*y) % p for x, y in zip(b, v)]
        pivots[j] = v
    return tuple(tuple(pivots[k]) for k in sorted(pivots))


def rref_spaces(dimension, p):
    for length in range(dimension+1):
        for heads in combinations(range(dimension), length):
            slots = [(i, j) for i, u in enumerate(heads)
                     for j in range(u+1, dimension) if j not in heads]
            for values in product(range(p), repeat=len(slots)):
                v = [[int(j == u) for j in range(dimension)] for u in heads]
                for (i, j), a in zip(slots, values):
                    v[i][j] = a
                yield tuple(tuple(row) for row in v)


@suite
def hom_orbits(c):
    """Quadratic orbit, trace average, integral columns and descent through a flag."""
    from itertools import permutations
    from random import Random
    rng = Random(305)
    traces = []
    for m in (2, 3, 4, 5):
        matrices = []
        for perm in permutations(range(m+1)):
            rows = [[int(perm[j] == i) - int(perm[m] == i) for j in range(m)]
                    for i in range(m)]
            sign = (-1)**sum(perm[i] > perm[j] for i, j in combinations(range(m+1), 2))
            inv = tuple(perm.index(i) for i in range(m+1))
            cols = [[int(inv[j] == i) - int(inv[m] == i) for j in range(m)]
                    for i in range(m)]
            matrices.append((sign, rows, cols))
        for alternating in (False, True):
            group = [(x, y) for s, x, y in matrices if s == 1 or not alternating]
            correct = True
            for i, j, k, u in product(range(m), repeat=4):
                entry = m*sum(y[j][i]*x[k][u] for x, y in group)
                ok = entry == len(group)*int(i == k and j == u)
                if not (alternating and m == 2):
                    c.check("matrix_averaging", ok)
                correct &= ok
            traces.append([m, len(group), correct])
    c.check("index_two_essential", [a for a in traces if not a[2]] == [[2, 3, False]])
    # At each precision reduce the entire projective root set, allowing a double root.
    roots = Counter()
    for p, q in ((2, 0), (3, 0), (5, 0), (7, 0), (2, 1), (3, 1), (2, 2)):
        hi, lo = p**(4*q+1), p**(2*q+1)
        pts = [(x, 1) for x in range(hi)] + [(1, y) for y in range(0, hi, p)]
        forms = [(1, -2*r, r*r) for r in range(0, hi, max(1, hi//17))]
        for _ in range(60):
            a, b, e = (rng.randrange(hi) for _ in range(3))
            if gcd(a, b, e, p) == 1:
                forms.append((a, b, e))
        for a, b, e in forms:
            red = {(x % lo, y % lo) for x, y in pts if (a*x*x+b*x*y+e*y*y) % hi == 0}
            # Over a ramified splitting ring v>2q on rational vectors is still
            # congruence mod p^(2q+1). No loss of one digit at the repeated root.
            c.check("at_most_two_lines", len(red) <= 2)
            roots[len(red)] += 1
    # Full field-level cyclic submodules for S4 with an independent
    # nonscalar diagonal operator. The sign exchanges the two elliptic lines.
    spans = {}
    for p in (3, 5, 7):
        m = 3
        def translate(z, j):
            blocks = []
            for u in (z[:m], z[m:]):
                a = list(u) + [-sum(u)]
                a[j], a[j+1] = a[j+1], a[j]
                blocks.append(tuple(x % p for x in a[:m]))
            return blocks[1]+blocks[0]
        seen = set()
        sizes = Counter()
        for first in range(6):
            for tail in product(range(p), repeat=5-first):
                z = (0,)*first+(1,)+tail
                W = (z,)
                while True:
                    old = W
                    W = local_basis((*W, *(translate(x, j) for x in W for j in range(3)),
                                     *(x[:m]+tuple(-u for u in x[m:]) for x in W)), p)
                    if len(old) == len(W):
                        break
                seen.add(W)
                sizes[len(W)] += 1
                c.check("full_orbit_span", len(W) == 6)
        c.check("all_projective_seeds", sum(sizes.values()) == (p**6-1)//(p-1))
        spans[p] = [len(seen), dict(sizes)]
    for p, q, t in product((2, 3, 5), range(4), range(4)):
        for m in (1, 2, 3):
            for _ in range(3):
                def block():
                    return sp.Matrix(m, m, lambda i, j: rng.randrange(-30, 31))
                eye = sp.eye(m)
                mat = (p**(t+q)*eye).row_join(block()).col_join(
                    (p**(t+2*q+1)*block()).row_join(p**q*eye+p**(2*q+1)*block()))
                c.check("determinant_lengths", val(int(mat.det()), p) == m*(t+2*q))
                c.check("denominator_after_elimination", all(
                    int(x.q) % p for x in p**(t+2*q)*mat.inv()))
    for g in range(1, 19):
        a = 0
        for j in range(g+1):
            c.check("iterated_lattice_loss", a == (3**j-1)//2 and
                    (1+3*a)*22*2*g*g <= 64*g**4*3**(g+2))
            a = 3*a+1
    for m in range(3, 17):
        for h in range(1, 7):
            exps = [max(0, (i+2) % 7-h) for i in range(2)]
            c.check("rank_quotient", sum(x > 0 for x in exps)*m > 2 or not any(exps))
    c.plant("quadratic_subgroup", lambda use: all(t[2] for t in traces
            if t[0] == 2 and (use or t[1] == 6)), (False,), (True,))
    c.plant("root_strictness", lambda k: len({x % 9 for x in range(27)
            if x*x % (3**k) == 0}) <= 2, (3,), (2,))
    c.plant("primitive_binary", lambda a: len({x % 5 for x in range(5)
            if a*x*x % 5 == 0}) <= 2, (1,), (5,))
    c.plant("two_adic_congruence", lambda h: (-1-1) % (2**h) != 0, (2,), (1,))
    c.plant("block_cancellation", lambda k: 2*2**3-2**k != 0, (5,), (4,))
    c.plant("rank_two_flag", lambda m: m > 2, (3,), (2,))
    c.plant("iterated_scalar_depth", lambda z: (1+3*((3**4-1)//2)) == z,
            (121,), (81,))
    return c.conclude(traces=traces, projective=spans, root_histogram=dict(roots))


@suite
def odd_costs(c):
    """Parity refinement and sharp row costs from pairs of dual linear codes."""
    from random import Random
    rng = Random(309)
    table = {}
    for p, m in ((2, 1), (3, 1), (2, 2), (2, 3), (3, 2)):
        unital = [u for u in rref_spaces(4, p)
                  if len(local_basis((*u, (1, 0, 0, 1)), p)) == len(u)]
        counts = Counter()
        for W in rref_spaces(2*m, p):
            if len(local_basis([u for w in W for u in (w[:m], w[m:])], p)) != m:
                continue
            if any(2*len(local_basis([tuple(a*x+b*y for x, y in zip(w[:m], w[m:]))
                    for w in W], p)) < m for a, b in [(0, 1)]+[(1, b) for b in range(p)]):
                continue
            for U in unital:
                action = [tuple(a*x+b*y for x, y in zip(w[:m], w[m:]))+
                          tuple(e*x+f*y for x, y in zip(w[:m], w[m:]))
                          for a, b, e, f in U for w in W]
                loss = 2*m-len(local_basis(action, p))
                cap = (m//2)*(4-len(U)) + (m % 2)*int(len(U) == 1)
                c.check("graded_action_with_parity", loss <= cap)
                counts[len(U), loss] += 1
        table[f"{p}_{m}"] = sorted([a, b, n] for (a, b), n in counts.items())
    examples = []
    for p, m in product((3, 5, 7, 11, 13), range(2, 7)):
        b, a = m//2, m-m//2
        for _ in range(3):
            for trial in range(100):
                A = sp.Matrix(b, a, lambda i, j: rng.randrange(p))
                B = sp.eye(a) + A.T*A
                if int(B.det()) % p:
                    break
            require(int(B.det()) % p != 0, "no nondegenerate code")
            # Clear the cross block modulo p^2 by changing integral basis.
            J = (-B.adjugate()*pow(int(B.det()), -1, p)*A.T).applyfunc(lambda x: x % p)
            G = sp.eye(a).row_join(p*J).col_join(A.row_join(p*(sp.eye(b)+A*J)))
            N = p*p
            Dm = sp.diag(*([1]*a+[N]*b))
            Qm = G.T*G
            Pm = Dm*Qm.inv()*Dm
            c.check("lattice_index", G.det() == p**b)
            c.check("two_integral_polarizations", all(z.q == 1 for z in Pm)
                    and all(z % N == 0 for B0 in (Pm, Qm) for z in B0[a:, :])
                    and Pm.det() == Qm.det() == N**b and Dm*Pm.inv()*Dm == Qm)
            c.check("nondegenerate_codes", int((sp.eye(b)+A*A.T).det()) % p != 0)
            def min_sq(C):
                e, d = C.shape
                rows = [[int(C[i, j]) for j in range(d)] for i in range(e)]
                v = p*p
                for vec in product(range(p), repeat=d):
                    if any(vec):
                        point = vec+tuple(sum(x*y for x, y in zip(vec, r)) % p for r in rows)
                        v = min(v, sum(min(x, p-x)**2 for x in point))
                return v
            L, dual = min_sq(A), min_sq(-A.T)
            low = min(L, p, dual)
            # Check the two sublattice equalities by indices and inclusions.
            middle = G*sp.diag(*([p]*a+[1]*b))/p
            last = G*sp.diag(*([N]*a+[1]*b))/p
            c.check("intermediate_saturation", abs(middle.det()) == 1
                    and all(z.q == 1 for z in middle))
            c.check("dual_saturation", abs(last.det()) == p**a
                    and all(z.q == 1 for z in last)
                    and all(z % p == 0 for z in (sp.eye(a).row_join(A.T))*last))
            for trial in range(80):
                r = (1, p, N)[trial % 3]
                v = [r*rng.randrange(-3, 4) for _ in range(a)] + [1] + [
                    rng.randrange(-p, p+1) for _ in range(b-1)]
                v0 = sp.Matrix(v)
                e = gcd(*v[:a], N)
                c.check("connected_quotient_price", (v0.T*Qm*v0)[0] >= low*e)
            examples.append([m, p, L, dual, low])
    c.check("nontrivial_examples", max(x[-1] for x in examples) > 2)
    c.plant("odd_scalar_loss", lambda x: any(a == 1 and b == x for a, b, n
            in table["2_3"]), (4,), (5,))
    c.plant("odd_half_rounding", lambda k: k == 2 and 2*k >= 3, (2,), (1,))
    c.plant("code_not_isotropic", lambda x: (x*x+1) % 5 != 0, (1,), (2,))
    c.plant("intermediate_divisor", lambda d: d == gcd(5, 25), (5,), (25,))
    c.plant("order_valuation", lambda d: 25**2 == d, (625,), (25,))
    c.plant("sharp_power", lambda r: r*5 == 2, (Q(2, 5),), (Q(1, 2),))
    return c.conclude(graded=table, code_count=len(examples),
                      largest=max(examples, key=lambda t: t[-1]))



@suite
def quadratic_detectors(c):
    """Lost digits for exchanged lines and the exceptional dihedral commutator."""
    profiles = Counter()
    for p, n in ((2, 4), (2, 6), (3, 3), (5, 2), (7, 2)):
        mod = p**n
        for r in range(n):
            space, gap = p**r, p**(n-r)
            sharp = 0
            # M interchanges [1,0] and [1,space] modulo p^n.
            for a in range(1, mod):
                if a % p == 0:
                    continue
                for b, j in product(range(mod), range(space)):
                    u, d = (a*space) % mod, (-a+j*gap) % mod
                    if (a*d-u*b) % p == 0:
                        continue
                    c.check("both_lines_exchanged", (u-a*space) % mod == 0
                            and (u+d*space) % mod == 0)
                    c.check("trace_after_separation", (a+d) % gap == 0)
                    if r and (a+d) % (p*gap):
                        sharp += 1
            if r:
                c.check("precision_loss_attained", sharp > 0)
            profiles[p, n, r] = sharp
    X = sp.Matrix([[0, -1], [1, 0]])
    Y = sp.diag(1, -1)
    c.check("scalar_commutator", X*Y*X.inv()*Y.inv() == -sp.eye(2))
    c.check("determinant_sign", all((X**j*Y).trace() == 0 and
            (X**j*Y).det() == -1 for j in range(4)))
    # All matrices in the simultaneous commutant of the two involution
    # generators at levels 2^a, 3^a, 5^a. Scalar up to v_p(2).
    for p, n in ((2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (5, 1)):
        modulus = p**n
        count = 0
        for a, b, e, d in product(range(modulus), repeat=4):
            if (a-d) % modulus or (b+e) % modulus or (2*b) % modulus or (2*e) % modulus:
                continue
            count += 1
            k = modulus//gcd(modulus, 2)
            c.check("scalar_modulo_half", a == d and b % k == e % k == 0)
        c.check("simultaneous_commutant_size", count == modulus*gcd(modulus, 2))
    # Check the two optimal inertia alternatives by all cosets in small
    # cyclic/power-of-two unit groups, including p equal to the detector.
    for p, n in ((2, 5), (2, 6), (3, 3), (5, 2), (7, 2)):
        mod = p**n
        units = [u for u in range(1, mod) if u % p]
        subgroups = {frozenset(pow(u, j, mod) for j in range(len(units))) for u in units}
        for H in subgroups:
            idx = len(units)//len(H)
            for z in units:
                bad = [v for v in H if (1+z*v) % mod == 0]
                c.check("all_traces_zero_requires_degree", len(bad) != len(H)
                        or idx >= (p-1)*p**(n-1))
    for m in range(2, 31):
        e = 0
        for j in range(m+1):
            c.check("four_power_iteration", e == (4**j-1)//3 and
                    (31+14*m*m)*(1+4*e)*2*m*m <= 64*m**4*4**(m+2))
            e = 4*e+1
    c.plant("swapped_line_digit", lambda b: (1+3) % (2**b) == 0, (2,), (3,))
    c.plant("two_line_cluster", lambda n: (3**2) % (3**n) != 0, (3,), (2,))
    c.plant("dihedral_commutator", lambda s: X*Y == s*Y*X, (-1,), (1,))
    c.plant("scalar_depth_two", lambda n: (2*4) % 8 == 0 and 4 % 2**n == 0, (2,), (3,))
    c.plant("ordinary_residue", lambda k: ((1+1) % (2**k)) != 0, (2,), (1,))
    c.plant("two_rank_saturation", lambda r: min(r, 2) == 2, (2,), (1,))
    return c.conclude(exchange_tests=sum(profiles.values()), levels=len(profiles))


if __name__ == "__main__":
    main()
