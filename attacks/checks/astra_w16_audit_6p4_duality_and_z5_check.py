#!/usr/bin/env python3
"""Exact certificates for the W16-6P4 audit. Run with uv run --offline --with sympy python3 -B.
Use --checkpoint FILE --resume for a durable run, --stage NAME for a subset, or --selftest.
Supply --mathlib ROOT if the pinned Mathlib is outside the local project/toolkit paths.
No upstream verifier is imported. Mathematical comparisons using the area integral are in the report.
"""
import argparse
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import runpy
import signal
import subprocess
import sys
import tarfile
import tempfile
import time
from fractions import Fraction as F

import sympy as s


ROOT = Path(__file__).resolve().parents[2]
PIN = "0e1c0848cf951a720f6367bbfaeba7b7108abdc0"
ARCH = "statements_only/statements_only/SharpMordellConjecture.lean"
TAR = "attacks/wave-15r/statements_only.tar"
ATLAS = "tools/check_calibration_atlas.py"
PINS = {
    TAR: "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8",
    ARCH: "2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283",
    "attacks/wave-16/opus_w16_hasunitmass_polarforms_disc_duality.md":
        "84af31b1c1d038b71446b596f13d73062ccc8bb5daa19d66ed1bdf972a222740",
    "attacks/checks/opus_w16_hasunitmass_polarforms_disc_duality_check.py":
        "416bcf6d61c198c0b1a5bfb9c00566c9a9bf0b6345d43ec463324751d21dab7d",
    "calibration/ATLAS.md": "03b6856288444486fd55b4ab3cf9b0e7f9b2fb296db3544f4a5336fb3e64810d",
    ATLAS: "069afefe69fb98f26032e35434b07ab61d90016700cc56a5144156e4566fd274",
    "attacks/lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean":
        "6df8f7e1466d3b122ac98e3caeabacf2ef3922604ba77fe539244f7ae8d62df7",
}
HEIGHT = "Mathlib/NumberTheory/Height/"
MATH = {
    HEIGHT + "Basic.lean": "94c50bd3a27a5eb0edca27b9465d1cc639b6a85d6c733179fc841864d642d4f2",
    HEIGHT + "NumberField.lean": "d7712fffae0cb869a560439bfaaa3e6fbe5badba9d6d52a293b62f9423d81883",
}
MATH_PIN = "d13f23b723b8a846827a245b89c10fc7d3f11612"


def need(value, reason):
    if not value:
        raise AssertionError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def packed(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":")).encode()


def mathlib_root(explicit):
    paths = [explicit, os.environ.get("LEAN4341_MATHLIB_SRC"), ROOT / ".lake/packages/mathlib"]
    if not any(p and (Path(p) / next(iter(MATH))).is_file() for p in paths):
        toolkit = ROOT / "tools/lean_4341_toolkit.py"
        if toolkit.exists():
            paths.append(runpy.run_path(str(toolkit))["DEFAULT_MATHLIB_SRC"])
    if explicit:
        paths = [explicit]
    for path in paths:
        if path and (Path(path) / next(iter(MATH))).is_file():
            return Path(path)
    raise ValueError("supply the v4.34.1 checkout with --mathlib")


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], timeout=8)


def sources(mathlib):
    src = ROOT / "statements_only/statements_only"
    ls = git(ROOT, "ls-tree", "-r", PIN, "--", "statements_only", *[p for p in PINS if p != TAR])
    blobs = {row.split("\t")[1]: row.split()[2] for row in ls.decode().splitlines()}
    members = {}
    with tarfile.open(ROOT / TAR) as tf:
        for entry in tf:
            if entry.isfile():
                key = "statements_only/" + entry.name
                need(key not in members, "duplicate member")
                members[key] = tf.extractfile(entry).read()
    need(set(members) == {p.relative_to(ROOT).as_posix() for p in src.glob("*.lean")}
         and len(members) == 41, "archive inventory")
    for key, data in members.items():
        header = f"blob {len(data)}\0".encode()
        need(data == (ROOT / key).read_bytes() and hashlib.sha1(header + data).hexdigest() == blobs[key],
             "archive/checkout/git bytes")
    for key, expected in PINS.items():
        data = (ROOT / key).read_bytes()
        need(digest(data) == expected, "source pin " + key)
        if key != TAR:
            need(hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == blobs[key], "Git pin")
    need(git(mathlib, "rev-parse", "HEAD").decode().strip() == MATH_PIN, "Mathlib commit")
    for key, expected in MATH.items():
        need(digest((mathlib / key).read_bytes()) == expected, "Mathlib source")
    basic = (mathlib / (HEIGHT + "Basic.lean")).read_text().splitlines()
    need("⨆ i, v (x i)" in basic[235] and "log (mulHeight x)" in basic[271]
         and "logHeight (c • x) = logHeight x" in basic[551], "tuple height")
    lean = (ROOT / ARCH).read_text().splitlines()
    for line, literal in {27: "logHeight fun p", 49: "4 * g", 92: "Subfield.closure", 95: "∃ φ a b",
                          220: "c.1 ^ N", 414: "∃ c ∈ W, ∃ u", 438: "∀ σ", 440: ".Finite",
                          553: "∀ (F E : Type)", 583: "finrank F E"}.items():
        need(literal in lean[line-1], f"archive line {line}")
    return [len(members), sum(map(len, members.values())), "projective", MATH_PIN]


def rational_line(area_power=-2):
    z, t, a, b = s.symbols("z t a b", nonzero=True)
    u = (z-a)/(z-b)
    coeff = -s.diff(u, z).subs(z, 1/t) / (t**2*u.subs(z, 1/t))
    need(s.cancel(coeff).subs(t, 0) == b-a, "dlog at infinity")
    m, n = s.symbols("m n", positive=True)
    degree = n*(m-1)-2*m
    need(s.simplify(2*degree/m-2*n*(m-1)/m+2) == area_power, "area scaling")
    for a0, c in [(6, 35), (8, 27), (-7, 3), (9, 17)]:
        h, k, g = s.gcdex(a0, c)
        need(h*a0+k*c == g == 1, "one global finite dlog witness")
    for p in [2, 3, 5]:
        poly = s.Poly(z**p+1, z, modulus=p)
        need(poly.diff().is_zero and s.Poly((z+1)**p, z, modulus=p) == poly, "inseparable control")
    return ["b-a", str(s.expand(degree)), "area H^-2", "one finite witness"]


def cubic_and_bounds(power=2):
    z, a, c = s.symbols("z a c", nonzero=True)
    w = (a-c)*z/(a*(z-c))
    ratio = s.factor(s.diff(w, z)**3 * (z*(z-a)*(z-c))**2 / (w*(w-1))**power)
    need(s.factor(ratio - a*c*(c-a)) == 0, "cubic pullback")
    m = s.symbols("m", positive=True)
    d = m-3
    for count, target in [(1, 1-4/m), (2, -1-2/m), (3, -3)]:
        need(s.simplify(1+2*d/m-2*count*(1-1/m)-target) == 0, "Jensen exponent")
    k = s.symbols("k", positive=True)
    for rem in range(3):
        # m=3k+rem, remaining two integer weights as balanced as possible.
        left = k + rem//2
        right = k + (rem+1)//2
        diff = s.Poly(s.expand(9*left*right-(3*k+rem)**2).subs(k, k+1), k)
        need(all(c0 >= 0 for c0 in diff.all_coeffs()), "product >=1/9")
    for n in [9, 17]:
        need(s.prod(s.factorint(n*(n-1))) == (6 if n == 9 else 34), "radical recovery")
    need(F(17*16, 9*8) > 2, "raw bounded-profile counterexample")
    return ["a*c*(c-a)", "2*pi <= J/Phi <= 72*pi*e", "N=9,17; radicals 6,34"]


def clusters(edge_shift=2):
    b, r = s.symbols("b r", positive=True)
    need(s.simplify(s.diff(r**(edge_shift-2*b)/(edge_shift-2*b), r) - r**(1-2*b)) == 0, "edge primitive")
    need(s.diff(s.log(r), r) == 1/r, "critical edge")
    sets = [[0, 1, 100, 101], [0, 1, 2, 500], [0, 1, 70, 100, 10001], [0, 4, 8, 12]]
    for pts in sets:
        n = len(pts)
        diameter = pts[-1]-pts[0]
        tau = max(min(x-pts[0], pts[-1]-x) for x in pts)
        packing = max(min(y-x, z-y) for x, y, z in itertools.combinations(pts, 3))
        need(tau <= packing <= 2*tau, "three-point packing")
        degree = (n-2)*5-n
        # Enumerate the integral edge data at m=5 for these small test trees.
        for zeros in itertools.combinations_with_replacement(range(n), degree):
            beta = [F(4-zeros.count(j),5) for j in range(n)]
            need(sum(beta) == 2 and max(beta) < 1, "tree masses")
            side = sum(b for x,b in zip(pts,beta) if x-pts[0] <= pts[-1]-x)
            need(max(side,2-side) >= 1, "binary root neck")
        for i, j in itertools.combinations(range(n), 2):
            single = max(pts[k+1]-pts[k] for k in range(i, j))
            need(single <= pts[j]-pts[i] <= (n-1)*single, "single linkage")
        need(0 < tau <= F(diameter, 2), "diameter normalization")
    # Two root children receive exactly unit exponent each at finite degree.
    need([sum(F(i, 2) for i in branch) for branch in [(1,1), (1,1)]] == [1,1], "balanced split")
    return ["finite tree edge exponents 2-2*beta", "upper witness on a diameter triple", len(sets)]


def plane_reduce(expr, x, y, cubic):
    p, q = s.fraction(s.factor(expr))
    return s.rem(s.expand(p), y**2-cubic, y) == 0 and q != 0


def dyadic_identities():
    x, y = s.symbols("x y", nonzero=True)
    cubic = x**3-2*x
    h = x*x+2
    z = h/(4*x)
    delta = lambda a: 2*y*s.diff(a, x)+(3*x*x-2)*s.diff(a, y)
    for expr in [delta(-x/y)/(-x/y)+h/y, delta(h)/h-4*x*y/h,
                 delta(z)-y*(1-4*z*z+z*x), y*y-4*x*(z*x-1),
                 (3*x*x-2)-(12*z*x-8)]:
        need(plane_reduce(expr, x, y, cubic), "elliptic derivation")
    need(len({F(i, 2)+5*F(j, 4) - math.floor(F(i, 2)+5*F(j, 4))
              for i, j in itertools.product(range(2), repeat=2)}) == 4, "orthogonal Gauss basis")
    slope = F(3-2, 2)
    x2 = slope*slope+2
    need((x2, slope*(-1-x2)-1) == (F(9,4), F(-21,8)), "double")
    return ["dlog t=-H/y", "dlog H=4xy/H", "Gauss basis classes 0,2,5,7 mod 4"]


def verify_halfline(expressions, t):
    for expr in expressions:
        poly = s.Poly(s.expand(expr), t)
        need(all(c >= 0 for c in poly.all_coeffs()), "ordered-group affine inequality")


def dyadic_cones(wild=F(5,4)):
    # Coordinates b=v(x), c=v(y), d=v(x^2+2); v(2)=1 in the coefficient notation.
    # t ranges over nonnegative differences in the divisible hull of ANY ordered group.
    t = s.symbols("t", nonnegative=True)
    q = s.Rational
    def region(b, c, d, rate):
        verify_halfline([wild-rate, 2+b-2*rate, q(5,2)+c-3*rate, q(5,2)+d-4*rate], t)
    b = q(1,2)-t
    region(b, 3*b/2, 2*b, b/2)
    b = q(1,2)+t
    region(b, (1+b)/2, 1, (1-b)/2)
    # At b=1/2 cover the closed intervals by checking endpoints (affine).
    for d in [1, 2]:
        d = s.Integer(d)
        region(q(1,2), q(1,4)+d/2, d, d/2-q(1,4))
    region(q(1,2), q(5,4)+t, 2, q(3,4)-t)
    for d in [s.Integer(2), q(5,2)]:
        region(q(1,2), q(5,4), d, d-q(5,4))
    d = q(5,2)+t
    region(q(1,2), q(5,4), d, q(15,4)-d)
    return ["four affine witness inequalities on every cone", "vertices 1,2,5/2"]


def val2(x):
    if x == 0:
        return math.inf
    x = F(x)
    def order(v):
        v = abs(v)
        return (v & -v).bit_length()-1
    return order(x.numerator)-order(x.denominator)


def basis(m):
    for i, j in itertools.product(range(2), repeat=2):
        for k in range((m-2*i-3*j)//4+1):
            yield i, j, k, math.ceil(F(5*m-2*i-5*j-10*k, 4))


def eval_cost(m, x, y):
    terms = []
    for i, j, k, exponent in basis(m):
        f = 2**exponent * F(x)**i * F(y)**j * (F(x)**2+2)**k
        terms.append(val2(f))
    return min(terms)


def dyadic_lattice(expected=3):
    for m in range(1, 65):
        pole_orders = sorted(2*i+3*j+4*k for i,j,k,_ in basis(m))
        need(pole_orders == [0, *range(2, m+1)], "Riemann-Roch basis")
        for i,j,k,e in basis(m):
            weight = 2*i+5*j+10*k
            need(4*(e-1)+weight < 5*m <= 4*e+weight, "sharp Gauss ceiling")
    qs = [(F(-1),F(1)), (F(9,4), F(-21,8)), (F(0),F(0))]
    rows = [[eval_cost(m, x, y) for m in (1,2,3,4,8,16)] for x,y in qs]
    need(rows[0][3] == expected and rows[1][0] == 2 and rows[1][3] == -1, "exhibited optima")
    need(rows[0][-1] == 10 and rows[2][-1] == 14, "two limit slopes")
    return rows


def invariants(discriminant_weight=40):
    pts = [(0,1), (1,1), (-1,1), (s.I,1), (-s.I,1), (1,0)]
    def edge(pair):
        (a,b),(c,d) = (pts[i] for i in pair)
        return s.expand((a*d-b*c)**2)
    def paired(edges):
        return s.prod(edge(e) for e in edges)
    indices = tuple(range(6))
    perms = list(itertools.permutations(indices))
    # Orbit sums of three graph types. Divide by graph stabilizer orders.
    i2 = sum(paired(zip(p[::2],p[1::2])) for p in perms)/48
    tri = lambda p: tuple(itertools.combinations(p[:3],2))+tuple(itertools.combinations(p[3:],2))
    i4 = sum(paired(tri(p)) for p in perms)/72
    i6 = sum(paired(tri(p)+tuple(zip(p[:3],p[3:]))) for p in perms)/12
    i10 = paired(itertools.combinations(indices,2))
    vals = [s.expand(v) for v in (i2,i4,i6,i10)]
    need(vals == [-40,-80,320,-256], "homogeneous sextic brackets")
    x, r = s.symbols("x r")
    need(s.discriminant(x**5-r**8*x,x) == -256*r**discriminant_weight, "scaled discriminant")
    return list(map(int, vals))


def stable_radius(expected=F(1,4)):
    x, u = s.symbols("x u", nonzero=True)
    X = u+1/u
    for sign in [1,-1]:
        need(s.factor((u**5+u)*(u+sign)**2/u**4-(X**2-2)*(X+sign*2)) == 0, "elliptic quotient")
        need(s.factor(s.diff(X,u)*u**2/(u+sign) - (u-sign)) == 0, "independent quotient forms")
        f = (x*x-2)*(x+sign*2)
        need(160**3 == 8000*16*s.discriminant(f,x), "elliptic j")
    rhs = s.expand(s.cancel(u**6*((1+1/u)**5-(1+1/u))))
    need(rhs == 4*u**5+10*u**4+10*u**3+5*u**2+u, "infinity chart")
    P = s.sqrt(5)*u+s.sqrt(10)*u**2
    G = s.expand(rhs-P**2)
    need(s.expand(G-(u+(10-2*s.sqrt(50))*u**3+4*u**5)) == 0, "square completion")
    w = F(1,2)
    need([F(e) - j*w for j,e in [(1,0),(3,1),(5,2)]] == [-w]*3
         and expected == w/2, "boundary valuation")
    need(s.Poly(u+u**3+u**5-u*(1+u+u**2)**2, u, modulus=2).is_zero, "residue normalization")
    need(not s.Poly(u+u**3+u**5, u, modulus=2).diff().is_zero, "purely inseparable residue degree two")
    need(s.factor(2/(s.I-1)**2-s.I) == 0, "central tangent inversion")
    special = [F(c,2**weight) for c, weight in zip([-40,-80,320,-256], [2,4,6,10])]
    need(special == [-10,-5,5,F(-1,4)], "attaining dyadic invariants")
    return ["j=8000 twice", "v^2=u(1+u+u^2)^2", "radius 2^(1/4)",
            "two supersingular elliptics", list(map(str,special))]


def window(scale=1):
    X = s.symbols("X")
    for g in range(1, 18):
        a0, b0 = 2*g, 2*g+1
        need({-b0*i % a0 for i in range(a0)} == set(range(a0)),
             "completed field has full ramification index")
        p = 3
        # The first binomial term at the positive odd exponent survives every lower pole function.
        need(s.series(s.sqrt(1-X/p), X, 0, 2).coeff(X,1) == -s.Rational(1,2*p)
             and all(-2*i != 2*g+1 for i in range(g+1)), "single-order hyperelliptic failure")
        k = 4*g
        N = k+1
        a = scale*(F(1,k)+F(1,k-1))/2
        for j in range(1,k):
            need(max(math.comb(j,h)*a**h for h in range(1,j+1)) < 1, "short window")
            need(all(h*N-j != N-k for h in range(j+1)), "uncancellable coefficient")
        need(k*a > 1, "archimedean endpoint")
        for gaps in [set(range(1,g+1)), set(range(1,2*g,2))]:
            semigroup = {n for n in range(4*g+4) if n not in gaps}
            for n in range(2*g+2,4*g+4):
                need(any(n-j in semigroup for j in semigroup if 0 < j < n), "actual pole semigroup")
    return ["ordinary and hyperelliptic extremes", "archimedean endpoint gap", "coprime degree and one-order failure", "17 genus controls"]


def screens():
    base = dict(claim_type="exploration", scope="unconditional", prime_additive="none", jet_symbol="m",
                gain_expr=None, cost_expr=None, certified_symbols={}, invariants=None, wild_slopes=None,
                trap_gains=None, offset_11a1_X1583=None, assumed_lower_bounds=[])
    cases = [
        ("dyadic-lattice", {"wild_slopes":{"x3-2x_p2":"5/4"}}, "NOT_YET_REFUTED", []),
        ("radical-extractor", {"prime_additive":"nonlinear"}, "NOT_YET_REFUTED", []),
        ("false-linear-gain", {"claim_type":"positivity","prime_additive":"valuation_linear",
                               "gain_expr":"m","cost_expr":"0"}, "KILLED", ["CONSERVATION_COLLAPSE"]),
        ("false-scalar-slope", {"wild_slopes":{"x3-2x_p2":"5/8"}}, "KILLED", ["WILD_SLOPE_MISMATCH"]),
    ]
    out = {}
    with tempfile.TemporaryDirectory() as td:
        for label, fields, verdict, codes in cases:
            path = Path(td) / "candidate.json"
            path.write_bytes(packed(dict(base, id="astra-6p4-"+label) | fields))
            proc = subprocess.run([sys.executable,"-B",str(ROOT/ATLAS),"--screen",str(path)],
                                  cwd=ROOT, capture_output=True, text=True, timeout=5)
            result = json.loads(proc.stdout.strip().splitlines()[-1])
            need((proc.returncode,result["verdict"],result["codes"]) == (int(verdict=="KILLED"),verdict,codes),
                 "live calibration verdict "+label)
            out[label] = [verdict, codes]
    return out


STAGES = {"sources": sources, "line": rational_line, "cubic": cubic_and_bounds,
          "tree": clusters, "elliptic": dyadic_identities, "cones": dyadic_cones,
          "lattice": dyadic_lattice, "invariants": invariants, "stable": stable_radius,
          "window": window, "screen": screens}


def timeout_handler(*_):
    raise TimeoutError("stage exceeded 15 seconds")


def fingerprint(mathlib):
    files = [ROOT / key for key in PINS] + sorted((ROOT / "statements_only/statements_only").glob("*.lean"))
    files += [mathlib/key for key in MATH] + [Path(__file__)]
    return digest(packed([PIN, MATH_PIN, s.__version__, list(sys.version_info[:3]),
                          git(mathlib,"rev-parse","HEAD").decode().strip(), *[digest(p.read_bytes()) for p in files]]))


def save(path, state):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        f.write(packed(state))
        f.flush()
        os.fsync(f.fileno())
    os.replace(f.name, path)


def run(names, mathlib, checkpoint, resume=False, quiet=False):
    key = fingerprint(mathlib)
    state = {"key":key,"stages":{}}
    if resume and checkpoint.exists():
        previous = json.loads(checkpoint.read_bytes())
        need(previous.get("key") == key, "checkpoint sources changed")
        state = previous
    reused = []
    signal.signal(signal.SIGALRM, timeout_handler)
    for name in names:
        if name in state["stages"]:
            row = state["stages"][name]
            need(row["seal"] == digest(packed([key,name,row["facts"]])), "damaged stage receipt")
            reused.append(name)
            if not quiet:
                print(f"{name:11s} REUSED")
            continue
        start = time.perf_counter()
        signal.setitimer(signal.ITIMER_REAL, 15)
        try:
            facts = sources(mathlib) if name == "sources" else STAGES[name]()
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
        elapsed = time.perf_counter()-start
        need(elapsed <= 15, "stage budget")
        state["stages"][name] = dict(facts=facts, seconds=elapsed, seal=digest(packed([key,name,facts])))
        if checkpoint:
            save(checkpoint,state)
        if not quiet:
            print(f"{name:11s} {elapsed:.3f}s {json.dumps(facts,sort_keys=True)}", flush=True)
    return reused


def selftest(mathlib):
    controls = [("wrong area scaling", lambda: rational_line(-1)),
                ("wrong cluster edge primitive", lambda: clusters(1)),
                ("wrong invariant weight", lambda: invariants(20)),
                ("missing archimedean endpoint obstruction", lambda: window(F(1,2))),
                ("wrong cubic tensor exponent", lambda: cubic_and_bounds(3)),
                ("stable slope as base rate", lambda: dyadic_cones(F(3,4))),
                ("constant-only dyadic answer", lambda: dyadic_lattice(5)),
                ("unit dyadic radius", lambda: stable_radius(F(0)))]
    for label, mutation in controls:
        try:
            mutation()
        except AssertionError:
            print("REJECT",label)
        else:
            raise AssertionError("surviving mutant "+label)
    with tempfile.TemporaryDirectory() as td:
        cp = Path(td)/"state.json"
        run(["line"],mathlib,cp,quiet=True)
        need(run(["line","tree"],mathlib,cp,resume=True,quiet=True) == ["line"], "selective resume")
        state = json.loads(cp.read_bytes())
        state["stages"]["line"]["facts"] = ["affine height"]
        save(cp,state)
        try:
            run(["line"],mathlib,cp,resume=True,quiet=True)
        except AssertionError as exc:
            need(str(exc) == "damaged stage receipt", "checkpoint mutation")
        else:
            raise AssertionError("damaged checkpoint accepted")
    print("PASS 8 mathematical mutations, selective resume, damaged receipt")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--mathlib")
    ap.add_argument("--stage", choices=STAGES, action="append")
    ap.add_argument("--checkpoint", type=Path)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    if args.resume and not args.checkpoint:
        ap.error("--resume requires --checkpoint")
    lib = mathlib_root(args.mathlib)
    start = time.perf_counter()
    if args.selftest:
        signal.signal(signal.SIGALRM, timeout_handler)
        signal.setitimer(signal.ITIMER_REAL, 15)
        try:
            selftest(lib)
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
    else:
        run(args.stage or list(STAGES),lib,args.checkpoint,args.resume)
    print(f"PASS {time.perf_counter()-start:.3f}s")


if __name__ == "__main__":
    main()
