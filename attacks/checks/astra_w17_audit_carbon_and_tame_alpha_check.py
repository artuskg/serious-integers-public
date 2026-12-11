#!/usr/bin/env python3
"""Exact certificates accompanying the Wave 17 Carbon audit. No Lean build."""

import argparse
import hashlib
import io
import json
import math
import os
import platform
import signal
import subprocess
import sys
import tarfile
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
PIN = "42dec6058ed428e1b41e38bedc8f08fde49ebb5d"
SUPPLEMENT = "b187548f87f52ae059fe5f1cb30c010c8abd6803"
ARCHIVE = "attacks/wave-15r/statements_only.tar"
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
MANIN = "attacks/checks/front2_fable_check.py"
READ_SET = (
    ("90bb9c0", "attacks/wave-16/carbon_redteam_w17_phase4_and_fable_audit.md"),
    ("90bb9c0", "attacks/checks/carbon_redteam_w17_fable_check.py"),
    ("1782802", "attacks/wave-16/fable_review_w17_phase4_and_listb.md"),
    ("208f74c", "STRENGTH_LEDGER.md"),
)


class Mismatch(ValueError):
    pass


def require(condition, label):
    if not condition:
        raise Mismatch(label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def check_archive(digest):
    require(digest == TAR_SHA, "archive digest")


def custody():
    raw = (ROOT / ARCHIVE).read_bytes()
    check_archive(sha(raw))
    pinned = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as archive:
        for member in archive:
            if member.isdir():
                continue
            name = Path(member.name)
            require(member.isfile() and name.parent == Path("statements_only")
                    and name.suffix == ".lean", "regular Lean member")
            path = "statements_only/" + name.as_posix()
            require(path not in pinned, "unique member")
            source = archive.extractfile(member).read()
            require((ROOT / path).read_bytes() == source, "checkout differs: " + path)
            pinned[path] = source
    tree = git("ls-tree", "-rz", PIN, "--", "statements_only/statements_only")
    blobs = {p.decode(): meta.split()[-1] for row in tree.split(b"\0") if row
             for meta, p in [row.split(b"\t", 1)] if p.endswith(b".lean")}
    require(len(pinned) == 41 and set(pinned) == set(blobs), "complete pinned Lean set")
    for path, data in pinned.items():
        blob = b"blob " + str(len(data)).encode() + b"\0" + data
        require(hashlib.sha1(blob).hexdigest().encode() == blobs[path], "Git blob: " + path)
    require(git("rev-parse", SUPPLEMENT + "^").decode().strip() == PIN, "supplement parent")
    require(git("diff", "--name-only", PIN, SUPPLEMENT, "--", "statements_only") == b"",
            "supplement archive tree")
    inputs = {path: sha(git("show", ref + ":" + path)) for ref, path in READ_SET}
    helper = git("show", PIN + ":" + MANIN)
    require(helper == (ROOT / MANIN).read_bytes(), "Manin helper drift")
    return {"archive": sha(raw), "bytes": len(raw), "members": len(pinned),
            "source_bytes": sum(map(len, pinned.values())), "sources": inputs, "Manin": sha(helper)}


def valuation(q, p=2):
    if not q:
        return math.inf
    value = Fraction(q)

    def exponent(n):
        count = 0
        while n % p == 0:
            count += 1
            n //= p
        return count

    return exponent(abs(value.numerator)) - exponent(value.denominator)


def rem(expr, mod, variable):
    return sp.rem(sp.expand(expr), mod, variable)


def quad_break(e, defect):
    require(0 < defect < 2 * e and defect % 2 == 1, "odd subcritical defect")
    shift = (defect - 1) // 2
    require(defect - 2 * shift == 1 and e - shift >= 1, "quadratic Eisenstein")
    return 2 * (e - shift) - 1


def herbrand(lower, orders):
    prev, value, result = 0, Fraction(0), []
    for end, order in zip(lower, orders, strict=True):
        value += Fraction((end - prev) * order, orders[0])
        result.append(value)
        prev = end
    return result


def ramification(mutation=None):
    u, w, T, s = sp.symbols("u w T s")
    poly = T**4 + 2*T**3 - 12*T**2 + 8*T - 2
    transform = (u**3 - u**2 + 4*u - 2) / 4
    if mutation == "uniformizer":
        transform += 1
    inverse = (-5*T**3 - 11*T**2 + 62*T - 22) / 7
    require(rem(poly.subs(T, transform), u**4 - 12, u) == 0, "uniformizer substitution")
    require(rem(inverse.subs(T, transform) - u, u**4 - 12, u) == 0, "inverse generator")
    coeffs = sp.Poly(poly, T).all_coeffs()
    require(list(map(valuation, coeffs)) == [0, 1, 2, 3, 1], "Eisenstein coefficients")
    discs = [valuation(sp.discriminant(P, T)) for P in (poly, (1+T)**4 - 3)]
    require(discs == [6, 8], "quotient differents")

    def torsion(variable, fourth, i, x1, x2, A, square):
        def reduce(e):
            return rem(rem(e, s**2 + 3, s), variable**4 - fourth, variable)
        require(reduce(i**2+1) == 0 and reduce(x1**2-x2**2) != 0, "distinct x orbits")
        for x in (x1, x2):
            require(reduce(3*x**4+6*A*x**2-A**2) == 0, "division polynomial")
        y1, y2 = [reduce(x**3+A*x) for x in (x1, x2)]
        require(reduce(y1*y2-square**2) == 0, "square product")
        return y1

    iw = s*w**2/3
    x1 = (1+w**2)*w**3/3
    x2 = iw*(w**2-1)*w**3/3
    yw = torsion(w, 3, iw, x1, x2, -2, 4*(w-s*w**3/3)/3)
    require(rem(yw*w**3 - 4*(1+w**2), w**4-3, w) == 0, "first ordinate")
    require(rem((w+s*w**3/3)**2-2*s, w**4-3, w).expand().subs(s**2, -3).expand() == 0,
            "quadratic subfield")
    inv = sp.invert(T**4, poly, T)
    defects = []
    weights = []
    for A, a in ((1, 1+T), (-1, sp.Integer(1))):
        xu = (6*u-A*u**3)/12
        iu = s*u**2/6
        ysq = torsion(u, 12, iu, xu, xu.subs(u, iu*u), A, (u-s*u**3/6)/3)
        diff = rem(ysq.subs(u, inverse)*inv-a**2, poly, T)
        # Integral uniformizer basis: the finite summand values are distinct modulo 4.
        weighted = [4*valuation(c)+i for (i,), c in reversed(sp.Poly(diff, T).terms())]
        weights.append(weighted)
        defects.append(min(weighted))
    require(defects == ([5, 3] if mutation == "defect" else [3, 5]), "odd defects")
    breaks = [quad_break(4, k) for k in [*defects, 1]]
    upper = [herbrand([1, breaks[0]], [8, 2]), herbrand([1, breaks[1]], [8, 2]),
             herbrand([1, 3, breaks[2]], [8, 4, 2])]
    swan = [2*row[-1] for row in upper]
    require(swan == [4, 3, 6], "Swan from upper filtration")
    return {"disc": discs, "k": [*defects, 1], "basis_weights": weights, "top": breaks,
            "upper": [[str(x) for x in row] for row in upper], "Swan": list(map(int, swan))}


def analytic(mutation=None):
    k = sp.symbols("k", integer=True, nonnegative=True)
    gamma_residue = (-1)**(2*k)*sp.cos(sp.pi*k)/sp.factorial(2*k)
    integral_residue = (-1)**k/sp.factorial(2*k)
    if mutation == "residue":
        integral_residue = -integral_residue
    require(sp.simplify(gamma_residue-integral_residue) == 0, "all Mellin residues")
    beta, theta, line = map(Fraction, ("3/5", "7/20", "1/2"))
    order = line+(beta-line)/theta
    require(order == Fraction(11, 14) and beta+theta-line == Fraction(9, 20), "exponents")
    powers = [beta+j*(theta-line) for j in range(1, 6)]
    require(powers[-1] < 0 and powers[0] < line, "Taylor variation and first error")
    # The two greedy choices have normalized error |d-1| for 0 <= d <= 2.
    d = sp.symbols("d", real=True)
    require(sp.solveset(abs(d-1) <= 1, d, domain=sp.S.Reals) == sp.Interval(0, 2),
            "greedy invariant")
    b, l, a = sp.symbols("b l a")
    critical = (b-l)/(1-b)
    gamma = (a+l)/(1+a)
    require(sp.cancel(gamma.subs(a, critical)-b) == 0, "sharp Perron exponent")
    require(sp.cancel(1-(1-l)/(1+a)-gamma) == 0, "smoothing width")
    require(sp.cancel(l+a*(1-l)/(1+a)-gamma) == 0, "Mellin truncation exponent")
    # Limit moment matrices of the prime blocks, all entries rational.
    for m in range(6):
        mat = sp.Matrix([[sp.Rational((2*i+1)**(j+1)-(2*i)**(j+1), j+1)
                          for i in range(m+2)] for j in range(m+1)])
        minors = []
        for i in range(m+2):
            cols = [h for h in range(m+2) if h != i]
            minors.append(mat[:, cols].det())
        require(all(d > 0 for d in minors), "positive ordered minors")
        vec = sp.Matrix([(-1)**i*d for i, d in enumerate(minors)])
        if mutation == "moment" and m == 2:
            vec[0] += 1
        require(mat*vec == sp.zeros(m+1, 1), "block moments")
    # The sharp model retains the true signs outside its blocks.
    require([Fraction(h, 2)-Fraction(g, 10) for h, g in [(12, 60), (0, 0), (2, 0)]]
            == [0, 0, 1], "five-cycle permutation identity")
    return {"A": str(order), "Chebotarev": str(powers[0]), "Taylor": list(map(str, powers)),
            "critical_at_3_5": str((beta-line)/(1-beta)), "moment_matrices": 6}


def local_identities(mutation=None):
    x, y, a1, a2, a3, a4, a6 = sp.symbols("x y a1 a2 a3 a4 a6")
    F = y**2+a1*x*y+a3*y-x**3-a2*x**2-a4*x-a6
    U, V = F.diff(y), -F.diff(x)
    D = lambda f: f.diff(x)*U+f.diff(y)*V
    require(sp.expand(D(F)) == 0, "tangent derivation")
    mat = sp.Matrix([[a1, 2], [6*x+2*a2, -a1]])
    require((mat*sp.Matrix([U, V])-sp.Matrix([D(U), D(V)])).applyfunc(sp.expand)
            == sp.zeros(2, 1), "nodal derivative matrix")
    require(sp.expand(mat.det()-sp.hessian(F, (x, y)).det()) == 0, "Hessian determinant")
    leading = (-1 if mutation != "infinity" else 1)*x**3
    require(rem(y*U-x*V-(leading+a4*x+2*a6-a3*y), F, y) == 0, "infinity numerator")
    # Smooth supersingular dyadic control and split/nonsplit node Hessians.
    good = {a1: 0, a2: 0, a3: 1, a4: 0, a6: 0}
    require(sp.Poly(U.subs(good), x, y, modulus=2).as_expr() == 1, "supersingular unit")
    for p in (2, 3, 5, 7):
        field = range(p)
        centers = 0
        for b1 in field:
            for b2 in field:
                # At a translated double point the tangent cone is Y^2+b1*X*Y-b2*X^2.
                if (b1*b1+4*b2) % p == 0:
                    continue
                for dx in field:
                    for dy in field:
                        if (dx,dy) != (0,0):
                            require(((b1*dx+2*dy) % p, (2*b2*dx-b1*dy) % p) != (0,0),
                                    "invertibility at an ordinary double point")
                centers += 1
        require(centers > 0, "node fixtures")
    return {"infinity": "-x^3+a4*x+2*a6-a3*y", "nodal_det": "-a1^2-4*a2-12*x"}


def frey(mutation=None):
    # Invoke only the exact integral modular-symbol routines in the pinned helper.
    import front2_fable_check as symbols
    rows = []
    for A, B, N, degree in ((-5, 32, 30, 2), (-1, 64, 42, 4)):
        model = (1, (B-A-1)//4, 0, -(A*B)//16, 0)
        c4, _, disc = symbols.w_invariants(*model)
        require(disc == (A*B*(A+B))**2//256 and valuation(c4) == 0, "minimal Frey")
        require(math.prod(sp.factorint(disc)) == N and math.gcd(c4, disc) == 1, "conductor")
        eig = symbols.eigen_data(N, model)
        require(eig["degree"] == degree + int(mutation == "degree"), "optimal modular degree")
        rows.append([N, c4, disc, int(eig["genus"]), degree])
    wild = (0, -7, 0, -8, 0)
    c4, _, disc = symbols.w_invariants(*wild)
    require(disc == 2**10*3**4 and valuation(c4, 3) == 0, "level 24 discriminant")
    # y=Y+x gives a1=2, a2=-8, a4=-8. Auxiliary cubic U^3, final a4/8 odd.
    require((-8//2) % 2 == (-8//4) % 2 == 0 and (-8//8) % 2 == 1, "Tate III* exit")
    f2 = valuation(disc)+1-8
    require(f2 == 3 and 2**f2*3 == 24 and symbols.genus_X0(24)[0] == 1, "level 24")
    js = []
    for B in (32, 288):
        c, _, d = symbols.w_invariants(1, B//4, 0, B//16, 0)
        js.append(Fraction(c**3, d))
    require(js[0] != js[1], "same residue data, different j")
    return {"24": [c4, disc, f2, f2-2, 1], "semistable": rows,
            "residue_counterexample_j": list(map(str, js))}


def tame(mutation=None):
    x, y, c, A, B = sp.symbols("x y c A B", nonzero=True)
    f = x**3 + A*x + B
    scaled = f.subs({x: c**2*x, A: c**4*A, B: c**6*B}, simultaneous=True)
    require(sp.expand(scaled-c**6*f) == 0, "short scaling")
    disc = -16*(4*A**3+27*B**2)
    require(sp.expand(disc.subs({A: c**4*A, B: c**6*B})-c**12*disc) == 0, "Delta scale")
    p = 7
    fixtures = [(0, p, 2), (p, 0, 3), (0, p**2, 4), (p**2, p**3, 6),
                (0, p**4, 8), (p**3, 0, 9), (0, p**5, 10)]
    dg = []
    for aa, bb, d in fixtures:
        v = valuation(disc.subs({A: aa, B: bb}), p)
        radius = min(Fraction(valuation(aa, p), 4) if aa else math.inf,
                     Fraction(valuation(bb, p), 6) if bb else math.inf)
        require(v == d and radius == Fraction(d, 12), "smooth scaled cubic")
        dg.append(str(radius))
    for n in (1, 2, 3, 6, 13, 28):
        aa, bb = -3*p**2, p**3*(2+p**n)
        d = valuation(disc.subs({A: aa, B: bb}), p)
        slope = Fraction(d, 12) if mutation == "star" else Fraction(valuation(-48*aa, p), 4)
        require(d == 6+n and 3*valuation(-48*aa, p)-d == -n and slope == Fraction(1, 2),
                "nodal twist slope")
    require(sp.expand((x-1)**2*(x+2)-(x**3-3*x+2)) == 0, "scaled node")
    z = sp.Symbol("z")
    require(sp.expand(4*(-3)**3+27*(2+z)**2-27*z*(4+z)) == 0, "all-n twist")
    # c^3=2 scales y^2+2y=x^3 to y'^2+y'=x'^3; d=4, c4=0.
    require(valuation(-27*2**4) == 4 and valuation(-27) == 0, "tame dyadic IV")
    return {"potentially_good": dg, "star_slope": "1/2", "star_n": [1, 2, 3, 6, 13, 28],
            "tame_dyadic_control": "1/3"}


def ring(mutation=None):
    t = sp.Symbol("t")
    poly = lambda expr: sp.Poly(expr, t, modulus=3)
    u = poly(2*t+(t**2+1)**3)
    a = poly(t**3*(t**4+t**3+1))
    c = a+poly(1)
    a0, a1 = poly(t**6+t**3+t**6*(t**2+1)**3), poly(2*t**6)
    require(a0+a1*u == a and all(i % 3 == 0 for f in (a0, a1) for (i,) in f.monoms()),
            "Frobenius coordinates")
    require(a1*u.diff() == a.diff(), "dual derivation")
    radical = poly(t*(t**4+t**3+1))*c
    require(radical.gcd(radical.diff()).degree() == 0 and (a*c).exquo(radical) == poly(t**2),
            "finite radical")
    numerator = (a1*radical).exquo(a*c).monic()
    require(numerator == poly(t**(3 if mutation == "radical" else 4)), "normalized numerator")
    pairs = [(a, b) for a in range(6) for b in range(6) if math.gcd(math.gcd(a,b),6) == 1]
    for a, b in pairs:
        for p in (2, 3):
            require((a*b*(a+b)) % p == 0 or (a-b) % p == 0, "rational content")
    return {"basis": [str(a0.as_expr()), str(a1.as_expr()), "0"], "n": "t^4",
            "primitive_residue_pairs_mod_6": len(pairs)}


def selftest():
    probes = [(check_archive, "0"*64, "archive digest"),
              (ramification, "uniformizer", "uniformizer substitution"),
              (ramification, "defect", "odd defects"), (quad_break, None, "odd subcritical defect"),
              (analytic, "residue", "all Mellin residues"), (analytic, "moment", "block moments"),
              (local_identities, "infinity", "infinity numerator"), (frey, "degree", "optimal modular degree"),
              (tame, "star", "nodal twist slope"), (ring, "radical", "normalized numerator")]
    for routine, arg, expected in probes:
        try:
            routine(arg) if arg is not None else routine(4, 4)
        except Mismatch as exc:
            require(str(exc) == expected, "unrelated rejection")
        else:
            raise Mismatch("survived mutation: " + expected)
    return {"rejected": [row[-1] for row in probes]}


def timed(fn):
    def expired(_signum, _frame):
        raise TimeoutError("15-second stage alarm: " + fn.__name__)
    previous = signal.signal(signal.SIGALRM, expired)
    start = time.perf_counter_ns()
    try:
        signal.alarm(15)
        value = fn()
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, previous)
    return {"value": value, "ns": time.perf_counter_ns()-start, "sha256": sha(canonical(value))}


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as fp:
        fp.write(canonical(data))
        fp.flush()
        os.fsync(fp.fileno())
    os.replace(fp.name, path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home()/".cache"))
    parser.add_argument("--checkpoint", type=Path, default=cache/"wave17"/"carbon-tame-alpha.json")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("pinned modular-symbol routines require normal assertions")
    start = time.perf_counter_ns()
    first = timed(custody)
    key = sha(canonical([first["sha256"], sha(Path(__file__).read_bytes()),
                         platform.python_version(), sp.__version__]))
    state = {"key": key, "stages": {}}
    if args.resume:
        state = json.loads(args.checkpoint.read_bytes())
        require(state["key"] == key, "checkpoint input mismatch")
        for row in state["stages"].values():
            require(sha(canonical(row["value"])) == row["sha256"], "damaged checkpoint")
    print("Python", platform.python_version(), "SymPy", sp.__version__)
    for fn in (custody, ramification, analytic, local_identities, frey, tame, ring):
        cached = args.resume and fn != custody and fn.__name__ in state["stages"]
        if not cached:
            state["stages"][fn.__name__] = first if fn == custody else timed(fn)
            save(args.checkpoint, state)
        row = state["stages"][fn.__name__]
        print(fn.__name__, "resumed" if cached else "verified", row["ns"], "ns", row["sha256"])
    if args.selftest:
        row = timed(selftest)
        print("selftest", len(row["value"]["rejected"]), "rejections", row["ns"], "ns", row["sha256"])
    print("total", time.perf_counter_ns()-start, "ns")


if __name__ == "__main__":
    main()
