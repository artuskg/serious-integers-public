#!/usr/bin/env python3
"""Independent Gate-B 26 certificates. Run with Python, SymPy and mpmath."""

import argparse
import hashlib
import json
import math
import os
import signal
import subprocess
import tarfile
import tempfile
import time
from pathlib import Path

import mpmath as mp
import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
PIN = "d4cb0bfb68f870bf98cc0af926389e88c6953326"
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
ARCHIVE = "statements_only/statements_only"
FILES = {
    "attacks/lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean":
        "cc734664a3c71cc9d023fadbc5eec3b528a1229358364d47a97690116175cc70",
    "attacks/checks/fable_w11_smoothcurve_disc_to_forms_check.py":
        "bf7ef07430dabae20264a884121cd2b8fe6ad44c03bed09e73e348f4377c3c11",
    "attacks/wave-11/fable_w11_smoothcurve_disc_to_forms_and_g0_abc.md":
        "0c9a7ff7db78706e82fdec8e75b65faf81980e88ec45b0321b615358d7e5598b",
    f"{ARCHIVE}/SharpMordellConjecture.lean":
        "2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283",
    f"{ARCHIVE}/BombieriLangHeights.lean":
        "4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d",
    f"{ARCHIVE}/AbcInequalityRationals.lean":
        "3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af",
    f"{ARCHIVE}/AbcInequalityFields.lean":
        "6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9",
}
Q = sp.Rational
LIMIT = Q(7, 8)


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pinned(relative):
    return subprocess.check_output(["git", "show", f"{PIN}:{relative}"], cwd=ROOT)


def custody(tar_path):
    for name, expected in FILES.items():
        data = (ROOT / name).read_bytes()
        require(sha(data) == expected and data == pinned(name), name)
    if tar_path is None:
        return "3 targets and 4 archive files match their pinned blobs"
    require(sha(tar_path.read_bytes()) == TAR_SHA, "TAR digest")
    with tarfile.open(tar_path) as archive:
        members = [m for m in archive if m.isfile() and m.name.startswith("statements_only/")
                   and Path(m.name).suffix == ".lean" and not Path(m.name).name.startswith("._")]
        names = {Path(m.name).name for m in members}
        tree = subprocess.check_output(["git", "ls-tree", "--name-only", f"{PIN}:{ARCHIVE}"],
                                       cwd=ROOT, text=True).splitlines()
        require(len(members) == len(names) == 41 and names == set(tree)
                == {f.name for f in (ROOT / ARCHIVE).glob("*.lean")}, "archive inventory")
        for member in members:
            name = f"{ARCHIVE}/{Path(member.name).name}"
            require(archive.extractfile(member).read() == pinned(name) == (ROOT / name).read_bytes(), name)
    return "41/41 TAR, pinned blob and checkout byte comparisons; 3 pinned targets"


def identities():
    x, y = sp.symbols("x y")
    X = x - 1
    E = x*x + 1
    T = X*X - 2
    Z = T/4
    z = Z - 1
    t = y/X - 1
    p = t/X - 1
    cubic = x**3 - x
    modulus = sp.Poly(y*y - cubic, y, domain=sp.QQ.frac_field(x))

    def zero(expression):
        num, den = sp.together(expression).as_numer_denom()
        num, den = (sp.Poly(poly, y, domain=modulus.domain) for poly in (num, den))
        return num.rem(modulus).is_zero and not den.rem(modulus).is_zero

    deriv = lambda f: 2*y*sp.diff(f, x) + sp.diff(cubic, x)*sp.diff(f, y)
    U = 1 + 2*Z
    D = U*(p*p + 2*p) + 2*Z
    N = Z + U*p
    formulas = [
        (y, 3*x*x-1), (E, 4*x*y), (t, T/X), (p, 2*(z-X+U*p)/U), (T, 4*X*y), (z, X*y),
    ]
    for f, df in formulas:
        require(zero(deriv(f)/f - df/f), f"incorrect logarithmic derivative of {f}")
    relations = [
        y*y - X*x*(x+1), t*t + 2*t - E/X, T - E + 2*(x+1),
        X*X*p*p + (2*X*X+2*X)*p + T*x/X, U*deriv(p) - 2*(z-X+U*p),
        X*X*deriv(p) - (T-4-4*X+2*X*X*p), X*X-2*U,
        X*N+U*D, 2*N*N-U*D*D, y-X*(1+X*(1+p)), 3*x*x-1-(8+6*X+12*Z),
    ]
    require(all(zero(f) for f in relations), "function field or blow-up identity")
    require(not zero(deriv(p) - 2*(z+X+U*p)/U), "wrong-sign control")
    return "6 logarithmic derivatives and 11 relations in Q(x)[y]/(y²-x³+x)"


def upper(limit=LIMIT):
    """Certify affine inequalities over entire intervals, including ties and unbounded rays."""
    v = sp.Symbol("v", real=True)
    interval = sp.Interval
    half, threehalf, fivehalf = Q(1, 2), Q(3, 2), Q(5, 2)
    witnesses = set()
    cells = []

    def halfspace(expr, strict=False):
        slope = sp.diff(expr, v)
        intercept = sp.sympify(expr).subs(v, 0)
        require(sp.expand(expr - slope*v - intercept) == 0 and not slope.has(v), "non-affine branch")
        if slope == 0:
            good = intercept < 0 if strict else intercept <= 0
            return sp.S.Reals if good else sp.EmptySet
        endpoint = -intercept/slope
        if slope > 0:
            return interval(-sp.oo, endpoint, right_open=strict)
        return interval(endpoint, sp.oo, left_open=strict)

    def unique(domain, first, *others):
        for other in others:
            require(domain.is_subset(halfspace(first-other, strict=True)), "uncertified cancellation")

    def cover(domain, rates):
        good = sp.EmptySet
        for name, rate in rates.items():
            good = good.union(halfspace(rate-limit))
            witnesses.add(name)
        require(domain.is_subset(good), f"uncovered {domain - good} with {rates}")
        cells.append(domain)

    # v = w(x); on the unit circle switch to v = w(x-1)+w(x+1).
    neg, pos = interval.open(-sp.oo, 0), interval.open(0, sp.oo)
    unique(neg, 2*v, 0)
    unique(pos, 0, 2*v)
    cover(neg, {"y": v/2})
    cover(pos, {"y": -v/2})
    small, large = interval.Ropen(0, 1), interval.open(1, sp.oo)
    unique(small, v, 1)
    unique(large, 1, v)
    cover(small, {"y": v/2})
    cover(large, {"y": 1-v/2})
    # At sum 1, x+1 = (x-1)+2 forces both orders to be 1/2.
    # v = w(x²+1) >= 1. Below 5/2 the quadratic for t forces its order to be (v-1/2)/2.
    t_order = (v-half)/2
    unique(interval.Ropen(1, fivehalf), 2*t_order, 1+t_order)
    for domain, q in [(interval.Ropen(1, threehalf), v), (interval.open(threehalf, fivehalf), threehalf)]:
        unique(domain, q, threehalf if q == v else v)
        cover(domain, {"y1": q-half-t_order})
    cover(interval(fivehalf, sp.oo), {"x²+1": fivehalf-v})
    # At e=3/2 use v = w(T) >= 3/2. The quadratic for p has valuations
    # 1+2w(p), 3/2+w(p), v-1/2. Below 5/2 its lower edge has horizontal length two.
    lam = v/2-Q(3, 4)
    unique(interval.Ropen(threehalf, fivehalf), 1+2*lam, threehalf+lam)
    require(sp.expand(1+2*lam-(v-half)) == 0, "quadratic edge")
    left, right = interval.Ropen(threehalf, 2), interval.open(2, fivehalf)
    unique(left, v, 2, fivehalf, 2+lam)
    unique(right, 2, v, fivehalf, 2+lam)
    cover(left, {"varpi": v-1-lam, "y1": v-1})
    cover(right, {"varpi": 2-1-lam, "T": 3-v})
    cover(interval(fivehalf, sp.oo), {"T": 3-v})
    # At q=2 use v = w(Z-1). The second logarithmic derivative remains valid at a tie.
    last = interval.Ropen(0, Q(1, 4))
    unique(last, v, half, Q(1, 4))
    cover(last, {"varpi": Q(3, 4)+v, "Z-1": 1-v})
    cover(interval(Q(1, 4), sp.oo), {"Z-1": 1-v})
    require(len(witnesses) == 6, "six witness functions")
    return f"{len(cells)} exact interval certificates; all six functions; limiting intersection at 1/8"


def lower():
    """Work on the DVR chart p=s*z². Its generic residue is F₂(s). Orders here are integral."""
    s, z = sp.symbols("s z")
    p, Z = s*z**2, 1+z
    U = 1+2*Z
    N = Z+U*p
    D = U*(p*p+2*p)+2*Z
    relation = sp.Poly(2*N*N-U*D*D, s, z)
    factors = relation.factor_list()[1]
    require(len(factors) == 1 and factors[0][1] == 1, "irreducible field chart")
    initial = sp.Poly(s**4*z**8, s, z)
    require((relation+initial).trunc(2).is_zero, "chart special fibre")
    H = (relation+initial).exquo_ground(2).as_expr()
    require(H.subs(z, 0) == -5, "unit H at the generic exceptional divisor")

    def order(poly):
        # 2/z⁸ has residue s⁴. Only accept an answer if the leading residue survives.
        terms = []
        for (j, i), coeff in sp.Poly(poly, s, z, domain=sp.ZZ).terms():
            n = int(coeff)
            if n:
                two = (abs(n) & -abs(n)).bit_length() - 1
                terms.append((i+8*two, j+4*two))
        w = min(weight for weight, _ in terms)
        initial_form = sum(s**degree for weight, degree in terms if weight == w)
        require(not sp.Poly(initial_form, s, modulus=2).is_zero, "leading residue cancellation")
        return w

    # X= -UD/N and y=X(1+X(1+p)). Keep the denominators as local units.
    Xnum = -U*D
    Ynum = Xnum*(N+Xnum*(1+p))
    wx = order(Xnum)-order(N)
    wy = order(Ynum)-2*order(N)
    wz, wp = order(z), order(p)
    dz = wx+wy
    dp = order(2*(z*N-Xnum+U*p*N))-order(U*N)
    ds_terms = [dp-2*wz, order(2)+wp+dz-3*wz]
    require(ds_terms == [7, 15], "derivative of the exceptional residue parameter")
    require((order(2), wx, wy, wp, wz, dz, dp) == (8, 4, 4, 2, 1, 8, 9), "DVR generators")
    Eorder = order(4*(1+Z)*N+2*Xnum)-order(N)
    dy = order((8+12*Z)*N+6*Xnum)-order(N)
    rates = [dy-wy, order(4)+wy-Eorder, order(4*Z)-wx-(wx+order(1+p)),
             dp-wp, order(4)+dz-order(4*Z), dz-wz]
    require(rates == [8, 8, 8, 7, 8, 7], "all six rates on the extremal DVR")
    require(min(dz-wz, min(ds_terms)) == 7, "generators of logarithmic derivatives")
    return "2~z⁸, X~z⁴, varpi=s*z²; 8w(r)=(8,8,8,7,8,7); d(s) and dlog(z) both have order 7"


def stable():
    # E₁: r²=1+d, 3d²=4, t²=rd. The tangent slope has s²=3r.
    # E₂ becomes E₁ via a quartic scaling. This needs just one flex computation.
    r, u, slope, t, A, B, k = sp.symbols("r u slope t A B k")
    flex = 12*r*(r**3-r)-(3*r*r-1)**2
    require(sp.expand(flex-(3*(r*r-1)**2-4)) == 0, "flex equation")
    difference = (u**3*B+u*u*slope*A+t)**2-(u*u*A+r)**3+(u*u*A+r)
    good = u**6*(B**2+(2*slope/u)*A*B+(2*t/u**3)*B-A**3)
    residual = sp.Poly(sp.expand(difference-good), A)
    expected = [t*t-r**3+r, u*u*(2*slope*t-3*r*r+1), u**4*(slope**2-3*r)]
    require(residual.degree() == 2 and all(sp.expand(residual.nth(i)-v) == 0
                                           for i, v in enumerate(expected)), "good model")
    twist = sp.expand((k**3*B)**2-(k*k*A)**3+2*k*k*A-k**6*(B*B-A**3+A))
    require(sp.rem(twist, k**4-2, k) == 0, "quartic twist")
    # r is a unit, v(d)=1, v(t)=1/2, v(slope)=0; dx/(2y) scales by 1/u.
    good_scale = Q(1, 2)
    require((1-good_scale, 1+Q(1, 2)-3*good_scale) == (Q(1, 2), 0), "a1,a3")
    scales = [good_scale+Q(1, 4), good_scale]
    require([12*w for w in scales] == [9, 6], "both transformed discriminants are units")
    # Singular centres at (0,0) for x³-2x and (1,0) for x³-x.
    # The latter becomes Y²+2XY=X³+2X²+2X. Both reach Tate's type III branch.
    require(sp.expand((B+A)**2-(A+1)**3+(A+1) - (B**2+2*A*B-A**3-2*A**2-2*A)) == 0,
            "integral translation of the singular centre")
    for a1, a2, a4, original_a4, vdelta in [(0, 0, -2, -2, 9), (2, 2, 2, -1, 6)]:
        b2, b8 = a1*a1+4*a2, -a4*a4  # a3=a6=0
        require(b2 % 2 == 0 and b8 % 8 == 4 and -64*original_a4**3 == 2**vdelta, "type III data")
    conductors = [9+1-2, 6+1-2]  # Ogg, two geometric components
    base = [Q(5, 4), LIMIT]
    require([Q(f+2, 8) for f in conductors] == base, "conductor fit")
    require([b-w for b, w in zip(base, scales)] == [Q(1, 2), Q(3, 8)], "base excesses")
    return "good-model exponents 3/4 and 1/2; type III on both curves; normalized base excesses 1/2 and 3/8"


def scaling():
    # Use integer exponents for every sample. Compute the beta mass via log-gamma.
    with mp.workdps(90):
        def beta(a, b, c):
            return mp.exp(mp.log(mp.pi)+sum(mp.loggamma(x)-mp.loggamma(1-x) for x in (a,b,c)))

        third = mp.mpf(1)/3
        a3 = beta(third, third, third)
        require(abs(a3-mp.mpf("24.325884792188083922")) < mp.mpf("1e-18"), "m=3 mass")
        for n in [10**3, 10**8, 10**20, 10**60]:
            ell = mp.log(n)
            diffs = [a-b for a in (0, 1, n) for b in (0, 1, n)]
            require(math.gcd(*diffs) == 1 and max(map(abs, diffs)) == n, "disc height")
            eq = mp.log(n*(n-1))/3
            require(abs(eq-2*ell/3-mp.log1p(-mp.mpf(1)/n)/3) < mp.mpf("1e-85"), "equal weights")
            m = math.ceil(2*ell)
            e = mp.mpf(1)/m
            mass = beta(e, e, 1-2*e)
            lower_bound = e*mp.log(n-1)+(1-2*e)*ell-mp.log(mass)/2
            # Poisson on 2/N <= radius <= 1/2 gives this upper bound for every m.
            upper_bound = mp.log(n-1)-mp.log(mp.log(mp.mpf(n)/4))/2+mp.log(3/(2*mp.pi))/2
            require(lower_bound <= upper_bound, "monomial and annular bounds cross")
            centered = ell-mp.log(ell)/2
            require(centered-3 < lower_bound and upper_bound < centered+1, "half log-log loss")
            require(abs(mass/(2*mp.pi*m)-1) < mp.mpf("0.015"), "beta asymptotic")
        require(mp.log(256/mp.pi)/2 < 4, "Pair 3 constant")
    return "m=3 gives slope 2/3; integer-weight beta and uniform annulus sandwich give the half-log-log loss; disc exact"


def scope():
    t = sp.Symbol("t")
    require(sp.cancel(sp.diff(t/(1-t), t)/(t/(1-t))-1/(t*(1-t))) == 0, "inner lattice branch")
    require(sp.cancel(sp.diff(1-t, t)/(1-t)+1/(1-t)) == 0, "outer lattice branch")
    # In the rational chart (1,t) with boundary T0*T1 use c=1 and u=t.
    for g in (t, 1/t):
        parameter = t if g == t else 1/t
        for unit in (t, 1/t):
            value = sp.cancel(g*unit)
            if parameter == 1/t:
                value = value.subs(t, 1/t)
            require(sp.cancel(value).is_polynomial(t), "log frame on a chart")
    require((1/t).subs(t, 1) == 1, "nonzero Jacobian at the centre t=1")
    # If X_0=U/4 with U in 1+8 Z_2, then (8Y_0)^2 is 1 mod 8.
    # Any transcendental such U embeds the function field. Rational approximants
    # to X_0 of increasing precision make w(2Y_0/(X_0-a)) unbounded below.
    unit = 1+8*t
    square_test = sp.Poly(unit*(unit**2-16)-1, t)
    require(square_test.trunc(8).is_zero, "square class for the rank-one example")
    # At e=3, w(y1²+2y1)=5/2. The two Newton slopes give 1 and 3/2.
    orders = (Q(1), Q(3, 2))
    for w in orders:
        terms = [2*w, 1+w, Q(5, 2)]
        require(terms.count(min(terms)) == 2, "outer roots")
    require((Q(3)-Q(1, 2))/2 not in orders, "outer y1 formula")
    return "two lattice charts; nonzero log form; rank-one no-minimum and outer Newton-polygon controls"


STAGES = {"identities": identities, "upper": upper, "lower": lower,
          "stable": stable, "scaling": scaling, "scope": scope}


def deadline(_signum, _frame):
    raise TimeoutError("15 second verification deadline")


def run(stages, checkpoint, resume, identity, quiet=False):
    previous = json.loads(checkpoint.read_text()) if checkpoint and checkpoint.exists() and resume else {}
    require(not previous or previous["identity"] == identity, "checkpoint belongs to a different verifier or input")
    completed = previous.get("completed", {})
    for name in stages:
        if name in completed:
            if not quiet:
                print(f"SKIP {name}")
            continue
        start = time.monotonic()
        message = STAGES[name]()
        elapsed = time.monotonic()-start
        completed[name] = {"result": message, "seconds": round(elapsed, 4)}
        if checkpoint:
            with tempfile.NamedTemporaryFile("w", dir=checkpoint.parent, delete=False) as out:
                json.dump({"identity": identity, "completed": completed}, out, sort_keys=True)
            os.replace(out.name, checkpoint)
        if not quiet:
            print(f"PASS {name} ({elapsed:.3f}s) {message}")
    return completed


def selftest(identity):
    try:
        upper(Q(3, 4))
    except AssertionError as err:
        require("uncovered" in str(err), "wrong negative control")
    else:
        raise AssertionError("3/4 upper bound accepted")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)/"state.json"
        first = run(["stable"], path, False, identity, quiet=True)
        after = run(["stable", "lower"], path, True, identity, quiet=True)
        require(after["stable"] == first["stable"] and len(after) == 2, "resume changed completed work")
        try:
            run(["stable"], path, True, "stale", quiet=True)
        except AssertionError as err:
            require("different verifier" in str(err), "wrong checkpoint control")
        else:
            raise AssertionError("stale checkpoint accepted")
    print("PASS selftest (3/4 rejection, checkpoint reuse and stale-input rejection)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=STAGES, action="append")
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--tar", type=Path, help="also byte-compare all 41 archive files")
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    if args.resume and not args.checkpoint:
        parser.error("--resume requires --checkpoint")
    signal.signal(signal.SIGALRM, deadline)
    signal.alarm(15)
    try:
        start = time.monotonic()
        print("PASS custody", custody(args.tar))
        identity = sha(Path(__file__).read_bytes()) + ":" + PIN
        if args.selftest:
            selftest(identity)
        else:
            run(args.stage or STAGES, args.checkpoint, args.resume, identity)
        print(f"PASS total ({time.monotonic()-start:.3f}s)")
    finally:
        signal.alarm(0)


if __name__ == "__main__":
    main()
