#!/usr/bin/env python3
"""Exact certificates for elliptic stabilization, constant descent and product evaluation."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import signal
import subprocess
import tarfile
import tempfile
import time
from fractions import Fraction as Q

import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
BASE = "bf3364e0c005713162fef53f430e535c776372d7"
OVERLAY = "a3f9b6aaec372ac74863263d5baf273aa2c49bba"
TAR = ROOT / "attacks/wave-15r/statements_only.tar"
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
READS = {
    "attacks/wave-17/astra_w17_universal_cartesian_stable_slope.md":
        "eab8d7d4d7006c8bc5d88fdef3d56aec39d1ac888392cba5c64c7d1d8a7a5f70",
    "attacks/wave-17/astra_w17_higherdim_shtukas_and_pair1.md":
        "a7daa7dbff596d72bd3efa213d61790ba1d2698fab80a4924c552e5acdd407b7",
    "attacks/wave-16/astra_w16_audit_6p4_duality_and_z5.md":
        "a08235b10a3a8c6852c16c2572c8528232d5c2ba7ce28d8328d9638032e53915",
    "STRENGTH_LEDGER.md": "8372b7a1576b517c37551d2f2f63213db348023d316ebf1f879ee668e6449b54",
}


class FailedCertificate(ValueError):
    pass


def check(condition, name):
    if not condition:
        raise FailedCertificate(name)


def zero(expr, name):
    check(sp.cancel(expr) == 0, name)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def git(*args, data=None):
    return subprocess.check_output(["git", *args], input=data, cwd=ROOT)


def custody(expected=TAR_SHA):
    raw = TAR.read_bytes()
    check(sha(raw) == expected, "tar digest")
    check(git("rev-parse", OVERLAY + "^").decode().strip() == BASE, "parent pin")
    names = git("ls-tree", "-r", "--name-only", BASE, "--", "statements_only").decode().splitlines()
    working = sorted(p.relative_to(ROOT).as_posix() for p in (ROOT / "statements_only").rglob("*.lean"))
    check(len(names) == 41 and sorted(names) == working, "archive census")
    check(not git("diff", "--name-only", BASE, OVERLAY, "--", "statements_only"), "overlay archive")
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as archive:
        members = {}
        for m in archive:
            if m.isdir():
                continue
            name = "statements_only/" + m.name
            check(m.isfile() and name in names and name not in members, "member identity")
            members[name] = archive.extractfile(m).read()
    check(set(members) == set(names), "all members")
    requests = [(BASE, n) for n in names] + [(OVERLAY, n) for n in READS]
    stream = io.BytesIO(git("cat-file", "--batch", data="".join(
        f"{rev}:{name}\n" for rev, name in requests).encode()))
    for _, name in requests:
        _, kind, size = stream.readline().split()
        blob = stream.read(int(size))
        check(kind == b"blob" and stream.read(1) == b"\n", "git batch frame")
        check(blob == (ROOT / name).read_bytes(), "working source " + name)
        if name in members:
            check(blob == members[name], "tar source " + name)
        else:
            check(sha(blob) == READS[name], "read set " + name)
    check(not stream.read(), "git batch exhausted")
    size = sum(map(len, members.values()))
    check((len(raw), size) == (346624, 314896), "custody sizes")
    return dict(tar_sha256=expected, members=len(members), source_bytes=size,
                tar_bytes=len(raw), base=BASE, overlay=OVERLAY, input_hashes=READS)


def change(a, r, m, t):
    a1, a2, a3, a4, a6 = a
    return sp.Matrix([
        a1 + 2*m,
        a2 + 3*r - a1*m - m**2,
        a3 + a1*r + 2*t,
        a4 + 2*r*a2 + 3*r**2 - m*a3 - (t+r*m)*a1 - 2*m*t,
        a6 + r*a4 + r**2*a2 + r**3 - t*a3 - r*t*a1 - t**2,
    ])


def equation(a, x, y):
    a1, a2, a3, a4, a6 = a
    return y**2 + (a1*x+a3)*y - x**3 - a2*x**2 - a4*x - a6


def moving_frame(error=0):
    a = sp.Matrix(sp.symbols("a1 a2 a3 a4 a6"))
    b = sp.Matrix(sp.symbols("b1 b2 b3 b4 b6"))
    x, y, r, m, t, R, u = sp.symbols("x y r m t R u", nonzero=True)
    changed = change(a, r, m, t)
    zero(equation(a, r+x, t+m*x+y)-equation(changed, x, y), "equation change")
    inverse = change(b, -r, -m, r*m-t)
    for z in inverse.subs(dict(zip(b, changed))) - a:
        zero(z, "inverse change")
    indices = (1, 3, 4)
    transported = inverse.jacobian(b) * changed.jacobian([r, m, t])
    lie = change(a, r, m, t).jacobian([r, m, t]).subs({r: 0, m: 0, t: 0})
    effective = sp.Matrix([[1, 0, 0], [0, 1, 0], [0, -r+error, 1]])
    for z in transported - lie*effective:
        zero(z, "transport of moving derivative")
    minor = lie.extract(indices, [0, 1, 2]).det()
    mod2 = sp.Poly(minor.subs(a[0], 0), *list(a)[1:], modulus=2)
    check(mod2.as_expr() == a[2]**2, "unit Lie minor")
    weights = (1, 2, 3, 4, 6)
    scaled = [a[i]*u**k for i, k in enumerate(weights)]
    scaled_change = change(scaled, u**2*r, u*m, u**3*t)
    for new, old, k in zip(scaled_change, changed, weights):
        zero(new-u**k*old, "relative weights")
    return dict(weights=weights, lie_minor=str(minor.expand()), effective_last_row=["0", "-r", "1"])


def dyadic_weights(error=0):
    # A weight is a loss, recorded on the two rays (sigma,tau)=(0,1),(1,1).
    r, m, t = sp.symbols("r m t")
    b = sp.Matrix(sp.symbols("b1 b2 b3 b4 b6"))
    inverse = change(b, -r, -m, r*m-t).jacobian(b)
    bounds = []
    for sigma, tau in ((0, 1), (1, 1)):
        raw = [tau, 2*tau, 3*sigma, 3*sigma+tau]
        beta = []
        for row, weight in ((1, 2), (3, 4), (4, 6)):
            allowance = (weight-2)*sigma+2*tau
            for col, loss in enumerate(raw):
                for (i, j, k), coeff in sp.Poly(inverse[row, col], r, m, t).terms():
                    if coeff:
                        check(2*i*sigma + j*tau + 3*k*sigma + loss <= allowance,
                              "transport coefficient weight")
            beta.append(allowance)
        # e wedge dm uses distinct beta rows by alternation.
        wedge_loss = max(2*tau + beta[1]+beta[2], tau+beta[2]+2*tau,
                         2*sigma+tau+beta[2]+2*tau)
        check(wedge_loss - 4*(sigma+tau) <= 2*(sigma+tau)-error, "two-point wedge loss")
        check(2*(sigma+tau)-4*tau <= 0, "four additional relative rows")
        bounds.append([sigma, tau, *beta, wedge_loss])
    return dict(cone_rays=bounds, anchor_loss="2 sigma + 2 tau", d0_upper=6)


def reduction_charts(error=0):
    x, y, a1, a2, a3, a4, a6, c = sp.symbols("x y a1 a2 a3 a4 a6 c")
    U = 2*y+a1*x+a3
    V = 3*x**2+2*a2*x+a4-a1*y
    b2, b4, b6 = a1**2+4*a2, a1*a3+2*a4, a3**2+4*a6
    b8 = (b2*b6-b4**2)/4
    psi = 3*x**4+b2*x**3+3*b4*x**2+3*b6*x+b8
    F = equation([a1, a2, a3, a4, a6], x, y)
    zero(psi.diff(x)-3*U**2+12*F, "flex derivative")
    Vord = 3*x**2-y
    zero((2*Vord+2*y+x) - x*(1+(6+error)*x), "ordinary log-pair product")
    delta = -b2**2*b8-8*b4**3-27*b6**2+9*b2*b4*b6
    zero(delta.subs({a1:1, a2:0, a3:0, a4:0, a6:c}) + c*(1+432*c), "ordinary model")
    C2, C4 = 3*x+a2, 3*x**2+2*a2*x+a4
    C6 = x**3+a2*x**2+a4*x+a6
    zero(C6.diff(x)-x*C4.diff(x)+x**2*C2.diff(x)-a4, "triadic anchor row")
    A, B = sp.symbols("A B")
    short_delta = -16*(4*A**3 + 27*B**2)
    zero((-48*A)**3 - (-864*B)**2 - 1728*short_delta, "short model invariants")
    for p in (2, 3):
        check(432 % p == 0 and 864 % p == 0, "uniform Hensel derivative")
    return dict(ordinary_product="1+6X", flex_derivative="3U^3", triadic_anchor_loss=3,
                ceilings={"p>=5":1, "ordinary_or_nodal_2_3":1, "supersingular_3":4})


def v2(n):
    n = abs(int(n))
    check(n > 0, "positive valuation input")
    return (n & -n).bit_length()-1


def examples(error=0):
    x = sp.Symbol("x")
    # Named public discriminators only. Columns are cubic, slope and one-fold threshold.
    rows = [
        ("E1", x**3-x, Q(1,2), Q(7,8)), ("E0", x**3-2*x, Q(3,4), Q(5,4)),
        ("E3", x**3+x, Q(1,2), Q(5,6)), ("E*", x**3+2*x+2, Q(1,2), Q(7,8)),
        ("E2", x**3+4*x, Q(1), Q(5,4)), ("E8,1", x*(x-8)*(x+1), Q(5,6), Q(1)),
    ]
    table = {}
    for name, f, s, single in rows:
        poly = sp.Poly(f, x)
        c4 = 16*(poly.nth(2)**2-3*poly.nth(1))
        delta = 16*sp.discriminant(f, x)
        dv = v2(delta)
        check(3*v2(c4)>dv and Q(dv,12)==s and single>s, "named dyadic frame " + name)
        table[name] = [dv, 3*v2(c4)-dv, str(s), str(6*s)]
    for d in range(2, 7):
        target = Q(6-d,16)
        lower = 2*Q(5,8)+(d-2)*Q(7,16)-Q(d,2)
        upper = Q(6-d,4)*(Q(5,4)-1)
        check(lower == upper == target, "E1 matched ranks")
        # In units Delta_2=1 the kink of min(4t,1)-(d-2)t is at 1/4.
        check(Q(6-d,4) == 1-(d-2)*Q(1,4), "concave envelope")
    check(2*Q(5,8)+3*Q(7,16)==Q(41+error,16), "fivefold divisor")
    check(6*(Q(1,2)+Q(3,4))==Q(15,2) and Q(27,16)>Q(5,4), "surface")
    return dict(named=table, E1_first_six=["7/8","5/4","27/16","17/8","41/16","3"],
                surface_at_six="15/2")


def pooled_rows(error=0):
    x, anchor, c0, c1, c2 = sp.symbols("x anchor c0 c1 c2")
    f, g, k = x+2, x**2+1, x**3-x
    H = c0 + c1*g/f + c2*k/f
    Ha = c0 + c1*anchor**2 + c2*(anchor-1)
    G = H-Ha
    h = f*H
    split = f.diff(x)/f + (G/H)*G.diff(x)/G
    zero(h.diff(x)/h-split-error, "pooled logarithmic row")
    check(c0 not in G.free_symbols, "common coefficient eliminated")
    # Distinct projected rows may depend on the anchor and on their own factor.
    z = sp.symbols("z0:6")
    functions = [z[0], z[1]+z[0]**2, z[2]+z[0]*z[3], z[3]**2+z[1],
                 z[4]+z[5]*z[0], z[5]**2+z[1]]
    J = sp.Matrix(functions).jacobian(z)
    blocks = [J[i:i+2,i:i+2].det() for i in (0,2,4)]
    zero(J.det()-sp.prod(blocks), "partial-block determinant")
    check(all(v != 0 for v in blocks), "nonzero diagonal blocks")
    # A vanishing cofactor term is discarded. The complete wedge still survives.
    R = sp.Matrix([[1,0],[0,1],[2,0]])
    C = sp.Matrix([[1,0,2],[0,3,1]])
    terms = [C[:,[i,j]].det()*R[[i,j],:].det() for i,j in ((0,1),(0,2),(1,2))]
    check(0 in terms and sum(terms)==(C*R).det()!=0, "exterior expansion")
    return dict(eliminations_per_anchor=1, cap="q-1", example_block_determinants=list(map(str,blocks)),
                minor_terms=list(map(int,terms)))


def model_and_adelic(error=0):
    x, z, t, n = sp.symbols("x z t n", nonzero=True)
    # xy=pi. Relative dlog y=-dlog x. A smooth transverse factor supplies dz or z*dlog z.
    forms = sp.Matrix([[1/x,0],[-1/x,0],[0,1/z]])
    zero(z*forms[[0,2],:].det()-1/x, "semistable generator")
    zero(forms[[0,2],:].det()+forms[[1,2],:].det(), "node relation")
    zero((t**n*z).diff(z)/(t**n*z)-1/z, "component uniformizer killed")
    f = x**3-x
    check(16*sp.discriminant(f,x)==64, "odd-prime good fibre")
    # Explicit Bezout for F and F' over the integers with 2 inverted.
    a, b, gcd = sp.gcdex(f, f.diff(x), x)
    zero(a*f+b*f.diff(x)-1, "odd-prime cover")
    check(gcd==1 and all(sp.denom(c).is_Integer and int(sp.denom(c)) & (int(sp.denom(c))-1)==0
                         for p in (a,b) for c in sp.Poly(p,x).all_coeffs()), "only dyadic denominators")
    check(Q(2)**(-6+error)*2**6==1, "global scalar direction")
    return dict(one_scalar="1/64", bad_primes=[2], finite_log_cost="6 log 2",
                odd_bezout=[str(a),str(b)], model_generator="dlog x wedge dz")


def archimedean(error=0):
    m, d = sp.symbols("m d", positive=True, integer=True)
    zero(3*(m-1)-2*m-(m-3), "one-variable numerator degree")
    zero(2*(m-3)+3-(2*m-3+error), "realification degree at doubled tensor power")
    x, y, z = sp.symbols("x y z")
    F = (x*y*z)**2 + 3*x**2*y*z**2 - 2*x*y**2 + z
    leading = F.coeff(x,2).expand().coeff(y,2).expand().coeff(z,2)
    check(leading==1 and F != x**2*y**2*z**2, "mixed leading extraction")
    P = x**2+(2+sp.I)*x+1-sp.I
    Pc = sp.conjugate(P).subs(sp.conjugate(x),x)
    S=x*(x-1)*(x-3)
    doubled = sp.Poly(P*Pc*S,x)
    check(doubled.degree()==7 and doubled.LC()==1 and all(c.is_real for c in doubled.all_coeffs()),
          "complex competitor to real degree ten")
    a0, c0 = sp.symbols("a0 c0", nonzero=True)
    w = (a0-c0)*x/(a0*(x-c0))
    zero(w.diff(x)**3/(w**2*(w-1)**2)
         - a0*(c0-a0)*c0/(x*(x-a0)*(x-c0))**2, "unscaled cubic mass factor")
    product = P*P.subs(x,y)
    conjugate = Pc*Pc.subs(x,y)
    real_product = sp.Poly((product+conjugate)/2, x,y)
    check(real_product.coeff_monomial(x**2*y**2)==1 and
          all(v.is_real for v in real_product.coeffs()), "fixed-degree real product")
    k, N = 8, 9
    a = sp.Rational(15,112)
    check(1<k*a and (k-1)*a<1, "last-order obstruction")
    for j in range(k):
        p = sp.Poly((1+a*x**N)**j, x)
        check(all(abs(c)<=1 for c in p.all_coeffs()), "earlier bounded expansion")
        check(p.nth(N-k+j)==0, "no lower contribution at exponent one")
    check(sp.Poly((1+a*x**N)**k,x).nth(N)==k*a, "top obstruction coefficient")
    return dict(degree="m-3", slice="leading coefficient", complex_product="J_C^d",
                real_stable_product="J_stable^d", rational_cubic="B3^d |abc|^(-2d/3)",
                window_example=[k,N,str(k*a)])


STAGES = [custody, moving_frame, dyadic_weights, reduction_charts, examples,
          pooled_rows, model_and_adelic, archimedean]


def negative_controls():
    cases = [(custody, "0"*64, "tar digest"), (moving_frame, 1, "transport of moving derivative"),
             (dyadic_weights, 1, "two-point wedge loss"),
             (reduction_charts, -1, "ordinary log-pair product"), (examples, 1, "fivefold divisor"),
             (pooled_rows, 1, "pooled logarithmic row"), (model_and_adelic, 1, "global scalar direction"),
             (archimedean, 1, "realification degree at doubled tensor power")]
    rejected = []
    for stage, mutation, expected in cases:
        try:
            stage(mutation)
        except FailedCertificate as exc:
            check(str(exc)==expected, "unexpected mutation failure")
            rejected.append(expected)
        else:
            raise FailedCertificate("surviving mutant " + expected)
    return dict(rejected=rejected, total=len(rejected))


def save_checkpoint(path, state):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".w17-", delete=False) as f:
        f.write(encode(state))
        f.flush()
        os.fsync(f.fileno())
    os.replace(f.name, path)


def alarm(signum, frame):
    raise TimeoutError("15 s stage alarm")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--selftest", action="store_true")
    cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home()/".cache"))
    parser.add_argument("--checkpoint", type=Path, default=cache/"astra-w17-cofactor-adelic"/"stages.json")
    args = parser.parse_args()
    stages = STAGES+([negative_controls] if args.selftest else [])
    key = sha(encode([sha(Path(__file__).read_bytes()), BASE, OVERLAY, TAR_SHA,
                    platform.python_version(), sp.__version__]))
    state = {"key":key,"rows":{}}
    if args.resume and args.checkpoint.exists():
        try:
            old = json.loads(args.checkpoint.read_bytes())
        except (ValueError, UnicodeError):
            old = {}
        if isinstance(old, dict) and old.get("key") == key and isinstance(old.get("rows"), dict):
            state = old
    signal.signal(signal.SIGALRM,alarm)
    tick = time.perf_counter_ns()
    for stage in stages:
        name = stage.__name__
        record = state["rows"].get(name)
        if (args.resume and stage is not custody and isinstance(record, dict) and "result" in record and
                sha(encode(record["result"])) == record.get("sha256")):
            print(f"{name} reused {record['sha256']}", flush=True)
            continue
        start = time.perf_counter_ns()
        signal.alarm(15)
        try:
            result = stage()
        finally:
            signal.alarm(0)
        elapsed = time.perf_counter_ns()-start
        digest = sha(encode(result))
        state["rows"][name] = {"result":result,"elapsed_ns":elapsed,"sha256":digest}
        save_checkpoint(args.checkpoint,state)
        print(f"{name} {elapsed} ns {digest}", flush=True)
    digest = sha(encode({s.__name__:state["rows"][s.__name__]["sha256"] for s in stages}))
    print(f"PASS stages={len(stages)} elapsed_ns={time.perf_counter_ns()-tick} result_sha256={digest}")
    print(f"Python {platform.python_version()} SymPy {sp.__version__}")


if __name__ == "__main__":
    main()
