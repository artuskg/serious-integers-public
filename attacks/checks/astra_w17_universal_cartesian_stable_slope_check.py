#!/usr/bin/env python3
"""Exact algebra and arithmetic certificates for Cartesian logarithmic slopes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import signal
import subprocess
import sys
import tarfile
import tempfile
import time

import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
BASE = "e1f072772420e322ce84f9de1b9fc4978741e62c"
INPUT = "904c497ac844b3982910fa622b30a5dafd3f1121"
TAR = ROOT / "attacks/wave-15r/statements_only.tar"
ARCHIVE_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
Q = sp.Rational
READ_SET = {
    "attacks/wave-17/astra_w17_dimd_subadditivity_and_rlog_model.md":
        "6b52a9977ce7d7830a9376c965cbf3339b5bf62d067fca0ece2be72cc22c77f3",
    "attacks/wave-17/astra_w17_p3_wild_and_basechange_towers.md":
        "a609d2de07eb0f5917469cd8fbfbec61454539ce4f81577745e3c81e491248bc",
    "attacks/wave-17/astra_w17_wild_mason_and_frey_rival3p.md":
        "935c5fb64865fa430f8cd728fc3b336faacb5ffe27692f13040702592122b4c6",
    "STRENGTH_LEDGER.md":
        "8372b7a1576b517c37551d2f2f63213db348023d316ebf1f879ee668e6449b54",
}


class CertificateError(ValueError):
    pass


def require(condition, name):
    if not condition:
        raise CertificateError(name)


def identity(expr, name):
    require(sp.cancel(expr) == 0, name)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def git(*args, input_data=None):
    return subprocess.check_output(["git", *args], cwd=ROOT, input=input_data)


def custody(expected=ARCHIVE_SHA):
    require(sha(TAR.read_bytes()) == expected, "tar digest")
    require(git("rev-parse", INPUT + "^").decode().strip() == BASE, "pin parent")
    listing = git("ls-tree", "-r", "--name-only", BASE, "--", "statements_only").decode().splitlines()
    local = sorted(p.relative_to(ROOT).as_posix() for p in (ROOT / "statements_only").rglob("*.lean"))
    require(len(listing) == 41 and sorted(listing) == local, "source census")
    require(not git("diff", "--name-only", BASE, INPUT, "--", "statements_only"), "pin archive delta")
    seen = set()
    size = 0
    with tarfile.open(TAR, "r:") as archive:
        for member in archive:
            if member.isdir():
                continue
            path = "statements_only/" + member.name
            require(member.isfile() and path in listing and path not in seen, "member identity")
            raw = archive.extractfile(member).read()
            require(raw == (ROOT / path).read_bytes() == git("cat-file", "blob", BASE + ":" + path),
                    "member mismatch " + path)
            seen.add(path)
            size += len(raw)
    require(seen == set(listing) and size == 314896, "member coverage")
    for path, digest in READ_SET.items():
        require(sha((ROOT / path).read_bytes()) == digest == sha(git("cat-file", "blob", INPUT + ":" + path)),
                "input digest " + path)
    return dict(base=BASE, overlay=INPUT, archive=expected, tar_bytes=TAR.stat().st_size,
                members=len(seen), source_bytes=size, pinned_inputs=len(READ_SET))


def ordp(n, p):
    n = abs(int(n))
    if not n:
        return sp.oo
    order = 0
    while n % p == 0:
        order += 1
        n //= p
    return order


def invariants(raw_swap=False):
    x = sp.Symbol("x")
    # p, quadratic, linear, constant, v(discriminant), v(j), stable gain
    rows = {
        "Frey13": (2, 2, -3, 0, 8, 4, Q(2, 3)),
        "Frey81": (2, -7, -8, 0, 10, 2, Q(5, 6)),
        "dyadic_star": (2, 0, 2, 2, 6, 9, Q(1, 2)),
        "dyadic_2": (2, 0, 4, 0, 12, 6, 1),
        "dyadic_1": (2, 0, -1, 0, 6, 6, Q(1, 2)),
        "triadic_IV": (3, 0, 27, 18, 7, 5, Q(7, 12)),
        "triadic_II": (3, 0, 3, 3, 3, 3, Q(1, 4)),
        "multiplicative_twist": (2, -29, -96, 0, 14, -2, 1),
    }
    out = {}
    for name, (p, a, b, c, delta_order, j_order, stable) in rows.items():
        delta = 16 * sp.discriminant(x**3 + a*x**2 + b*x + c, x)
        c4 = 16 * (a*a - 3*b)
        vdelta = ordp(delta, p)
        vj = 3*ordp(c4, p) - vdelta
        slope = Q(vdelta - (0 if raw_swap else max(0, -vj)), 12)
        require((vdelta, vj, slope) == (delta_order, j_order, stable), name + " invariants")
        out[name] = [int(c4), int(delta), vdelta, vj, str(slope)]
    return out


def semistable(alter=0):
    x, y, a1, a2, a3, a4, a6 = sp.symbols("x y a1 a2 a3 a4 a6")
    F = y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x - a6
    U, V = sp.diff(F, y), -sp.diff(F, x)
    D = lambda h: U*sp.diff(h, x) + V*sp.diff(h, y)
    b2, b4, b6 = a1*a1+4*a2, a1*a3+2*a4, a3*a3+4*a6
    G = 4*x**3 + b2*x*x + 2*b4*x + b6
    identity(U**2 - G - 4*F, "completed square")
    identity(sp.diff(G, x) - 2*a1*U - 4*V, "gradient")
    identity(D(U) - a1*U - 2*V, "node first row")
    identity(D(V) - (6*x+2*a2)*U + a1*V, "node second row")
    identity(x*V-y*U - (x**3-a4*x-2*a6+a3*y) + 2*F, "parameter at infinity")
    B, C, H = sp.symbols("B C H")
    G0 = 4*x**3+B*x*x+2*C*x+H
    delta = -B**2*(B*H-C**2)/4 - 8*C**3 - 27*H**2 + 9*B*C*H
    identity(sp.resultant(G0, sp.diff(G0, x), x) + (64+alter)*delta, "resultant")
    u, m, t, r, X, Y = sp.symbols("u m t r X Y")
    change = {x: r + u*u*X, y: t + m*u*u*X + u**3*Y}
    new = sp.expand(F.subs(change) / u**6)
    identity(sp.diff(new, Y)*u**3 - U.subs(change), "U descends")
    identity(-sp.diff(new, X)*u**4 - (V-m*U).subs(change), "V descends")
    return dict(resultant="-64 Delta", node_determinant="-a1^2-12x-4a2", scalar_cost="v(64 Delta)")


def interpolation(drop=0):
    c, f, g, h = (sp.symbols(prefix + "0:3") for prefix in ("c", "f", "g", "h"))
    row = lambda v: sum(a*b for a, b in zip(c, v))
    reduced = sum(c[i]*(f[i]/f[0]-g[i]/g[0]) for i in (1, 2))
    identity(row(f)/f[0] - row(g)/g[0] - reduced, "eliminate one coefficient")
    terms = [f[i]/f[0]-g[i]/g[0] for i in (1, 2)]
    anchor = [h[i]/h[0]-g[i]/g[0] for i in (1, 2)]
    identity(reduced/terms[0] - sum(c[i+1]*anchor[i] for i in range(2))/anchor[0]
             - c[2]*(terms[1]/terms[0]-anchor[1]/anchor[0]), "eliminate second coefficient")
    a, b, c0, e, p, q, z, k = sp.symbols("a b c e p q z k")
    matrix = sp.Matrix([[a, b, 0, 0], [c0, e, 0, 0], [p, q, z, 0], [1, 2, 3, k]])
    identity(matrix.det() - (a*e-b*c0)*z*k, "triangular logarithmic determinant")
    counts = [2, 3, 1, 2]
    require(sum(n-1 for n in counts) == 4+drop, "retained factors")
    return dict(support_sizes=counts, maximum_retained=4, good_maximum=3)


def genuine_twist(wrong=0):
    X, Y = sp.symbols("X Y")
    x, y = 4*X, 8*Y+4*X
    identity((y**2-x*(x+32)*(x-3))/64 - (Y**2+X*Y-X**3-7*X**2+(6+wrong)*X),
             "multiplicative equation")
    possibilities = [(r, m) for r in range(16) for m in range(4)
                     if (3*r*r-58*r-96) % 2 == 0 and (r**3-29*r*r-96*r) % 16 == 0
                     and (3*r-29-m*m) % 4 == 0]
    require(not possibilities, "minimality congruences")
    b2, b4 = 1+4*7, -12
    require(b2**2-24*b4 == 1129 and ordp(16*32**2*3**2*35**2,2)-12 == 2,
            "multiplicative c4 and discriminant")
    require(all(((a*a+4*b)**2-24*(a*c+2*d)) % (16 if a % 2 == 0 else 2)
                == (0 if a % 2 == 0 else 1)
                for a in range(4) for b in range(4) for c in range(4) for d in range(4)),
            "dyadic c4 parity")
    return dict(raw_type="potentially multiplicative", stable=1, quadratic_type="I4", square=2)


def frey_chart(sign=1):
    l, h = sp.symbols("l h")
    q, v = 1+l, 3+h*l
    Dl, Dv = 2*v*q, 2*l*(2+l)/q
    Dh = (Dv-h*Dl)/l
    G = (1-q**-2)/v
    x, y = sp.symbols("x y")
    raw = y**2-x*(x+1)*(x+4)
    Draw = lambda f: 2*y*sp.diff(f,x)+(3*x*x+10*x+4)*sp.diff(f,y)
    identity(Draw(y/x) - (x-4/x) + 2*raw/x**2, "raw quotient derivative")
    identity(Dh/Dl - ((2+l)/(v*q*q)-h/l), "slope derivative")
    identity(h-G + l*Dh/Dl, "error derivative")
    identity((v*v-9-2*l*l/q)/l**2 - (h*h+6*h/l-2/q), "Frey conic")
    l1, l2, h1, h2 = sp.symbols("l1 l2 h1 h2")
    q1, q2, T, H = 1+l1, 1+l2, l2-l1, h2-h1
    v1 = 3+h1*l1
    conic = lambda L, f: f*f+6*f/L-2/(1+L)
    S = -1/(q1*q2) + sign*3*h1/(l1*l2)
    identity(H**2+(2*h1+6/l2)*H - 2*T*S - (conic(l2,h2)-conic(l1,h1)), "difference quadratic")
    G1 = (1-q1**-2)/v1
    identity((-1/(q1*q2)+3*G1/(l1*l2))*v1*q1*q1*l2*q2
             - (6*q2-3*T-h1*l1*q1*l2), "tie numerator")
    identity((3+h2*l2)-v1 - h2*T-l1*H, "ordinate difference")
    return dict(chart="(x-1)/2-1, (y/(x-1)-3)/l", crossing="1/4", difference_weight="5/8")


def frey_weights(offset=0):
    # Affine comparisons on the closed interval certify every rational or ordered-group value.
    lo, hi = Q(1,4), Q(3,8)
    for t in (lo, hi):
        M = t+Q(3,8)
        target = 2*t-Q(1,4)
        require(t+Q(1,2)>target and Q(1,4)+2*t>target, "first slope difference errors")
        require(M-Q(1,4) >= target and (t < hi) == (M-Q(1,4) > target), "ordinate error")
        require(2+target-t-M == Q(11,8)+offset, "tie cost")
    for dev in (0, Q(1,8)):
        require(Q(3,4)+Q(5,4)-dev-(Q(5,8)-dev/2) <= Q(11,8), "unequal weight cover")
    require(Q(3,4)+Q(5,8) == Q(11,8) and (Q(5,8)*4).q == 2, "orthogonal quadratic")
    return dict(row_gains=["3/4", "5/8"], square="11/8", split="3/2", stable_square="4/3")


def triadic(wrong_degree=0):
    x, r, z, u, B = sp.symbols("x r z u B")
    identity((r+u*u*x)**3+B*(r+u*u*x) - (r**3+B*r)
             - (u**6*x**3+3*r*u**4*x*x+(3*r*r+B)*u*u*x), "translated cubic")
    identity((x+z)**3+B*(x+z)-x**3-B*x - (z**3+3*x*z*z+(3*x*x+B)*z), "difference cubic")
    V, W = sp.symbols("V W")
    quotient = sp.div(V**2-W**2, V-W, V)
    require(quotient[1] == 0 and sp.rem(quotient[0], V-W, V) == 2*W, "simple zero for cubic")
    output = {}
    for label, a, S, expected in (
            ("IV", Q(2,3), Q(7,3), ["5/6","4/3","11/6","7/3"]),
            ("II", Q(1,3), Q(1), ["1/3","5/9","7/9","1"])):
        s, b, rho = S/4, (S+a)/2, (S-a)/2
        require(1+a>2*s and 2*b/3<2*s and rho>b/3, "initial polynomial weights")
        require(1+a+4*b/3>2*b and S+2*b/3>2*b, "difference cubic leading")
        for d in range(1,5):
            cost = max(d*s, rho+(d-1)*b/3)
            require(str(cost) == expected[d-1], "exact triadic cost")
        d = sp.Symbol("d")
        identity(rho+(d-1)*b/3-d*s - ((4+wrong_degree-d)*(3*s-b)/3), "dimension crossing")
        require(S-3*s==s and b-a==S-b==rho and 3*a in (1,2), "endpoint identities")
        output[label] = dict(costs=expected, first_stable=4, swan=int(3*S-6*a))
    return output


def fourfold_chart(wrong=0):
    X, Y, A, R, L, b, k, y0 = sp.symbols("X Y A R L b k y0")
    U, V = 2*Y+A*X+1, 3*X**2-A*Y
    psi = 3*X**4+A**2*X**3+3*A*X**2+3*X
    identity(sp.diff(psi,X)*U-(12*X**3+3*A**2*X**2+6*A*X+3)*U, "division derivative")
    h = sp.Symbol("h")
    identity(3*(h*h+2)**2-16-12*h**3 - (3*h**4-12*h**3+12*h*h-4), "flex field relation")
    m, n = sp.symbols("m n")
    cut = sp.Poly(X**3-(m*X+n)**2-A*X*(m*X+n)-(m*X+n), X)
    identity(-cut.nth(2)-(m**2+A*m), "chord sum of abscissas")
    curve = Y**2+A*X*Y+Y-X**3
    identity(sp.diff(curve,X)*U+sp.diff(curve,Y)*V, "good invariant vector field")
    Z = sp.Symbol("Z")
    eq = Z*Z+2*(y0+(1+k)*R)*Z - R*(R-L)*(R-b)
    partial = sp.diff(R*(R-L)*(R-b),R) - 2*(1+k)*Z
    identity(partial-((3+wrong)*R**2-2*(L+b)*R+L*b-2*(1+k)*Z), "fourth ordinate derivative")
    require(sp.Poly(R*(R-L)*(R-b), R).degree()==3 and sp.Poly(-eq.subs(Z,0), R).LC()==1,
            "odd Gauss degree")
    return dict(flex_weights=["1/2","7/4","9/8"], lower_rows=["5/8","5/8","7/16","7/16"])


def fourfold_weights(wrong=0):
    edge = Q(1,16)
    require(2*(1-2*edge)==Q(7,4) and Q(3,2)+1-2*edge>Q(7,4), "shallow flex threshold")
    require(min(1-3*edge,Q(1,2)-2*edge,2-6*edge,1-4*edge,Q(3,2)-2*edge)>0,
            "good derivative units")
    require(Q(27,16)+Q(1,2)-edge==Q(17,8), "large depth upper")
    require(2*Q(5,8)+2*Q(7,16)==Q(17,8)+wrong, "lower equals upper")
    # Sorted depths have nonnegative successive differences.
    a,b,c,d = sp.symbols("a b c d", nonnegative=True)
    t1,t2,t3,t4 = a,a+b,a+b+c,a+b+c+d
    identity(2*t2-t3-t4+2*c+d, "four equal-or-larger depths")
    require(8+2-(12-2)==0 and Q(1,4)-(12-2)*edge<0, "eventual zero")
    require(3*Q(7,8)==2*Q(21,16) and Q(3,2)>Q(21,16)
            and 1+Q(21,16)>Q(7,4), "fourth Gauss weights")
    return dict(fourfold="17/8", defect="1/8", sufficient_stable_dimension=12)


def negative_controls():
    mutations = [
        ("wrong custody", custody, "0"*64), ("raw discriminant", invariants, True),
        ("resultant unit", semistable, 1), ("missing retained factor", interpolation, -1),
        ("twist coefficient", genuine_twist, 1), ("secant sign", frey_chart, -1),
        ("tie cost", frey_weights, Q(1,16)), ("triadic crossing", triadic, 1),
        ("fourth derivative", fourfold_chart, -2), ("fourfold lower", fourfold_weights, Q(1,16)),
    ]
    rejected = {}
    for label, test, mutation in mutations:
        try:
            test(mutation)
        except CertificateError as error:
            rejected[label] = str(error)
        else:
            raise CertificateError("accepted mutation " + label)
    return rejected


STAGES = [custody, invariants, semistable, interpolation, genuine_twist, frey_chart, frey_weights,
          triadic, fourfold_chart, fourfold_weights]


def save(path, state):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("wb", dir=path.parent, prefix=".cartesian-", delete=False) as tmp:
        tmp.write(encode(state))
        tmp.flush()
        os.fsync(tmp.fileno())
    os.replace(tmp.name, path)


def timeout_handler(signum, frame):
    raise TimeoutError("15 s stage alarm")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--selftest", action="store_true")
    cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home()/".cache"))
    parser.add_argument("--checkpoint", type=Path, default=cache/"astra-w17-cartesian"/"stages.json")
    args = parser.parse_args()
    signal.signal(signal.SIGALRM, timeout_handler)
    stages = STAGES + ([negative_controls] if args.selftest else [])
    key = sha(encode([sha(Path(__file__).read_bytes()), str(sp.__version__), platform.python_version(),
                      BASE, INPUT, [stage.__name__ for stage in stages]]))
    state = {"key": key, "rows": {}}
    if args.resume and args.checkpoint.is_file():
        saved = json.loads(args.checkpoint.read_bytes())
        if saved["key"] == key:
            state = saved
    started = time.perf_counter_ns()
    for stage in stages:
        name = stage.__name__
        record = state["rows"].get(name)
        if args.resume and name != "custody" and record and sha(encode(record["result"])) == record["sha256"]:
            print(f"{name} reused {record['sha256']}", flush=True)
            continue
        tick = time.perf_counter_ns()
        signal.alarm(15)
        try:
            result = stage()
        finally:
            signal.alarm(0)
        ns = time.perf_counter_ns()-tick
        record = {"result": result, "elapsed_ns": ns, "sha256": sha(encode(result))}
        state["rows"][name] = record
        save(args.checkpoint, state)
        print(f"{name} {ns} ns {record['sha256']}", flush=True)
    digest = sha(encode({s.__name__: state["rows"][s.__name__]["sha256"] for s in stages}))
    print(f"PASS stages={len(stages)} elapsed_ns={time.perf_counter_ns()-started} result_sha256={digest}")
    print(f"Python {platform.python_version()} SymPy {sp.__version__}")


if __name__ == "__main__":
    main()
