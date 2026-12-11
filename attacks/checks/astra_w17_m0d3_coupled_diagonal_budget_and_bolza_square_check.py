"""Exact certificates for the diagonal budget and dyadic component estimates."""
import argparse
from fractions import Fraction as Q
from hashlib import sha1, sha256
from io import BytesIO
from itertools import combinations
from math import gcd, lcm, prod
from pathlib import Path
import subprocess
import tarfile
import time

import mpmath as mp
import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
PIN = "a7dc7cef87dcc1d6b8e265e7a5195348aafb54c0"
TAR = "attacks/wave-15r/statements_only.tar"
DIGEST = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
BENCH = [(1, 2400, 2401), (37, 32768, 32805), (1, 512, 513)]


class Failure(ValueError):
    pass


def require(ok, name):
    if not ok:
        raise Failure(name)


def custody(digest=DIGEST):
    data = (ROOT / TAR).read_bytes()
    require(len(data) == 346624 and sha256(data).hexdigest() == digest, "archive identity")
    tree = subprocess.check_output(
        ["git", "-C", str(ROOT), "ls-tree", "-r", PIN, "--", "statements_only/statements_only"],
        text=True)
    blobs = {line.split("\t")[1].split("/")[-1]: line.split()[2]
             for line in tree.splitlines() if line.endswith(".lean")}
    sources = {}
    with tarfile.open(fileobj=BytesIO(data)) as archive:
        for member in archive.getmembers():
            if member.isfile():
                raw = archive.extractfile(member).read()
                name = member.name.split("/")[-1]
                require(name not in sources and blobs.get(name) == sha1(
                    f"blob {len(raw)}".encode() + bytes([0]) + raw).hexdigest(), "pinned blob")
                sources[name] = raw
    require(len(sources) == len(blobs) == 41 and sum(map(len, sources.values())) == 314896,
            "archive counts")
    anchors = {
        "SharpMordellConjecture": {91: "def IsIntegralForm", 93: "derivative F u / u",
            180: "Set.Icc (2 * g) (4 * g)", 188: "def DivisorHeightLe", 197: "DivisorReduction",
            391: "def LineHeightWith", 393: "diffHeight", 413: "def IsLogarithmic",
            414: "∃ c ∈ W", 436: "def CanonicalLe", 439: "s' v", 441: "a' v",
            642: "0 < P.C.genus", 668: "ack 16 (s + 5)", 769: "HeightAckermannBounds"},
        "AbcInequalityRationals": {15: "m.primeFactors", 18: "a + b = c", 40: "tower 3"},
        "HeightConjecture": {17: "structure TopFormModel", 30: "def archSqNorm",
                             59: "structure AbelianVariety"},
        "LangSilvermanConjecture": {53: "def InLogLattice", 57: "exteriorPower", 75: "def finLogNorm"},
        "EffectiveRoth": {15: "2 ≤ f.natDegree", 16: "Irreducible", 20: "α - x / y"},
        "UniformMordellCountSharp": {90: "2 ≤ C.genus", 91: "ENat.card", 114: "Count ∧ Model"},
        "VojtaConjecture": {172: "def Divisor.IsWeilFunction", 186: "truncatedCount",
                            325: "lD.truncatedCount", 336: "D.IsNormalCrossings"}
    }
    for name, refs in anchors.items():
        lines = sources[name + ".lean"].decode().splitlines()
        for number, needle in refs.items():
            require(needle in lines[number - 1], f"{name} line {number}")


def vp(x, p):
    x = Q(x)
    if not x:
        raise ValueError("valuation of zero")
    def order(a):
        n = 0
        while a % p == 0:
            n += 1
            a //= p
        return n
    return order(abs(x.numerator)) - order(x.denominator)


def prime_support(values):
    ans = set()
    for x in map(Q, values):
        ans.update(sp.factorint(abs(x.numerator)))
        ans.update(sp.factorint(x.denominator))
    return sorted(ans)


def edges(points, p):
    root = len(points)
    result = [(vp(x - mark, p), i, root) for i, x in enumerate(points) for mark in (0, 1)]
    result.extend((vp(points[i] - points[j], p), i, j)
                  for i, j in combinations(range(root), 2))
    return result


def tree_cost(es, d):
    blocks = [{i} for i in range(d + 1)]
    total = 0
    for weight, i, j in sorted(es, reverse=True):
        if blocks[i] != blocks[j]:
            block = blocks[i] | blocks[j]
            for k in block:
                blocks[k] = block
            total += weight
    return total


def det_cost(es, d):
    # Independently evaluate every nonzero maximal minor of the incidence matrix.
    rows = [[int(i == k) - int(j == k) for k in range(d)] for _, i, j in es]
    costs = []
    for basis in combinations(range(len(es)), d):
        det = sp.Matrix([rows[i] for i in basis]).det()
        require(abs(det) <= 1, "unimodular minor")
        if det:
            costs.append(sum(es[i][0] for i in basis))
    return max(costs)


def gamma(points, compare=False):
    d = len(points)
    test = list(points) + [x - 1 for x in points] + [x - y for x, y in combinations(points, 2)]
    result = {}
    for p in prime_support(test):
        es = edges(points, p)
        best = tree_cost(es, d)
        if compare:
            require(best == det_cost(es, d), "tree equals maximal determinant")
        extra = best - sum(max(vp(x, p), vp(x-1, p)) for x in points)
        require(extra >= 0, "finite gain sign")
        if extra:
            result[int(p)] = extra
    return result


def log_coefficient(x, ell):
    a, b, c = ell
    return x**a / (1-x)**(a+c)


def arithmetic(cap=False, flip=False):
    points = [Q(a, c) for a, b, c in BENCH]
    for i, (a, b, c) in enumerate(BENCH):
        rad = prod(prime_support([a, b, c]))
        require(a+b == c and gcd(a, b) == 1 and rad == [210, 1110, 114][i]
                and c**10 > rad**13, "quality greater than 1.3")
    for d, expected, arch in [(2, {17: 1, 103: 1}, Q(2517630976, 3066001)),
                              (3, {17: 1, 59: 1, 103: 1}, Q(1547476985184256, 10672749481))]:
        t = points[:d]
        marks = [Q(0),Q(1),*t]
        diffs = [x-y for x,y in combinations(marks,2)]
        finite_diameter = prod(Q(p)**max(-vp(x,p) for x in diffs) for p in prime_support(diffs))
        require(max(map(abs,diffs))*finite_diameter == lcm(*(x.denominator for x in t)),
                "one-line difference height")
        require(gamma(t, compare=True) == expected, "benchmark tree")
        ratio = prod(log_coefficient(z/t[0], (1, 1, 1)) / log_coefficient(z, (1, 1, 1))
                     for z in t[1:])
        require(ratio == arch and ratio > 1, "cubic mass comparison")
        finite = prod(Q(p)**((-1 if not flip else 1)*vp(ratio, p)) for p in prime_support([ratio]))
        require(ratio * finite == 1, "paired product formula")
    require([a*c1 - a1*c for (a, b, c), (a1, b1, c1) in combinations(BENCH, 2)]
            == [-56032, -1888, -13824], "homogeneous brackets")
    for n in (2, 5, 11):
        p, t0 = 5, Q(1, 2)
        t1 = t0 + Q(5**n, 3)
        depth = vp(t0-t1, p)
        if cap:
            depth = min(1, depth)
        require(depth == n and gamma([t0, t1]).get(p) == n, "untruncated collision")
    for n in (5, 8, 101, 2**11):
        require(gamma([Q(1,n), Q(2,n)]) == {}, "common cusp gives zero tree surcharge")
    for triple in [(Q(-5,2), Q(4,3), Q(11,6)), (Q(2,9), Q(1,9), Q(8,27))]:
        gamma(triple, compare=True)
    # In each term the three log generators omit one of the three marked poles.
    for m in range(3, 10):
        for a in range(1, m-1):
            for b in range(1, m-a):
                c = m-a-b
                for z in [Q(-3, 7), Q(7, 3), Q(4, 9)]:
                    coefficient = (z/(z-1))**a * (1/(1-z))**c
                    require(abs(coefficient) == abs(log_coefficient(z, (a,b,c))),
                            "three logarithmic factors")
    z1, z2, z3 = sp.symbols("z1 z2 z3")
    chart = [z1, z2/z1, z3/z1]
    require(sp.simplify(sp.Matrix(chart).jacobian([z1,z2,z3]).det()
                        *z1*z2*z3/prod(chart) - 1) == 0, "log Jacobian")
    # Under inversion the quartic numerator interchanges its two coefficients.
    a, b = sp.symbols("a b")
    section = (a+b/z1)*(-1/z1**2)**4 / ((1/z1)*(1-1/z1))**3
    require(sp.cancel(section*(z1*(1-z1))**3 + (b+a*z1)) == 0, "quartic inversion")
    for t, middle in combinations(sorted(points),2):
        new = t/middle
        require(t < new < 1 and (new/t)*((1-t)/(1-new))**2 > 1,
                "strict quartic factor")


def curve_algebra(bad=False):
    z, r, a, l, d, y, u = sp.symbols("z r a l d y u")
    delta = sp.Symbol("delta")
    f = lambda x: x**5-x
    def reduce_i(expr):
        return sp.rem(sp.expand(expr), delta**2+2*delta+2, delta)
    q = z*z + delta*z
    central = z**5 + 4*z**4 + (10-2*delta)*z**3 + (10-delta**2)*z*z + 4*z
    require(reduce_i(f(1+z)-q*q-central) == 0, "central square")
    # 10-delta^2 = 2(6+delta), with w(delta)=1/2.
    require(reduce_i(10-delta**2-2*(6+delta)) == 0, "central coefficient order")
    qz = z**2/2
    H = (z**4+2*z**2-4*z+4)/4
    B = (y-2)/2
    G = z*qz*(1+qz*B)
    A = qz-1+5*qz**5
    rhs = A*(qz**2+qz+1)+qz**5*(z*H+2*z**3+z**2-6)+2*(qz**4-qz**5)*B
    require(sp.rem(sp.expand(G**2/2-1-rhs), y**2-f(1+z), y) == 0, "square sector identity")
    q0 = sp.Symbol("q")
    red = (q0**3+q0**2+1)*q0+q0**5*(q0-3)-q0**2
    require(sp.rem(red,q0**2+q0+1,q0,modulus=2) == 0, "square sector correction")
    qtail = 2+l*r+r*r
    poly = sp.Poly(f(a+r)-d*qtail**2, r)
    require(poly.nth(3) == 10*a*a - 2*d*l and poly.nth(4) == 5*a-d
            and poly.nth(5) == 1, "tail cubic and higher")
    require(poly.nth(2).expand() == 10*a**3-d*l*l-4*d, "tail square coefficient")
    require(sp.simplify(sp.diff(f(a+r)/qtail**2, r)*qtail**3
                        -(sp.diff(poly.as_expr(), r)*qtail-2*poly.as_expr()*sp.diff(qtail,r))) == 0,
            "tail tangent")
    h, e = sp.symbols("h e")
    norm = e**2+2*e+2
    require(reduce_i((e-delta)*(e+2+delta)-norm) == 0
            and sp.diff(norm, e) == 2*e+2, "quadratic descent norm")
    odd_norm = e**2-h**2
    require(sp.cancel(1/(e-h) - (e+h)/(2*e)*sp.diff(odd_norm,e)/odd_norm) == 0,
            "odd quadratic descent")
    # Difference of square approximants on opposite components.
    v, lam, k, h1, h2 = sp.symbols("v lam k h1 h2")
    diff = h2 + 1 - (1+lam*v+k)**2
    reduced = sp.rem(diff, v*v+2*v-h1, v)
    leading = 2*(lam**2-(0 if bad else lam))*v
    target = h2-lam**2*h1-k*k-2*k + leading-2*lam*k*v
    require(sp.expand(reduced-target) == 0, "opposite square classes")
    for t in (Q(9, 16), Q(3, 4), Q(7, 8), Q(31, 32)):
        vals = [2+2*t, 1+3*t, Q(1,2)+4*t, 5*t]
        require(vals[1] < min(vals[0], vals[2], vals[3])
                and (3*t-1)/2 == 1-Q(3,2)*(1-t), "open tail minimum")
    f3 = (1+z*z)*(z**3+81*z+243)
    require(f3.subs(z,-3) == -270 and f3.subs(z,-1) == 322 and 322 % 3 == 1,
            "two split-zero divisors")
    require(sp.gcd(f3, sp.diff(f3,z)) == 1, "ternary smooth generic curve")


def cube_divisor(wrong=False):
    t = Q(7,8)
    e0 = 3*t-1
    weight = e0/2
    require(weight == Q(13,16) and 1+weight > e0, "additional ordinate Newton edge")
    r1, ri = sp.symbols("r1 ri")
    initial = ri**(2 if wrong else 3) - r1**(2 if wrong else 3)
    at_root = sp.diff(initial, ri).subs(ri,r1)
    require(not sp.Poly(at_root,r1,modulus=2).is_zero, "new residue simple zero")
    du1, dui = sp.symbols("du1 dui", nonzero=True)
    changed = sp.eye(3)
    changed[0,2] = du1/dui
    require(changed.det() == 1 and (changed * sp.Matrix([-du1,0,dui]))[0] == 0,
            "additional ordinate row cancellation")
    require(min(2-t,2*t-Q(5,8),2*t-Q(1,4)) == Q(9,8)
            and min(2-t,2*t-weight) == Q(15,16), "cube row gains")
    for d, expected in [(2,Q(9,4)),(3,Q(51,16)),(4,Q(33,8))]:
        require(2*Q(9,8)+(d-2)*Q(15,16) == expected, "higher divisorial lower bound")


def retained(tau, offset):
    return min(tau, max(offset-2*tau, -tau/2))


def profiles(wrong=False):
    # All breakpoints of A, B, the diagonal s=S and the closed endpoints.
    grid = (Q(0), Q(1,8), Q(1,4), Q(1,2))
    for d in range(2, 11):
        central = Q(1,2)-Q(d,4)
        one = max(retained(s,Q(3,4))+s-(d-1)*s/2 for s in grid)
        two = max(retained(s,Q(3,4))+s+retained(v,Q(3,8))-(d-2)*s/2
                  for s in grid for v in grid if s <= v)
        actual = max(central, one, two)
        expected = max(Q(1,8), Q(8-d,16))
        require(actual == expected, "all-rank profile vertices")
        over_i = max(-Q(d,4),
                     max(retained(s,Q(3,4))-(d-1)*s/2 for s in grid),
                     max(retained(s,Q(3,4))+retained(v,Q(3,8))-(d-2)*s/2
                         for s in grid for v in grid if s <= v))
        exact_i = max(Q(1,8), 2*Q(9,8)+(d-2)*Q(15,16)-d)
        require(over_i == exact_i, "quadratic field matching upper and lower")
    require(max(retained(s,Q(3,4)) for s in grid) == Q(1,4), "quadratic field one factor")
    for n in range(65):
        s = Q(n,128)
        require(retained(s,Q(3,8)) <= (Q(0) if wrong else Q(1,8)), "opposite-tail maximum")
    require(retained(Q(1,8),Q(3,8)) == Q(1,8), "persistent endpoint")
    sector = lambda e: min(Q(5,4)+e,Q(3,2)-e) + 1-min(e,Q(1,4))/2
    require(max(sector(e) for e in (Q(0),Q(1,8),Q(1,4))) == Q(37,16),
            "simultaneous critical sector")
    require(Q(9,4) <= Q(19,8) and 3+Q(5,16) == Q(53,16), "small powers")


def beta_checks():
    mp.mp.dps = 45
    def beta(a,b,c):
        return mp.pi*prod(mp.gamma(v)/mp.gamma(1-v) for v in (a,b,c))
    a,b,c = (mp.mpf(x)/10 for x in (2,3,5))
    # Independent pair of Euler beta integrals in the Gaussian reduction.
    quadrature = (mp.beta(a,b)*mp.beta(a+b,c) /
                  (mp.gamma(1-a)*mp.gamma(1-b)*mp.gamma(1-c))) * mp.pi
    require(mp.almosteq(beta(a,b,c), quadrature), "complex beta normalization")
    # Stable trial with ordinary log frame. The theorem uses Gamma asymptotics.
    for L in (30, 60, 120):
        t = mp.exp(-L)
        a = mp.mpf(1)/(2*L)
        b = c = (1-a)/2
        mass = beta(a,b,c)*t**(-2*a)*(1-t)**(2*(1-b))
        require(abs(mass/(2*mp.pi*mp.e*L)-1) < mp.mpf(2)/L, "stable beta trial")
    return "beta comparison at 45 decimal digits"


def selftest():
    tests = [(lambda: custody("0"*64), "archive identity"),
             (lambda: arithmetic(cap=True), "untruncated collision"),
             (lambda: arithmetic(flip=True), "paired product formula"),
             (lambda: curve_algebra(bad=True), "opposite square classes"),
             (lambda: cube_divisor(wrong=True), "new residue simple zero"),
             (lambda: profiles(wrong=True), "opposite-tail maximum")]
    for mutant, label in tests:
        try:
            mutant()
        except Failure as exc:
            require(str(exc) == label, "specific mutation failure")
        else:
            raise Failure(f"accepted mutation: {label}")
    return len(tests)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    start = time.perf_counter()
    custody()
    arithmetic()
    curve_algebra()
    cube_divisor()
    profiles()
    print("PASS 41 pinned members, 7 receiver files, determinant minors, product formulas, "
          "Bolza chart identities and ordered profile vertices")
    print("PASS", beta_checks())
    if args.selftest:
        print("PASS", selftest(), "rejected mutations")
    print(f"Certificate time {time.perf_counter()-start:.3f} s")
