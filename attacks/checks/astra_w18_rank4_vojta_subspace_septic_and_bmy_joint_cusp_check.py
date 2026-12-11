"""Exact finite certificates for the Wave 18 rank-four, septic and cusp report."""

import argparse
import hashlib
import io
import tarfile
from fractions import Fraction as F
from graphlib import TopologicalSorter
from itertools import combinations
from math import gcd
from pathlib import Path
from time import perf_counter

import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
TAR = ROOT / "attacks/wave-15r/statements_only.tar"
DIGEST = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
STATEMENT_TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"


def require(condition, label):
    if not condition:
        raise ValueError(label)


def git_object(kind, data):
    header = kind + b" " + str(len(data)).encode() + b"\0"
    return hashlib.sha1(header + data).digest()


def archive(raw):
    require(len(raw) == 346624 and hashlib.sha256(raw).hexdigest() == DIGEST, "TAR pin")
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as stream:
        files = {}
        for member in stream:
            if member.isdir():
                require(member.name == "statements_only", "directory")
                continue
            parent, name = member.name.split("/")
            require(member.isfile() and parent == "statements_only" and name.endswith(".lean")
                    and name not in files, "regular members")
            files[name] = stream.extractfile(member).read()
    tree = b"".join(b"100644 " + name.encode() + b"\0" + git_object(b"blob", files[name])
                    for name in sorted(files))
    require(len(files) == 41 and git_object(b"tree", tree).hex() == STATEMENT_TREE, "all 41 blobs")
    return {name[:-5]: data.decode().splitlines() for name, data in files.items()}


def source_guards(docs):
    guards = {
        "VojtaConjecture": {23: "P.totalDegree ≤ g", 165: "HasNormalCrossings h",
                            186: "min (l F P w) w.logNorm", 314: "Bounded e H",
                            325: "lD.truncatedCount", 342: "finrank k F ≤ r",
                            344: "B = T g", 345: "(1 + logRoot F)"},
        "EffectiveSubspace": {40: "LinearIndependent K", 51: "(3 * n + 70)",
                              65: "r + 1 /", 67: "< affineHeight x", 68: "4 ^ r * (r + 1) ^ 2"},
        "FourTermEquation": {23: "logHeight c⁻¹", 24: "ack 13 (finrank ℚ F + n)",
                             26: "7 ≤ N → N ≠ 8", 27: "HeightLe 29 N c x"},
        "BombieriLangHeights": {318: "Exceptional (G g)", 319: "G (g + finrank ℚ F)"},
        "BogomolovMiyaokaYau": {224: "AlgebraicClosure P.ResidueField", 245: "if 3 * s ≤",
                               247: "sInf (insert", 285: "3 * nu C l", 286: "4 * g + 2",
                               287: "(tau C l + ε) * N l", 288: "* tau C l + ε"},
    }
    for name, rows in guards.items():
        for line, token in rows.items():
            require(token in docs[name][line - 1], f"{name} line {line}")


def arrangement(log_shift=0, use_union=False):
    rows = sp.eye(4).tolist() + [[1, 1, 0, 0], [1, 0, 1, 0], [1, 1, 1, 0]]
    indices = range(len(rows))
    ranks = {subset: sp.Matrix([rows[i] for i in subset]).rank()
             for size in range(1, 5) for subset in combinations(indices, size)}
    bases = [s for s in ranks if len(s) == ranks[s] == 4]
    flats = set()
    for span, c in ranks.items():
        if len(span) != c or c not in (2, 3):
            continue
        flat = frozenset(i for i in indices if i in span or
                         ranks[tuple(sorted((*span, i)))] == c)
        flats.add((c, flat))
    require(any(c == 2 and len(flat) == 3 for c, flat in flats), "triple line")
    require(any(c == 3 and len(flat) == 6 for c, flat in flats), "sextuple point")
    for c, flat in flats:
        m = len(flat)
        strict_discrepancy = (c - 1) - m
        require(strict_discrepancy + 1 == c - m + log_shift, "reduced discrepancy")
        for basis in bases:
            local = m if use_union else len(flat.intersection(basis))
            require(1 + (c - 1) >= local, "one-place frame multiplicity")
    r = sp.symbols("r", integer=True, positive=True)
    # log((r-1)!) <= (r-1)^2, and r <= 4^r by induction from 1.
    require(sp.expand(r*(r+1)**2 - r*(r-1)**2) == 4*r**2
            and sp.expand(4*(r+1)-(r+2)) == 3*r+2 and 4**4*5**2 == 6400, "normal budget")
    return len(bases), len(flats)


def second_form(sections, a, b, log_first=False):
    operators = [lambda f: (a if log_first else 1) * f.diff(a), lambda f: f.diff(b)]
    row = sp.Matrix([sections])
    first = [row.applyfunc(op) for op in operators]
    return sp.Matrix(2, 2, lambda i, j: row.col_join(first[0]).col_join(first[1]).col_join(
        first[j].applyfunc(operators[i])).det().factor())


def jets(log_power=4, marked_order=3):
    u, v = sp.symbols("u v")
    graph = [sp.S.One, u, v, u**2 + u*v + v**2]
    ordinary = second_form(graph, u, v)
    require(ordinary == sp.Matrix([[2, 1], [1, 2]]), "rank-two second form")
    log = second_form(graph, u, v, log_first=True)
    change = sp.diag(u, 1)
    require(log == u * change * ordinary * change, "log tensor")
    require(sp.expand(log.det() - u**log_power * ordinary.det()) == 0, "log determinant order")
    matrix = sp.Matrix([[1, 1, 0, 0], [0, 2, 0, 0], [0, 1, 1, 0], [1, 0, 0, 1]])
    require(second_form(list(sp.Matrix([graph]) * matrix), u, v) == matrix.det() * ordinary,
            "frame change")
    # Tangent surface of the twisted cubic. The Gauss parameter is u.
    curve = [sp.S.One, u, u**2, u**3]
    tangent = [f + v*f.diff(u) for f in curve]
    developable = second_form(tangent, u, v)
    require(developable == sp.diag(-12*v**2, 0), "rank-one second form")
    require(second_form(tangent, u, v, log_first=True)[0, 0] ==
            u**marked_order * developable[0, 0], "marked Gauss fibre order")
    e = sp.symbols("e", integer=True, positive=True)
    require(sp.simplify(u * sp.diff(u**e, u) / u**e) == e, "multiple fibre log generator")
    require(second_form(graph[:3] + [u + v], u, v) == sp.zeros(2), "plane control")
    # Five sections on a surface. Different completions of the first jets disagree.
    five = sp.Matrix([[1, u, v, u**2, u*v]])
    first = five.col_join(five.diff(u)).col_join(five.diff(v))
    require(first.col_join(five.diff(u, 2)).col_join(five.diff(u, v)).det() == 2 and
            first.col_join(five.diff(v, 2)).col_join(five.diff(u, v)).det() == 0, "rank-five test")


def flag_controls(strict=True):
    # Complementary thresholds are essential even for osculation at two points.
    e = 5
    orders = [0, 1, 3, 5]
    opposite = [e - a for a in orders]
    threshold = int(strict)
    lhs = sum(sum(a >= j for a in orders) + sum(b >= e + threshold - j for b in opposite)
              for j in range(1, e + 1))
    require(lhs == sum(orders) + sum(opposite) == 4*e, "two flags")
    # Two coordinate spans containing the same plane relation supply its short row.
    A = sp.Matrix([[1, 1, 0, 0], [0, 1, 0, 0]])
    B = sp.Matrix([[1, 0, 1, 0], [0, 0, 1, 0]])
    ann = sp.Matrix.vstack(*(v.T for v in A.nullspace() + B.nullspace()))
    require(ann.nullspace() == [sp.Matrix([1, 0, 0, 0])], "row-span intersection")


def septic(branch_weight=6, exception_depends_on_degree=False):
    degree = lambda g, b: F(14*g - 14 + branch_weight*b, 7)
    require(degree(0, 3) == F(4, 7) and degree(1, 0) == 0 and degree(2, 0) == 2,
            "orbifold gap")
    require(all((degree(g, b) <= 0) == (g == 0 and b <= 2 or g == 1 and b == 0)
                for g in range(3) for b in range(8)), "septic alternatives")
    require(1 - F(1, 8) - F(4, 7) == F(17, 56) and degree(0, 3) - F(3, 7) > 0,
            "two height margins")
    g, r = sp.symbols("g r", positive=True, integer=True)
    three_fold, five_fold = sp.Function("T"), sp.Function("G")
    input_size = g+r if exception_depends_on_degree else g
    cutoff = sp.Max(five_fold(g), three_fold(input_size, 8))
    require(r not in cutoff.free_symbols, "degree-independent exception")
    u0 = 10**16 * 33**5
    require(u0 < 2**80 and 2*10**15*33**5 == u0//5 and 4 + u0//5 < u0, "fixed tower input")
    require(80 < 2**16 and 11 < 28 + 3, "tower comparison")
    u, v, z = sp.symbols("u v z")
    conic = [u**2, sp.S.One, u, -u**2-u-1]
    require(sum(conic) == 0 and conic[0]*conic[1] == conic[2]**2 and
            all(sp.expand(a+b) != 0 for a, b in combinations(conic, 2)), "nonlinear conic")
    require(sp.discriminant(u**2+u+1, u) == -3 and (u**2+u+1).subs(u, 0) == 1 and
            49*degree(0, 4) == 2*36-2 and 49*2//7 == 14, "degree-fourteen septic lift")
    coords = [sp.S.One, u, v]
    for t in coords:
        for f in [1/t, u/t, v/t, t**3, 1/t, u*v*(1+u+v)/t**4]:
            num, den = sp.fraction(sp.cancel(f))
            eq = sp.Poly(den*z - num, z, u, v)
            require(eq.total_degree() <= 5 and sum(map(abs, eq.coeffs())) <= 5, "plane atlas")
    d, g, points = sp.symbols("d g points")
    slack = 21*d + 3*(2*g-2) - (20*d + 2*(d-points))
    require(sp.expand(slack) == 2*points-d+6*g-6, "one-coordinate Wronskian")
    nodes = sp.symbols("nodes", nonnegative=True, integer=True)
    l = 2*g-2
    square = 7*3**2 + 6*d + l + 2*nodes - 3*d
    euler = 7*(7**2-4*7+6) + l + nodes
    require(sp.expand(3*euler-square-(504+2*l+nodes-3*d)) == 0 and
            500//3 == 166 and 504//3 == 168, "log surface bound")
    # Cyclic two-branch cover of the line, versus an unramified elliptic cover.
    require(7*degree(0, 2) == -2 and all(m*degree(1, 0) == 0 for m in (1, 7, 49)),
            "low-genus deck possibilities")


def rho(s):
    return 3*s if 3*s <= 1 else 2 - 1/(3*s)


def strong(k):
    return rho(F(3, 2*k))


def weak(k):
    e = 6//gcd(6, k)
    return 2*(1 - F(1, e)) + rho(F(6, e*k))/e


def joint(k, divisor=2):
    return (strong(3*k) + weak(3*k))/divisor


def cusps(divisor=2, norm_sign=-1, gap=F(1, 9)):
    t, w = sp.symbols("t w")
    require(sp.rem((t+w)*(t+w**2) - (t**2+norm_sign*t+1), w**2+w+1, w) == 0,
            "quadratic norm")
    require(sp.rem((t+w)**3-(w**2*t+w)**3-3*(2*w+1)*t*(t-1), w**2+w+1, w) == 0,
            "protected simple roots")
    require((strong(3), weak(3), joint(1, divisor), weak(1)) ==
            (F(4, 3), F(11, 6), F(19, 12), F(35, 18)), "joint simple cost")
    require(weak(1) - (5 - 2*joint(1)) == gap, "endpoint gap")
    require(weak(1)/(5 - 2*joint(1)) == F(35, 33), "direct slope")
    k, j, e = sp.symbols("k j e", positive=True)
    require(sp.factor(9/(2*k) - (2-2*k/9) - (2*k-9)**2/(18*k)) == 0,
            "strong lower tangent")
    require(sp.factor(2*(1-1/e) + 3/(j*e) - (2-j/(3*e)) - (j-3)**2/(3*j*e)) == 0,
            "weak lower tangent")
    for n in range(1, 65):
        require(0 <= weak(1)-weak(n) <= F(n-1, 18), "protected deficiency")
        require(0 <= joint(1)*n-joint(n) <= 2*(n-1), "auxiliary deficiency")
    require(sp.factorint(64**2 - 64 + 1) == {37: 1, 109: 1}
            and sp.factorint(63) == {3: 2, 7: 1} and 42 < 64, "actual low radical")
    require(sp.discriminant(t**2-t+1, t) == -3, "simple quadratic roots")
    for p in (5, 7, 11, 13, 19):
        q = p*p
        forbidden = [n for n in range(q) if any(f % q == 0 for f in (n, n-1, n*n-n+1))]
        require(len(forbidden) == (4 if p % 3 == 1 else 2), "squarefree sieve")
    require(sp.expand((t+1)*(t**2-t+1) - (t**3+1)) == 0 and pow(2, 6, 9) == 1,
            "infinite family")
    a = sp.symbols("a")
    endpoint = sp.solve(sp.Eq(a, sp.Rational(109, 18)*(2-18*a)/35), a)
    require(endpoint == [sp.Rational(109, 1296)] and endpoint[0] < gap, "uniform saving ceiling")


# Premises precede the target. Each row is one previously proved whole-file arrow.
EXACT = """
AbcInequalityRelative AbcInequalityFields
EffectiveMordell MordellPlaneCurves
SzpiroConjectureSharp SzpiroConjecture
EffectiveFaltingsCosets EffectiveFaltings
UniformMordellCountSharp UniformMordellCount
ArtinHolomorphy DedekindConjecture
EffectiveSubspace EffectiveRidout
MordellPlaneCurves EffectiveMordell
UniformBombieriLang UniformMordellCount
EffectiveSubspace FueterPolyaExplicit
BombieriLangConjecture BombieriLangHeights BombieriLangHypersurface
AbcInequalityFields AbcInequalityRationals SzpiroConjectureSharp
EffectiveSubspace SkolemProblem
EffectiveSubspace SkolemPositivity
"""
FREE = """
AbcInequalityFields AbcInequalityRationals
VojtaConjecture AbcInequalityRationals
SharpMordellConjecture AbcInequalityRationals
SzpiroConjecture AbcInequalityRationals
EffectiveRidout EffectiveRoth
EffectiveMordellSharp EffectiveMordell
SkolemPositivity SkolemProblem
FourTermEquation FueterPolyaExplicit
FueterPolyaConjecture FueterPolyaExplicit
ShafarevichVarieties EffectiveShafarevich
BombieriLangHeights BombieriLangHypersurface
EffectiveFaltings EffectiveMordell
VojtaConjecture EffectiveMordell
HeightConjecture AbcInequalityRationals
HeightConjecture EffectiveShafarevich
EffectiveShafarevich EffectiveMordell
VojtaConjecture UniformMordellCount UniformMordellCountSharp
BombieriLangHeights UniformMordellCount UniformMordellCountSharp
BombieriLangHeights EffectiveShafarevich
VojtaConjecture EffectiveShafarevich
VojtaConjecture EffectiveRidout
VojtaConjecture UniformMordellCount
BombieriLangHeights UniformMordellCount
BombieriLangConjecture UniformMordellCountSharp
BombieriLangHypersurface UniformMordellCountSharp
VojtaConjecture FueterPolyaExplicit
"""


def graph(nodes, extra="", expected=24, free=True):
    rows = (EXACT + (FREE if free else "") + extra).strip().splitlines()
    rules = [(set(t[:-1]), t[-1]) for row in rows if (t := row.split())]
    require(all(p <= nodes and q in nodes for p, q in rules), "Horn endpoints")

    def close(seeds, applicable=rules):
        known = set(seeds)
        while True:
            new = {q for p, q in applicable if p <= known} - known
            if not new:
                return known
            known.update(new)

    reach = {x: close({x}) for x in nodes}
    blocks = {frozenset(y for y in reach[x] if x in reach[y]) for x in nodes}
    mandatory = [b for b in blocks if not (b & close(nodes - b))]
    seeds = {min(b) for b in mandatory}
    require(len(mandatory) == expected and close(seeds) == nodes,
            "disjoint lower witnesses and attaining basis")
    # Flatten only for a topological ordering. Keep every premise in each actual update.
    arcs = [({x}, q) for p, q in rules for x in p]
    paths = {x: close({x}, arcs) for x in nodes}
    parts = {frozenset(y for y in paths[x] if x in paths[y]) for x in nodes}
    owner = {x: part for part in parts for x in part}
    dag = {part: set() for part in parts}
    for p, q in rules:
        dag[owner[q]].update(owner[x] for x in p if owner[x] != owner[q])
    known = set(seeds)
    for part in TopologicalSorter(dag).static_order():
        known = close(known, [(p, q) for p, q in rules if q in part])
    require(known == nodes, "topological Horn replay")
    return close({"EffectiveSubspace"})


def reject(name, function):
    try:
        function()
    except ValueError as error:
        require(str(error) == name, f"mutation failed for a different reason: {error}")
    else:
        raise ValueError(f"mutant survived: {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    start = perf_counter()
    raw = TAR.read_bytes()
    docs = archive(raw)
    source_guards(docs)
    bases, flats = arrangement()
    jets()
    flag_controls()
    septic()
    cusps()
    nodes = set(docs)
    exact_closure = graph(nodes, expected=29, free=False)
    require(exact_closure == {"EffectiveSubspace", "EffectiveRidout", "FueterPolyaExplicit",
                              "SkolemProblem", "SkolemPositivity"}, "five-file closure")
    graph(nodes)
    proposed = "\nVojtaConjecture EffectiveSubspace"
    septic_arrow = "\nVojtaConjecture FourTermEquation"
    graph(nodes, proposed, 23)
    graph(nodes, septic_arrow, 23)
    graph(nodes, proposed+septic_arrow, 22)
    if args.selftest:
        bad = dict(docs, EffectiveSubspace=list(docs["EffectiveSubspace"]))
        bad["EffectiveSubspace"][67] = "weakened normal"
        tests = [
            ("TAR pin", lambda: archive(raw[:-1] + bytes([raw[-1] ^ 1]))),
            ("EffectiveSubspace line 68", lambda: source_guards(bad)),
            ("reduced discrepancy", lambda: arrangement(log_shift=1)),
            ("one-place frame multiplicity", lambda: arrangement(use_union=True)),
            ("log determinant order", lambda: jets(log_power=3)),
            ("marked Gauss fibre order", lambda: jets(marked_order=2)),
            ("two flags", lambda: flag_controls(strict=False)),
            ("orbifold gap", lambda: septic(branch_weight=5)),
            ("degree-independent exception", lambda: septic(exception_depends_on_degree=True)),
            ("quadratic norm", lambda: cusps(norm_sign=1)),
            ("joint simple cost", lambda: cusps(divisor=1)),
            ("endpoint gap", lambda: cusps(gap=F(1, 8))),
            ("disjoint lower witnesses and attaining basis", lambda: graph(nodes, proposed)),
            ("disjoint lower witnesses and attaining basis", lambda: graph(nodes, septic_arrow)),
        ]
        for label, mutant in tests:
            reject(label, mutant)
        print(f"PASS {len(tests)} rejected mutations")
    print(f"PASS 41 TAR members and Git tree; {bases} frames, {flats} flats; jets, flags, septic, cusps")
    print(f"PASS Horn minima exact 29 / free 24; elapsed {perf_counter()-start:.3f} s")


if __name__ == "__main__":
    main()
