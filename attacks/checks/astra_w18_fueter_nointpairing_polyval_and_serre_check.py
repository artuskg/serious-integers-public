"""Finite certificates for Frontier 10. Read the pinned TAR without extracting it."""

import argparse
import hashlib
import io
import math
import re
import tarfile
import time
from pathlib import Path

import sympy as sp


ARCHIVE = Path(__file__).resolve().parents[1] / "wave-15r/statements_only.tar"
TAR_DIGEST = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
X, Y, T, S, W = sp.symbols("x y t s w")
SIGNED = "FueterPolyaConjecture"
LANG = "BombieriLangConjecture"
POLY = "PolynomialValues"
SUBSPACE = "EffectiveSubspace"
SERRE = "SerreUniformityQuestion"

GUARDS = {
    SIGNED: {
        27: "Set.univ (Set.range (Int.cast : ℤ → ℚ))",
        270: "BinaryValues.NoIntPairing",
        274: "RatInjective (24 + 2 * A)",
        280: "IntegerStatement ∧ RationalCase",
    },
    POLY: {
        19: "∀ T : Finset ℚ",
        20: "C * N / Real.sqrt (Real.log N)",
        22: "BddBelow (Set.range (integerEvaluation f)) → LandauFew f",
        30: "≤ α * z.1",
        39: "s ≤ θ ∧ θ ≤ t",
        41: "f : MvPolynomial (Fin 2) ℝ",
        42: "fun z : ℤ × ℤ",
        43: "(Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2",
        51: "AnySector.DegreeTwo ∧",
        54: "FewValues ∧ Sectors",
    },
    LANG: {201: "def IsLogGeneralType", 207: "IsLogGeneralType g d Y.x n",
           211: "OffBoundary g d y.rep O}.Finite", 221: "Log.LangVojtaGenerated"},
    SERRE: {51: "360 * finrank ℚ F ^ 2 + 13",
            71: "252500 * 2 ^ finrank ℚ F + 8", 72: "¬ (p : ℤ) ∣ discr F",
            103: "c * finrank ℚ F ^ 4 < p", 106: "2 ^ 2 ^ 2 ^ 20",
            109: "2 ^ 2 ^ 161"},
    "EffectiveMordellSharp": {
        66: "2 ≤ g ∧ Genus Ω g", 101: "(1 + Real.log (finrank ℚ K)) ^ 2 ^ 55",
        105: "(δ : ℝ) ^ 2 ^ 420 * (H + fieldTerm K)",
    },
}


def require(condition, label):
    if not condition:
        raise ValueError(label)


def git_object(kind, content):
    header = kind + b" " + str(len(content)).encode() + b"\0"
    return hashlib.sha1(header + content).digest()


def members(raw):
    require(len(raw) == 346624 and hashlib.sha256(raw).hexdigest() == TAR_DIGEST, "TAR pin")
    docs = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as tar:
        for item in tar:
            if item.isdir() and item.name == "statements_only":
                continue
            name = re.fullmatch(r"statements_only/([A-Za-z0-9]+)\.lean", item.name)
            require(name and item.isfile() and name[1] not in docs, "archive layout")
            docs[name[1]] = tar.extractfile(item).read()
    return docs


def tree(docs):
    entries = []
    for name, content in sorted(docs.items()):
        entries.append(b"100644 " + name.encode() + b".lean\0" + git_object(b"blob", content))
    require(git_object(b"tree", b"".join(entries)).hex() == TREE, "source tree")
    sizes = (len(docs), sum(map(len, docs.values())), sum(v.count(b"\n") for v in docs.values()))
    require(sizes == (41, 314896, 7424), "archive census")


def contracts(docs):
    for name, guards in GUARDS.items():
        lines = docs[name].decode().splitlines()
        for number, token in guards.items():
            require(token in lines[number - 1], f"{name} line {number}")


def zero(expr, label):
    require(sp.cancel(expr) == 0, label)


def monomials(expr):
    return set(sp.Poly(expr, X, Y).monoms())


def newton_polygon(expr):
    points = sorted(monomials(expr))

    def boundary(ordered):
        chain = []
        for c in ordered:
            while len(chain) >= 2:
                a, b = chain[-2:]
                cross = (b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0])
                if cross > 0:
                    break
                chain.pop()
            chain.append(c)
        return chain

    return tuple(boundary(points)[:-1] + boundary(reversed(points))[:-1])


def weighted_face(expr, weights):
    poly = sp.Poly(expr, X, Y)
    scores = {m: m[0] * weights[0] + m[1] * weights[1] for m in poly.monoms()}
    top = max(scores.values())
    return sum(poly.coeff_monomial(m) * X**m[0] * Y**m[1] for m in scores if scores[m] == top)


def quadratics():
    a, b, c, d, e, k = sp.symbols("a b c d e k")
    q = a*X**2 + b*X*Y + c*Y**2 + d*X + e*Y + k
    zero(q.subs({X: e, Y: -d}) - q.subs({X: -e, Y: d}), "signed quadratic collision")
    zero(q.subs({X: 1, Y: 0, d: 0, e: 0}) - q.subs({X: -1, Y: 0, d: 0, e: 0}),
         "zero linear part")
    v1, v2, lam = sp.symbols("v1 v2 lam")
    hess = sp.hessian(q, (X, Y))
    v = sp.Matrix([v1, v2])
    gradient = hess * v
    offset = sp.Matrix([-gradient[1], gradient[0]])
    zero((lam * gradient).dot(offset), "moving quadratic centre")
    hx, hy = sp.symbols("hx hy")
    centre = sp.Matrix([hx, hy])
    linear = -hess * centre
    centred = q.subs({d: linear[0], e: linear[1]})
    middle = centre + lam*v
    left, right = middle + offset, middle - offset
    zero(centred.subs({X: left[0], Y: left[1]})
         - centred.subs({X: right[0], Y: right[1]}), "sector collision")
    triangular = lambda n: n*(n+1)/2
    zero(triangular(T+1) - triangular(T) - (T+1), "Cantor row length")


def arcs(multiplicity=3):
    u, v, a, c = sp.symbols("u v a c", nonzero=True)
    m, n = 2, 3
    # The identity is linear in the values of A and C at the two arguments.
    new_u = S**multiplicity * u
    lhs = new_u**m * (a*v+c)**n
    rhs = u**m * (S**m*(a*v+c))**n
    zero(lhs-rhs, "split-fibre scaling")
    A = lambda u: u**2 + 1
    C = lambda u: 3*u + 2
    other_v = (S**m*(A(new_u)*v+C(new_u))-C(u))/A(u)
    zero(u**m*(A(u)*other_v+C(u))**n-new_u**m*(A(new_u)*v+C(new_u))**n,
         "companion coordinates")
    zero(other_v.subs(S, 1)-v, "integral base point")


def power_intersection(m, n):
    require(m > 1 and n > 1 and math.lcm(m, n) == m*n, "coprime-power descent")


def local_branches():
    curves = [X**3+Y-T, X**3-Y**2-T, X**2*Y+X-T, X**2*Y+Y**2+X-T]
    supports = [((0, 0), (3, 0), (0, 1)), ((0, 0), (3, 0), (0, 2)),
                ((0, 0), (1, 0), (2, 1)), ((0, 0), (1, 0), (2, 1), (0, 2))]
    for f, vertices in zip(curves, supports):
        require(newton_polygon(f) == vertices, "Newton vertices")
    for f, top in zip(curves, (X**3, X**3, X**2*Y, X**2*Y)):
        zero(weighted_face(f, (1, 1))-top, "leading form")

    for f, pole, parameter in [(curves[0], Y, T-X**3), (curves[2], Y, (T-X)/X**2)]:
        zero(f.subs(pole, parameter), "rational fibre parameter")
    # w = Z/Y on the first two charts, and the last chart has w = Z/X.
    first = sp.expand(W**3*curves[1].subs({X: S/W, Y: 1/W}))
    second = sp.expand(W**3*curves[3].subs({X: S/W, Y: 1/W}))
    third = sp.expand(W**3*curves[3].subs({X: 1/W, Y: S/W}))
    zero(first - (S**3-W-T*W**3), "one-place cubic chart")
    zero(second - (S**2+W+S*W**2-T*W**3), "double direction chart")
    zero(third - (S+S**2*W+W**2-T*W**3), "simple direction chart")
    for eq, solve_var, parameter, approximation, error_order in (
            (first, W, S, S**3, 9), (second, W, S, -S**2, 5),
            (third, S, W, -W**2, 3)):
        require(eq.diff(solve_var).subs({S: 0, W: 0}) != 0, "implicit function")
        residual = sp.Poly(eq.subs(solve_var, approximation), parameter)
        require(min(i for (i,) in residual.monoms()) == error_order, "Puiseux order")
    smooth = curves[3].subs(T, 1)
    gradients = [smooth, sp.diff(smooth, X), sp.diff(smooth, Y)]
    require(sp.groebner(gradients, X, Y, domain=sp.QQ).polys[0].as_expr() == 1,
            "smooth mixed cubic witness")
    require(sp.discriminant(X**3-T, X) == -27*T**2, "elliptic pencil discriminant")


def values(face_exponent=4, cusp_power=3):
    valley = X**3-Y**2
    positive, negative = valley**face_exponent + X**2+1, valley**4-X**2+1
    require(newton_polygon(positive) == newton_polygon(negative) ==
            ((0, 0), (12, 0), (0, 8)), "valley polygon")
    require(monomials(positive) == monomials(negative), "valley supports")
    zero(weighted_face(positive, (2, 3))-weighted_face(negative, (2, 3)), "valley face")
    on_cusp = {X: S**2, Y: S**cusp_power}
    zero(positive.subs(on_cusp)-(S**4+1), "bounded valley")
    zero(negative.subs(on_cusp)-(1-S**4), "negative valley")
    sextic = valley**2+X**2
    zero(sextic.subs(on_cusp)-S**4, "sextic middle region")
    zero(weighted_face(sextic, (1, 1)).subs(on_cusp)-S**12, "failed leading-form estimate")
    form = X**6+X**3*Y**2+Y**4
    zero(form-((X**3+Y**2/2)**2+3*Y**4/4), "positive non-square face")
    require(sp.gcd(form.subs(Y, 1), form.diff(X).subs(Y, 1)) == 1, "squarefree slice")
    zero((X**2-2*Y**2).subs({X: 3*X+4*Y, Y: 2*X+3*Y}, simultaneous=True)
         -(X**2-2*Y**2), "norm-one Pell action")
    zero(((X-Y**5)**2+Y**2).subs(X, X+Y**5)-(X**2+Y**2), "Landau shear")
    e, d = sp.symbols("e d", positive=True)
    zero(1/e + (2-d/e)/(d-e) - 1/(d-e), "upper shell exponent")
    zero(1/e + (2-d/e)/d - 2/d, "lower shell exponent")
    j, eta, A, C = sp.symbols("j eta A C")
    zero((A*(j+eta)**2+C)-(A*eta**2+C)-A*(j**2+2*eta*j), "recentered row")
    positive_j = sp.Symbol("k", nonnegative=True) + 4
    zero(positive_j**2-2*positive_j-positive_j**2/2
         - positive_j*(positive_j-4)/2, "outer row inequality")


def quadratic_discriminant(d):
    return d if d % 4 == 1 else 4*d


def candidate_level(p, disc, lower_base, exponent, upper, strict=True):
    lower = lower_base * (1+abs(disc).bit_length())**exponent
    past_lower = lower < p if strict else lower <= p
    return bool(sp.isprime(p) and past_lower and p <= upper and disc % p != 0)


def serre_window(degree=2, strict=True):
    b, t = 252500*2**degree + 8, 2**20
    require(b == 1010008 and t-b == 38568 and degree**4 == 16, "quadratic tower")
    require((4+pow(2, t, 120)-pow(2, b, 120)) % 120 == 4, "field cap residue")
    # Exercise both exact integer and irrational cap endpoints on finite towers.
    for scale_power, exponent in ((12, 3), (13, 3), (19, 4)):
        ceiling = 2**scale_power
        max_log = int(sp.integer_nthroot(ceiling-1, exponent)[0])
        require(max_log**exponent < ceiling <= (max_log+1)**exponent, "field cap floor")
        for n in range(2, 153):
            require(((1+n.bit_length())**exponent < ceiling) == (n < 2**(max_log-1)),
                    "discriminant endpoint")
    disc = quadratic_discriminant(2)
    require(disc == 8 and not candidate_level(5, disc, 1, 1, 16, strict)
            and candidate_level(7, disc, 1, 1, 16, strict), "strict prime endpoint")
    discriminants = {quadratic_discriminant(n) for n in range(-32, 33)
                     if n not in (0, 1) and sp.mobius(abs(n)) != 0}
    domain = {p for p in sp.primerange(1, 80)
              if any(candidate_level(p, D, 2, 2, 64) for D in discriminants)}
    require(domain == set(sp.primerange(2*3**2+1, 65)), "level projection")
    # 2 B 3^120 < 16 T by comparing integer base-two exponents.
    require((1 << t)-(1 << b) > 240 and 3**120 < 2**240, "nonempty prime interval")
    require([c*degree+1 for c in (9, 12, 15)] == [19, 25, 31], "exceptional cutoffs")
    require(101 * 10**862 < (1 << 3000) and (1 << b) > 3000, "GRH signature cutoff")
    return b


ALLOW = {(0, 6), (0, 12), (4, 8), (6, 6)}
SMALL = {(0, 0): 73, (0, 4): 53, (0, 8): 41, (4, 4): 41, (4, 6): 23}


def signature(a, b):
    return min(tuple(sorted(row)) for row in ((a, b), (12-a, 12-b)))


def character_tests(inert=True):
    raw = (0, 4, 6, 8, 12)
    orbits = {signature(a, b) for a in raw for b in raw}
    require(orbits == ALLOW | set(SMALL) and max(SMALL.values()) == 73, "signature orbits")
    for p in [17, 19, 23, 29, 31, 37, 41, 43]:
        h = math.gcd(12, p-1)
        for a, b in ALLOW:
            # A generator of F_{p^2}^* has image exponent a+p*b.
            in_base = (a+p*b) % (p+1) == 0
            allowed_inert = (in_base if inert else True) and a % h == 0
            require(allowed_inert == ((a, b) == (6, 6) and p % 4 == 3), "inert signature")
            split = a % h == 0 and b % h == 0
            expected = ((a, b) == (0, 12) or ((a, b) == (4, 8) and p % 3 == 2)
                        or (b == 6 and p % 4 == 3))
            require(split == expected, "split signature")
        require(all((2*(p+s)) % p for s in (-1, 1)), "Cartan normalizer orders")
    for d, unit, expected in ((5, (1+sp.sqrt(5))/2, (5, 16, 320)),
                              (2, 1+sp.sqrt(2), (32, 196, 39200))):
        conjugate = unit.xreplace({sp.sqrt(d): -sp.sqrt(d)})
        norms = tuple(abs(sp.expand((unit**k-1)*(conjugate**k-1))) for k in (4, 6, 12))
        require(norms == expected, "quadratic unit norms")


# Each row is a conjunction of whole input files followed by one output.
EXACT = """AbcInequalityRelative AbcInequalityFields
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
EffectiveSubspace SkolemPositivity"""

FREE = """AbcInequalityFields AbcInequalityRationals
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
VojtaConjecture FueterPolyaExplicit"""


def rules(source, nodes):
    result = []
    for line in source.splitlines():
        *inputs, output = line.split()
        require(set(inputs) <= nodes and output in nodes, "whole-file rule")
        result.append((frozenset(inputs), output))
    return result


def closure(seeds, edges):
    known = set(seeds)
    while True:
        available = {out for inputs, out in edges if inputs <= known}
        if available <= known:
            return known
        known |= available


def minimum(nodes, edges, size):
    # Every generating set meets each indispensable block; the representatives
    # witness an upper bound of exactly the same size using only whole files.
    reach = {n: closure({n}, edges) & nodes for n in nodes}
    blocks = {frozenset(v for v in reach[n] if n in reach[v]) for n in nodes}
    require(sum(map(len, blocks)) == len(nodes), "block partition")
    needed = [b for b in blocks if not (b & closure(nodes-b, edges))]
    seeds = {min(b) for b in needed}
    require(len(seeds) == size and nodes <= closure(seeds, edges), "generator endpoints")
    return seeds


def graph(nodes, new_source=LANG, expect_signed=True):
    exact, free = rules(EXACT, nodes), rules(FREE, nodes)
    require((len(exact), len(free)) == (14, 26), "register lengths")
    parts = {"pairing", "notOnto", "signed", "rational", "printedPower"}
    clauses = [({SIGNED}, p) for p in parts] + [(parts, SIGNED)]
    clauses += [({POLY}, p) for p in ("pairing", "notOnto")]
    clauses += [({SUBSPACE}, "printedPower")]
    clauses += [({s}, "rational") for s in (LANG, "UniformBombieriLang", "VojtaConjecture")]
    clauses += [({LANG}, "signedSquarefree")]
    for original, size in ((exact, 29), (exact+free, 24)):
        old = original + clauses
        previous = minimum(nodes, old, size)
        require(parts-closure(nodes-{SIGNED}, old) == {"signed"}, "prior missing clause")
        strengthened = old + [({new_source}, "signed")]
        result = closure({LANG, POLY, SUBSPACE}, strengthened)
        require((SIGNED in result) == expect_signed, "whole-file implication")
        current = minimum(nodes, strengthened, size-1)
        require(current == previous-{SIGNED} and {POLY, SERRE} <= current,
                "exactly one generator removed")
        for omitted in (LANG, POLY, SUBSPACE):
            require(SIGNED not in closure({LANG, POLY, SUBSPACE}-{omitted}, strengthened),
                    "three-premise conjunction")


def mutations(raw, docs):
    changed = dict(docs)
    changed[POLY] = docs[POLY] + b" "
    wrong_contract = dict(docs)
    wrong_contract[POLY] = docs[POLY].replace(b"f.totalDegree = 2", b"f.totalDegree = 3")
    tests = [
        ("archive byte", lambda: members(raw[:-1]+bytes([raw[-1] ^ 1])), "TAR pin"),
        ("member byte", lambda: tree(changed), "source tree"),
        ("sector conclusion", lambda: contracts(wrong_contract), f"{POLY} line 43"),
        ("wrong scaling power", lambda: arcs(2), "split-fibre scaling"),
        ("shared cover factor", lambda: power_intersection(6, 9), "coprime-power descent"),
        ("wrong Newton face", lambda: values(face_exponent=3), "valley polygon"),
        ("wrong cusp parameter", lambda: values(cusp_power=2), "bounded valley"),
        ("wrong field degree", lambda: serre_window(3), "quadratic tower"),
        ("prime left endpoint", lambda: serre_window(strict=False), "strict prime endpoint"),
        ("dropped inert descent", lambda: character_tests(False), "inert signature"),
        ("circular signed rule", lambda: graph(set(docs), SIGNED), "whole-file implication"),
    ]
    for label, modified, reason in tests:
        try:
            modified()
        except ValueError as err:
            require(str(err) == reason, f"wrong rejection for {label}: {err}")
        else:
            raise ValueError(f"accepted mutation: {label}")
    return len(tests)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    start = time.perf_counter()
    raw = args.archive.read_bytes()
    docs = members(raw)
    tree(docs)
    contracts(docs)
    quadratics()
    arcs()
    power_intersection(11, 13)
    local_branches()
    values()
    serre_window()
    character_tests()
    graph(set(docs))
    print("41 members, 314896 source bytes, 7424 lines; pinned TAR and Git tree pass")
    print("Newton charts, polynomial collisions, value counts' algebra and local character tests pass")
    print("whole-file register: qualitative 24 -> 23; exact 29 -> 28")
    if args.selftest:
        print(f"{mutations(raw, docs)} targeted mutations rejected at the intended check")
    print(f"finite replay {time.perf_counter()-start:.3f} s")


if __name__ == "__main__":
    main()
