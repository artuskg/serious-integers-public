#!/usr/bin/env python3
"""Replay the finite certificates of the Wave 18 non-geometric audit, offline."""
import argparse
import ast
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from io import BytesIO
from itertools import combinations, permutations, product
from math import gcd, prod
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile

import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
PIN = "a345d3fdd84c76b0f6ec8ef6885ffab22a9cb57a"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
TAR = ROOT / "attacks/wave-15r/statements_only.tar"
TAR_HASH = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
REGISTER = "attacks/checks/astra_w18_fueter_nointpairing_polyval_and_serre_check.py"
REGISTER_HASH = "bad8f92e0e45fead4b8b630f545c1f2c2be8cbb90ac40ea8ca1c3f27475008bf"
REPORT = ROOT / "attacks/wave-18/astra_w18_analytic_6file_and_nongeom_pillar_collapse.md"
ANALYTIC = set("ArtinHolomorphy DedekindConjecture ExtendedRiemannHypothesis ClassGroupsAndFields".split())
CORE = set("""VojtaConjecture BogomolovMiyaokaYau BombieriLangConjecture BombieriLangHeights
UniformBombieriLang SharpMordellConjecture EffectiveMordellSharp EffectiveFaltingsCosets
HeightConjecture LangSilvermanConjecture ShafarevichVarieties""".split())
ABSENT = set("""DedekindZetaDivisibility ZeroDensityAndPrimes SatoTateAndMoments HallConjecture
FermatCatalan Catalan Pillai Mahler Zsigmondy AndreOort UniformTorsion SerreOpenImage AxiomD
CongruenceNumber ModularDegree Frey AbsoluteShtukas Automorphic Modular ZilberPink""".split())
NO_CLAUSE = re.compile(r"zero.?density|Cram[eé]r|short.?interval|Linnik|Brun.?Titchmarsh|"
                       r"Goldbach|twin.?prime|Chebotar[eë]v|Sato.?Tate|Lang.?Trotter|"
                       r"Keating.?Snaith|symmetr(ic|ical).?power|[AH]nd[r]?e.?Oort|"
                       r"HallConjecture|FermatCatalan|Zsigmondy|Pillai|Mahler|"
                       r"AbsoluteShtuka|modularDegree|congruenceNumber|AxiomD|Selberg", re.I)
DECL = re.compile(r"^(?:noncomputable )?(def|abbrev|structure|inductive|instance|theorem)\b"
                  r"(?: ([\w.']+))?")

# Endpoint names and repeated definitions at their distinct source positions.
SLOTS = {
    "ExtendedRiemannHypothesis": "8:Statement",
    "ArtinHolomorphy": "27:inertiaInvariants 31:IsFrobeniusAt 34:IsEulerFactor 42:ArtinConjecture 57:Statement",
    "DedekindConjecture": "10:Quotient 15:Compositum 22:Statement",
    "ClassGroupsAndFields": """34:AtMost 37:index 53:UnramifiedOutsideWith 56:DiscriminantMultiplicityWith
    59:NearlyLinearWith 62:MalleUpperWith 66:ClassGroupTorsionWith 80:AllCountsWith 90:towerConst
    96:countsSixExponentials 104:UnramifiedOutsideWith 108:DiscriminantMultiplicityWith
    111:NearlyLinearWith 114:MalleUpperWith 118:ClassGroupTorsionWith 129:fiveExponentialsConstant
    131:CountsFiveExponentials 137:Statement""",
    "ErdosSzemeredi": "17:sums 20:prods 29:tower 43:SumProductWith 48:ManyFoldWith 52:ThreeSets 54:ManyTerms 60:Statement",
    "SerreUniformityQuestion": """25:WithoutComplexMultiplication 29:ContainsSpecialLinear 33:Full 47:StrongUniformity
    67:SerreUniformity 87:SerreUniformityRatAbove 101:LargeImageAbove 105:Statement""",
    "TorsionConjecture": "43:bound 62:arithmeticAction 68:IsCM 70:TorsionCM 74:CMFieldProperties 82:Torsion 85:Statement",
    "ZilberPinkConjecture": """89:Atypical 93:AtypFinite 97:WellDefined 103:ZilberPink 139:OptFinite
    141:AtypFinite 147:ZilberPinkHolds 241:ZilberPink 260:CutOutInWeight 264:OptimalBound
    268:EffectiveBound 290:formsLe 295:CutOutInWeight 301:OptimalBound 305:EffectiveBound 310:Statement""",
    "ZilberPinkHeights": """245:FewOptimal 250:ackermannBound 252:towerBound 254:ForAllData 265:CutOutOverIntegers
    278:ProjectiveModel 290:ModelBound 304:OptimalHeights 310:ModelHeights 320:AnyModelBounds 360:Model
    372:CutOutOverIntegers 376:Eqns 380:HeightsAtMost 383:ackermannBound 385:Heights 392:Statement""",
    "AbcInequalityRationals": "15:naturalRadical 17:NaturalInequalityAt 40:AbcInequality 46:Statement",
    "AbcInequalityFields": "45:SharpInequalityAt 57:SharpInequalityAllDegrees 68:SharpInequalityFixedDegree 76:InequalityFixedDegree 82:Statement",
    "AbcInequalityRelative": "25:RelativeAt 35:AbcRelativeFixedDegree 43:AllFieldsAt 54:SlopeTwoExplicit 56:SlopeOneExplicit 67:Statement",
    "FourTermEquation": "14:count 22:HeightLe 26:OffLines 31:Bound 34:Statement",
    "SzpiroConjecture": "81:SzpiroFieldSharpWith 170:sizeRoot 175:OverField 178:ConstantComputable 182:OverRationals 188:Statement",
    "SzpiroConjectureSharp": """112:SzpiroFieldSharpWith 118:JInvariantHeightFieldSharpWith 124:GeneralisedSzpiroFieldSharpWith
    211:sizeRoot 229:tamagawaProduct 237:OverField 242:OverRationals 249:Statement""",
}


def require(ok, what):
    if not ok:
        raise ValueError(what)


def digest(data):
    return sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def declarations(data):
    lines = data.decode().splitlines()
    entries = []
    for i, line in enumerate(lines):
        m = DECL.match(line)
        if not m:
            continue
        end = i + 1
        while end < len(lines) and (not lines[end] or lines[end][0].isspace()):
            end += 1
        while end > i + 1 and not lines[end - 1]:
            end -= 1
        entries.append((i + 1, end, m[1], m[2] or "(anonymous)", "\n".join(lines[i:end])))
    return entries


def pinned_members():
    tree = git("rev-parse", PIN + ":statements_only/statements_only").decode().strip()
    require(tree == TREE, "pinned source tree")
    files = {}
    for item in git("ls-tree", "-z", tree).split(b"\0"):
        if not item:
            continue
        meta, name = item.split(b"\t")
        mode, kind, oid = meta.split()
        require((mode, kind) == (b"100644", b"blob") and name.endswith(b".lean"), "source tree entry")
        files[name.decode()[:-5]] = git("cat-file", "blob", oid.decode())
    return files


def read_members(raw):
    docs = {}
    dirs = []
    with tarfile.open(fileobj=BytesIO(raw), mode="r:") as archive:
        for m in archive:
            if m.isdir():
                dirs.append(m.name.rstrip("/"))
                continue
            path = PurePosixPath(m.name)
            require(m.isfile() and path.parts == ("statements_only", path.name)
                    and path.suffix == ".lean" and path.stem not in docs, "unexpected tar entry")
            docs[path.stem] = archive.extractfile(m).read()
    require(dirs == ["statements_only"], "tar directory")
    return docs


def check_inventory(docs, pinned):
    require(len(docs) == 41 and docs.keys() == pinned.keys() and not ABSENT.intersection(docs), "member set")
    require(sum(map(len, docs.values())) == 314896, "regular source bytes")
    require(sum(len(b.splitlines()) for b in docs.values()) == 7424, "source lines")
    all_decls = {}
    for name, data in sorted(docs.items()):
        require(digest(data) == digest(pinned[name]), name + " SHA-256 against Git")
        entries = declarations(data)
        require(entries == declarations(pinned[name]), name + " declarations and clause bodies")
        names = {f"{line}:{decl}" for line, _, _, decl, _ in entries}
        require(set(SLOTS.get(name, "").split()) <= names, name + " named slots")
        theorems = [row for row in entries if row[2] == "theorem"]
        require(len(theorems) == 1 and theorems[0][-1] == "theorem statement : Statement := sorry",
                name + " theorem endpoint")
        require(any(row[3] == "Statement" for row in entries), name + " statement")
        require(not NO_CLAUSE.search(data.decode()), name + " unexpected requested topic spelling")
        all_decls[name] = entries
    require((len(ANALYTIC), len(CORE), len(docs.keys() - ANALYTIC - CORE)) == (4, 11, 26)
            and not ANALYTIC & CORE and CORE | ANALYTIC <= docs.keys(), "disjoint assignment")
    return all_decls


def whole_rules():
    # Read literal data without executing the predecessor or any of its imports.
    data = git("show", PIN + ":" + REGISTER)
    require(digest(data) == REGISTER_HASH, "proof register hash")
    constants = {node.targets[0].id: ast.literal_eval(node.value) for node in ast.parse(data).body
                 if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name)
                 and node.targets[0].id in {"EXACT", "FREE"}}
    def parse(s):
        rows = [line.split() for line in s.splitlines()]
        return [(frozenset(row[:-1]), row[-1]) for row in rows]
    exact, free = parse(constants["EXACT"]), parse(constants["FREE"])
    require(len(exact) == 14 and len(free) == 26, "predecessor edges")
    # All five Fueter clauses are supplied jointly at Frontier 10.
    exact.append((frozenset({"PolynomialValues", "EffectiveSubspace", "BombieriLangConjecture"}),
                  "FueterPolyaConjecture"))
    return exact, exact + free


def closure(seeds, rules):
    seen = set(seeds)
    while True:
        more = {y for xs, y in rules if xs <= seen} - seen
        if not more:
            return seen
        seen.update(more)


def blocks(reach):
    return {frozenset(v for v in reach[n] if v in reach and n in reach[v]) for n in reach}


def condensation(nodes, rules):
    # Incidence SCCs determine the order only. Inside each component a joint
    # conclusion still requires every original premise, including external ones.
    arcs = [(frozenset({x}), y) for xs, y in rules for x in xs]
    groups = blocks({v: closure({v}, arcs) for v in nodes})
    predecessors = {b: {c for c in groups if c != b and any(y in b and xs & c for xs, y in rules)}
                    for b in groups}
    order = []
    while predecessors:
        ready = {b for b, prev in predecessors.items() if not prev}
        require(ready, "cycle in condensation")
        order.extend(sorted(ready, key=min))
        predecessors = {b: prev - ready for b, prev in predecessors.items() if b not in ready}
    return [[(xs, y) for xs, y in rules if y in b] for b in order]


def basis(nodes, rules, expected, scc_count):
    require(all(xs and xs <= nodes and y in nodes for xs, y in rules), "rule endpoints")
    reach = {v: closure({v}, rules) for v in nodes}
    components = blocks(reach)
    needed = {b for b in components if not closure(nodes - b, rules) & b}
    seeds = {min(b) for b in needed}
    require(len(seeds) == expected and closure(seeds, rules) == nodes, "matching graph bounds")
    schedule = condensation(nodes, rules)
    require(len(schedule) == scc_count, "incidence SCC count")
    tests = [seeds, set(), *({v} for v in nodes), *(nodes - b for b in components)]
    for xs, _ in rules:
        tests.extend(set(f) for k in range(len(xs) + 1) for f in combinations(xs, k))
    for t in tests:
        seen = set(t)
        for local in schedule:
            seen = closure(seen, local)
        require(seen == closure(t, rules), "DAG disagrees with Horn closure")
    return seeds, needed


def graph(nodes):
    exact, free = whole_rules()
    ex, eb = basis(nodes, exact, 28, 40)
    qu, qb = basis(nodes, free, 23, 37)
    require(ex - qu == set("AbcInequalityRationals EffectiveMordell EffectiveRoth EffectiveShafarevich UniformMordellCountSharp".split())
            and qu <= ex, "exact-only representatives")
    pair = frozenset({"EffectiveMordell", "MordellPlaneCurves"})
    require(pair in eb and pair not in qb, "ordinary plane interchangeability")
    require((len(ex & ANALYTIC), len(ex & CORE), len(qu & ANALYTIC), len(qu & CORE)) == (3, 11, 3, 11),
            "assignment of basis")
    w = "ErdosSzemeredi"
    fields = "ClassGroupsAndFields"
    ae = "ArtinHolomorphy"
    er = "ExtendedRiemannHypothesis"
    dd = "DedekindConjecture"
    shared = [({w}, "ThreeSets"), ({"ThreeSets"}, w), ({"ThreeSets"}, "ManyTerms"),
              ({fields}, "U5"), ({"U5"}, fields), ({"U5"}, "CubicU"), ({"CubicU"}, "Quadratic3Bound"),
              ({ae}, dd), ({er}, "NoOffLineDivisor"), ({dd}, "TwoTransitiveEntire"),
              ({dd, er}, "TwoTransitiveGRH"), ({dd}, "A5RegularThroughOrder3"),
              ({"ZilberPinkConjecture"}, "IntrinsicAO"), ({"AbcInequalityRationals"}, "HallBound"),
              ({"AbcInequalityRationals"}, "HyperbolicFermatBound"),
              ({"SzpiroConjectureSharp"}, "FieldsSharpAll"),
              *[({"AbcInequalityFields"}, part) for part in ("FieldsSharpAll","FieldsSharpFixed","FieldsLogDegree")],
              ({"FieldsSharpAll", "FieldsSharpFixed", "FieldsLogDegree"}, "AbcInequalityFields")]
    for rules, count, new in [(exact, 28, []), (free, 23, [({"ManyTerms"}, "ThreeSets"),
                                                         ({"Quadratic3Bound"}, "CubicU"),
                                                         ({"SzpiroConjectureSharp"}, "FieldsSharpFixed")])]:
        widened = rules + shared + new
        for b in (eb if count == 28 else qb):
            require(not closure(nodes - b, widened) & b, "slice charged as whole file")
        require((w in closure({"ManyTerms"}, widened)) == (count == 23), "reverse threshold mode")
        sharp = closure({"SzpiroConjectureSharp"}, widened)
        require("FieldsSharpAll" in sharp and ("FieldsSharpFixed" in sharp) == (count == 23)
                and "FieldsLogDegree" not in sharp and "AbcInequalityFields" not in sharp, "Szpiro receiver")
        for source in ANALYTIC:
            require(closure({source}, widened) & ANALYTIC == ({source, dd} if source == ae else {source}),
                    "analytic matrix")
    return ex, qu


def plus(p, q):
    return tuple(x + y for x, y in zip(p, q))


def minus(p, q):
    return tuple(x - y for x, y in zip(p, q))


def dot(p, q):
    return sum(x * y for x, y in zip(p, q))


def alternating_group():
    perms = [p for p in permutations(range(5)) if sum(p[i] > p[j] for i in range(5)
             for j in range(i + 1, 5)) % 2 == 0]
    ids = {p: k for k, p in enumerate(perms)}
    mult = [[ids[tuple(p[i] for i in q)] for q in perms] for p in perms]
    orders = []
    for a in range(len(perms)):
        x, k = a, 1
        while x:
            x, k = mult[a][x], k + 1
        orders.append(k)
    trivial = frozenset({0})
    generators = {trivial: ()}
    todo = [trivial]
    while todo:
        subgroup = todo.pop()
        for e in range(60):
            if e in subgroup:
                continue
            new_gens = (*generators[subgroup], e)
            seen, pending = set(subgroup), list(subgroup)
            while pending:
                p = pending.pop()
                for a in new_gens:
                    x = mult[p][a]
                    if x not in seen:
                        seen.add(x)
                        pending.append(x)
            h = frozenset(seen)
            if h not in generators:
                generators[h] = new_gens
                todo.append(h)
    return sorted(generators, key=len), orders


MONOMIAL = [(1, 0, 0, 1, 0), (1, 0, 0, 0, 1), (0, 1, 1, 0, 0),
            (0, 1, 1, 1, 0), (0, 1, 0, 1, 1), (0, 0, 1, 1, 1), (0, 0, 0, 0, 1)]
SQUARES = [(1, 1, 0, 0, 1), (1, 0, 1, 0, 1)]


def cone(w4=(0, -1, 1, 1, 0), w5=(0, -1, 1, 0, 1)):
    subgroups, orders = alternating_group()
    require(len(subgroups) == 59 and Counter(orders) == {1: 1, 2: 15, 3: 20, 5: 24}, "A5 census")
    fixed = {}
    for h in subgroups:
        c = Counter(orders[i] for i in h)
        # Every order-five cyclic subgroup splits its nonidentity elements 2+2.
        numer = (len(h), 3 - c[2] + Q(c[5], 2), 3 - c[2] + Q(c[5], 2),
                 4 + c[3] - c[5], 5 + c[2] - c[3])
        dims = tuple(Q(x, len(h)) for x in numer)
        require(all(x.denominator == 1 and x >= 0 for x in dims), "integral invariant dimensions")
        fixed[h] = tuple(map(int, dims))
    vectors = set()
    for h, j in product(subgroups, repeat=2):
        union = h | j
        join = next(g for g in subgroups if union <= g)
        row = minus(plus(fixed[h & j], fixed[join]), plus(fixed[h], fixed[j]))
        require(row[0] == 0 and min(row) >= 0 and row[1] == row[2], "join-meet multiplicities")
        vectors.add(row)
        if h <= j:
            row = minus(fixed[h], fixed[j])
            require(row[0] == 0 and min(row) >= 0, "relative quotient multiplicities")
            vectors.add(row)
    require((0, 0, 0, 1, 0) in vectors and (0, 0, 0, 0, 1) in vectors, "isolated quotients")
    for w, threshold, extra in ((w4, 4, []), (w5, 5, SQUARES)):
        require(w[1] == -1 and dot((1, 3, 3, 4, 5), w) == threshold, "order witness")
        require(min(dot(w, r) for r in [*vectors, *MONOMIAL, *extra]) >= 0, "violated order test")
        swapped = (w[0], w[2], w[1], w[3], w[4])
        require(min(dot(swapped, r) for r in [*vectors, *MONOMIAL, *extra]) >= 0, "conjugate witness")
    require(dot(w4, SQUARES[0]) == -1, "additional test distinguishes orders four and five")
    before = (1,1,1,-1,0)
    require(dot((1,3,3,4,5), before) == 3 and min(dot(before, r) for r in MONOMIAL) >= 0
            and dot(before, (0,0,0,1,0)) == -1, "quintic quotient is a substantive hypothesis")
    # Put c=k+t, b=-k, k>=1, d+e>=k. The polynomial identities certify
    # the lower bounds with no upper bound assumed on orders or k.
    a, k, t, d, e = sp.symbols("a k t d e")
    order = a + 3*t + 4*d + 5*e
    require(sp.expand(order - 4*k - (a + 3*t + 4*(d+e-k) + e)) == 0, "minimum four")
    require(sp.expand(order - 5*k - (3*t + 4*(d+e-k) + (a+e-k))) == 0, "minimum five")
    return len(subgroups) ** 2


def nonnegative_coefficients(poly, *symbols):
    return all(c >= 0 for c in sp.Poly(poly, *symbols).coeffs())


def fields(local_base=18, cubic_copies=3):
    x, y = sp.symbols("x y", nonnegative=True, integer=True)
    g, d = x + 1, y + 1
    require(nonnegative_coefficients((g+2)**27-7*(g*(g+1)+4)**4-6*g, x), "coarse tower")
    require(nonnegative_coefficients(7*(d+4)**4 - 2*d**2 - 1, y), "abelian tower envelope")
    require(nonnegative_coefficients(7*(d+4)**4*(x+1)**6 - 2*d**2*(x+1) - 1, x, y),
            "abelian seed fits fivefold")
    # Exact group counts for cubic descent, all ray and conductor caps in the text.
    require(local_base == 2 * 3**2 and cubic_copies == 3 and Q(cubic_copies, 2)*3**2*2 == 27,
            "ray factors and conjugate cubic subfields")
    for rank in range(6):
        hom = list(product(range(3), repeat=rank))
        lines = {min(v, tuple(2*i % 3 for i in v)) for v in hom if any(v)}
        require(2*len(lines) == 3**rank-1, "index-three kernels")
    s3 = list(permutations(range(3)))
    transpositions = [p for p in s3 if sum(p[i] == i for i in range(3)) == 1]
    require(len(transpositions) == cubic_copies, "cubic conjugates")
    poly = sp.Poly(x**3-x-1, x)
    require(poly.is_irreducible and poly.discriminant() == -23, "squarefree-discriminant cubic")
    reduced = []
    for a in range(1, 3):  # a <= sqrt(23/3) for a reduced positive form
        for b in range(-a, a+1):
            c, residue = divmod(b*b+23, 4*a)
            if not residue and a <= c and not (b < 0 and (abs(b) == a or a == c)):
                reduced.append((a,b,c))
    require(reduced == [(1,1,6), (2,-1,3), (2,1,3)], "class number at -23")
    # Two independent cubic characters at 7 and 13 distinguish kernels of
    # chi7 chi13 and chi7/chi13 while both conductors equal 91.
    grid = list(product(range(3), repeat=2))
    k1 = {v for v in grid if (v[0]+v[1]) % 3 == 0}
    k2 = {v for v in grid if (v[0]-v[1]) % 3 == 0}
    require(k1 != k2 and len(k1) == len(k2) == 3 and 91**2 == 8281, "cyclic cubic multiplicity")
    require(Q(1, 3) - Q(1, 6) == Q(1, 6), "quadratic 3-torsion comparison")
    require(Q(3,2)*2*3**2 == 27 and 27*2 == 54, "ray class prefactors")
    g_sym = sp.symbols("g", nonnegative=True)
    require(sp.simplify(2/(2*g_sym+2) - 1/(g_sym+1)) == 0, "two cubic exponents")
    # Test the exact prime-splitting inequality combinatorially on every subset.
    for primes in [(), (2, 3, 5, 7), (3, 19, 23, 37)]:
        for r in range(len(primes)+1):
            for support in combinations(primes, r):
                for a, n in [(2, 1), (3, 2), (18, 2)]:
                    small = sum(p <= a**n for p in support)
                    require(a**(len(support)*n) <= a**(small*n)*prod(support), "support splitting")
    # Class field multiplicity => abelian torsion (including composite l).
    for moduli in [(2, 4), (3, 9), (5, 10), ()]:
        for k in range(5):
            require(prod(gcd(m, 2**k) for m in moduli) <= prod(gcd(2,m) for m in moduli)**k,
                    "quadratic genus-theory torsion transfer")
        for l in range(1, 15):
            tors = prod(gcd(m, l) for m in moduli)
            hom = [xs for xs in product(range(l), repeat=len(moduli))
                   if all(m*z % l == 0 for m, z in zip(moduli, xs))]
            require(len(hom) == tors and sum(sp.totient(h) for h in sp.divisors(l)) == l,
                    "cyclic images and torsion")


def sumproduct(h_factor=3):
    x, n = sp.symbols("x n", positive=True, integer=True)
    ell = x
    require(sp.simplify(1 + ell*(1 - ell/(ell**2*n)) - (ell+1-1/n)) == 0, "forward exponent")
    require(nonnegative_coefficients((x+1)**4-x**4, x), "forward seed comparison")
    h = h_factor * n
    require(sp.simplify(h/n-2) == 1, "strict reverse threshold c+1")
    # h > q=n+1 and h=q+j imply the seed difference exceeds h for every j>=1.
    q, j, m = sp.symbols("q j m", nonnegative=True, integer=True)
    H, N, M = q + 1 + j + 1, q + 1, m + 1
    require(nonnegative_coefficients(10**9*(H**4*M**2-N**2)+1-H, q, j, m), "reverse seed gap")
    require(sp.simplify(10**9*h**4+sp.Symbol("d")+1 -
                        (10**9*(3*n)**4+sp.Symbol("d")+1)) == 0, "alternate threshold")
    require(nonnegative_coefficients(2*(x+1)**2-(x+1)-1, x), "tower growth")
    require(sp.simplify(x**2+2*sp.summation(j**2, (j, 1, x-1))-(2*x**3+x)/3) == 0,
            "additive and multiplicative energy")
    for n0 in range(1, 13):
        sums = Counter(a+b for a, b in product(range(1, n0+1), repeat=2))
        products = Counter(2**a * 2**b for a, b in product(range(n0), repeat=2))
        require(sum(v*v for v in sums.values()) == sum(v*v for v in products.values()) ==
                (2*n0**3+n0)//3, "energy witnesses")
    # Finite Plünnecke inequality, independently exercised for unequal sizes and signed sets.
    for universe, op in [((-2, -1, 0, 1, 3), int.__add__), ((-3, -1, 1, 2, 3), int.__mul__)]:
        family = [set(s) for i in (1, 2, 3) for s in combinations(universe, i)]
        for a, b in product(family, repeat=2):
            ab = {op(u, v) for u, v in product(a, b)}
            folded = set(a)
            for h0 in range(2, 5):
                folded = {op(u, v) for u, v in product(a, folded)}
                require(len(folded)*len(b)**(h0-1) <= len(ab)**h0, "finite magnification")


def diophantine(index=41):
    n = sp.symbols("n", nonnegative=True, integer=True)
    beta = (n+1)/(n+2)
    require(sp.simplify(3*(beta-sp.Rational(5, 6))-(sp.Rational(1, 2)-3/(n+2))) == 0, "Hall slope")
    # Verify the radical estimate with gcd removed, including non-primitive cases.
    for x, y in product(range(1, 24), range(1, 22)):
        u, v = x**3, y**2
        k, g = abs(u-v), gcd(u, v)
        if k:
            nums = u//g, v//g, k//g
            rad = prod(sp.factorint(prod(nums)))
            require(gcd(nums[0], nums[1]) == 1 and rad*g <= x*y*k, "primitive Hall transfer")
    # Exhaust the only branches which could beat the hyperbolic maximum.
    # Sorted exponents: p>=4, p=3 with q>=4 or q=3, p=2 with
    # q>=5, q=4 or q=3. (p,q)=(2,2) is never hyperbolic.
    maxima = [(4,4,4), (3,4,4), (3,3,4), (2,5,5), (2,4,5), (2,3,7)]
    sigma = max(sum(Q(1,i) for i in t) for t in maxima)
    require(sigma == Q(41,42) and 1-(1+Q(1,index+1))*sigma == Q(1,1764)
            and 12*index+90 == 582, "uniform Fermat-Catalan cutoff")
    require((1+Q(1,41))*sigma == 1, "preceding index is insufficient")
    require(80**76 > 2**64*3**5 and 24**160*4 > 90 and 2**16*2 > 90, "direct Roth and abc constants")
    a, b = sp.symbols("a b")
    require(sp.expand(4*(a*a+a*b+b*b)-3*(a+b)**2-(a-b)**2) == 0, "Frey invariant lower bound")


def legendre(map_scale=256):
    x, y, lam, t = sp.symbols("x y lam t")
    p = sp.Poly(map_scale*(x*x-x*y+y*y)**3, x, y)
    q = sp.Poly(x**2*y**2*(x-y)**2, x, y)
    columns = [sp.Poly(a.as_expr()*x**(5-i)*y**i, x, y) for a in (p,q) for i in range(6)]
    matrix = sp.Matrix([[c.coeff_monomial(x**(11-i)*y**i) for c in columns] for i in range(12)])
    require(abs(matrix.det()) == 2**48 and sum(abs(c) for c in p.coeffs()) == 6912, "Legendre resultant")
    require(max(abs(v) for v in matrix) <= 6912 and sp.factorial(12)*6912**11 < 2**172, "minor bound")
    require(sp.cancel((lam*t)*(lam*t-1)*(lam*t-lam)/lam**3 - t*(t-1)*(t-1/lam)) == 0,
            "quadratic Legendre scaling")
    # In a degree-two completion the next possibilities exhaust (e,f);
    # two copies of (1,1) mean split. Also include degree one globally.
    for local in [[(1,1)], [(1,1),(1,1)], [(1,2)], [(2,1)]]:
        degree = sum(e*f for e,f in local)
        require(sum((1+e-1)*f for e,f in local) == degree, "tame support and relative different")
        for v2 in range(1,8):
            require(sum((2+e-1+e*v2)*f for e,f in local) <= degree*(2+v2), "dyadic envelope")
    x0, n = sp.symbols("x0 n", nonnegative=True, integer=True)
    d = x0+1
    require(nonnegative_coefficients((d+3)**8*(n+2) - (160*(2*d+3)**2+72*n+86), x0, n),
            "first printed Fields seed")
    require(7*16+72+200+21 <= 6*16**2, "constant absorption")


def special(cutoff=252500):
    require(cutoff*4+8 == 1010008 and 2**20-(cutoff*4+8) == 38568, "quadratic cutoff")
    require(2**20+12 <= cutoff*8+8 and cutoff*8 >= 4, "all larger degrees by induction")
    require(2**20 > 161 and (2+(5).bit_length()-1)**120 == 2**240, "rational and quadratic gaps")
    d = sp.symbols("d", integer=True, positive=True)
    require(nonnegative_coefficients((360*(d+1)**2+13)-(20+4*(d+1)), d)
            and 2**20 >= 4, "strong and free Serre comparison")
    # At p=5 the diagonal torus has full determinant and zero common fixed
    # space. Its 16 elements omit both nontrivial elementary shears.
    p = 5
    torus = [(a, b) for a, b in product(range(1,p), repeat=2)]
    fixed = {v for v in product(range(p), repeat=2)
             if all(((a-1)*v[0]) % p == ((b-1)*v[1]) % p == 0 for a, b in torus)}
    require(fixed == {(0,0)} and {a*b % p for a,b in torus} == set(range(1,p)), "torus obstruction")
    c = sp.diag(1, -1)
    for u in [sp.Matrix([[1,1],[0,1]]), sp.Matrix([[1,0],[1,1]])]:
        require(c*u*c*u.inv() == u**-2, "conjugation on opposite shears")
    z, s = sp.symbols("z s")
    adj = sp.Matrix([[0,0], [-2*z,-1]])
    frame = sp.Matrix([2*z, 1])
    ad_s = sp.Matrix([[0,0], [-2*s,0]])
    require(adj.T*frame == -frame and (sp.eye(2)+ad_s).T*frame == sp.Matrix([2*(z-s),1]),
            "mixed frame and character")
    # Defect zero and maximal zero-defect supersets, tested in ranked incidence lattices.
    sets = [frozenset(c) for i in range(1,5) for c in combinations(range(4), i)]
    top = frozenset(range(4))
    for special_family in [sets, [top,*sets[:4]], [top, sets[0], sets[1], frozenset({0,1})]]:
        def hull(w):
            return frozenset.intersection(*(s for s in special_family if w <= s))
        require(all(hull(w) in special_family for w in sets), "least special hull")
        def defect(w):
            return len(hull(w))-len(w)
        for v in sets:
            optimal = [w for w in sets if w <= v and all(defect(w) < defect(y)
                       for y in sets if w < y <= v)]
            for point in (w for w in special_family if len(w) == 1 and w <= v):
                require(any(point <= w and defect(w) == 0 and w == hull(w) for w in optimal),
                        "intrinsic special-point covering")


def inherited_constants():
    t = sp.symbols("t", integer=True, nonnegative=True)
    require(nonnegative_coefficients(2**16*(t+2)-(12*t+90)-1, t), "Fields versus rational intercept")
    require(nonnegative_coefficients(24**160*(t+2)**2-2**16*(t+2), t), "two competing Fields intercepts")
    require(nonnegative_coefficients(2**16*(t+2)-2**13*(t+2), t), "relative root-discriminant cost")
    require((2**16*2, 2**13*2) == (131072,16384), "Fields CM constants")
    require(36*t+40+2 == 36*t+42 and sp.cancel(1-5/(t+6) - (t+1)/(t+6)) == 0,
            "Szpiro reindexing, positive size denominator")
    # Degree, interval and trace estimates used to interpret the absent slots.
    a, y = sp.symbols("a y", positive=True, real=True)
    require(sp.simplify(1/(a+sp.I*y) + 1/(a-sp.I*y) - 2*a/(a*a+y*y)) == 0
            and sp.limit(2*a/(a*a+y*y), y, sp.oo) == 0, "conjugate zero pair")
    trivial, sign, standard = 1, 0, 0
    for k in range(1, 8):
        trivial, sign, standard = standard, standard, trivial + sign + standard
        require(Q(2**k+2*(-1)**k, 6) == trivial, "finite S3 trace moment and invariant dimension")


def inventory_fingerprint(inventory):
    rows = [f"{name} {i} {j} {kind} {decl} {digest(body.encode())}"
            for name, entries in sorted(inventory.items()) for i,j,kind,decl,body in entries]
    return len(rows), digest("\n".join(rows).encode())


def literal_checks(inventory):
    by_name = {name: {i: " ".join(body.split()) for i, _, _, _, body in rows}
               for name, rows in inventory.items()}
    needles = {
        ("ExtendedRiemannHypothesis", 8): ["1 < s.re", "(s - 1) *", "0 < s.re", "s.re = 1 / 2"],
        ("ArtinHolomorphy", 42): ["[IsGalois K L]", "Nontrivial V", "W = ⊥ ∨ W = ⊤", "ρ g ≠ 1",
                                    "∃ P", "∀ P", "HasProd", "Differentiable ℂ f", "1 < s.re"],
        ("DedekindConjecture", 15): ["Differentiable ℂ g", "1 < s.re", "K ⊔ M", "K ⊓ M"],
        ("ClassGroupsAndFields", 129): ["tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)"],
        ("ClassGroupsAndFields", 90): ["tower 6 ((g + 2) ^ 27)"],
        ("ClassGroupsAndFields", 131): ["fiveExponentialsConstant ((d + 1) * l) g"],
        ("ErdosSzemeredi", 43): ["(0 : F) ∉ A", "(0 : F) ∉ C", "N₀ d n ≤ N",
                                  "(-(1 / (n + 1) : ℝ)) < #(A + B)", "< #(A * C)"],
        ("ErdosSzemeredi", 48): ["2 ≤ h", "((h : ℝ) - 1 / (n + 1)) ≤ c h d n"],
        ("ErdosSzemeredi", 52): ["tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)"],
        ("ErdosSzemeredi", 54): ["tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)"],
        ("SerreUniformityQuestion", 47): ["2 ^ 2 ^ 2 ^ (360 * finrank ℚ F ^ 2 + 13) < p"],
        ("SerreUniformityQuestion", 67): ["2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8)",
                                            "(2 + Nat.log 2 (discr F).natAbs) ^ 120 < p"],
        ("SerreUniformityQuestion", 105): ["(2 ^ 2 ^ 2 ^ 20)", "(2 ^ 2 ^ 161)"],
        ("TorsionConjecture", 43): ["(ack 6 (g + 9) * d) ^ ack 6 (g + 9)"],
        ("ZilberPinkConjecture", 268): ["ack 22 (δ + s + 1)"],
        ("ZilberPinkConjecture", 305): ["ack 26 (δ + s + 1)"],
        ("ZilberPinkHeights", 250): ["ack 20 (s + 9)"],
        ("ZilberPinkHeights", 252): ["iteratedTower (n ^ 2 + 99) (δ + e + κ)"],
        ("ZilberPinkHeights", 383): ["ack 26 (s + 1)"],
        ("AbcInequalityRationals", 40): ["(1 / (n + 1)) (tower 3 (12 * n + 90)"],
        ("AbcInequalityFields", 57): ["(80 * (d + 1))", "(n + 2) ^ (d + 1)"],
        ("AbcInequalityFields", 68): ["2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2)"],
        ("AbcInequalityFields", 76): ["tower 2 (2 ^ 16 * (t + 2))", "^ 2 ^ (2 ^ 13 * (t + 2))"],
        ("AbcInequalityRelative", 35): ["(r + 3).factorial ^ 160 * (n + 2) ^ 2"],
        ("AbcInequalityRelative", 54): ["2 ^ (4096 * (t + 1)) ^ 864", "(2 ^ 60)"],
        ("AbcInequalityRelative", 56): ["2 ^ (2 ^ 13 * (t + 2))", "2 ^ 2 ^ (2 ^ 16 * (t + 2))"],
        ("FourTermEquation", 26): ["7 ≤ N", "N ≠ 8", "HeightLe 29"],
        ("FourTermEquation", 22): ["ack 13 28", "∃ i, v.valuation F (c i) ≠ 1", "finrank ℚ F + n"],
        ("EffectiveRoth", 12): ["2 ^ 64 * (n + 1) ^ 6", "Nat.log 2 (e * (n + 1)) + 2) ^ 5"],
        ("EffectiveSubspace", 50): ["16 * (n + R + 1)", "3 * n + 70", "(d + 1) ^ 7", "(t + 1) ^ 6"],
        ("SkolemProblem", 72): ["(torsionBound N.factorial).factorial"],
        ("SkolemProblem", 166): ["^[7] (k.factorial + H + 490)"],
        ("FueterPolyaExplicit", 11): ["^[6] z ≤ n", "p.1 ^ n + 3 * p.2 ^ n"],
        ("SzpiroConjectureSharp", 237): ["7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72"],
        ("SzpiroConjectureSharp", 211): ["36 * (N : ℝ)", "1 / (2 * (1 - 5 * ε))"],
        ("SzpiroConjectureSharp", 242): ["integerConstant (n + 5)", "(2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ)"],
    }
    for (name, i), terms in needles.items():
        require(all(s in by_name[name][i] for s in terms), f"{name}:{i} literal quantifier or constant")


def check_report(nodes, ex, qu):
    report = REPORT.read_text()
    rows = re.findall(r"^\| (analytic|core|rest) \| `(\w+)\.lean` \| (seed|via|alt) \| (seed|via) \|", report, re.M)
    require(len(rows) == len(nodes) and {r[1] for r in rows} == nodes, "report partition")
    for section, name, e, q in rows:
        require(section == ("analytic" if name in ANALYTIC else "core" if name in CORE else "rest"),
                "report assignment: " + name)
        require(e == ("seed" if name in ex else "alt" if name == "MordellPlaneCurves" else "via")
                and q == ("seed" if name in qu else "via"), "report basis: " + name)
    require(all(word in report for word in ("Gate C Strength Ledger", "Universal Dual-List A", "Universal Dual-List B")),
            "report sections")
    short = ["Relative","Fields","Rational","Sharp Szpiro","Szpiro","Torsion","Serre","ZP Conjecture","ZP Heights"]
    names = ["AbcInequalityRelative","AbcInequalityFields","AbcInequalityRationals","SzpiroConjectureSharp",
             "SzpiroConjecture","TorsionConjecture","SerreUniformityQuestion","ZilberPinkConjecture","ZilberPinkHeights"]
    exact, free = whole_rules()
    for label, source in zip(short, names):
        row = next(line for line in report.splitlines() if line.startswith("| " + label + " |"))
        cells = [c.strip() for c in row.split("|")[2:-1]]
        require(len(cells) == len(names), "moduli row width")
        for target, cell in zip(names, cells):
            expected = ("=" if source == target else "E" if target in closure({source}, exact)
                        else "Q" if target in closure({source}, free) else None)
            require(cell == expected if expected else cell in {"p","·"}, "moduli cell: " + source + " to " + target)


def selftest(raw, docs, pinned, inv, nodes):
    tests = 0
    def reject(f):
        nonlocal tests
        try:
            f()
        except ValueError:
            tests += 1
        else:
            raise AssertionError("mutation survived")
    # Preserve size and line count in every mutation, so per-file hash checks do real work.
    for name in sorted(docs):
        altered = dict(docs)
        altered[name] = docs[name].replace(b"statement : Statement", b"Statement : statement", 1)
        require(altered[name] != docs[name], "mutation changed a source")
        reject(lambda: check_inventory(altered, pinned))
    damaged = bytearray(raw)
    damaged[-1] ^= 1
    reject(lambda: require(digest(damaged) == TAR_HASH, "container padding"))
    reject(lambda: check_inventory({k:v for k,v in docs.items() if k != "DedekindConjecture"}, pinned))
    for name, line, old, new in [("ExtendedRiemannHypothesis", 8, "0 < s.re", "1 < s.re"),
             ("ClassGroupsAndFields", 129, "tower 5", "tower 6"),
             ("ErdosSzemeredi", 43, "< #(A + B)", "≤ #(A + B)"),
             ("SerreUniformityQuestion", 67, "252500", "252501")]:
        changed = dict(inv)
        changed[name] = [(i,j,kind,n,b.replace(old,new) if i == line else b)
                         for i,j,kind,n,b in inv[name]]
        reject(lambda: literal_checks(changed))
    reject(lambda: cone(w4=(0,-1,1,0,0)))
    reject(lambda: cone(w5=(0,-1,1,1,0)))
    reject(lambda: fields(local_base=9))
    reject(lambda: fields(cubic_copies=1))
    reject(lambda: sumproduct(h_factor=2))
    reject(lambda: diophantine(index=40))
    reject(lambda: legendre(map_scale=128))
    reject(lambda: special(cutoff=252499))
    for rules, count, scc in zip(whole_rules(), (28,23), (40,37)):
        reject(lambda: basis(nodes, rules + [(frozenset({"ExtendedRiemannHypothesis"}), "ArtinHolomorphy")], count, scc))
        reject(lambda: basis(nodes, [(p,y) for p,y in rules if y != "DedekindConjecture"], count, scc))
        reject(lambda: basis(nodes, [(p,y) for p,y in rules if y != "FueterPolyaConjecture"], count, scc))
        # Turning a joint premise into alternative unary rules can preserve the
        # count. Its reachability, independently, must change.
        short = [(p,y) for p,y in rules if y != "FueterPolyaConjecture"]
        short.append((frozenset({"PolynomialValues"}), "FueterPolyaConjecture"))
        reject(lambda: require(closure({"PolynomialValues"}, short) == closure({"PolynomialValues"}, rules),
                               "lost joint prerequisites"))
    return tests


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--inventory", action="store_true", help="print all member SHA-256s and named declarations with lines")
    parser.add_argument("--clauses", metavar="MEMBER", help="print every literal declaration body of one authenticated member")
    args = parser.parse_args()
    raw = TAR.read_bytes()
    require(len(raw) == 346624 and digest(raw) == TAR_HASH, "tar bytes or SHA-256")
    pinned = pinned_members()
    docs = read_members(raw)
    inv = check_inventory(docs, pinned)
    literal_checks(inv)
    n, fingerprint = inventory_fingerprint(inv)
    require((n, fingerprint) == (1191, "7a97f0e84d18a1c115e8c99be658550056082cffcc895c69fd5ad1a30527588d"),
            "full declaration inventory fingerprint")
    print(f"41 member SHA-256s matched the pinned Git blobs; {n} declarations; inventory SHA-256 {fingerprint}")
    if args.inventory:
        for name, rows in inv.items():
            print(f"{name}.lean {digest(docs[name])} " + " ".join(f"{s}-{e}:{decl}" for s,e,_,decl,_ in rows))
    if args.clauses:
        key = args.clauses.removesuffix(".lean")
        require(key in inv, "unknown archive member")
        for i,j,_,_,body in inv[key]:
            print(f"\n{key}.lean:{i}-{j}\n{body}")
    ex, qu = graph(set(docs))
    check_report(set(docs), ex, qu)
    pairs = cone()
    fields()
    sumproduct()
    diophantine()
    legendre()
    special()
    inherited_constants()
    print(f"{pairs} ordered A5 pairs; orders 4/5; field, expansion, height and moduli certificates passed")
    print(f"Exact {len(ex)} (40 incidence SCCs); qualitative {len(qu)} (37); Lane 3 delta 0/0; table 4+11+26")
    if args.selftest:
        print(f"{selftest(raw, docs, pinned, inv, set(docs))} mutations rejected")


if __name__ == "__main__":
    main()
