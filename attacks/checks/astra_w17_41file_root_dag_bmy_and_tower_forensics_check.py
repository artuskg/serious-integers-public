"""Reproduce the Wave 17 archive census, Horn closure and exact algebra over QQ.

Run with uv run --offline --with sympy python3 -B. All outputs go to stdout.
--census prints the report tables. --bounds prints bound declarations and their named dependencies.
--index prints every named declaration and its namespace, plus anonymous instances.
--member NAME prints the exact source of one member on the verified archive.
"""
import argparse
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
from io import BytesIO
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import re
import tarfile
from time import perf_counter

import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / "attacks/wave-15r/statements_only.tar"
DIGEST = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"

# Each list names the actual displays that supply the formula, including transitive
# constant constructors when the endpoint takes a function argument. Duplicate
# names in different namespaces are all selected. The table cites their lines.
BUDGETS = {
    "AbcInequalityFields": ("SharpInequalityAllDegrees SharpInequalityFixedDegree InequalityFixedDegree",
        "Log-height intercepts T3(((d+3)!)^(80(d+1))(n+2)^(d+1)), T2(((d+3)!)^160(n+2)^2). All-degree coefficient T2(2^16(t+2)), log-degree exponent T1(2^13(t+2))."),
    "AbcInequalityRationals": ("AbcInequality", "Multiplicative constant T3(12n+90) at slope 1+1/(n+1)."),
    "AbcInequalityRelative": ("AbcRelativeFixedDegree SlopeTwoExplicit SlopeOneExplicit",
        "For u=((r+3)!)^160(n+2)^2 use (T2(u),T1(u)). Slope two uses 2^((4096(t+1))^864), exponent 2^60. Slope one uses (T1(v),T2(w),T1(v)), v=2^13(t+2), w=2^16(t+2)."),
    "ArtinHolomorphy": ("ArtinConjecture", "Entire continuation of each nontrivial irreducible Artin product, with local factor existence. No numerical cutoff."),
    "BogomolovMiyaokaYau": ("rho tau nodeSum BoundsWith ComputableBounds",
        "Computable A(g,d,n), unspecified growth. Four linear inequalities with slopes 2g−2+ε and 4g+2+ε and local ν,τ weights."),
    "BombieriLangConjecture": ("BombieriLangWith BombieriLangBound LangVojtaFiniteness",
        "Exceptional-equation budget A17(g+5), plus qualitative non-density and finiteness clauses."),
    "BombieriLangHeights": ("Level General Special Hyperbolic WithForms ExplicitlyComputed",
        "Forms A17(g+5), level/general A19(g+5), special A21(g+5), hyperbolic projective A21(g+6), logarithmic A21(g+5), plus partial-recursive search."),
    "BombieriLangHypersurface": ("WithForms FromEquations SizedDataExist",
        "One hypersurface A17(g+5), both equation clauses A19(g+6), plus existence of sized data."),
    "ClassGroupsAndFields": ("towerConst fiveExponentialsConstant CountsFiveExponentials",
        "Five counts at T6((g+2)^27). Refined C(d,g)=T5(2^(7(d+4)^4)(g+1)^6), torsion C((d+1)l,g)."),
    "DedekindConjecture": ("Quotient Compositum", "Two entire functions on the indicated field diagrams. No height bound."),
    "EffectiveFaltings": ("OffCosetsWith StatementWith", "Computable a(b) ≤ A17(b+5), both coefficients a(g), a(g+d), plus addition laws."),
    "EffectiveFaltingsCosets": ("jump baseBound vojtaBound vojtaConst ExplicitWith AckermannBounds CutOutInWeight",
        "V=J^[7](baseBound …). J^[j]V(b)≤A(12+j,b+5), off-cosets j=5, coset counts j=4, lists j=6. Rows 17/18, cut-out weight (g+2)^(2(g+2)^2)."),
    "EffectiveMordell": ("Plane PlaneGenus", "u=15δd, bound u^(2·10^9 d)(1+H+log disc)+u^(4·10^16 d), plus genus equivalence. Polynomial in δ at fixed d."),
    "EffectiveMordellSharp": ("Superelliptic SmoothPlane fieldTerm Mordell Siegel",
        "u=15(m+1)d or 15Nd, exponents 2·10^8 d and 4·10^15 d. All degrees δ^(2^420) times height plus field/S term, log-degree exponent 2^55."),
    "EffectiveRidout": ("RidoutBound ridoutExplicit", "2^(((d+t+2)^((2d+4)^(24(t+1)^2+2))+2)^16000). Height three in varying inputs, multiplies the lower bound on log y."),
    "EffectiveRoth": ("rothExplicitThreshold", "2^(2^64(n+1)^6(⌊log2(e(n+1))⌋+2)^5) on log y. Height one."),
    "EffectiveShafarevich": ("conductorSize SmallModel Statement", "Degree 8g−8, coefficient-height sum ≤ A28(g+d+5)·conductorSize."),
    "EffectiveSubspace": ("singleBound exists_hyperplane_of_singleBound",
        "S(r,R,d,t)=2^((16(r+R+1))^(3r+70)(d+1)^7(t+1)^6(⌊log2((d+1)(t+1))⌋+1)^7). Normal height ≤4^r(r+1)^2(1+listHeight)."),
    "ErdosSzemeredi": ("SumProductWith ManyFoldWith ThreeSets ManyTerms",
        "Three sets T9(10^9(n+1)^2+d) threshold on N. h-fold T9(10^9 h^4(n+1)^2+d+1) multiplicative loss."),
    "ExtendedRiemannHypothesis": ("Statement", "Zeros of the entire extension of (s−1)ζ_F(s) with Re s>0 have Re s=1/2. No height parameter."),
    "FourTermEquation": ("HeightLe OffLines", "Linear in N·logHeight x, A13(28) on the bad coefficient support, A13(d+29) on 1+log disc. N=7 or N≥9."),
    "FueterPolyaConjecture": ("constantSizeC comparisonConstantDiagonal auxiliaryConstant constantZero blockSize kappa41 subspaceConstant sumOfTwoBounds termsConst RationalStatement",
        "Odd n>24+2[U(2,1,0)+U(3,1,0)], U=subspaceConstant assembled from κ1…κ41. Four other qualitative clauses. No literal call to tower 9."),
    "FueterPolyaExplicit": ("InjectiveFrom Statement", "Odd n≥T6(421), inclusive. One injectivity assertion on ordered rational pairs."),
    "HeightConjecture": ("ForAllVarieties StableHeightWith SlopeSharp Statement",
        "Slope g/2+1/(n+1) on normalized bad support and log discriminant, intercept A28(g+n+d+5), sharpness at g/2."),
    "LangSilvermanConjecture": ("ForAllData HeightGap OverGround",
        "B=(2d)^A32(g), regulator and cardinality estimates including B(floor(sqrt(BT))+1)^r. Polynomial in d at fixed g."),
    "MordellPlaneCurves": ("mordell_height_max_le", "u=15δd, bound u^(2·10^9 d)(1+η+log disc)+u^(4·10^16 d), on max of the two heights."),
    "PolynomialValues": ("LandauFew FewIfBelow SectorPacking DegreeTwo",
        "∃C_f, count ≤ C_f N/√log N for bounded-below values. Sector degree exactly 2, finite-slope packing forces rational slope. No explicit C_f."),
    "SerreUniformityQuestion": ("StrongUniformity SerreUniformity LargeImageAbove Statement",
        "T3(20)d^4, T3(360d²+13), T2(252500·2^d+8)(2+⌊log2 abs(disc)⌋)^120, rational cutoff T2(161)."),
    "ShafarevichVarieties": ("cond Szpiro Count General",
        "Computable G, κ=(2[K:Q])^G(N+d) (n+d for hypersurfaces). Heights ≤κ·cond, counts ≤exp(κ·cond), general varieties also extension degree and relation degree ≤κ."),
    "SharpMordellConjecture": ("nestedBound PointHeightDiagonal PairHeightDiagonal DivisorForms HeightAckermannBounds CanonicalAckermannBounds DivisorAckermannBounds ExplicitConstantsForm ExplicitInequalities AckermannBounds",
        "J-iterates of b↦A(4b+21,b+5), including 22,23,24. Genus-zero row 16, positive genus row 19, indicated +4s form/pole shifts, global row 19."),
    "SkolemPositivity": ("torsionBound skolemPeriod SignThresholdEffective ClassDichotomyEffective PositivityOrderFive",
        "P=((2k!)^(k!+1))!, computable sign and dichotomy thresholds, no displayed growth for them. Order ≤5 plus stable/oscillating, simple and tame classes."),
    "SkolemProblem": ("torsionBound skolemPeriod skolemExplicit signsExplicit",
        "First zero / eventual period cutoff B as in §5. T6(2N+N!+440) inside T, plus factorial and M factors. Simple-sign cutoff T7(k!+H+490)."),
    "SzpiroConjecture": ("integerConstant sharpConstant szpiroIndex szpiroFieldSharpConst sizeRoot OverRationals",
        "Field intercept 7·T_(100(d+1))(d+36m+40)+72. Rational sizeRoot uses T3(12(n+5)+90), ε=1/(n+6), twelfth power."),
    "SzpiroConjectureSharp": ("integerConstant sizeRoot OverField OverRationals",
        "Field intercept 7·T2(((d+3)!)^160(36m+42)^2)+72. Same rational B, plus h_F≤log B and Tamagawa ≤(2k)^(2^k)B^(12/k)."),
    "TorsionConjecture": ("bound TorsionCM Torsion", "Both torsion counts ≤(A6(g+9)d)^A6(g+9). CM field assertions are qualitative."),
    "UniformBombieriLang": ("Uniformly Uniform Lang Count", "A23(σ+1) controls equation degree, covers and point counts with their respective hypotheses."),
    "UniformMordellCount": ("jump degreeBound UniformPoints", "Apply J sixteen times to b↦A(4b+21,b+5), then evaluate at g+d for the rational-point count."),
    "UniformMordellCountSharp": ("strongBound UniformModel Count Model", "Count ≤A11(g+d+5). Model threshold and degree A18(g+5), height A18(g+d+5)(1+log disc)."),
    "VojtaConjecture": ("fiveExponentials threeFold weilTerm VojtaExplicitWith VojtaBothDegrees",
        "G(b)=T5(10^16(b+1)^5), T(b,j)=T3((j+2)^(2^(2·10^15(b+1)^5))). Height five jointly, height three for the second function at fixed b. Bounded-degree and all-degree errors appear in §2."),
    "ZilberPinkConjecture": ("EffectiveBound", "Pure A22(δ+s+1), mixed A26(δ+s+1) on optimal counts and cutouts, plus qualitative foundations."),
    "ZilberPinkHeights": ("iteratedTower ackermannBound towerBound ModelHeights AnyModelBounds Heights",
        "Pure a(s)=A20(s+9), the twelfth iterate of a at b+s, T_(n²+99)(δ+e+κ) with iterated a inputs. Mixed A26(s+1), A26(ω+s+1), A26(b+s+1)."),
}

# First ten rules and the two joint premises are accounted for in the report.
# R8 and R9 have classical geometric proofs whose auxiliary premises matter.
RULES = (
    (("AbcInequalityRelative",), "AbcInequalityFields"),
    (("EffectiveMordell",), "MordellPlaneCurves"),
    (("SzpiroConjectureSharp",), "SzpiroConjecture"),
    (("EffectiveFaltingsCosets",), "EffectiveFaltings"),
    (("UniformMordellCountSharp",), "UniformMordellCount"),
    (("ArtinHolomorphy",), "DedekindConjecture"),
    (("EffectiveSubspace",), "EffectiveRidout"),
    (("MordellPlaneCurves",), "EffectiveMordell"),
    (("UniformBombieriLang",), "UniformMordellCount"),
    (("EffectiveSubspace",), "FueterPolyaExplicit"),
    (("BombieriLangHeights", "BombieriLangConjecture"), "BombieriLangHypersurface"),
    (("AbcInequalityFields", "AbcInequalityRationals"), "SzpiroConjectureSharp"),
)

DECL = re.compile(r"^(?:noncomputable )?(def|abbrev|structure|inductive|theorem|instance)\b(.*)$")
SOURCE_CENSUS = "127480249f8a8ad9e31ffa9aa49cb84cb6e32ea5189c25a6635340c5024862cf"
BOUND_CENSUS = "140419efcc716e9fdd274831f6b99b76e516c8b4499a006b7dc6cb4bd6adc0eb"


class CheckError(ValueError):
    pass


def require(test, message):
    if not test:
        raise CheckError(message)


def hash_text(s):
    return sha256(s.encode()).hexdigest()


def open_archive(raw):
    require(sha256(raw).hexdigest() == DIGEST, "archive digest")
    require(len(raw) == 346624, "archive size")
    docs = {}
    with tarfile.open(fileobj=BytesIO(raw), mode="r:") as tar:
        for member in tar:
            if member.isdir() and member.name == "statements_only":
                continue
            match = re.fullmatch(r"statements_only/([A-Za-z]+)\.lean", member.name)
            require(match and member.isfile(), "unexpected member")
            name = match[1]
            require(name not in docs, "duplicate member")
            docs[name] = tar.extractfile(member).read().decode("utf-8")
    require(docs.keys() == BUDGETS.keys() and len(docs) == 41, "member set")
    return dict(sorted(docs.items()))


@dataclass(frozen=True)
class Decl:
    scope: str
    name: str
    kind: str
    start: int
    stop: int
    source: str

    @property
    def normalized(self):
        return " ".join(self.source.split())


def declarations(text):
    """Layout scanner for this pinned vocabulary, disambiguating reopened namespaces."""
    lines = text.splitlines()
    scope = []
    ds = []
    for idx, line in enumerate(lines):
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        elif re.fullmatch(r"(?:noncomputable |@\[expose\] public )?section(?: \w+)?", line):
            scope.append("")
        elif re.fullmatch(r"end(?: [\w.]+)?", line):
            require(scope, f"unbalanced end at {idx+1}")
            scope.pop()
        match = DECL.match(line)
        if not match:
            continue
        kind, rest = match.groups()
        name = "(instance)" if kind == "instance" else re.match(r"\s+([^\s:({]+)", rest)[1]
        stop = idx + 1
        while stop < len(lines) and (not lines[stop] or lines[stop][0].isspace()):
            stop += 1
        while stop > idx + 1 and not lines[stop - 1].strip():
            stop -= 1
        ds.append(Decl(".".join(x for x in scope if x), name, kind,
                       idx + 1, stop, "\n".join(lines[idx:stop])))
    # Artin opens a public section at module scope which may extend to EOF.
    require(not any(scope), "unclosed namespace")
    return ds


def budget_decls(name, ds):
    keys = set(BUDGETS[name][0].split())
    selected = [d for d in ds if d.name in keys]
    require({d.name for d in selected} == keys, f"{name} bound selectors")
    return selected


def bound_dependencies(name, ds):
    """Include named references under every matching namespace in this member."""
    by_name = defaultdict(list)
    for d in ds:
        if d.kind not in {"instance", "theorem"}:
            by_name[d.name.rsplit(".", 1)[-1]].append(d)
    pending = budget_decls(name, ds) + by_name["Statement"]
    reached = set(pending)
    while pending:
        d = pending.pop()
        for token in re.findall(r"[\w']+", d.source):
            for dependency in by_name.get(token, ()):
                if dependency not in reached:
                    reached.add(dependency)
                    pending.append(dependency)
    return [d for d in ds if d in reached]


def check_imports(docs):
    total = 0
    for name, source in docs.items():
        imports = re.findall(r"^(?:public )?import\s+(.+)$", source, re.M)
        require(imports and all(re.fullmatch(r"Mathlib(?:\.[A-Za-z0-9_]+)*", s)
                                for s in imports), f"Mathlib imports {name}")
        total += len(imports)
    require(total == 50, "import count")


def census_signatures(index):
    source, bounds = [], []
    for name, ds in index.items():
        require([d.name for d in ds if d.kind == "theorem"] == ["statement"], f"{name} endpoints")
        require(ds[-1].normalized == "theorem statement : Statement := sorry", f"{name} proof body")
        for records, group in ((source, ds), (bounds, budget_decls(name, ds))):
            for d in group:
                records.append(f"{d.scope}.{d.name}@{d.start}-{d.stop} {d.normalized}")
    return hash_text("\n".join(source)), hash_text("\n".join(bounds))


def shared(index):
    """Equal declaration text including binders. Outer contexts are audited separately."""
    refs = defaultdict(list)
    for name, ds in index.items():
        for d in ds:
            if d.kind not in {"theorem", "instance"} and d.name != "Statement":
                refs[d.normalized].append((name, d))
    families = defaultdict(list)
    for occurrences in refs.values():
        files = tuple(sorted({name for name, _ in occurrences}))
        if len(files) > 1:
            families[files].append(occurrences)
    return sorted(families.items())


def table(index, docs):
    fams = shared(index)
    yield "| Member, lines | Named definitions with source line | Quantitative statement and bound carriers | Shared groups |"
    yield "|---|---|---|---|"
    for name, ds in index.items():
        names = " ".join(f"{d.name}@{d.start}" for d in ds if d.kind not in {"theorem", "instance"})
        refs = ", ".join(str(d.start) for d in budget_decls(name, ds))
        tags = ", ".join(f"G{k}" for k, (files, _) in enumerate(fams, 1) if name in files)
        yield f"| {name} ({len(docs[name].splitlines())}) | `{names}` | {BUDGETS[name][1]} Lines {refs}. | {tags or '—'} |"
    yield ""
    yield "| Group | Members | Matching declaration texts |"
    yield "|---|---|---|"
    for k, (files, groups) in enumerate(fams, 1):
        names = ", ".join(sorted(f"{g[0][1].name}@{min(d.start for n,d in g if n==files[0])}" for g in groups))
        yield f"| G{k} | {', '.join(files)} | {names} |"


def closure(start, rules):
    known = set(start)
    while True:
        new = {out for inputs, out in rules if known.issuperset(inputs)} - known
        if not new:
            return known
        known.update(new)


def graph(nodes, rules):
    unary = [(inputs, out) for inputs, out in rules if len(inputs) == 1]
    reach = {v: closure({v}, unary) for v in nodes}
    scc = {frozenset(w for w in reach[v] if v in reach[w]) for v in nodes}
    forced = {c for c in scc if closure(nodes - c, rules).isdisjoint(c)}
    basis = {min(c) for c in forced}
    require(closure(basis, rules) == nodes, "basis closure")
    require(all(closure(basis - {v}, rules) != nodes for v in basis), "basis deletion")
    return scc, basis


def one(index, file, name):
    matches = [d for d in index[file] if d.name == name]
    require(len(matches) == 1, f"ambiguous {file}.{name}")
    return matches[0]


def literal_checks(index):
    bmy, sharp = "BogomolovMiyaokaYau", "SharpMordellConjecture"
    core = "SmoothCurve.formsOn SmoothCurve.constants SmoothCurve.localRing SmoothCurve field forms genus".split()
    for key in core:
        original = one(index, bmy, key).normalized
        peers = {n for n,ds in index.items() if any(d.normalized == original for d in ds)}
        require(peers == {bmy, sharp, "EffectiveMordell", "EffectiveShafarevich",
                          "UniformMordellCount", "UniformMordellCountSharp"}, f"curve peers {key}")
    for key in "power pluriformsOn HasValue pluriforms mass IsBaseChange jacobianWith IsDualising IsNodal".split():
        require(one(index, bmy, key).normalized == one(index, sharp, key).normalized, f"curve pair {key}")
    for key in ("TopFormModel", "archSqNorm", "formIn", "RegularOn", "SmoothModel", "DegreeBelow"):
        require(one(index, "HeightConjecture", key).normalized ==
                one(index, "LangSilvermanConjecture", key).normalized, f"top forms {key}")
    sentinels = (
        (bmy, "IsThick", "IsNode f y (π ^ m)"),
        (bmy, "nodeSum", "q.1.2 * Real.log"),
        (bmy, "tau", "(1 / q.1.2 : ℝ)"),
        (bmy, "ComputableBounds", "2 ≤ g → 1 / (n + 1) ≤ ε"),
        (bmy, "BoundsWith", "(1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l"),
        (bmy, "BoundsWith", "δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), N l) + A"),
        (bmy, "BoundsWith", "((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A"),
        ("VojtaConjecture", "truncatedCount", "min (l F P w) w.logNorm"),
        ("FourTermEquation", "OffLines", "7 ≤ N → N ≠ 8 →"),
        ("FourTermEquation", "OffLines", "i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0"),
        ("ErdosSzemeredi", "ThreeSets", "tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)"),
        ("ErdosSzemeredi", "ManyTerms", "tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)"),
        ("EffectiveSubspace", "singleBound", "(Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7"),
        ("EffectiveRidout", "ridoutExplicit", "2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000"),
        ("SkolemProblem", "skolemExplicit", "2 ^ 2 ^ AbcStatement.tower 4 (N + N + F + 440)"),
        ("SkolemProblem", "signsExplicit", "(fun x : ℕ => 2 ^ x)^[7]"),
        ("VojtaConjecture", "threeFold", "tower 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))"),
        ("AbcInequalityRelative", "AbcRelativeFixedDegree", "2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)"),
    )
    for name, decl, clause in sentinels:
        require(clause in one(index, name, decl).normalized, f"literal {name}.{decl}")
    for file in ("EffectiveSubspace", "VojtaConjecture", bmy):
        require(len(closure({file}, RULES)) == (3 if file == "EffectiveSubspace" else 1), "single-source reach")


def node_calculation(power=2):
    x, y, w, lam, s, u, v, t = sp.symbols("x y w L s u v t")
    up, vp = 2*x-lam+2*w, 2*x-lam-2*w
    require(sp.expand(up*vp-lam**power+4*(w**2-x*(x-lam))) == 0, "node smoothing power")
    invx, invw = (u+v+2*lam)/4, (u-v)/4
    require((sp.expand(up.subs({x: invx, w: invw})),
             sp.expand(vp.subs({x: invx, w: invw}))) == (u, v), "inverse chart")
    for unit in (x-1, (x-1)*(x-2)*(x-3)):
        require(int(unit.subs(x, 0)) % 5 in (1, 4), "split etale unit")
        require(sp.expand((y**2-x*(x-lam)*unit).subs(y, s*w)
                          - s**2*(w**2-x*(x-lam))-x*(x-lam)*(s**2-unit)) == 0, "etale cover")
    cubic = x*(x-1)*(x-lam)
    delta = 16*sp.discriminant(cubic, x)
    c4 = (4*(1+lam))**2 - 48*lam
    require(sp.factor(delta-16*lam**2*(1-lam)**2) == 0 and
            sp.expand(c4-16*(1-lam+lam**2)) == 0, "elliptic invariants")
    # A relative Jacobian has these values irrespective of the smoothing exponent.
    f = u*v-lam**power
    deriv = lambda a: sp.expand(sp.diff(a, u)*sp.diff(f, v) - sp.diff(a, v)*sp.diff(f, u))
    require((deriv(u), deriv(v), deriv(f)) == (u, -v, 0), "dualising generator")
    ideal = sp.groebner([f, deriv(u), deriv(v)], u, v, lam)
    require([p.as_expr() for p in ideal.polys] == [u, v, lam**2], "singular quotient")
    # This symbolic substitution is the parameter analogue; the report gives
    # the DVR length proof for every n, including mixed characteristic.
    for n in (1, 2, 5, 11):
        G = sp.groebner([u*v-t**n, u, -v], u, v, t)
        require(G.reduce(t**n)[1] == 0 and G.reduce(t**(n-1))[1] == t**(n-1), "length")
    for k in (1, 2, 3, 8):
        value = int(delta.subs(lam, 5**k))
        require(value % 5**(2*k) == 0 and value % 5**(2*k+1) != 0 and
                int(c4.subs(lam, 5**k)) % 5 != 0, "minimal discriminant order")
    branch = x*(x-lam)*(x-1)*(x-2)*(x-3)
    require(sp.factor(sp.discriminant(branch, x)) ==
            144*lam**2*(lam-3)**2*(lam-2)**2*(lam-1)**2, "genus-two discriminant")
    infinity = sp.cancel(t**6*branch.subs(x, 1/t))
    require(sp.diff(infinity, t).subs(t, 0) == 1, "smooth infinity")
    require(sp.gcd(sp.Poly((x-1)*(x-2)*(x-3), x, modulus=5),
                   sp.Poly((x-1)*(x-2)*(x-3), x, modulus=5).diff()).degree() == 0, "residual curve")
    # On uv=L², dx/(2y) = (1/(2s))du/u and d(uv)=0 in relative differentials.
    require(sp.cancel(sp.diff(invx.subs(v, lam**2/u), u) /
                      (2*s*invw.subs(v, lam**2/u)) - 1/(2*s*u)) == 0, "local log generator")


def octic_calculation(equation_power=8, twist=46, septic_cross_term=10):
    x0, x1, x2, x3, lam, mu, nu = sp.symbols("x0 x1 x2 x3 L mu nu")
    X = (x0, x1, x2, x3)
    a, b = x0**2+x2**2, x1**2+x3**2
    p, s = x0*x2, x1*x3
    q1, q2 = a+lam*s, b+lam*p
    A = (a-lam*s)*(a**2+(lam*s)**2-4*p**2)
    B = (b-lam*p)*(b**2+(lam*p)**2-4*s**2)
    target = x0**equation_power+x2**equation_power-x1**equation_power-x3**equation_power
    require(sp.expand(target-A*q1+B*q2-(lam**4-2)*(s**4-p**4)) == 0, "octic containment")
    pencil = (sp.hessian(mu*q1+nu*q2, X)/2).det()
    require(sp.expand(pencil-(mu**2-lam**2*nu**2/4)*(nu**2-lam**2*mu**2/4)) == 0, "quadric pencil")
    disc = sp.rem(sp.discriminant(pencil.subs(nu, 1), mu), lam**4-2, lam)
    require(disc == sp.Rational(2401, 2048), "four simple pencil roots")
    # y²=2t⁴+3t²+2 downstairs. Prove the morphism identity in the source ideal.
    basis = sp.groebner([q1, q2, lam**4-2], *X, lam, order="grevlex", domain=sp.QQ)
    require(basis.reduce((x0**2-x2**2)**2+lam**2*(2*x3**4+3*x1**2*x3**2+2*x1**4))[1] == 0,
            "quartic quotient")
    t, w = sp.symbols("t w")
    h = 2*t**4+3*t**2+2
    xx, yy = 2*t**2, 2*t*w
    require(sp.expand(yy**2-xx*(xx**2+3*xx+4)-4*t**2*(w**2-h)) == 0, "elliptic quotient")
    require(h.subs(t, 2) == twist, "twist parameter")
    z2 = -1+sp.I*sp.sqrt(twist)/2
    require(sp.expand(2*z2*sp.conjugate(z2)) == 25, "lift product")
    u8, v8 = (sp.expand(2*z**4) for z in (z2, sp.conjugate(z2)))
    terms = [u8, -1, v8, -256]
    require(sum(terms) == 0 and all(sp.expand(a+b) != 0 for a,b in combinations(terms, 2)), "off lines")
    # The twist in short integral Weierstrass form, with x shifted by twist.
    px, py = 9*twist, 4*twist**2
    require(py**2 == px**3+twist**2*px-2*twist**3, "twist point")
    slope = Fraction(3*px**2+twist**2, 2*py)
    require(slope**2-2*px == Fraction(409, 4), "nonintegral double")
    require(4*(twist**2)**3 + 27*(-2*twist**3)**2 != 0, "nonsingular twist")
    z = sp.symbols("z0:3")
    c = (*z, -sum(z))
    powers = lambda e: sum(q**e for q in c)
    require(sp.expand(24*powers(7)-7*powers(3)*(powers(2)**2+2*powers(4))) == 0, "septic section")
    a, b, c0 = z
    section = (a+b+c0, a-b-c0, -a+b-c0, -a-b+c0)
    p2 = sum(q**2 for q in section)
    p4 = sum(q**4 for q in section)
    quartic = 3*sum(t**4 for t in z) + septic_cross_term*sum(r**2*s**2 for r,s in combinations(z,2))
    require(sp.expand(p2**2+2*p4-8*quartic) == 0, "septic quartic factor")
    require(all(sp.expand(sp.diff(quartic, q)-4*q*(5*sum(t**2 for t in z)-2*q**2)) == 0
                for q in z), "septic gradient")
    require(all(5*support != 2 for support in (1, 2, 3)), "septic projective smoothness")


def genus_two_transfer(cluster_size=3, dyadic_scale=4):
    x, y, z, s, t, X, Y, d, a = sp.symbols("x y z s t X Y d a")
    u = x**cluster_size-1
    sextic = u*(u-d)
    require(sp.factor(sp.discriminant(sextic, x)-729*(1+d)**2*d**6) == 0, "sextic bad support")
    infinity = sp.cancel(t**6*sextic.subs(x,1/t))
    require(infinity.subs(t,0) == 1 and sp.expand(infinity-(1-t**3)*(1-(1+d)*t**3)) == 0,
            "even-degree infinity")
    # The change of variables works above 2 on the extended integral model.
    eq = ((y**2-X*(X-d)).subs({y: 2*Y+X, d: dyadic_scale*a}))/4
    require(sp.expand(eq-(Y+a)*(Y+X-a)-a**2) == 0, "dyadic node chart")
    require(sp.Matrix([Y+a,Y+X-a]).jacobian([X,Y]).det() == -1, "unit coordinate change")
    require(sp.gcd(sp.Poly(u,x,modulus=2), sp.Poly(u,x,modulus=2).diff()).degree() == 0,
            "dyadic geometric nodes")
    # s=zeta_3-1 satisfies s²+3s+3=0. Thus 3/s²=-1/(1+s).
    E = s**2+3*s+3
    F = sp.cancel(u.subs(x,1+s*z)/s**3)
    require(sp.expand(F-(z**3+3/s*z**2+3/s**2*z)) == 0, "triadic coordinate")
    require(sp.rem(3*(1+s)+s**2,E,s) == 0, "triadic unit")
    reduced = sp.Poly(z**3-z,z,modulus=3)
    require(reduced.gcd(reduced.diff()).degree() == 0 and all(reduced.eval(i)==0 for i in (0,1,-1)),
            "triadic split nodes")
    require(sp.cancel(sextic.subs(x,1+s*z)/s**6-F*(F-d/s**3)) == 0, "triadic integral model")
    # Base change of ramification e and residue degree f weights lengths by ef.
    # At 3 take e even so s has integral order e/2. Clipping handles small k.
    for k in range(7):
        for e in (2, 4, 6):
            require(3*max(0,2*e*(k-2)) >= e*(6*k-12), "dyadic loss")
            require(3*max(0,2*e*k-3*e) >= e*(6*k-9), "triadic loss")
    require(Fraction(4*2+2,6) == Fraction(5,3), "BMY slope")
    k = sp.symbols("k", positive=True)
    reciprocal_sum = 3/(2*k)
    require(sp.cancel(5*(2-(2-1/(3*reciprocal_sum)))-10*k/9) == 0, "shallow node saving")
    require(sp.cancel(5*(2-3*reciprocal_sum)-(10-45/(2*k))) == 0, "deep node saving")
    require(Fraction(9, 2*4) > 1 and Fraction(9, 2*5) < 1, "reciprocal branch switch")


def exponent_sums(h, n, loss=2):
    ell = h-1
    p1 = ell**loss*(n+1)
    require(Fraction(1)+ell*(1-Fraction(ell, p1)) == h-Fraction(1, n+1), "folded exponent")
    return p1


def finite_sets(A, h, multiplication=False):
    op = (lambda a,b: a*b) if multiplication else (lambda a,b: a+b)
    result = {1 if multiplication else 0}
    for _ in range(h):
        result = {op(x, y) for x in result for y in A}
    return result


def numeric_checks():
    ell, a = sp.symbols("ell a", positive=True)
    require(sp.cancel(1+ell*(1-ell/(ell**2*a))-(ell+1-1/a)) == 0, "growth identity")
    for h in (2, 3, 7, 25):
        for n in (0, 3, 100):
            p1 = exponent_sums(h, n)
            require(10**9*p1**2+1 <= 10**9*h**4*(n+1)**2+1, "tower seed")
    for A in ({0}, {-1, 0, 2}, {1, 2, 4}, {Fraction(-1, 2), 0, Fraction(1, 3)}):
        for h in range(1, 5):
            require(finite_sets(A,h) == {sum(row) for row in product(A, repeat=h)}, "sumsets")
            require(finite_sets(A,h,True) == {prod(row) for row in product(A, repeat=h)}, "product sets")
    bound = lambda r,R,d,t: ((16*(r+R+1))**(3*r+70) * (d+1)**7*(t+1)**6 *
                             ((d+1)*(t+1)).bit_length()**7)
    require(bound(3,4,1,0) == 2**567 and bound(2,3,1,0) == 96**76*2**14, "two subspace budgets")
    a0, b0, H = sp.symbols("a0 b0 H", positive=True)
    require(sp.cancel((a0*b0/H**2)/(a0*b0*(a0+b0))-1/((a0+b0)*H**2)) == 0,
            "rational abc frame product")
    require(50000 < 2**16 and 567+1 < 2**421 and 2**567+16 < 2**568, "height-three envelope")
    inner_exponents = []
    for r in (2,3):
        q = (r+1)**r
        t = comb(r,2)+1
        inner_t = 2*(2*r+2)*r**2*(t+1)-1
        for j in range(r):
            N = comb(r,j)
            k6 = (8*(q+1)*N).bit_length()
            k7 = N+(k6+1)*N+k6
            k9 = 16*N*(k6+2*k7+4)*(inner_t+1)
            inner_exponents.append(2*((k9+k6+4)//2))
    require(inner_exponents == [99082,313356,668174,3974414,3974414], "five Fueter input exponents")
    # S=empty, d=2,t=0: prove the displayed Ridout log-cutoff exceeds Roth's,
    # comparing the two *exponents* symbolically, without evaluating a tower.
    roth_exp = 2**64 * (1+2)**5
    require(4**8 > 2**15 and 2**(15*8) > roth_exp and 8**26 >= 8, "Roth versus Ridout")
    # Vojta on the three-pointed line, including the finite-place truncation
    # and the exact comparison of the two logarithmic intercepts at r=1,n=0.
    k = sp.symbols("k", nonnegative=True, integer=True)
    for va, vb, vc in ((k,0,0), (0,k,0), (0,0,k)):
        vt, vt1 = va-vc, vb-vc
        require(sp.simplify(3*sp.Max(0,-vt)+vt+vt1-k) == 0, "three-point local height")
    require(sp.cancel(1/(1-1/(a+1))-(1+1/a)) == 0, "rational abc slope")
    require(4*24**160 < 2**802 and 802 < 2*10**15, "relative abc versus Vojta seed")
    # Quadratic Roth: the conjugate derivative is controlled by the l1 norm.
    qa, qb, qc, root = sp.symbols("A B C r")
    require(sp.expand((2*qa*root+qb)**2-(qb**2-4*qa*qc)
                      -4*qa*(qa*root**2+qb*root+qc)) == 0, "quadratic derivative")
    # h(1:2^m) is unbounded while the two-element inputs have the same pattern.
    for m in (1, 8, 64):
        A = {1,2**m}
        require(len(finite_sets(A,2)) == len(finite_sets(A,2,True)) == 3, "height versus cardinality")
    require(2*2-1 == 3 and 2-2 == 0, "Skolem order conventions")


def check_graph(nodes, rules=RULES):
    scc, basis = graph(nodes, rules)
    require(len(scc) == 40 and len(basis) == 31, "recorded closure count")
    for omitted in ((7,), (8,), (7,8)):
        groups, roots = graph(nodes, [r for i,r in enumerate(rules) if i not in omitted])
        require(len(roots) == 31 and len(groups) == (41 if 7 in omitted else 40), "paper variants")
    require(len(graph(nodes, rules[:9]+rules[10:])[1]) == 32, "without R10")
    new = ((("SharpMordellConjecture",), "AbcInequalityRationals"),)
    require(len(graph(nodes, rules+new)[1]) == 30, "counterfactual intercept")
    return basis


def mutation_tests(raw, docs, index):
    total = 0

    def reject(fn, reason):
        nonlocal total
        try:
            fn()
        except CheckError as error:
            require(str(error) == reason, f"wrong mutation detector: {error}")
            total += 1
        else:
            raise CheckError(f"surviving mutation: {reason}")

    reject(lambda: open_archive(raw[:-1]+bytes([raw[-1]^1])), "archive digest")
    reject(lambda: check_imports({**docs, "EffectiveRoth": docs["EffectiveRoth"].replace(
        "import Mathlib", "import EffectiveSubspace", 1)}), "Mathlib imports EffectiveRoth")
    changes = [
        ("BogomolovMiyaokaYau", "IsNode f y (π ^ m)", "IsNode f y π", "IsThick"),
        ("BogomolovMiyaokaYau", "q.1.2 * Real.log", "1 * Real.log", "nodeSum"),
        ("BogomolovMiyaokaYau", "(1 / q.1.2 : ℝ)", "(q.1.2 : ℝ)", "tau"),
        ("BogomolovMiyaokaYau", "2 ≤ g → 1 / (n + 1) ≤ ε", "1 ≤ g → 1 / (n + 1) ≤ ε", "ComputableBounds"),
        ("BogomolovMiyaokaYau", "(1 + ε) * ∑ᶠ l, (min", "∑ᶠ l, (min", "BoundsWith"),
        ("VojtaConjecture", "2 * 10 ^ 15", "2 * 10 ^ 14", "threeFold"),
        ("VojtaConjecture", "min (l F P w) w.logNorm", "max (l F P w) w.logNorm", "truncatedCount"),
        ("FourTermEquation", "7 ≤ N → N ≠ 8 →", "7 ≤ N →", "OffLines"),
        ("ErdosSzemeredi", "tower 9 (10 ^ 9 * (n", "tower 8 (10 ^ 9 * (n", "ThreeSets"),
        ("ErdosSzemeredi", "10 ^ 9 * h ^ 4", "10 ^ 9 * h ^ 3", "ManyTerms"),
        ("EffectiveSubspace", "(Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7", "(Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 6", "singleBound"),
        ("EffectiveRidout", "^ 16000", "^ 1600", "ridoutExplicit"),
        ("SkolemProblem", "AbcStatement.tower 4 (N", "AbcStatement.tower 3 (N", "skolemExplicit"),
    ]
    for name, old, new, decl in changes:
        target = one(index, name, decl).source
        require(target.count(old) == 1 and docs[name].count(target) == 1, f"mutation fixture {decl}")
        altered = {**index, name: declarations(docs[name].replace(target, target.replace(old, new)))}
        reject(lambda: literal_checks(altered), f"literal {name}.{decl}")
        require(census_signatures(altered) != (SOURCE_CENSUS, BOUND_CENSUS), "source fingerprint control")
    alt = {**index, "BogomolovMiyaokaYau": declarations(docs["BogomolovMiyaokaYau"].replace(
        "‖q.1.2‖ₑ ^ (2 / m : ℝ)", "‖q.1.2‖ₑ ^ (1 / m : ℝ)"))}
    reject(lambda: literal_checks(alt), "curve pair mass")
    reject(lambda: node_calculation(1), "node smoothing power")
    reject(lambda: genus_two_transfer(cluster_size=2), "sextic bad support")
    reject(lambda: genus_two_transfer(dyadic_scale=2), "dyadic node chart")
    reject(lambda: octic_calculation(7), "octic containment")
    reject(lambda: octic_calculation(twist=7), "twist parameter")
    reject(lambda: octic_calculation(septic_cross_term=9), "septic quartic factor")
    reject(lambda: exponent_sums(4, 2, loss=1), "folded exponent")
    reject(lambda: check_graph(set(docs), RULES[:-1]), "recorded closure count")
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    for opt in ("census", "index", "bounds", "selftest"):
        mode.add_argument("--"+opt, action="store_true")
    mode.add_argument("--member", choices=sorted(BUDGETS), metavar="NAME")
    args = parser.parse_args()
    started = perf_counter()
    raw = ARCHIVE.read_bytes()
    docs = open_archive(raw)
    check_imports(docs)
    index = {name: declarations(source) for name,source in docs.items()}
    signatures = census_signatures(index)
    require(signatures == (SOURCE_CENSUS, BOUND_CENSUS), "declaration and budget fingerprints")
    literal_checks(index)
    named = sum(d.kind not in {"instance","theorem"} for ds in index.values() for d in ds)
    total = sum(len(ds) for ds in index.values())
    require((sum(len(s.splitlines()) for s in docs.values()), named, total) == (7424,1121,1191),
            "archive line and declaration counts")
    if args.member:
        print(docs[args.member], end="")
        return
    if args.census:
        print("\n".join(table(index, docs)))
        return
    if args.index or args.bounds:
        for name, ds in index.items():
            for d in (bound_dependencies(name, ds) if args.bounds else ds):
                print(f"{name}.lean:{d.start}-{d.stop} {d.scope}.{d.name}")
                if args.bounds:
                    print(d.source)
        return
    basis = check_graph(set(docs))
    node_calculation()
    genus_two_transfer()
    octic_calculation()
    numeric_checks()
    print(f"PASS archive {len(raw)} B, {len(docs)} files, {sum(len(s.splitlines()) for s in docs.values())} lines; {DIGEST}")
    print(f"PASS {total} declarations, {named} named definitions, {len(shared(index))} cross-file text groups")
    print(f"PASS 12 Horn rules, 40 unary SCCs, {len(basis)} forced components, closure 41/41")
    print("Basis:", ", ".join(sorted(basis)))
    print("PASS node length and Legendre/minimal discriminant, genus-two node, log differential; octic pencil and non-torsion double 409/4")
    print("PASS genus-two transfer to rational triples: three nodes, losses 12 at 2 and 9 at 3, limiting slope 5/3 and reciprocal-thickness saving")
    print("PASS sum-product bootstrap, two subspace budgets, Ridout/Roth threshold and recurrence-order controls")
    if args.selftest:
        count = mutation_tests(raw, docs, index)
        print(f"PASS {count}/{count} mutations rejected")
    print(f"elapsed including archive checks, after imports: {perf_counter()-started:.6f} s")


if __name__ == "__main__":
    main()
