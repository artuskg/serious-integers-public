"""Frontier 13. Pinned source custody, finite mathematics and Horn certificates."""

import argparse
import ast
from collections import defaultdict
from graphlib import TopologicalSorter
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile

import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
PIN = "aa5ad62698f37f31b7e9c1846c18ebd8d5619c20"
P11 = "422b4603e4ecbbc47b9bc4e249ffe864fe786660"
TAR = ROOT / "attacks/wave-15r/statements_only.tar"
TAR_HASH = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
SOURCE = "statements_only/statements_only"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
GEOM = "attacks/checks/astra_w18_geometric_core_collapse_and_polyval_check.py"
ANALYTIC = "attacks/checks/astra_w18_analytic_6file_and_nongeom_collapse_check.py"
GEOM_HASH = "3d8e73e0ff470a92fffc3c0ec8fdfe91ed61387a4a5971db2bb9620aeac8291a"
ANALYTIC_HASH = "6e677547c316aae0f6da6951a14dc17896255abdf06a0d4cfdac9c4ef692f7bd"
REPORT = ROOT / "attacks/wave-19/astra_w19_frontier13_fewifbelow_torsioncm_zilberpink.md"

C, L, V, U = "BombieriLangConjecture", "BombieriLangHeights", "VojtaConjecture", "UniformBombieriLang"
P, T, Z, ZH = "PolynomialValues", "TorsionConjecture", "ZilberPinkConjecture", "ZilberPinkHeights"
LS = "LangSilvermanConjecture"
COMMON = set("""AbcInequalityRelative ArtinHolomorphy BogomolovMiyaokaYau BombieriLangHeights
ClassGroupsAndFields EffectiveFaltingsCosets EffectiveMordellSharp EffectiveSubspace ErdosSzemeredi
ExtendedRiemannHypothesis FourTermEquation HeightConjecture LangSilvermanConjecture PolynomialValues
SerreUniformityQuestion ShafarevichVarieties SharpMordellConjecture TorsionConjecture UniformBombieriLang
VojtaConjecture ZilberPinkConjecture ZilberPinkHeights""".split())
EXTRA = set("""AbcInequalityRationals BombieriLangConjecture EffectiveMordell
EffectiveRoth EffectiveShafarevich UniformMordellCountSharp""".split())

CLUSTERS = {
    "geometric heights": """BogomolovMiyaokaYau BombieriLangConjecture BombieriLangHeights
        BombieriLangHypersurface EffectiveFaltings EffectiveFaltingsCosets EffectiveMordell
        EffectiveMordellSharp EffectiveShafarevich HeightConjecture LangSilvermanConjecture
        MordellPlaneCurves ShafarevichVarieties SharpMordellConjecture UniformBombieriLang
        UniformMordellCount UniformMordellCountSharp VojtaConjecture""",
    "approximation and values": """AbcInequalityFields AbcInequalityRationals AbcInequalityRelative
        EffectiveRidout EffectiveRoth EffectiveSubspace FourTermEquation FueterPolyaConjecture
        FueterPolyaExplicit PolynomialValues SkolemPositivity SkolemProblem SzpiroConjecture SzpiroConjectureSharp""",
    "analytic L-functions": "ArtinHolomorphy DedekindConjecture ExtendedRiemannHypothesis",
    "class fields": "ClassGroupsAndFields",
    "Shimura incidence": "ZilberPinkConjecture ZilberPinkHeights",
    "Galois and torsion": "SerreUniformityQuestion TorsionConjecture",
    "additive expansion": "ErdosSzemeredi",
}


def need(test, label):
    if not test:
        raise ValueError(label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def pinned(pin, path, expected):
    data = git("show", f"{pin}:{path}")
    need(sha(data) == expected, "pinned digest " + path)
    return data


def archive(raw):
    need(len(raw) == 346624 and sha(raw) == TAR_HASH, "TAR custody")
    docs = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as stream:
        for member in stream:
            if member.isdir() and member.name == "statements_only":
                continue
            match = re.fullmatch(r"statements_only/([A-Za-z0-9]+)\.lean", member.name)
            need(member.isfile() and match and match[1] not in docs, "archive layout")
            docs[match[1]] = stream.extractfile(member).read()
    return docs


def check_member(name, data):
    path = f"{SOURCE}/{name}.lean"
    need(data == git("show", f"{PIN}:{path}") == (ROOT / path).read_bytes(), name)


def custody(docs):
    need(git("rev-parse", f"{PIN}:{SOURCE}").decode().strip() == TREE, "pinned tree")
    need(len(docs) == 41 and sum(map(len, docs.values())) == 314896, "census")
    need(sum(doc.count(b"\n") for doc in docs.values()) == 7424, "newlines")
    for name, data in docs.items():
        check_member(name, data)
    for pin, name, checksum in (
        (P11, "astra_w18_geometric_core_collapse_and_polyval", "6f7c3557eaf8ccf3109a40c6d77966ef7df03dee68d319ee05cd7ccc28ea2bb3"),
        (PIN, "astra_w18_analytic_6file_and_nongeom_pillar_collapse", "7466db2866bc7fbf43d586d3772ced1280863a9e9badb8a8aedbd1c160fad59c"),
    ):
        pinned(pin, "attacks/wave-18/" + name + ".md", checksum)


def rule(*names):
    return frozenset(names[:-1]), names[-1]


def package(parent, children):
    return {rule(parent, c) for c in children} | {(frozenset(children), parent)}


def predecessors(docs):
    # Replay only known, hash-pinned graph constructors. Neither predecessor main
    # nor a worktree import runs. Frontier 12 records its clause rules inside graph().
    def module(path, pin, digest):
        data = pinned(pin, path, digest)
        env = {"__file__": str(ROOT / path), "__name__": "pinned_frontier"}
        exec(compile(data, path, "exec"), env)
        return data, env

    _, geo = module(GEOM, P11, GEOM_HASH)
    analytic_source, analytic = module(ANALYTIC, PIN, ANALYTIC_HASH)
    geo["contracts"](docs)
    archive_nodes = set(docs)
    exact12, free12 = analytic["whole_rules"]()
    fn = next(n for n in ast.parse(analytic_source).body if isinstance(n, ast.FunctionDef) and n.name == "graph")
    assignments = [n for n in fn.body if isinstance(n, ast.Assign)
                   and isinstance(n.targets[0], ast.Name)]
    # Evaluate the pinned expressions that constructed the published clause register.
    scope = {"exact": exact12, "free": free12, "eb": (), "qb": ()}
    for n in assignments:
        label = n.targets[0].id
        if label in {"w", "fields", "ae", "er", "dd", "shared"}:
            scope[label] = eval(compile(ast.Expression(n.value), ANALYTIC, "eval"), scope)
    loop = next(n for n in fn.body if isinstance(n, ast.For) and isinstance(n.target, ast.Tuple))
    scenarios = eval(compile(ast.Expression(loop.iter), ANALYTIC, "eval"), scope)

    registered = {}
    for base, count, added in scenarios:
        free = count == 23
        old = geo["inherited"](archive_nodes, free)
        broad = geo["frontier"](docs, free) + old
        twelve = {(frozenset(xs), y) for xs, y in base + scope["shared"] + added}
        # This is one and the same fixed-degree field-abc clause in the two registers.
        aliases = {"FieldsSharpFixed": "AbcInequalityFields/SharpFixedDegree"}
        twelve = {(frozenset(aliases.get(x, x) for x in xs), aliases.get(y, y)) for xs, y in twelve}
        registered[free] = set(broad) | twelve
    return registered


def research_rules(free):
    r = set()
    r |= package(T, [T + "/fixed", T + "/rational", T + "/fields"])
    r |= {rule(T + "/fixed", T + "/rational"), rule(T + "/fields"), rule(T + "/fixedFinite")}
    if free:
        r.add(rule(LS, T + "/rational"))
    r.add(rule("SerreUniformityQuestion", T + "/largePrimeElliptic"))
    r |= package(Z, [Z + "/pure", Z + "/mixed", Z + "/pureWeight", Z + "/mixedWeight"])
    r |= package(ZH, [ZH + "/model", ZH + "/anyModel", ZH + "/mixedModel"])
    for side in ("pure", "mixed"):
        structural = Z + "/" + side + "Structure"
        finite = Z + "/" + side + "Finite"
        atyp = Z + "/" + side + "Atypical"
        r |= package(Z + "/" + side, [structural, finite, atyp])
        r |= {rule(Z + "/" + side + "Weight", finite), rule(structural, finite, atyp)}
    r |= {
        rule(Z + "/mixed", Z + "/pure"),
        rule(Z + "/mixedWeight", Z + "/pureWeight26"),
        rule(ZH + "/model", Z + "/pureFinite"),
        rule(ZH + "/model", Z + "/pureLeastHull"),
        rule(ZH + "/model", Z + "/pureOrbit"),
        rule(ZH + "/mixedModel", Z + "/mixedIntegralInputs"),
        rule(L + "/LangVojtaWith", C + "/row17Budgeted"), rule(C + "/dimensionZero"),
        rule(P + "/integerGapValley"), rule(P + "/noncoercivePell"), rule(P + "/derangementSieve"),
    }
    if free:
        r.add(rule(Z + "/pureWeight26", Z + "/pureWeight"))
    return r


def closure(seeds, rules):
    seen = set(seeds)
    while True:
        more = {out for before, out in rules if before <= seen} - seen
        if not more:
            return seen
        seen.update(more)


def add_minimal(family, candidate):
    if any(old <= candidate for old in family):
        return False
    family.difference_update([old for old in family if candidate < old])
    family.add(candidate)
    return True


def eliminate_clause_vertices(files, rules):
    # Treat a whole archive file as an input terminal even when it also has a
    # producer. Stop its provenance there, so a subsequent file rule preserves
    # every conjunct. Auxiliary cycles use the least, not greatest, fixed point.
    supports = defaultdict(set)
    for f in files:
        supports[f].add(frozenset({f}))

    def joint(before):
        result = {frozenset()}
        for name in sorted(before):
            next_sets = set()
            for a in result:
                for b in supports[name]:
                    add_minimal(next_sets, a | b)
            result = next_sets
        return result

    aux_rules = [(before, out) for before, out in rules if out not in files]
    changed = True
    while changed:
        changed = False
        for before, out in aux_rules:
            for r in joint(before):
                changed |= add_minimal(supports[out], r)
    heads = defaultdict(set)
    for before, out in rules:
        if out in files:
            for r in joint(before):
                if out not in r:
                    add_minimal(heads[out], r)
    return {(xs, out) for out, rows in heads.items() for xs in rows}


def equivalence(files, reach):
    return {frozenset(w for w in files if w in reach[v] and v in reach[w]) for v in files}


def condensation(files, rules):
    arcs = {rule(x, y) for xs, y in rules for x in xs}
    blocks = equivalence(files, {f: closure([f], arcs) for f in files})
    idx = {f: tuple(sorted(b)) for b in blocks for f in b}
    deps = {b: set() for b in idx.values()}
    for xs, y in rules:
        deps[idx[y]].update(idx[x] for x in xs if idx[x] != idx[y])
    # Stable output as well as a topological check.
    order = TopologicalSorter({b: sorted(deps[b]) for b in sorted(deps)}).static_order()
    return [(b, deps[b], [(xs, y) for xs, y in rules if y in b]) for b in order]


def rule_list(rules):
    return sorted([sorted(xs), y] for xs, y in rules)


def graph_certificate(files, full):
    whole = eliminate_clause_vertices(files, full)
    reach = {f: closure({f}, whole) for f in files}
    eq = equivalence(files, reach)
    mandatory = {b for b in eq if closure(files - b, whole).isdisjoint(b)}
    reps = {min(b) for b in mandatory}
    need(closure(reps, whole) == files, "constructive upper bound")
    dag = condensation(files, whole)
    # Compare three engines at every gate boundary, every singleton, every
    # proper subset of each gate, and every mandatory-block complement.
    seeds = {frozenset(), frozenset(reps), *(frozenset({f}) for f in files),
             *(frozenset(files - b) for b in eq)}
    for before, _ in whole:
        choices = {frozenset()}
        for x in before:
            choices |= {s | {x} for s in choices}
        seeds.update(choices)
    for s in seeds:
        seen = set(s)
        for _, _, local in dag:
            seen = closure(seen, local)
        need(seen == closure(s, whole) == closure(s, full) & files, "projection or DAG")
    return whole, dag, mandatory, reps


def verify_mode(files, rules, free):
    full = rules | research_rules(free)
    whole, dag, blocks, reps = graph_certificate(files, full)
    need(reps == (COMMON if free else COMMON | EXTRA), "basis identities")
    pair = frozenset({"EffectiveMordell", "MordellPlaneCurves"})
    need(blocks == {frozenset({f}) for f in reps - {"EffectiveMordell"}} | (set() if free else {pair}), "lower blocks")
    for leaf in (P + "/FewIfBelow", T + "/fixed", Z + "/mixedStructure", ZH + "/anyModel"):
        node = leaf.split("/")[0]
        reached = closure(files - {node}, full)
        need(node not in reached and leaf not in reached, "unresolved " + leaf)
    rest = closure(files - {C}, full)
    need((C in rest) == free and (C + "/BombieriLangWith" in rest) == free, "printed gap")
    need({C + "/BombieriLang", C + "/HyperbolicFinite", C + "/LangVojtaGenerated",
          C + "/row17Budgeted", C + "/dimensionZero"} <= rest, "closed receiver clauses")
    mixed = closure({Z + "/mixedWeight"}, full)
    need(Z + "/pureWeight26" in mixed and (Z + "/pureWeight" in mixed) == free
         and Z + "/mixedStructure" not in mixed, "weight comparison")
    need(Z + "/pure" in closure({Z + "/mixed"}, full), "structural specialization")
    two_mixed = {Z + "/mixed", Z + "/mixedWeight"}
    need((Z in closure(two_mixed, full)) == free, "two mixed conjuncts")
    need(Z in closure(two_mixed | {Z + "/pureWeight"}, full), "three printed conjuncts")
    arcs = {rule(x, y) for xs, y in whole for x in xs}
    undirected = arcs | {rule(y, next(iter(xs))) for xs, y in arcs}
    weak = equivalence(files, {f: closure({f}, undirected) for f in files})
    need(len(weak) == (11 if free else 21), "weak component count")
    need((T + "/rational" in closure({LS}, full)) == free and T not in closure({LS}, full), "rational torsion")
    digest = sha(json.dumps(rule_list(whole), separators=(",", ":")).encode())
    expected = "dcc0d2ec7db323823b0580448f52812cf54a57c6a847c3712dee66ef82688c22" if free else "09ef11b98b78fa5db327fb3d62a9d683a33385fc5baa41160a36551301747d46"
    need(digest == expected and len(dag) == (37 if free else 40), "full contracted register")
    return whole, dag, blocks, reps


def clusters(files):
    mapping = {}
    for name, listing in CLUSTERS.items():
        for f in listing.split():
            need(f not in mapping, "overlapping clusters")
            mapping[f] = name
    need(set(mapping) == files, "cluster coverage")
    return mapping


def literal_endpoints(docs):
    # Line-pinned clauses that distinguish the proposed implications.
    guards = {
        P: [(19, "∀ T : Finset ℚ"), (20, "C * N / Real.sqrt (Real.log N)"), (22, "BddBelow")],
        T: [(43, "(ack 6 (g + 9) * d) ^ ack 6 (g + 9)"), (68, "∃ y, ∀ e"),
            (71, "∀ s, (∀ x, IsCM x → s x = x)"), (72, "RingHom.id K"), (75, "IsTotallyReal F ∨ IsCMField F")],
        Z: [(40, "= I • Matrix.of B"), (60, "killingMatrix"), (97, "WellDefined"),
            (147, "ZilberPinkHolds"), (183, "def Pure"), (205, ")ᵀ * Matrix.of B = -Matrix.of B"),
            (224, "∃ C : ℝ, ∀ a"), (243, "Module.finrank ℚ D.u"), (269, "ack 22 (δ + s + 1)"),
            (292, "HeightAtMost δ χ"), (306, "ack 26 (δ + s + 1)"), (311, "MixedShimuraBounds.EffectiveBound")],
        ZH: [(248, "IsLeast"), (250, "ack 20 (s + 9)"), (281, "IsForm"), (285, "arithmeticAction γ J"),
             (294, "D : ℝ) ^ (1 / (e : ℝ))"), (308, "x i / x j"), (312, "ackermannBound^[12]"),
             (320, "∀ (r : ℕ)"), (367, "Set (MvPolynomial κ ℂ)"), (373, "AlgebraicOfSize b η"),
             (380, "Λ ≤ Γ"), (383, "ack 26 (s + 1)"), (393, "AnyModelBounds")],
        C: [(14, "≤ 2 ^ g"), (143, "V.M + m ≤ g"), (146, "Exceptional (G g)"),
            (147, "/ finrank ℚ F"), (218, "ack 17 (g + 5)")],
        L: [(75, "∀ b, x b ≠ 0"), (123, "P.M + P.r ≤ g"), (136, "m + k + N ≤ g"),
            (143, "Exceptional (e g"), (164, "fun g _ => G g"), (333, "ack 19 (g + 5)"),
            (337, "ack 21 (g + 6)"), (416, "ack 17 (g + 5)")],
        V: [(252, "tower 5"), (262, "tower 3"), (338, "∃ N, Δ.IsModulus"), (355, "∃ (Z : Closeds")],
        U: [(88, "ack 23 (σ + 1)"), (90, "P.totalDegree ≤ B")],
        "HeightConjecture": [(304, "ack 28 (g + n + d + 5)")],
        LS: [(353, "ack 32 A.dim"), (359, ".encard ≤")],
    }
    for f, rows in guards.items():
        for i, token in rows:
            need(token in docs[f].splitlines()[i - 1], f"endpoint {f}:{i}")


def polynomial_certificate(step=1, d=2, translation=1):
    x, y, v, h = sp.symbols("x y v h")
    q = x**2 - d*y**2
    poly = q*(q-step)*(x**2+y**2+1)+y**2
    need(sp.expand(h*(h-step) - ((h-sp.Rational(1,2))**2-sp.Rational(1,4))) == 0,
         "integer gap factor")
    at_half = sp.rem(poly, x**2 - d*y**2-sp.Rational(1,2), x).expand()
    need(at_half == y**2/4-sp.Rational(3,8), "coercive real-branch comparison")
    # This outer polynomial is unbounded below on the real half-level.
    bad_real = q*(q-step)*(x**2+y**2+1) + q**2
    rem = sp.rem(bad_real, x**2-d*y**2-sp.Rational(1,2), x).expand()
    need(rem == -3*y**2/4-sp.Rational(1,8), "lattice-only lower bound")
    need(sp.expand(q.subs({x: 3*x+4*y, y: 2*x+3*y}, simultaneous=True)-q) == 0, "Pell unit")
    need(sp.expand(bad_real.subs({x: v, y: 0})) != 0, "nonconstant polynomial")
    need(sp.expand((h*(h-1)*v+h**2).subs(h, 0)) == 0
         and sp.expand((h*(h-1)*v+h**2).subs(h, 1)) == 1, "exceptional levels")
    # A real escape with cubic-algebraic leading slope and inhomogeneous tail.
    p = x**3-2*y**3+translation
    f = p**2
    need(sp.expand(f - (x**3-2*y**3+1)**2) == 0, "curved cubic strip")
    need(sp.Poly(v**3-2, v).is_irreducible, "degree three slope")
    fixed = (10*x-1)**2-3*y**2
    matrix = sp.Matrix([[2,3], [1,2]])
    need(matrix.det() == 1 and matrix.T*sp.diag(1,-3)*matrix == sp.diag(1,-3), "shifted Pell norm")
    # GL2 over Z/10 is finite. Here the order of this particular unit is six.
    need((matrix**6-sp.eye(2)).applyfunc(lambda a: a % 10) == sp.zeros(2), "preserved affine coset")
    need(sp.expand(fixed.subs(x, (v+1)/10) - (v*v-3*y*y)) == 0, "shifted Pell coordinate")
    return poly


def sieve_certificate(quadratic=2, linear=1):
    x, y, c = sp.symbols("x y c")
    h = x**3-2*y**3+1
    u = h**2+2*y**2+1
    example = 3+u**2-quadratic*y**2
    conjugates = (u+sp.sqrt(2)*y)*(u-sp.sqrt(2)*y)
    need(sp.expand(example-3-conjugates) == 0 and sp.Poly(example,x,y).total_degree() == 12,
         "inhomogeneous norm fibre")
    for prime in (3, 5):
        need(all((a*a-2*b*b) % prime or not (a or b)
                 for a in range(prime) for b in range(prime)), "inert quadratic residue")
    need(3**2-2 == 7, "valuation one at a split prime")
    a, b, z = sp.symbols("a b z")
    sq = sp.Poly((x**3+a*x*x+b*x+z)**2 - (x**6+linear*x+c), x)
    eliminated = sp.solve([sq.nth(i) for i in (5,4,3)], [a,b,z], dict=True)
    need(eliminated == [{a:0,b:0,z:0}] and sq.nth(1).subs(eliminated[0]) == -1,
         "irreducible finite fibres")
    # Every nonnegative prime exponent except one is 2a+3b with b=0 or 1.
    for e in range(32):
        representations = [b for b in (0,1) if e >= 3*b and (e-3*b) % 2 == 0]
        need(len(representations) == int(e != 1), "powerful factor")


def frame_certificate(sign=-1, metric_scale=1):
    e = sp.Matrix([[0, 1], [0, 0]])
    f = e.T
    h = e*f-f*e
    basis = [e, f, h]

    def coordinates(a):
        return sp.Matrix([a[0, 1], a[1, 0], a[0, 0]])

    adj = [sp.Matrix.hstack(*(coordinates(a*b-b*a) for b in basis)) for a in basis]
    form = sp.Matrix(3, 3, lambda i, j: (adj[i]*adj[j]).trace())
    need(form.det() != 0 and all(a.T*form == -form*a for a in adj), "Killing polars")
    a = (adj[0]-adj[1])/2
    need(a**3 == -a and (-(form*(sp.eye(3)+2*a**2))).is_positive_definite, "period point")
    mu = -sp.I*a
    need(3-(mu+sp.eye(3)).rank() == a.rank()//2 == 1, "complex dimensions")
    frame = (a-sp.I*sp.eye(3)).nullspace()[0]
    dual = form*frame
    need(mu.T*dual == sign*dual and dual != sp.zeros(3,1), "transpose frame")
    u = sp.Matrix([[1, 1], [0, 1]])
    gamma = sp.Matrix.hstack(*(coordinates(u*b*u.inv()) for b in basis))
    need(gamma.det()==1 and gamma.T*form*gamma == metric_scale*form, "automorphism norm")
    need(gamma.T*form == form*gamma.inv() and gamma.T != gamma.inv(), "right dual action")
    other = (mu.T+sp.eye(3)).nullspace()[0]
    need(sp.Matrix.hstack(dual, other).rank() == 1, "onto frame line")
    need((frame.conjugate().T*form*frame)[0] != 0, "frame determinant")
    # The earlier mixed line has u=0 but a genuine grade-two eigenspace.
    t = sp.symbols("t")
    line = sp.Matrix([[0,0], [-2*t,-1]])
    need(line.T*sp.Matrix([2*t,1]) == -sp.Matrix([2*t,1]), "mixed line")


def row_certificate(source_row=19, charge=1, factor_sign=1):
    # A_n(x) >= 2x+1 for n>=2, monotone in both args and strictly
    # increasing in x. These symbolic one-step checks use that recurrence.
    g, m, n = sp.symbols("g m n", integer=True, nonnegative=True)
    a = g+5
    need(source_row >= 18 and sp.expand((2*a+1)-(a+2)) == a-1, "strict higher row")
    need(sp.expand((m+n+charge)-(m+n)) == 1, "forms charge")
    # A canonical smooth plane quartic has n=m=1 and M=2.
    need(max(2+1, 1+1+charge) == 3, "plane-curve row budget")
    # The determinant basis cancels from the charged quotient.
    t, u, coeff, scale = sp.symbols("t u coeff scale", nonzero=True)
    change = sp.Matrix([[2,1],[1,1]])*sp.diag(scale, 1)
    jac = (change*sp.diag(1/t, 1/u)).det()
    for m0 in (1, 2, 5):
        need(sp.simplify(change.det()**m0*coeff / jac**m0 - coeff*(t*u)**(factor_sign*m0)) == 0,
             "logarithmic normalization")
    # The product can exceed the allowed quotient degree even over Q(t).
    z = sp.symbols("z")
    b = sp.Poly(1+z-z**2, z)
    need((sp.Poly(z**7, z)*b).degree() == b.degree()+7, "uncancellable monomial degree")
    # Finite small analogue of the strict upward closure of Exceptional(E).
    x = sp.symbols("x")
    level = 3
    value = 2**level
    need(sum(abs(c) for c in sp.Poly(x-value, x).all_coeffs()) == 2**level+1,
         "integer root mass cutoff")


def torsion_certificate(complex_dimension=1, rank=2):
    # On A x conjugate(A), conjugation exchanges the two blocks
    # real-linearly. In real tangent coordinates each block has size 2g.
    size = 2*complex_dimension
    k = sp.diag(*([1,-1]*complex_dimension))
    swap = sp.zeros(2*size)
    swap[:size, size:] = k
    swap[size:, :size] = k
    need(swap**2 == sp.eye(2*size) and (swap-sp.eye(2*size)).rank() == rank,
         "real locus codimension")
    # An unbounded finite subfield degree is compatible with a fixed base.
    x = sp.symbols("x")
    for j in range(2, 7):
        cy = sp.cyclotomic_poly(2**j, x)
        need(sp.degree(cy, x)==2**(j-1) and sp.rem(x**(2**j)-1, cy, x)==0, "CM degrees")
    two_division = sp.Poly(x*(x-1)*(x+1), x)
    need(set(two_division.ground_roots()) == {-1,0,1} and two_division.discriminant() != 0,
         "four rational 2-torsion points")
    cubic = x**3-4*x+1
    need(sp.Poly(cubic,x).is_irreducible and sp.discriminant(cubic,x) == 229
         and sp.integer_nthroot(229,2)[1] is False, "nonabelian totally real example")
    j = sp.Matrix([[1,1],[0,1]])
    need(j.det()==1 and j*sp.eye(2)[:,0] == sp.eye(2)[:,0] and j*sp.eye(2)[:,1] != sp.eye(2)[:,1],
         "one point versus full level")
    # The rational torsion subgroup has rank zero.
    # The Lang--Silverman r=T=0 bound is exactly B.
    b = sp.symbols("b", positive=True)
    need(sp.simplify(b*(sp.sqrt(b*0)+1)**0)==b, "rank-zero substitution")


def report_check(files, mapping, modes):
    report = REPORT.read_text(encoding="utf-8")
    rows = re.findall(r"^\| `([A-Za-z0-9]+)` \| ([^|]+?) \| ([RD]) \| ([RD]) \|", report, re.M)
    need(len(rows) == 41 and {r[0] for r in rows} == files, "41-row report")
    for f, cluster, qual, exact in rows:
        need(cluster == mapping[f] and (qual == "R") == (f in modes[True][3])
             and (exact == "R") == (f in modes[False][3]), "table row " + f)
    for tag in ["ANCHOR-ABC", "ANCHOR-AXD", "ANCHOR-ERH", "ANCHOR-ARTIN", "ANCHOR-DED", "ANCHOR-GEOM",
                "Universal Dual-List A", "Universal Dual-List B"]:
        need(tag in report, "ledger " + tag)


def reject(call, name, rejected):
    try:
        call()
    except ValueError:
        rejected.append(name)
        return
    raise AssertionError("undetected mutation " + name)


def mutations(raw, docs, files, registers, modes):
    rejected = []
    reject(lambda: archive(raw[:-1]+bytes([raw[-1]^1])), "TAR", rejected)
    for f, original in docs.items():
        altered = original.replace("theorem statement", "theorem changed", 1)
        need(altered != original, "source mutation applied")
        reject(lambda: check_member(f, altered.encode()), f, rejected)
    for f, src, dst in [(P, "∀ T : Finset ℚ", "∃ T : Finset ℚ"), (T, "s x = x", "s x ≠ x"),
                        (Z, "ack 22", "ack 26"), (ZH, "Λ ≤ Γ", "Γ ≤ Λ"), (L, "m + k + N ≤ g", "m + k ≤ g")]:
        reject(lambda: literal_endpoints({**docs, f: docs[f].replace(src, dst)}), f + " clause", rejected)
    for name, check in (
        ("integer gap", lambda: polynomial_certificate(step=2)), ("Pell", lambda: polynomial_certificate(d=3)),
        ("cubic", lambda: polynomial_certificate(translation=0)),
        ("split norm", lambda: sieve_certificate(quadratic=1)),
        ("constant fibre", lambda: sieve_certificate(linear=0)), ("transpose", lambda: frame_certificate(sign=1)),
        ("metric", lambda: frame_certificate(metric_scale=2)), ("rank", lambda: torsion_certificate(rank=1)),
        ("row budget", lambda: row_certificate(charge=0)), ("row order", lambda: row_certificate(source_row=17)),
        ("log quotient", lambda: row_certificate(factor_sign=-1)),
    ):
        reject(check, name, rejected)
    for free, rules in registers.items():
        mutations = [
            rule(P+"/DegreeTwo", P+"/FewIfBelow"), rule(T+"/fixedFinite", T+"/fixed"),
            rule(Z, ZH), rule(ZH, Z), rule("AbcInequalityFields", "SzpiroConjectureSharp"),
        ]
        if not free:
            mutations += [rule(C+"/row17Budgeted", C+"/BombieriLangWith"),
                          rule(Z+"/pureWeight26", Z+"/pureWeight")]
        for wrong in mutations:
            def check(r=wrong):
                got = verify_mode(files, rules | {r}, free)
                need(got[0] == modes[free][0], "changed Horn gates")
            reject(check, ("free " if free else "exact ")+str(wrong[1]), rejected)
    return rejected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--dag", action="store_true", help="emit all gates, ordered SCCs and lower-bound blocks as JSON")
    args = parser.parse_args()
    raw = TAR.read_bytes()
    data = archive(raw)
    custody(data)
    docs = {n: b.decode() for n, b in data.items()}
    files = set(docs)
    mapping = clusters(files)
    literal_endpoints(docs)
    registers = predecessors(docs)
    modes = {free: verify_mode(files, rules, free) for free, rules in registers.items()}
    for check in (polynomial_certificate, sieve_certificate, frame_certificate, torsion_certificate, row_certificate):
        check()
    report_check(files, mapping, modes)
    rejected = mutations(raw, docs, files, registers, modes) if args.selftest else []
    if args.dag:
        output = {"pin": PIN, "source_tree": TREE, "tar_sha256": TAR_HASH, "clusters": mapping}
        for free, (gates, dag, blocks, reps) in modes.items():
            output["qual" if free else "exact"] = {
                "gates": rule_list(gates),
                "dag": [{"members": b, "predecessors": sorted(d), "gates": rule_list(r)} for b, d, r in dag],
                "mandatory": sorted(sorted(b) for b in blocks), "basis": sorted(reps)}
        if args.selftest:
            output["mutations_rejected"] = len(rejected)
        print(json.dumps(output, sort_keys=True))
        return
    for free, (gates, dag, blocks, reps) in modes.items():
        mode = "qual" if free else "exact"
        print(f"{mode} files={len(files)} gates={len(gates)} SCCs={len(dag)} lower={len(blocks)} upper={len(reps)}")
    if args.selftest:
        print(f"rejected {len(rejected)} mutations")
    print("OK")


if __name__ == "__main__":
    main()
