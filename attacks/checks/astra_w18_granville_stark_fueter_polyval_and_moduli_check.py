"""Offline finite certificates accompanying the Wave 18 Lane 2 paper proofs."""

import argparse
import ast
import hashlib
import io
import itertools
import math
import re
import tarfile
from pathlib import Path
from time import perf_counter

import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / "attacks/wave-15r/statements_only.tar"
TAR_DIGEST = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
# Git tree of statements_only/statements_only at 1adc55f. Rebuild all 41 blob IDs.
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git_id(kind, data):
    return hashlib.sha1(kind + b" " + str(len(data)).encode() + b"\0" + data).digest()


def read_archive(raw):
    require(len(raw) == 346624 and hashlib.sha256(raw).hexdigest() == TAR_DIGEST, "TAR pin")
    docs = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as archive:
        for item in archive:
            if item.isdir() and item.name == "statements_only":
                continue
            match = re.fullmatch(r"statements_only/([A-Za-z0-9]+)\.lean", item.name)
            require(match and item.isfile() and match[1] not in docs, "member type or name")
            docs[match[1]] = archive.extractfile(item).read()
    return docs


def check_tree(docs):
    tree = bytearray()
    for name, data in sorted(docs.items()):
        tree.extend(b"100644 " + name.encode() + b".lean\0" + git_id(b"blob", data))
    require(git_id(b"tree", tree).hex() == TREE and len(docs) == 41, "41 Git blobs")
    require(sum(map(len, docs.values())) == 314896, "member bytes")
    require(sum(d.count(b"\n") for d in docs.values()) == 7424, "member lines")


# Line-local contracts guard the logical direction and the coefficients used below.
GUARDS = """AbcInequalityFields|47|(1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C
AbcInequalityFields|58|(d + 3).factorial ^ (80 * (d + 1))
AbcInequalityFields|68|(d + 3).factorial ^ 160 * (n + 2) ^ 2
AbcInequalityFields|77|tower 2 (2 ^ 16 * (t + 2))
AbcInequalityFields|78|(1 + Real.log (finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2))
AbcInequalityRelative|28|(1 + Real.log (finrank ℚ k)) ^ E
AbcInequalityRelative|36|(r + 3).factorial ^ 160 * (n + 2) ^ 2
AbcInequalityRelative|44|C * (1 + Real.log (finrank ℚ F)) ^ E
AbcInequalityRelative|46|AllFieldsAt (2 + 1 / (t + 1)) (2 + 1 / (t + 1))
AbcInequalityRelative|54|2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)
AbcInequalityRelative|57|fun t => 2 ^ (2 ^ 13 * (t + 2))
SzpiroConjecture|85|logTameCond W + log |(discr F : ℝ)| / d) + C d m
ExtendedRiemannHypothesis|12|0 < s.re → Z s = 0 → s.re = 1 / 2
ArtinHolomorphy|50|Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re
ClassGroupsAndFields|104|∀ d g m : ℕ, 0 < m
ClassGroupsAndFields|106|C d g * (m : ℝ) ^ (1 / (g + 1 : ℝ))
ClassGroupsAndFields|129|tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)
FueterPolyaConjecture|21|Set.range (integerEvaluation f) ≠ Set.range (Nat.cast
FueterPolyaConjecture|25|2 * f = (X 0 + X 1) ^ 2
FueterPolyaConjecture|27|Set.univ (Set.range (Int.cast
FueterPolyaConjecture|38|Function.Bijective fun z : ℚ × ℚ
FueterPolyaConjecture|40|Odd n → N < n
FueterPolyaConjecture|274|RatInjective (24 + 2 * A)
FueterPolyaExplicit|11|^[6] z ≤ n
FourTermEquation|23|N * logHeight x ≤ logHeight c⁻¹
FourTermEquation|24|ack 13 (finrank ℚ F + n)
FourTermEquation|27|HeightLe 29 N c x
PolynomialValues|19|∃ C : ℝ, ∀ N : ℝ, 2 ≤ N
PolynomialValues|20|C * N / Real.sqrt (Real.log N)
PolynomialValues|22|BddBelow (Set.range (integerEvaluation f)) → LandauFew f
PolynomialValues|30|{z | (z.2 : ℝ) ≤ α * z.1}
PolynomialValues|31|f.totalDegree = 2 ∧ ¬ Irrational α
PolynomialValues|43|(Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2
PolynomialValues|51|AnySector.DegreeTwo ∧ Arithmetic.Deduction.SectorPacking.SectorPacking
PolynomialValues|54|FewValues ∧ Sectors
BombieriLangConjecture|108|V.PointsNotDense F
BombieriLangConjecture|211|OffBoundary g d y.rep O}.Finite
UniformBombieriLang|90|(∃ e, Dominates e X)
VojtaConjecture|325|lD.truncatedCount P S / finrank ℚ k
UniformMordellCountSharp|91|ENat.card C.Point ≤ G (C.genus + finrank ℚ F)
EffectiveMordellSharp|105|^ 2 ^ 420 * (H + fieldTerm K)
TorsionConjecture|43|(ack 6 (g + 9) * d) ^ ack 6 (g + 9)
TorsionConjecture|68|∀ e : Algebraic →+* ℂ, e y = starRingEnd ℂ (e x)
TorsionConjecture|71|(∀ x, IsCM x → s x = x) → arithmeticAction s P = P
LangSilvermanConjecture|359|c.canon P ≤ T
HeightConjecture|225|StableNeronHeightWith
ShafarevichVarieties|227|∃ T : Finset (Ideal
SerreUniformityQuestion|71|2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) * (2 + Nat.log 2 (discr F).natAbs) ^ 120
SerreUniformityQuestion|103|c * finrank ℚ F ^ 4 < p
ZilberPinkHeights|293|FinitelyGeneratedOfDegree D K
ZilberPinkHeights|367|Set (MvPolynomial κ ℂ)
ZilberPinkHeights|373|∃ η, AlgebraicOfSize b η
ZilberPinkHeights|380|Λ ≤ Γ
ZilberPinkHeights|381|CutOutOverIntegers D μ₀ θ b V →
ZilberPinkHeights|387|(N : ℤ) ∣ (γ.1 - 1) i j
ZilberPinkConjecture|151|OptFinite X 𝓕 SpecialSet ∧ AtypFinite
ZilberPinkConjecture|223|exponentialCharacter
ZilberPinkConjecture|301|∃ δ, CutOutInWeight
ZilberPinkConjecture|306|ack 26 (δ + s + 1)"""


def contracts(docs):
    for row in GUARDS.splitlines():
        name, number, expected = row.split("|", 2)
        require(expected in docs[name].decode().splitlines()[int(number) - 1], name + ":" + number)


def constant_ast(expression, index):
    """Specialize a natural-number expression without constructing an exponential tower."""
    def small(value):
        if type(value) is int:
            return value
        tag, base, exponent = value
        require(tag == "pow" and type(base) is int and type(exponent) is int
                and base.bit_length()*exponent <= 64, "oversized scalar operation")
        return base**exponent

    def visit(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return node.value
        if isinstance(node, ast.Name) and node.id == "t":
            return index
        require(isinstance(node, ast.BinOp), "constant grammar")
        left, right = visit(node.left), visit(node.right)
        if isinstance(node.op, ast.Pow):
            return ("pow", left, right)
        if isinstance(node.op, ast.Mult):
            return small(left) * small(right)
        require(isinstance(node.op, ast.Add), "unknown arithmetic operator")
        return small(left) + small(right)

    return visit(ast.parse(expression.replace("^", "**"), mode="eval").body)


def archive_constants(docs):
    relative = docs["AbcInequalityRelative"].decode().splitlines()
    fields = docs["AbcInequalityFields"].decode().splitlines()
    two = re.search(r"SlopeTwoWith \(fun t => (.+)\) \((.+)\)$", relative[53])
    require(two is not None, "slope-two definition")
    require(constant_ast(two[1], 0) == ("pow", 2, ("pow", 4096, 864)) and
            constant_ast(two[2], 0) == ("pow", 2, 60), "slope-two specialization")
    one = re.search(r"SlopeOneWith \(fun t => (.+?)\) \(fun t => (.+?)\) fun t => (.+)$", relative[56])
    require(one is not None, "slope-one definition")
    require([constant_ast(exp, 5) for exp in one.groups()] ==
            [("pow", 2, 57344), ("pow", 2, ("pow", 2, 458752)), ("pow", 2, 57344)],
            "direct Weber specialization")
    factor = re.search(r"tower 2 \((2 \^ 16 \* \(t \+ 2\))\)", fields[76])
    exponent = re.search(r"\^ (2 \^ \(2 \^ 13 \* \(t \+ 2\)\))\)", fields[77])
    require(factor and exponent, "all-fields degree cost")
    require(constant_ast(factor[1], 0) == 131072 and
            constant_ast(exponent[1], 0) == ("pow", 2, 16384), "Fields specialization")


def archimedean():
    # Rational majorants in the Kronecker limit formula. pi in (3,22/7).
    R = sp.Rational
    exp_lower = lambda x, n: sum(R(x)**i / math.factorial(i) for i in range(n + 1))
    require(3**2 * 3 > 5**2 and exp_lower(5, 7) > 100, "Fourier radius")
    require(exp_lower(12, 17) > 100000, "cusp radius")
    r = R(1, 100000)
    require(240*r/(1-16*r) < R(1, 2) and 24*r/(1-r) < R(1, 2), "E4 and Delta")
    require(4*R(1, 100)/(1-R(1, 100))**2 < 1, "Kronecker product tail")
    require(4*R(22, 7) < 13 and R(13, 6)+2+R(1, 2) < 5, "real zero intercept")


def cm(weber_offset=1728, lambda_degree=6):
    x, y, u, v, z = sp.symbols("x y u v z")
    cubic = z**3-3*x*z-2*y
    disc = sp.discriminant(cubic, z)
    require(sp.expand(disc-108*(x**3-y**2)) == 0 and 108*weber_offset == 432**2,
            "Weber cubic square discriminant")
    require(144**3 == 1728**2 and 16*432**2 == 1728**2, "Weierstrass j")
    numerator = 256*(u**2-u*v+v**2)**3
    denominator = u**2*v**2*(u-v)**2
    require(sp.gcd(numerator, denominator) == 1 and
            all(sp.Poly(p,u,v).is_homogeneous and sp.total_degree(p) == lambda_degree
                for p in (numerator, denominator)), "Legendre morphism")
    require(sum(abs(a) for a in sp.Poly(numerator,u,v).coeffs()) == 6912, "height norm")
    require(2*6*3 == 36 and 2**12 == 4096, "degree and slope-two base")
    require(1-sp.Rational(7, 6)*sp.Rational(5, 6) == sp.Rational(1, 36), "Weber absorption")
    require((2**13)*7 == 57344 and (2**16)*7 == 458752, "slope-one exponents")
    archimedean()


def powers_and_pencils(coefficient=3, exponents=(5, 7)):
    require(all((a + coefficient*b != c + coefficient*d) or (a,b) == (c,d)
                for a,b,c,d in itertools.product((-1,0,1), repeat=4)), "height-zero power sums")
    require(math.gcd(*exponents) == 1 and all(sp.isprime(p) for p in exponents), "section descent")
    # Independent monomial basis test at the two coprime covers; general proof uses lcm.
    p, q = exponents
    require(set(range(0, 4*p*q+1, p)) & set(range(0, 4*p*q+1, q)) ==
            set(range(0, 4*p*q+1, p*q)), "intersection of polynomial subrings")
    for m in exponents:
        require(-2 + 3*(1-sp.Rational(1,m)) > 0, "log divisor on squarefree leading cubics")
    x, y, t = sp.symbols("x y t")
    fold = 2*x*x+x
    require(sp.expand(fold.subs(x,-x-sp.Rational(1,2))-fold) == 0, "rational folded collision")
    require(sp.factor(fold-fold.subs(x,y)) == (x-y)*(2*x+2*y+1), "integer fold injective")
    require(sp.gcd(x**3+y**3, sp.diff(x**3+y**3,x), x) == 1, "squarefree sample")
    require(sp.discriminant(x**4-t,x) != 0 and sp.degree(x**4-t,t) == 1, "Hilbert translate")
    require(sp.Poly(((x*x+y*y)**2+2).subs(y,0),x).is_irreducible, "quartic Hilbert example")
    form = x**3+3*y**5
    require(sp.expand(form.subs({x:t**5*x,y:t**3*y})-t**15*form) == 0, "weighted dilation")


def quadratic_counts():
    # Embedded quadratic fields correspond to signed squarefree radicands other than +1.
    for m in range(1, 65):
        primes = sorted(sp.factorint(m))
        radicands = {sign*math.prod(part) for k in range(len(primes)+1)
                     for part in itertools.combinations(primes,k) for sign in (-1,1)} - {1}
        discriminants = [n if n%4 == 1 else 4*n for n in radicands]
        allowed = [d for d in discriminants if all(m%p == 0 for p in sp.factorint(abs(d)))]
        require(len(allowed) <= 2**(1+len(primes)), "support count")
        for g in range(5):
            small = [p for p in primes if p <= 2**(g+1)]
            big = set(primes)-set(small)
            require(2**(len(big)*(g+1)) <= math.prod(big)
                    and len(small) <= 2**(g+1), "all-epsilon prime split")


def commutator_group(p):
    # Left multiplication by the two conjugation commutators modulo p.
    seen = {(1, 0, 0, 1)}
    pending = list(seen)
    while pending:
        a, b, c, d = pending.pop()
        for row in (((a-2*c)%p, (b-2*d)%p, c, d), (a, b, (c-2*a)%p, (d-2*b)%p)):
            if row not in seen:
                pending.append(row)
                seen.add(row)
    require(len(seen) == p*(p*p-1) and all((a*d-b*c)%p == 1 for a,b,c,d in seen),
            "SL2 in CM-fixing subgroup")


def optimal_covers():
    """Enumerate finite incidence structures with least special hulls on three atoms."""
    def le(x, y):
        return (x & y) == x

    covered = 0
    for labels in itertools.product(range(3), repeat=6):
        sub = [x for x in range(1,7) if labels[x-1]] + [7]
        special = [x for x in range(1,7) if labels[x-1] == 2] + [7]
        hulls = {x: [h for h in special if le(x,h) and
                     all(le(h,s) for s in special if le(x,s))] for x in sub}
        if not all(hulls.values()):
            continue
        dim = {}
        for x in sub:
            dim[x] = max([0]+[dim[y]+1 for y in dim if le(y,x)])
        defect = {x: dim[hulls[x][0]]-dim[x] for x in sub}
        for ambient in special:
            for v in (v for v in sub if le(v,ambient)):
                below = [x for x in sub if le(x,v)]
                opt = {x for x in below if all(defect[x]<defect[y] for y in below if x!=y and le(x,y))}
                atypical = set()
                for t in (t for t in special if le(t,ambient)):
                    inter = [x for x in below if le(x,t)]
                    atypical.update(x for x in inter if dim[v]+dim[t]<dim[x]+dim[ambient]
                                    and not any(x!=y and le(x,y) for y in inter))
                for x in atypical:
                    require(any(le(x,y) for y in opt & atypical), "optimal atypical cover")
                    covered += 1
    require(covered > 0, "nonvacuous atypical cases")


def count_and_geometry(cutoff=252500, weight=2):
    x, y = sp.symbols("x y")
    a, b, c, u, v, w = sp.symbols("a b c u v w")
    Q = a*x*x+b*x*y+c*y*y+u*x+v*y+w
    det = 4*a*c-b*b
    U, V = 2*a*x+b*y+u, b*x+2*c*y+v
    require(sp.expand(c*U**2-b*U*V+a*V**2-det*(Q-w)-(c*u**2-b*u*v+a*v**2)) == 0,
            "definite quadratic completion")
    require(2**20-(cutoff*4+8) == 38568 and cutoff*8+8 > 2**20+12, "Serre degree split")
    require((5).bit_length()-1 == 2 and 4**120 == 2**240
            and 2**20 > cutoff*4+8+8, "quadratic discriminant control")
    s = sp.sqrt(2)
    X, Y = 1+s, 2+s
    slope = (3*X**2-1)/(2*Y)
    require(sp.simplify(Y**2-X**3+X) == 0 and sp.simplify(slope**2-2*X) == 1 and
            sp.simplify(slope*(X-1)-Y) == 0, "totally real point of order four")
    sig = sp.diag(1,-1)
    for unit in (sp.Matrix([[1,1],[0,1]]), sp.Matrix([[1,0],[1,1]])):
        require(sig*unit*sig*unit.inv() == unit**-2, "conjugation commutator")
    for p in (5,7):
        commutator_group(p)
    quadratic_counts()
    # Two primitive cubic characters modulo 91 in additive character coordinates.
    kernels = [{(i,j) for i,j in itertools.product(range(3),repeat=2) if (i+s*j)%3 == 0}
               for s in (1,-1)]
    require(kernels[0] != kernels[1] and all(len(k)==3 for k in kernels), "two cubic kernels")
    z, t = sp.symbols("z t")
    ad = lambda x,y: sp.Matrix([[0,0],[-weight*y,weight*x]])
    A, B = ad(1,0), ad(0,1)
    require(A*B-B*A == weight*B and sp.diag(4,0) ==
            sp.Matrix([[sp.trace(p*q) for q in (A,B)] for p in (A,B)]), "mixed Lie datum")
    mu = sp.Matrix([-sp.Rational(1,2),z])
    frame = sp.Matrix([2*z,1])
    require(ad(*mu).T*frame == -frame and
            (sp.eye(2)+ad(0,t)).T*frame == sp.Matrix([2*(z-t),1]), "mixed character frame")
    require((sp.eye(2)+ad(0,z))*sp.Matrix([-sp.Rational(1,2),0]) == mu, "mixed domain")
    require(sp.exp(-4*sp.pi*sp.I*sp.Rational(1,2)) == 1, "integral character period")


# Proof register at the reference commit, with conjunctions kept intact.
RULES = """R1 AbcInequalityRelative AbcInequalityFields
R2 EffectiveMordell MordellPlaneCurves
R3 SzpiroConjectureSharp SzpiroConjecture
R4 EffectiveFaltingsCosets EffectiveFaltings
R5 UniformMordellCountSharp UniformMordellCount
R6 ArtinHolomorphy DedekindConjecture
R7 EffectiveSubspace EffectiveRidout
R8 MordellPlaneCurves EffectiveMordell
R9 UniformBombieriLang UniformMordellCount
R10 EffectiveSubspace FueterPolyaExplicit
E08 BombieriLangConjecture BombieriLangHeights BombieriLangHypersurface
E09 AbcInequalityFields AbcInequalityRationals SzpiroConjectureSharp
R11 EffectiveSubspace SkolemProblem
R12 EffectiveSubspace SkolemPositivity
Q1 AbcInequalityFields AbcInequalityRationals
Q2 VojtaConjecture AbcInequalityRationals
Q3 SharpMordellConjecture AbcInequalityRationals
Q4 SzpiroConjecture AbcInequalityRationals
Q5 EffectiveRidout EffectiveRoth
Q6 EffectiveMordellSharp EffectiveMordell
Q7 SkolemPositivity SkolemProblem
Q8 FourTermEquation FueterPolyaExplicit
Q9 FueterPolyaConjecture FueterPolyaExplicit
Q10 ShafarevichVarieties EffectiveShafarevich
Q11 BombieriLangHeights BombieriLangHypersurface
Q12 EffectiveFaltings EffectiveMordell
Q13 VojtaConjecture EffectiveMordell
Q14 HeightConjecture AbcInequalityRationals
Q15 HeightConjecture EffectiveShafarevich
Q16 EffectiveShafarevich EffectiveMordell
Q17 VojtaConjecture UniformMordellCount UniformMordellCountSharp
Q18 BombieriLangHeights UniformMordellCount UniformMordellCountSharp
Q19 BombieriLangHeights EffectiveShafarevich
Q20 VojtaConjecture EffectiveShafarevich
Q21 VojtaConjecture EffectiveRidout
Q22 VojtaConjecture UniformMordellCount
Q23 BombieriLangHeights UniformMordellCount
Q24 BombieriLangConjecture UniformMordellCountSharp
Q25 BombieriLangHypersurface UniformMordellCountSharp
Q26 VojtaConjecture FueterPolyaExplicit"""


def closure(seeds, edges):
    known = set(seeds)
    while True:
        more = {target for source, target in edges if source <= known}
        if more <= known:
            return known
        known.update(more)


def basis(nodes, edges, expected):
    singles = {n: closure({n},edges) & nodes for n in nodes}
    blocks = {frozenset(m for m in singles[n] if n in singles[m]) for n in nodes}
    needed = [b for b in blocks if not (b & closure(nodes-b,edges))]
    representatives = {min(b) for b in needed}
    require(len(needed) == expected and nodes <= closure(representatives,edges), "matching generator bounds")
    return representatives


def graphs(docs, extra=None):
    exact, free = [], []
    for line in RULES.splitlines():
        label, *premises, target = line.split()
        edge = (set(premises),target)
        free.append(edge)
        if not label.startswith("Q"):
            exact.append(edge)
    if extra:
        free.append(extra)
    nodes = set(docs)
    require(all(p <= nodes and t in nodes for p,t in free), "archive rule domain")
    require(len(exact) == 14, "exact register")
    # Proper clauses can be derived, but only whole archive files can be seeds.
    fueter = "FueterPolyaConjecture"
    parts = {"pairing", "notOnto", "printedPower", "signed", "rational"}
    clauses = [({fueter}, k) for k in parts] + [(parts, fueter)]
    clauses += [({"PolynomialValues"}, k) for k in ("pairing","notOnto")]
    clauses += [({"EffectiveSubspace"}, "printedPower")]
    clauses += [({k}, "rational") for k in ("VojtaConjecture","BombieriLangConjecture","UniformBombieriLang")]
    clauses += [({"BombieriLangConjecture"}, "signedSquarefree")]
    for edges, expected in ((exact,29),(free,24)):
        strengthened = edges + clauses
        other_files = nodes-{fueter}
        require(parts - closure(other_files,strengthened) == {"signed"}, "unique missing Fueter clause")
        require(basis(nodes,strengthened,expected) == basis(nodes,edges,expected), "clause-aware basis")
        basis(nodes,strengthened+[(set(),"signed")],expected-1)
    return basis(nodes,exact,29), basis(nodes,free,24)


def rejects(fn, label):
    try:
        fn()
    except ValueError:
        return
    raise RuntimeError("accepted mutation: " + label)


def selftest(raw, docs):
    changed = dict(docs)
    name = "ZilberPinkHeights"
    changed[name] = changed[name].replace("CutOutOverIntegers D μ₀ θ b V →".encode(), b"True ->")
    wrong_power = dict(docs)
    wrong_power["AbcInequalityRelative"] = docs["AbcInequalityRelative"].replace(b"^ 864",b"^ 863")
    cases = [
        ("tar byte", lambda: read_archive(bytes([raw[0]^1])+raw[1:])),
        ("missing member", lambda: check_tree({k:v for k,v in docs.items() if k!=name})),
        ("Git tree pin", lambda: check_tree(changed)),
        ("mixed algebraicity gate", lambda: contracts(changed)),
        ("printed tower AST", lambda: archive_constants(wrong_power)),
        ("Weber offset", lambda: cm(1729)),
        ("wrong projective degree", lambda: cm(lambda_degree=5)),
        ("power-sum collision", lambda: powers_and_pencils(2)),
        ("noncoprime section covers", lambda: powers_and_pencils(exponents=(5,5))),
        ("quadratic cutoff", lambda: count_and_geometry(252501)),
        ("mixed root weight", lambda: count_and_geometry(weight=1)),
        ("partial rational clause as whole file", lambda: graphs(docs,({"BombieriLangConjecture"},"FueterPolyaConjecture"))),
        ("CM real zeros as universal ERH", lambda: graphs(docs,({"AbcInequalityFields"},"ExtendedRiemannHypothesis"))),
    ]
    for label, fn in cases:
        rejects(fn,label)
    return len(cases)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    start = perf_counter()
    raw = ARCHIVE.read_bytes()
    docs = read_archive(raw)
    check_tree(docs)
    contracts(docs)
    archive_constants(docs)
    cm()
    powers_and_pencils()
    count_and_geometry()
    optimal_covers()
    exact, free = graphs(docs)
    mutations = selftest(raw,docs) if args.selftest else 0
    print(f"41 blobs / 314896 bytes / 7424 lines; {len(GUARDS.splitlines())} source contracts")
    print("CM, pencils, values, field counting, torsion, Serre, mixed datum: finite certificates passed")
    print(f"K_qual={len(free)} K_exact={len(exact)}; {mutations} mutations rejected; {perf_counter()-start:.3f}s in process")


if __name__ == "__main__":
    main()
