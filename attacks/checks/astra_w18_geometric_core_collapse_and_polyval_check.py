"""Finite certificates for Frontier 11. The only data file is the frozen TAR."""

import argparse
import hashlib
import io
import re
import tarfile
import time
from fractions import Fraction
from pathlib import Path

import sympy as sp


TAR = Path(__file__).resolve().parents[1] / 'wave-15r/statements_only.tar'
SHA = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
TREE = '8c3d5478ea29beb686fda26c93088e09b2f1e045'
V, H, U, B = 'VojtaConjecture', 'HeightConjecture', 'UniformBombieriLang', 'BogomolovMiyaokaYau'
C, L, M = 'BombieriLangConjecture', 'BombieriLangHeights', 'SharpMordellConjecture'
E, F, S, A = 'EffectiveMordellSharp', 'EffectiveFaltingsCosets', 'ShafarevichVarieties', 'LangSilvermanConjecture'
P, FP, SUB = 'PolynomialValues', 'FueterPolyaConjecture', 'EffectiveSubspace'
CORE = {V, H, U, B, C, L, M, E, F, S, A}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def git_hash(kind, data):
    return hashlib.sha1(kind + b' ' + str(len(data)).encode() + b'\0' + data).digest()


def check_tree(docs):
    data = b''.join(b'100644 ' + name.encode() + b'.lean\0' + git_hash(b'blob', body)
                    for name, body in sorted(docs.items()))
    need(git_hash(b'tree', data).hex() == TREE, '41-file source tree')
    need((len(docs), sum(map(len, docs.values())), sum(x.count(b'\n') for x in docs.values()))
         == (41, 314896, 7424), 'source census')


def archive(raw):
    need(len(raw) == 346624 and hashlib.sha256(raw).hexdigest() == SHA, 'TAR pin')
    docs = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode='r:') as members:
        for item in members:
            if item.isdir() and item.name == 'statements_only':
                continue
            match = re.fullmatch(r'statements_only/([A-Za-z0-9]+)\.lean', item.name)
            need(match and item.isfile() and match[1] not in docs, 'member layout')
            docs[match[1]] = members.extractfile(item).read()
    check_tree(docs)
    return docs


# Relative namespace labels disambiguate the two General/Special/Hyperbolic triples.
GROUPS = {
    V: {'Statement': 'vojtaExplicit vojtaBothDegrees'},
    H: {'Statement': 'StableHeightWith StableNeronHeightWith DegreeIsStable SlopeSharp AllVarietiesOccurInFamilies'},
    U: {'Statement': 'Uniform Lang Count'},
    B: {'Statement': 'ComputableBounds SectionIdentities DegreeIdentities NodeIdentities RankEq FibreIdentities GlobalModel'},
    C: {'Statement': 'BombieriLangBound LangVojtaFiniteness', 'BombieriLangBound': 'BombieriLang BombieriLangWith',
        'LangVojtaFiniteness': 'LangVojtaGenerated HyperbolicFinite'},
    L: {'Statement': 'WithForms FromEquations ExplicitlyComputed', 'WithForms': 'LangVojtaWith LogFormsAreDivisorial',
        'FromEquations': 'ProjectiveHeights.Level ProjectiveHeights.General ProjectiveHeights.Special ProjectiveHeights.Hyperbolic LogarithmicHeights.General LogarithmicHeights.Special LogarithmicHeights.Hyperbolic',
        'ExplicitlyComputed': 'HyperbolicAlgorithm'},
    M: {'Statement': 'ExplicitInequalities SharpInequality Comparisons ExplicitConstantsForm AckermannBounds AuxiliaryInequalities Families Rings',
        'ExplicitInequalities': 'SharpMordellExplicit SharpMordellAllWith', 'SharpInequality': 'PsiExists SharpMordellAll FiniteBad',
        'Comparisons': 'Complete Comparable PsiOfOne SharpMordellAllWith', 'ExplicitConstantsForm': 'DiscIsPsi SharpMordellDisc DiscsOfWeil Least',
        'AckermannBounds': 'SharpMordellWith DiscMordell HeightAckermannBounds CanonicalAckermannBounds DivisorAckermannBounds',
        'AuxiliaryInequalities': 'WeilOfDiscs PsiFibre SharpMordell',
        'Families': 'PointedHeight DivisorForms SplittingProperties', 'Rings': 'PointHeightDiagonal PairHeightDiagonal'},
    E: {'Statement': 'Special AllDegrees', 'Special': 'SmoothPlane Superelliptic', 'AllDegrees': 'Mordell Siegel'},
    F: {'Statement': 'ExplicitWith AckermannBounds CutOutInWeight', 'AckermannBounds': 'OffCosetsWith CosetListWith',
        'CutOutInWeight': 'OffCutCosetsWith'},
    S: {'Statement': 'Hypersurfaces Varieties', 'Hypersurfaces': 'Count Szpiro', 'Varieties': 'General'},
    A: {'Statement': 'LangSilverman OverGround HeightGap'},
    P: {'Statement': 'FewValues Sectors', 'FewValues': 'FewIfBelow', 'Sectors': 'DegreeTwo SectorPacking'},
}


def declaration(doc, name):
    match = re.search(r'(?m)^def ' + re.escape(name) + r'(?=\s|:)[^\n]*(?:\n(?!\s*\n)[ \t]+[^\n]*)*', doc)
    need(match, 'missing declaration ' + name)
    return match[0].split(':=', 1)[1].strip()


def split_and(body):
    chunks, start, depth = [], 0, 0
    for i, c in enumerate(body):
        if c in '([{':
            depth += 1
        elif c in ')]}':
            depth -= 1
        elif c == '∧' and depth == 0:
            chunks.append(body[start:i].strip())
            start = i + 1
    need(depth == 0, 'unbalanced conjunction')
    return [*chunks, body[start:].strip()]


def short_clause(clause):
    # The first family clause starts with a universal binder and a stability guard.
    if clause.startswith('(∀ g n : ℕ,'):
        return re.search(r'Arithmetic\.SmoothCurve\.(\w+)', clause)[1]
    name = re.match(r'\(*([A-Za-z][A-Za-z0-9_.]*)', clause)[1].split('.')
    return '.'.join(name[-2:]) if any(s in name for s in ('ProjectiveHeights', 'LogarithmicHeights')) else name[-1]


def tag(file, leaf):
    return file if leaf == 'Statement' else file + '/' + leaf


def conjunction(parent, children):
    need(len(children) == len(set(children)), 'duplicate clause of ' + parent)
    return [*((frozenset({parent}), child) for child in children), (frozenset(children), parent)]


def wrappers(docs):
    edges = []
    for file, groups in GROUPS.items():
        for name, expected in groups.items():
            parts = split_and(declaration(docs[file], name))
            labels = [short_clause(part) for part in parts]
            need(labels == expected.split(), 'clause order ' + file + '.' + name)
            # Keep separate instantiations of one predicate in different wrappers.
            children = [tag(file, label) for label in labels]
            if file == M and name in ('ExplicitInequalities', 'Comparisons'):
                which = 'row19' if name == 'ExplicitInequalities' else 'nested24'
                need(('ack 19' if which == 'row19' else 'nestedBound 24') in parts[-1], 'psi constant')
                children[-1] += '.' + which
            if file == F and name == 'AckermannBounds':
                children = [tag(F, 'Off17'), tag(F, 'List18')]
            edges.extend(conjunction(tag(file, name), children))
    parts = split_and(declaration(docs[F], 'ExplicitWith'))
    keys = ['Computable', 'ack (12 + j)', 'AdditionLawsExist', 'OffCosetsWith', 'CosetsUniform', 'CosetListWith']
    need(len(parts) == 6 and all(keyword in part for keyword, part in zip(keys, parts)), 'explicit coset package')
    edges.extend(conjunction(tag(F, 'ExplicitWith'), [tag(F, s) for s in 'Comp Cap Addition Off5 Uniform4 List6'.split()]))
    return edges


# Guards below attach the semantic bridges to the quantified TAR endpoints.
GUARDS = {
    V: {312: 'Data.exceptional', 314: 'MvPolynomial (Fin V.dim) ℤ', 342: 'finrank k F ≤ r',
        345: 'Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot F)', 350: '∀ r : ℕ, ∃ Z',
        355: '∃ (Z : Closeds V.X) (B : ℕ)', 359: 'C * Real.log (2 * finrank ℚ F) ^ B'},
    C: {55: 'PointsNotDense', 108: '[NumberField F]', 143: 'V.M + m ≤ g', 147: 'logHeight x / finrank ℚ F',
        176: 'Differentiable ℂ f', 193: 'OffBoundary', 203: 'IsLogOn g d x O', 206: '(⊤ : IntermediateField ℚ k).FG',
        208: '∃ (G : MvPolynomial', 209: '∀ (F : Type)', 211: 'OffBoundary g d y.rep O}.Finite', 218: 'ack 17 (g + 5)'},
    L: {103: '∀ b q, ∃', 158: 'P.logJacobian u ^ m', 198: 'IsDivisorial ℚ X.n O', 312: 'm ≤ g',
        315: 'G g * count', 317: 'IsGeneralType ℚ X.K X.n', 323: '¬ IsGeneralType', 327: 'NoEntireCurve',
        329: 'G (g + finrank ℚ F)', 355: 'LogGeneral X B e', 363: '¬ LogGeneral', 369: 'HyperbolicModulo',
        402: 'Partrec f', 404: 'c • y ∈ zerosOf', 406: '∃ C ∈ f', 408: 'logHeight y ≤ C'},
    U: {43: 'IsDiscreteValuationRing', 72: 'W ≠ ⊥ ∧ GeneralType', 88: 'ack 23', 90: 'P.totalDegree ≤ B',
        92: '∀ e, ¬ Dominates e Z', 95: '(points K X).encard ≤ B'},
    M: {27: 'y p.1 - y p.2', 74: 'Computable (nestedBound 22)', 75: 'PointHeightAt g s', 186: 'Algebra.FormallyUnramified O',
        196: 'I ≠ ⊥ → I.IsRadical', 197: 'finrank F (A ⧸ I) = n', 201: 'DivisorHeightAt g n s',
        203: 'PairHeightWith (nestedBound 23)', 372: 'def bound', 391: 'def LineHeightWith', 438: 'C.mass σ m',
        549: 'Function.Injective y', 620: 'finrank ℚ F', 625: 'finrank ℚ F ≤ r', 628: 'IsPsiHeight 0 4',
        649: 'P.DiscLe h → w ≤ h + c', 651: 'P.DiscLe (w + c)', 667: 'HeightAckermannBounds', 668: 'ack 16',
        673: 'CanonicalAckermannBounds', 676: 'DivisorAckermannBounds', 696: 'Fin N → WeilFamily',
        744: 'P.conductor + G s', 768: 'DiscMordell fun s => ack 19 (s + 5)'},
    E: {26: '3 ≤ a * (N - 1)', 66: '2 ≤ g ∧ Genus Ω g', 76: '2 * 10 ^ 8 * d', 83: '4 * 10 ^ 15 * d',
        93: '1 < v.1 x ∨ 1 < v.1 y', 101: '(1 + Real.log (finrank ℚ K)) ^ 2 ^ 55',
        105: '(δ : ℝ) ^ 2 ^ 420 * (H + fieldTerm K)', 108: '2 < 2 * g + n', 111: ' / finrank ℚ K + fieldTerm K)'},
    F: {65: 'G^[G^[99] b] b', 240: 'AlgOfSize g', 258: 'P - Q ∈ H', 259: 'finrank F F\' ≤ A g', 281: 'Infinite H',
        307: 'Infinite H', 316: 'c.IsLawOn X law', 405: 'c.IsCutOut (e g) H', 406: 'c.IsCutOut (e g) ((P * ·)',
        416: 'jump^[5]', 417: 'jump^[4]', 418: 'jump^[6]', 421: 'ack 17', 422: 'ack 18', 426: '(g + 2) ^ (2 * (g + 2) ^ 2)'},
    H: {153: 'RegularOn', 196: 'DegreeBelow', 221: '/ 2 + 1 / (n + 1', 229: '𝒩.IsNeron ∨ IsProper',
        289: '↔ stableHeight m ≤ H', 292: 'IsGLB', 295: 'a < g / 2', 304: 'ack 28'},
    A: {53: 'InLogLattice', 56: 'K\'ˣ', 82: '⨆ (O : ValuationSubring', 90: 'relFaltingsHeight', 322: 'Generates',
        337: '≤ H', 340: 'ω.relFaltingsHeight ≤', 355: 'B * c.canon P', 359: '((B * T).sqrt + 1) ^ r', 372: 'c.reg P'},
    S: {49: 'Computable G', 52: 'coeff α', 56: 'Real.exp', 117: 'P.IsPrime', 137: 'IntermediateField.adjoin',
        164: 'IsGeneral', 185: "Local K x O = Local K x' O", 188: 'BirationalTypes.Regular', 190: 'O.valuation (ψ i)',
        195: "SameModel K x x'", 197: 'IsCanonicallyPolarised', 200: 'SameModel K x ψ',
        202: 'IsGeneral 2 d I', 206: 'n = 2 ∧ IsMinimalSurface', 221: 't : Fin (n + 1)', 223: 'χ.totalDegree ≤ κ',
        226: 'Birational K I J', 228: 'Isomorphic I J'},
    B: {194: 'SectionIdentities', 201: 'DegreeIdentities', 229: 'NodeIdentities', 271: 'RankEq', 274: 'FibreIdentities',
        284: 'nu C l ≠ 0}.Finite', 285: 'κ ≤', 286: 'δ ≤', 287: 'κ ≤', 288: 'δ ≤', 301: 'IsStable', 313: 'Computable A'},
    P: {19: '∀ T : Finset ℚ', 20: 'Real.sqrt (Real.log N)', 22: 'BddBelow', 30: 'α * z.1',
        39: 's ≤ θ ∧ θ ≤ t', 41: 'MvPolynomial (Fin 2) ℝ', 42: 'ℤ × ℤ', 43: '→ f.totalDegree = 2'},
    'EffectiveMordell': {51: '(15 * δ * d : ℝ)', 107: 'PlaneGenus'},
    'EffectiveShafarevich': {95: '8 * C.genus - 8'}, 'SzpiroConjecture': {84: 'logMinDisc W ≤', 185: 'conductor', 190: 'ConstantComputable'},
    'AbcInequalityFields': {47: 'logarithmicRadical x + log', 78: '(1 + Real.log (finrank ℚ F))'},
    'ZilberPinkConjecture': {265: 'Optimal', 302: 'OptimalWithin'},
}


def contracts(docs):
    for name, rows in GUARDS.items():
        lines = docs[name].splitlines()
        for index, phrase in rows.items():
            need(phrase in lines[index-1], f'{name} line {index}')
    for name in ('archSqNorm', 'RegularOn', 'smoothMultipliers', 'DegreeBelow'):
        need(declaration(docs[H], name) == declaration(docs[A], name), 'shared formula ' + name)


def ack_seed(docs):
    source = docs[F]
    # Upper bound one evaluation, counting repeated calls separately. Replace
    # the monotone finite sum by (k+1) times its last term before counting.
    calls = {
        'constantSizeC': [], 'comparisonConstant': [], 'comparisonConstantDiagonal': ['comparisonConstant'],
        'auxiliaryConstant': [], 'primitiveElementConstant': [], 'normFormConstant': [], 'cRel': [],
        'blockSize': ['cRel', 'normFormConstant', 'primitiveElementConstant'],
        'constantM': ['comparisonConstantDiagonal', 'auxiliaryConstant'],
        'constantC': ['constantM', 'constantSizeC', 'constantSizeC'], 'constantH': ['constantC'],
        'derivativeConstant': ['constantH'], 'constantZero': ['derivativeConstant'],
        'baseBound': ['blockSize', 'blockSize', 'constantZero'],
    }
    costs = {}
    for name, nested in calls.items():
        body = declaration(source, name)
        literals = [int(x) for x in re.findall(r'\b\d+\b', body)]
        need(max(literals, default=0) <= 100000, 'elementary seed literals')
        costs[name] = sum(body.count(op) for op in ('^', '*', '+')) + sum(costs[call] for call in nested)
    need('F^[99]' not in declaration(source, 'baseBound') and '∑ j ∈ Finset.range (k + 1)' in declaration(source, 'baseBound'), 'finite monotone sum')
    need('jump^[7]' in declaration(source, 'vojtaBound') and 'constantZero blockSize' in declaration(source, 'vojtaConst'), 'seven seed jumps')
    height = 3 + 2 * (costs['baseBound'] + 4)
    need(height < 1000 and 2**16 > 1000 + 4 + 3*99, 'Ackermann induction slack')
    return height


# Each line is a conjunction of archive files followed by its conclusion.
EXACT = '''AbcInequalityRelative AbcInequalityFields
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
EffectiveSubspace SkolemPositivity'''
FREE = '''AbcInequalityFields AbcInequalityRationals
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
VojtaConjecture FueterPolyaExplicit'''


def edge(*ends):
    return frozenset(ends[:-1]), ends[-1]


def inherited(nodes, free):
    rows = EXACT.splitlines() + (FREE.splitlines() if free else [])
    need(all(set(row.split()) <= nodes for row in rows), 'inherited source labels')
    need(len(rows) == (40 if free else 14), 'inherited hyperedges')
    edges = [edge(*row.split()) for row in rows]
    signed = [tag(FP, s) for s in ('pairing', 'notOnto', 'signed', 'rational', 'power')]
    edges += conjunction(FP, signed)
    edges += [edge(P, signed[0]), edge(P, signed[1]), edge(C, signed[2]), edge(SUB, signed[4])]
    edges += [edge(source, signed[3]) for source in (C, U, V)]
    return edges


SHARP_REDUCED = ('FiniteBad Complete DiscsOfWeil DiscMordell HeightAckermannBounds CanonicalAckermannBounds '
                 'DivisorAckermannBounds WeilOfDiscs PsiFibre SplittingProperties PointAt22 PairWith23').split()
SHARP_GEOMETRY = {'FiniteBad', 'Complete', 'PsiFibre', 'SplittingProperties'}


def internal_edges(free):
    edges = conjunction(M, [tag(M, label) for label in SHARP_REDUCED])
    for diagonal, comp, arithmetic in [('PointHeightDiagonal', 'Computable22', 'PointAt22'),
                                        ('PairHeightDiagonal', 'Computable23', 'PairWith23')]:
        edges += conjunction(tag(M, diagonal), [tag(M, comp), tag(M, arithmetic)])
        edges.append(edge(tag(M, comp)))
    for label in SHARP_GEOMETRY:
        edges.append(edge(tag(M, label)))
    for line in ['WeilOfDiscs DiscsOfWeil Comparable', 'Comparable SplittingProperties PsiOfOne',
                 'Complete WeilOfDiscs DiscMordell Least', 'WeilOfDiscs DiscsOfWeil Least SplittingProperties DiscIsPsi',
                 'DiscIsPsi Complete SplittingProperties PsiExists', 'DiscIsPsi Complete DiscMordell Least SharpMordellAllWith.row19',
                 'SharpMordellAllWith.row19 SharpMordellAllWith.nested24', 'SharpMordellAllWith.row19 SharpMordellAll',
                 'DiscIsPsi DiscMordell Least SharpMordellExplicit', 'DiscMordell Least SharpMordellDisc',
                 'PsiOfOne SharpMordellAllWith.row19 SharpMordellWith', 'PsiOfOne SharpMordellAll SharpMordell',
                 'WeilOfDiscs DiscMordell SplittingProperties PointedHeight', 'DivisorAckermannBounds DivisorForms']:
        edges.append(edge(*(tag(M, label) for label in line.split())))
    if free:
        edges.append(edge(tag(M, 'PairWith23'), tag(M, 'PointAt22')))
        edges.append(edge(tag(F, 'OffCutCosetsWith'), tag(F, 'Off5')))
    edges += conjunction(tag(S, 'General'), [tag(S, x) for x in ('Equation', 'BirationalList', 'RigidList')])
    edges += [edge(tag(S, 'BirationalList'), tag(S, 'RigidList')), edge(tag(S, 'Equation'), tag(S, 'GeometricList'))]
    edges += conjunction(tag(A, 'OverGround'), [tag(A, x) for x in ('OverPoint', 'OverSmall', 'OverReg')])
    edges += conjunction(tag(A, 'HeightGap'), [tag(A, x) for x in ('Gap', 'Count')])
    edges += [edge(tag(A, 'OverSmall'), tag(A, 'OverPoint')), edge(tag(A, 'OverSmall'), tag(A, 'Gap'), tag(A, 'OverReg'))]
    edges += [edge(tag(B, x)) for x in ('SectionIdentities', 'DegreeIdentities', 'NodeIdentities', 'RankEq', 'FibreIdentities', 'GlobalModel')]
    edges += [edge(tag(H, x)) for x in ('DegreeIsStable', 'SlopeSharp', 'AllVarietiesOccurInFamilies')]
    edges.append(edge(tag(H, 'StableHeightWith'), tag(H, 'DegreeIsStable'), tag(H, 'StableNeronHeightWith')))
    edges.append(edge(tag(M, 'DiscMordell'), tag(M, 'WeilOfDiscs'), tag(E, 'FixedPresentation')))
    return edges


def frontier(docs, free, specialization=True, heights_persistence=True, brody=True):
    edges = wrappers(docs)
    edges += internal_edges(free)
    named = [(U, 'Lang', U, 'Count'), (U, 'Uniform', C, 'BombieriLang'), (V, 'vojtaBothDegrees', C, 'BombieriLang'),
             (C, 'LangVojtaGenerated', C, 'BombieriLang'),
             (L, 'ProjectiveHeights.Hyperbolic', L, 'HyperbolicAlgorithm'), (S, 'Szpiro', S, 'Count'),
             (F, 'OffCutCosetsWith', F, 'Off17'), (P, 'DegreeTwo', P, 'SectorPacking'),
             (V, 'vojtaBothDegrees', P, 'DegreeTwo'), (C, 'LangVojtaGenerated', P, 'DegreeTwo'),
             (C, 'LangVojtaGenerated', FP, 'signed')]
    if specialization:
        named.append((V, 'vojtaBothDegrees', C, 'LangVojtaGenerated'))
    if heights_persistence:
        named.extend((L, leaf, C, 'LangVojtaGenerated') for leaf in ('ProjectiveHeights.Level', 'LogarithmicHeights.General'))
    if brody:
        named.append((L, 'ProjectiveHeights.Hyperbolic', C, 'HyperbolicFinite'))
    if free:
        named += [(U, 'Lang', U, 'Uniform'), (L, 'ProjectiveHeights.General', L, 'ProjectiveHeights.Special'),
                  (L, 'LogarithmicHeights.General', L, 'LogarithmicHeights.Special'),
                  (L, 'LogarithmicHeights.General', L, 'ProjectiveHeights.General'),
                  (L, 'LogarithmicHeights.Hyperbolic', L, 'ProjectiveHeights.Hyperbolic'),
                  (L, 'ProjectiveHeights.General', C, 'BombieriLangWith')]
        edges += [edge(V, tag(C, 'BombieriLangWith')), edge(V, tag(L, 'LangVojtaWith')),
                  edge(V, tag(L, 'ProjectiveHeights.Level')),
                  edge('AbcInequalityFields/SharpFixedDegree', 'AbcInequalityRationals', 'SzpiroConjecture'),
                  edge(V, tag(E, 'SiegelFixedDegree')), edge('EffectiveMordell', tag(E, 'MordellFixedDegree')),
                  edge(H, 'AbcInequalityFields/SharpFixedDegree'), edge(M, 'AbcInequalityFields/SharpFixedDegree'),
                  edge('EffectiveMordell', tag(E, 'SmoothPlane')), edge('EffectiveMordell', tag(E, 'Superelliptic'))]
    edges.extend(edge(tag(f, s), tag(g, t)) for f, s, g, t in named)
    edges.append(edge(tag(F, 'Cap'), tag(F, 'List6'), tag(F, 'List18')))
    edges += [edge(tag(f, n)) for f, n in ((L, 'LogFormsAreDivisorial'), (F, 'Comp'), (F, 'Cap'), (F, 'Addition'))]
    return edges


def closure(seeds, edges):
    known = set(seeds)
    while True:
        ready = {out for before, out in edges if before <= known}
        if ready <= known:
            return known
        known.update(ready)


def basis(nodes, edges):
    # Only whole files may be seeds. A disjoint block that cannot be reached
    # from its whole-file complement requires at least one representative.
    reach = {n: closure({n}, edges) & nodes for n in nodes}
    blocks = {frozenset(v for v in reach[n] if n in reach[v]) for n in nodes}
    need(sum(map(len, blocks)) == len(nodes), 'mutual reachability partition')
    indispensable = [b for b in blocks if not (b & closure(nodes-b, edges))]
    reps = {min(b) for b in indispensable}
    need(nodes <= closure(reps, edges), 'matching constructive upper bound')
    return reps


def graph(docs):
    nodes = set(docs)
    four = {V, H, U, B}
    for free, old, new in ((True, 23, 22), (False, 28, 28)):
        inherited_edges = inherited(nodes, free)
        previous = basis(nodes, inherited_edges)
        rules = inherited_edges + frontier(docs, free)
        current = basis(nodes, rules)
        need((len(previous), len(current)) == (old, new), 'basis counts')
        need(current == (previous-{C} if free else previous), 'identity of removed seed')
        need((C in closure({V, L}, rules)) == free, 'whole Bombieri-Lang with two premises')
        need((C in closure({L}, rules)) == free, 'single-source Heights collapse')
        need(tag(C, 'LangVojtaGenerated') in closure({tag(L, 'ProjectiveHeights.Level')}, rules), 'vertical boundary persistence')
        got = closure(four, rules)
        need(got & CORE == four, 'four-input core closure')
        need(closure(four | {L}, rules) & CORE == four | {L} | ({C} if free else set()), 'core with Heights')
        need(tag(C, 'LangVojtaGenerated') in got and tag(C, 'HyperbolicFinite') not in got, 'field and analytic split')
        need(closure(nodes-{P}, rules) & {P, tag(P, 'DegreeTwo'), tag(P, 'SectorPacking'), tag(P, 'FewIfBelow')}
             == {tag(P, 'DegreeTwo'), tag(P, 'SectorPacking')}, 'unique polynomial leaf')
        need(closure(nodes-{C}, rules) >= {tag(C, 'BombieriLang'), tag(C, 'LangVojtaGenerated'), tag(C, 'HyperbolicFinite')}, 'other Bombieri-Lang leaves')
        need(FP in closure({V, P, SUB}, rules), 'new signed route')
        sharp_leaves = set(SHARP_REDUCED) - SHARP_GEOMETRY
        if free:
            sharp_leaves.remove('PointAt22')
        sharp_tags = {tag(M, x) for x in sharp_leaves}
        need(len(sharp_leaves) == (7 if free else 8) and M in closure(sharp_tags, rules), 'reconstruction of sharp wrappers')
        need(all(M not in closure(sharp_tags-{leaf}, rules) for leaf in sharp_tags), 'sharp core ablations in register')
        need(tag(A, 'OverReg') in closure({tag(A, 'OverSmall'), tag(A, 'Gap')}, rules), 'regulator input')
        need(tag(S, 'RigidList') in closure({tag(S, 'BirationalList')}, rules), 'rigid model list')
        equation_reach = closure({tag(S, 'Equation')}, rules)
        need(tag(S, 'GeometricList') in equation_reach and tag(S, 'BirationalList') not in equation_reach, 'descent boundary')
        need({tag(E, 'Mordell'), tag(E, 'Siegel')}.isdisjoint(got), 'all-degree field slots')
        if free:
            missing_log = {tag(L, 'LogarithmicHeights.General'), tag(L, 'LogarithmicHeights.Hyperbolic')}
            need(L in closure(four | missing_log, rules) and L not in got, 'two logarithmic leaves')
            need(all(L not in closure(four | {leaf}, rules) for leaf in missing_log), 'one logarithmic leaf alone')
            need(all('SzpiroConjecture' in closure({seed}, rules) for seed in (M, H)), 'fixed-degree slope to Szpiro')
            for switches in ({'specialization': False, 'heights_persistence': False}, {'brody': False}):
                broken = inherited_edges + frontier(docs, free, **switches)
                need(C not in closure({V, L}, broken) and basis(nodes, broken) == previous, 'essential bridge family')
            for switch in ('specialization', 'heights_persistence'):
                partial = inherited_edges + frontier(docs, free, **{switch: False})
                need(C in closure({V, L}, partial) and basis(nodes, partial) == current, 'independent persistence proof')
        print(('free' if free else 'exact') + f' {old} -> {new}; basis ' + ' '.join(sorted(current)))


def symbolic(offset=1, chain_degree=2, relative_power=1, diagonal_step=1, face_sign=1):
    x, y, t, m = sp.symbols('x y t m')
    # The trace dual retrieves rational coefficients in a nontrivial extension.
    trace = lambda f: sp.simplify(f.subs(y, sp.sqrt(t+1)) + f.subs(y, -sp.sqrt(t+1)))
    a, b = (t+3)/(t**2+2), (2*t**2-1)/(t+5)
    need(sp.cancel(trace((a+b*y)/2)-a) == 0, 'constant trace coefficient')
    need(sp.cancel(trace((a+b*y)*y/(2*(t+offset)))-b) == 0, 'second trace coefficient')
    vand = sp.Matrix([[i**j for j in range(5)] for i in range(5)])
    need(vand.det() == 288, 'grid unisolvence')
    cross_difference = sp.expand((x+y)*(x+2) - (x+1)*(x+y+1))
    masked = sp.Poly((x-1)*(y-2)*cross_difference, x, y)
    need(not masked.is_zero and any(masked.eval({x:i, y:j}) for i in range(5) for j in range(5)), 'grid erasure witness')
    # Good reduction of the Legendre model; the j map has degree six at infinity too.
    z = sp.symbols('z')
    top, bot = 256*(x*x-x*z+z*z)**3, x*x*z*z*(x-z)**2
    need(sp.gcd(top, bot) == 1 and sp.Poly(top, x, z).total_degree() == sp.Poly(bot, x, z).total_degree() == 6, 'fixed height comparison')
    need(sp.factor(sp.discriminant(y*(y-1)*(y-x), y)) == x**2*(x-1)**2, 'Legendre bad support')
    eps = 1/(36*m+41)
    need(sp.cancel(6*(1+eps)/(1-5*eps) - 6 - 1/(m+1)) == 0, 'Szpiro slope')
    n, a0 = sp.symbols('n a', integer=True, positive=True)
    for deg, ram in ((a0*n, n), (a0*n-1, 1)):
        need(sp.expand((n-1)*deg-n-ram - n*(a0*(n-1)-2)) == 0, 'superelliptic genus')
    # For t=x^p/p a unit, ord(c*x^j) = p*v_p(c)+j. Use dlog(x) as frame.
    def vertical_order(monomial, prime):
        coeff, power = monomial.as_coeff_exponent(x)
        num, den = map(int, sp.fraction(coeff))
        return int(power) + prime*(sp.factorint(abs(num)).get(prime, 0)-sp.factorint(den).get(prime, 0))

    for prime in (2, 3, 5, 7):
        parameter = x**prime / prime
        ordinary = [x**relative_power, sp.diff(parameter, x)*x]
        log_frame = sp.cancel(x*sp.diff(x, x)/x)
        need(vertical_order(parameter, prime) == 0, 'base parameter unit')
        need(min(vertical_order(v, prime) for v in ordinary) - vertical_order(log_frame, prime) == 1,
             'ordinary/log index length')
    # For the two final shears s and w are polynomial coordinates, with
    # a section at every fixed w. The count exponent is maximized at (2,2).
    u = y-x**3
    w = x+u**2
    f = u+w**chain_degree
    r0, w0 = sp.symbols('r w')
    inverse = {x: w0-r0**2, y: r0+(w0-r0**2)**3}
    need(sp.expand(f.subs(inverse, simultaneous=True)-r0-w0**2) == 0, 'inverse affine row')
    need(Fraction(1, 2)*(1+Fraction(1, 2)) == Fraction(3, 4), 'escape exponent')
    i, j = sp.symbols('i j', integer=True, nonnegative=True)
    candidate = (x+y)*(x+y+1)/2 + diagonal_step*y
    entry = candidate.subs({x:i-j, y:j}, simultaneous=True)
    first_next = candidate.subs({x:i+1, y:0})
    need(sp.expand(entry-i*(i+1)/2-j) == 0 and sp.expand(first_next-entry.subs(j, i)-1) == 0,
         'generic diagonal parametrization and consecutive endpoints')
    cantor = lambda i,j: (i+j)*(i+j+1)//2+j
    need(tuple(cantor(k-j,j) for k in range(11) for j in range(k+1)) == tuple(range(66)), 'Cantor intervals')
    need((3*5)*(4*7) == (3*7)*(4*5), 'split quadratic collision')
    need(sp.expand((x-y**3)**2+y**2).subs(x, x+y**3).expand() == x**2+y**2, 'area obstruction')
    cusp = (x**4-y**3)**2 + x*x
    need(sp.Poly(cusp, x, y).degree_list() == (8, 6) and sp.expand(cusp.subs({x:t**3, y:t**4})) == t**6, 'norm image and branch')
    face = x**4 + face_sign*x**2*y**4 + y**8
    need(sp.expand(face-(x**2-y**4)**2-3*x**2*y**4) == 0, 'positive weighted face certificate')
    need(sp.expand(face.subs({x:x*t**2, y:y*t}, simultaneous=True)-t**8*face) == 0 and
         Fraction(2+1, 8) == Fraction(3, 8), 'weighted image exponent')
    f2 = y*(2-x*y**2)*(3-x*y**2)
    need(sp.expand(f2.subs({x:t**3, y:1/t})) == sp.expand((2-t)*(3-t)/t), 'monomial parameter')
    for p in (3, 7, 11):
        need(all((i*i+j*j) % p for i in range(p) for j in range(p) if i or j), 'inert norm prime')
    # The old product error and the desired additive error need different powers of d.
    k = sp.symbols('k', positive=True, integer=True)
    need(sp.limit((k*(1+sp.exp(k)))/(sp.exp(k)+(1+k)**17), k, sp.oo) == sp.oo, 'field error mismatch')


def rejected(check, label):
    try:
        check()
    except ValueError:
        return
    raise ValueError('mutation escaped: ' + label)


def selftest(raw, blobs, docs):
    altered = {**blobs, P: blobs[P] + b' '}
    rejected(lambda: archive(raw[:-1]), 'TAR length')
    rejected(lambda: archive(raw[:-1] + bytes([raw[-1] ^ 1])), 'TAR checksum')
    rejected(lambda: check_tree(altered), 'single member')
    for file, old, new in ((C, 'OffBoundary g d y.rep O}.Finite', 'True}.Finite'),
                           (V, '∃ (Z : Closeds V.X) (B : ℕ)', '∀ q, ∃ (Z : Closeds V.X) (B : ℕ)'),
                           (L, 'm ≤ g → (∃ j, aeval X.x', 'm < g → (∃ j, aeval X.x'),
                           (S, 'Local K x O = Local K x\' O', 'Local K x O ⊆ Local K x\' O'),
                           (M, 'I ≠ ⊥ → I.IsRadical', 'I ≠ ⊤ → I.IsRadical'),
                           (E, '(1 + Real.log (finrank ℚ K)) ^ 2 ^ 55', '1'),
                           (F, 'c.IsCutOut (e g) ((P * ·)', 'c.IsCutOut (g) ((P * ·)')):
        changed = {**docs, file: docs[file].replace(old, new)}
        if file == V:
            # Remove the original quantified phrase as well as reversing its scope.
            changed[V] = changed[V].replace('∀ q, ∃ (Z : Closeds V.X) (B : ℕ)', '∀ q, ∃ Z : Closeds V.X, ∃ B : ℕ')
        rejected(lambda: contracts(changed), 'semantic ' + file)
    changed = {**docs, P: docs[P].replace('FewValues ∧ Sectors', 'Sectors ∧ FewValues')}
    rejected(lambda: wrappers(changed), 'conjunction structure')
    rejected(lambda: symbolic(offset=2), 'trace pole')
    rejected(lambda: symbolic(chain_degree=3), 'coordinate chain')
    rejected(lambda: symbolic(relative_power=0), 'local lattice')
    rejected(lambda: symbolic(diagonal_step=2), 'skipped Cantor interval entries')
    rejected(lambda: symbolic(face_sign=-1), 'weighted face decomposition')
    rules = inherited(set(docs), True) + frontier(docs, True)
    counterfeit = rules + [edge(tag(P, 'DegreeTwo'), tag(P, 'FewIfBelow'))]
    need(len(basis(set(docs), counterfeit)) == 21, 'counterfactual polynomial merger')
    print('mutations rejected; deleting both persistence routes or deleting analytic finiteness restores 23')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--selftest', action='store_true')
    args = parser.parse_args()
    start = time.perf_counter()
    raw = TAR.read_bytes()
    blobs = archive(raw)
    docs = {name: body.decode() for name, body in blobs.items()}
    contracts(docs)
    seed_height = ack_seed(docs)
    graph(docs)
    symbolic()
    if args.selftest:
        selftest(raw, blobs, docs)
    print(f'PASS 41 sources; 11 core files; seed tower certificate {seed_height}; {time.perf_counter()-start:.3f}s internal')


if __name__ == '__main__':
    main()
