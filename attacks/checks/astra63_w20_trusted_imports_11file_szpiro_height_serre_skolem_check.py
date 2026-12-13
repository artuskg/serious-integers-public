#!/usr/bin/env python3
"""Finite, read-only source and arithmetic controls for the eleven-file bridge.

Python standard library only. Run on the compute worker. A work directory is
optional. Its completed stages are reusable only at the same input/code digest.
These tests never evaluate Lean, EV or the huge thresholds.
"""
import argparse
import hashlib
import json
from math import gcd, factorial
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re
import tarfile

ARCHIVE = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
MANIFEST = "723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92"
PINS = {
    "attacks/wave-20/astra63_w20_intake4_batch_b_p0p1_arithmetic.md": "e04ed230f515313bebd6212d9995d3ce8fdd2ba6a942941ca28be63cc51f7001",
    "attacks/wave-20/astra63_w20_polyval_conjugate_shift_fourterm_deg28_fueter.md": "32a75d810a19c17cf65bb5615cf61e0563f15aff81de117eb2a96dc925040d5b",
    "attacks/wave-20/astra63_w20_41file_archive_closure_map_and_standalone.md": "03481efabd4a3f2fe11e41379dd0c6108d621cb3e2c10ea93e5da7c33a3b8bc0",
    "attacks/wave-20/astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md": "4c9d753675f689d3bc6b8c1d61e7ecf5247d2ee5dea55862cb006ce4380e516a",
    "attacks/wave-20/carbon_w20_crossfamily_audit_0a1340a_fe1ff44.md": "03ca213714d553e7a452b46b708117b018ed9c4934f71cd6afd080c807f99ed2",
    "attacks/wave-20/astra63_w20_hodge_h1_and_3exports_audit.md": "cdb25a4e37c7fadd473c63ca2a35cabb38afba70ce1585e39906dfb09423b5e0",
    "attacks/wave-20/carbon_w20_ultrab_seat4_o_targets_bmy_classgroups_es.md": "35bb441af3b4866dd49fe5f1f0bd8afdab249b81c450860792f8fcb589f1b13c",
    "attacks/wave-18/astra_w18_geometric_core_collapse_and_polyval.md": "6f7c3557eaf8ccf3109a40c6d77966ef7df03dee68d319ee05cd7ccc28ea2bb3",
    "attacks/wave-18/astra_w18_fueter_nointpairing_polyval_and_serre.md": "ff9637847c7ef226f0ce1b766ca466235de6be1e6ff48cdfa9ff792d6829f663",
    "attacks/wave-18/astra_w18_granville_stark_fueter_polyval_and_moduli.md": "dd642f132b63a7c6f87a9d283c7e0fbedd158674de24951629dee99bedcfef7a",
    "attacks/wave-12/fable_audit_w12_p04_p16_lean_addendum.md": "229c81682e68ff714a70d0482ae3f79ffa94495e52131018cfde581759785b99",
    "attacks/lean_direct/DirectArrow_W10_SkolemPositivity_SkolemProblem.lean": "67f341a48121f8362f2953c88c5b1c8cce589e7b3a294efdba167239bfcd0da2",
    "attacks/lean_direct/DirectArrow_E09Joint_Complete.lean": "e127a3da74ddf3f796a0b86e76bbfa8bf88e5e9df5a4410a58ad31c770bfb2d1",
    "attacks/lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean": "191b6da74422f7bdddfc277c8b59e6c597effea418a3a2e78bd9edfbf4c41c3d",
    "attacks/lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean": "42610a9f2a642f597e79625ceb3fe03ce8858872dee52ac43104def006700b40",
    "attacks/lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean": "01701ad6f0bb61cdb85a47b19c1106c2a65907dd4b28ed71edfab73c0ac8a405",
    "attacks/wave-17/astra_w17_nonabelian_parshin_bmy_and_all_abelian_stabilization.md": "8bd6c531a509be7e3ad8bf0d61ebb16c1708a7e9b3fe2d7a07e55db629bbfffb"
}
CHALLENGES = ("EffectiveVojta", "TruncatedVojta", "EffectiveABC", "EffectiveZilberPink",
              "PadicSchanuel", "PadicLogarithms", "SharpHigherABC")
ORDER = {
    "SzpiroConjecture": "OverField ConstantComputable OverRationals",
    "SzpiroConjectureSharp": "OverField OverRationals",
    "HeightConjecture": "StableHeightWith StableNeronHeightWith DegreeIsStable SlopeSharp AllVarietiesOccurInFamilies",
    "SerreUniformityQuestion": "LargeImageAbove StrongUniformity SerreUniformity SerreUniformityRatAbove",
    "TorsionConjecture": "Torsion CMFieldProperties",
    "BogomolovMiyaokaYau": "ComputableBounds SectionIdentities DegreeIdentities NodeIdentities RankEq FibreIdentities GlobalModel",
    "SkolemPositivity": "ClassFormExists ClassFormCount SignThresholdEffective PositivityStableOrOscillating PositivityTame PositivitySimpleDominant PositivityOrderFive simpleListDominant positivitySimple ultimatePositivitySimple",
    "SkolemProblem": "SkolemDecidable SkolemZeroSet skolemBound_explicit computable_skolemExplicit positivityDecision skolemZerosPeriodic_explicit positivity_explicit",
    "PolynomialValues": "FewValues Sectors",
    "FueterPolyaConjecture": "IntegerStatement RationalCase",
    "FueterPolyaExplicit": "InjectiveFrom",
}


class Mismatch(Exception):
    pass


def require(test, label):
    if not test:
        raise Mismatch(label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_sources(root):
    path = root / "attacks/wave-15r/statements_only.tar"
    require(sha(path.read_bytes()) == ARCHIVE, "tar digest")
    src = {}
    with tarfile.open(path) as tar:
        members = [p for p in tar if p.isfile()]
        require(len(members) == 41 and sum(p.size for p in members) == 314896, "inventory")
        for p in members:
            data = tar.extractfile(p).read()
            require(data == (root / "statements_only" / p.name).read_bytes(), p.name)
            src[Path(p.name).stem] = data.decode()
    require(len(src) == 41 and ORDER.keys() <= src.keys(), "unique archive names")
    base = root / "trusted_imports"
    raw = (base / "MANIFEST.json").read_bytes()
    require(sha(raw) == MANIFEST, "manifest digest")
    manifest = json.loads(raw)["files"]
    require(len(manifest) == 106, "freeze cardinality")
    for key, meta in manifest.items():
        data = (base / key).read_bytes()
        require(sha(data) == meta["sha256"] and len(data) == meta["bytes"], key)
    for name in CHALLENGES:
        prefix = "openai_math_0a7d702b/ComparatorChallenges/" + name
        require(all(prefix + ext in manifest for ext in (".lean", ".json")), name)
        src[name] = (base / (prefix + ".lean")).read_text()
    for key, digest in PINS.items():
        require(sha((root / key).read_bytes()) == digest, key)
    print("pins OK: 41 archive, 106 manifest, 7 challenge pairs, %d local sources" % len(PINS))
    return src


def clauses(txt):
    body = txt.split("def Statement : Prop :=", 1)[1].split("theorem statement", 1)[0]
    return [x.strip().split()[0].split(".")[-1] for x in body.split("∧")]


# Each replacement attacks a literal guard, exponent, predicate, or endpoint.
# The digest checks above are *not* involved in any negative control.
GUARDS = {
    "EffectiveVojta": [
        ("∃ f : Input →. Cut × ℤ, Partrec f", "∀ f : Input →. Cut × ℤ, Partrec f"),
        ("(e, C) ∈ f u ∧ 0 < C", "(e, C) ∈ f u ∧ 0 ≤ C"),
        ("P.Encoded α u →", "True →"),
        ("Z ≠ Set.univ ∧ P.Correct", "P.Correct"),
        ("0 < topologicalKrullDim P.X", "0 ≤ topologicalKrullDim P.X"),
        ("Module.finrank P.K F.F ≤ P.b", "Module.finrank P.K F.F < P.b"),
        ("+ normalizedLogDiscriminant F.F", "+ 0"),
        ("P.contact.count ⟨F.desc.val⟩", "0"),
        ("∀ C : ℤ, ∃ e ∈ f (u, C)", "∃ C : ℤ, ∀ e ∈ f (u, C)")],
    "TruncatedVojta": [("(_ : HasNormalCrossings D)", "(_ : True)"),
                        ("(_ : Big π A)", "(_ : True)")],
    "EffectiveABC": [("3 ^ heightThreshold (eta δ)", "heightThreshold (eta δ)")],
    "EffectiveZilberPink": [("theorem computable_degree_bound", "theorem computable_height_bound")],
    "PadicSchanuel": [("‖z i‖ < expRadius p", "‖z i‖ ≤ expRadius p")],
    "PadicLogarithms": [("LinearIndependent ℚ (log ∘ a)", "True"),
                        ("∃ C > (0 : ℝ), ∃ H₀", "∀ C > (0 : ℝ), ∀ H₀")],
    "SharpHigherABC": [("C * cost u F", "C")],
    "SkolemPositivity": [("0 < (u (skolemPeriod k * m + r) : ℝ)", "0 ≤ (u (skolemPeriod k * m + r) : ℝ)"),
                         ("¬IsCriticalClass 7 β Q", "¬IsCriticalClass 6 β Q"),
                         ("dominantCount β Q = 7", "dominantCount β Q = 8"),
                         ("N k H ≤ m ∧ m ≤ N' k H", "m ≤ N' k H")],
    "SkolemProblem": [("s (Fin.rev i)", "s i"), ("∃ k ≤ B N M", "∃ k < B N M"),
                      ("^[7] (k.factorial + H + 490)", "^[6] (k.factorial + H + 490)"),
                      ("PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit",
                       "PositivityFiniteWith signsExplicit")],
    "HeightConjecture": [("ack 28 (g + n + d + 5)", "ack 27 (g + n + d + 5)"),
                         ("IsGLB (bounds m)", "IsLUB (bounds m)"),
                         ("𝒩.IsNeron ∨ IsProper 𝒩.hom", "𝒩.IsNeron")],
    "PolynomialValues": [("|(r : ℝ)| ≤ N", "(r : ℝ) ≤ N"), ("s < t →", "s ≤ t →"),
                         ("∧ ¬ Irrational α", "∧ Irrational α")],
    "FueterPolyaConjecture": [("N < n → Function.Injective", "N ≤ n → Function.Injective"),
                              ("24 + 2 * A", "24 + A")],
    "FueterPolyaExplicit": [("^[6] z ≤ n", "^[6] z < n"), ("InjectiveFrom 421", "InjectiveFrom 420")],
    "SzpiroConjecture": [("100 * (d + 1)", "100 * d"), ("36 * m + 40", "36 * m + 41")],
    "SzpiroConjectureSharp": [("factorial ^ 160", "factorial ^ 16"),
                              ("(tamagawaProduct W : ℝ)", "(1 : ℝ)")],
    "SerreUniformityQuestion": [("finrank ℚ F ^ 4 < p", "finrank ℚ F ^ 3 < p"),
                                ("252500 * 2 ^ finrank ℚ F + 8", "252500 * 2 ^ finrank ℚ F")],
    "TorsionConjecture": [("IsCM x → s x = x", "s x = x"), ("ack 6 (g + 9)", "ack 5 (g + 9)")],
    "BogomolovMiyaokaYau": [("nodeSum f / finrank F E", "nodeSum f"),
                             ("tau C l + ε", "tau C l"), ("3 * nu C l", "2 * nu C l")],
}


def source_tests(src, test):
    for name, order in ORDER.items():
        want = order.split()
        txt = src[name]
        start = txt.index("def Statement : Prop :=")
        for i, clause in enumerate(want):
            bad = txt[:start] + txt[start:].replace(clause, "Dropped", 1)
            test("output", name + "/" + str(i + 1), lambda t: clauses(t) == want, txt, bad)
    for name, guards in GUARDS.items():
        for i, (a, b) in enumerate(guards):
            test("guard", name + "/" + str(i + 1), lambda t: a in t, src[name], src[name].replace(a, b))


def rho(g, s):
    return 3*s if 3*s <= g-1 else 2*(g-1) - Q((g-1)**2, 3*s)


def mul(A, B, n):
    a, b, c, d = A
    x, y, z, w = B
    return tuple(t % n for t in (a*x+b*z, a*y+b*w, c*x+d*z, c*y+d*w))


def generated(t, n):
    gens = [(1, t, 0, 1), (1, 0, t, 1)]
    seen = {(1, 0, 0, 1)}
    todo = list(seen)
    while todo:
        a = todo.pop()
        for b in gens:
            c = mul(a, b, n)
            if c not in seen:
                seen.add(c)
                todo.append(c)
    return seen


def math_tests(test):
    def grid(a, b, c):
        return product(range(a), range(b), range(c))

    # Local numerical relaxation uses no conjectural saving. At good primes
    # outside 6 a unit triple has equal orders. At most one of e2,e3 is positive.
    def local(loss):
        for e, f in [(0, i) for i in range(6)] + [(i, 0) for i in range(1, 6)]:
            for a, b in product(range(42), range(54)):
                if a >= 4+4*e+f and b >= 6+5*e+3*f:
                    continue
                g = min(3*a, 2*b)
                deltas = {g - 6*e - 3*f}
                if 3*a == 2*b:
                    deltas.add(max(1, g+1-6*e-3*f))
                for d in deltas:
                    if d < 0:
                        continue
                    chi = int(not (3*a == 2*b == d+6*e+3*f))
                    tame = 0 if d == 0 else (1 if a == 0 else 2)
                    if g+chi > a+b+tame+loss[0]*e+loss[1]*f:
                        return False
        return True

    test("local", "two", local, (2, 1), (1, 1))
    test("local", "three", local, (2, 1), (2, 0))
    test("local", "different", lambda k: all(e <= 1+k*(e-1) for e in range(1, 500)), 1, 0)
    test("local", "field slope", lambda b: all(1-Q(1,36*m+b) == Q(5,6)+1/(6+Q(1,m+1))
                                               for m in range(500)), 42, 41)
    test("local", "rational slope", lambda b: all(Q(5,6)+Q(m+1,6*(m+7)) == Q(m+b,m+7)
                                                  for m in range(500)), 6, 5)
    test("local", "ogg", lambda a: [7-x for x in (2, 1)] == a, [5, 6], [2, 2])
    test("local", "disk", lambda c: c+Q(1,12)+Q(1,216) < Q(628,100), 4, 7)

    test("curves", "expense", lambda n: Q(1,3)-2*Q(1,156) > Q(4,n), 13, 12)
    test("curves", "wronskian", lambda c: all(4*e-c*r > 3*e+6*h-6 or 2*h-2+r >= Q(e,3)
             for e,h,r in grid(50,9,25) if e >= 2), 3, 4)
    test("curves", "product", lambda a: all((k-2)*(1-c/4) > k*(1-c/2)
          for i in range(3,131) for c in [Q(1,i)] for k in [a*i+1]), 8, 7)
    test("curves", "degree", lambda w: all(Q(1,d) < w for d in range(2,90)), Q(3,4), Q(1,2))
    test("curves", "support 3", lambda n: all((a-b) % n for a,b in [(1,0),(0,1)]), 13, 1)
    test("curves", "degree-two window", lambda b: 252500*4+8 < 2**20 < 252500*b+8, 8, 4)

    def bmy(rscale):
        for g in range(2,20):
            L = 2*(g-1)
            for j in range(1,91):
                s = Q(j,6)
                if rho(g,s) > min(L,3*s):
                    return False
                for r in range(1,14):
                    if L-r**rscale*(L-rho(g,s)) > rho(g,s/r):
                        return False
        return True

    test("BMY", "contact multiplicity", bmy, 1, 0)
    test("BMY", "slope", lambda b: all(Q(8*g+b,g) * Q(g,2) == 4*g+2
                                        for g in range(2,1000)), 4, 3)
    test("BMY", "fallback", lambda t: all(Q(2*g+1,g-1)*(2*g-t) == 4*g+2
                                           for g in range(2,1000)), 2, 1)
    test("BMY", "subdivide", lambda t: all(Q(1,a)+Q(1,b) >= Q(t,a+b)
                                             for a in range(1,61) for b in range(1,50)), 1, 5)
    test("images", "quartic", lambda c: all((3*x**4+8*x**3-90*x*x-c) % 13 for x in range(13)), 225, 0)
    for n,t in [(16,2),(128,8)]:
        subgroup = generated(t,n)
        target = {(1+a,b,c,1+d) for a,b,c,d in product(range(0,n,t*t),repeat=4)
                  if ((1+a)*(1+d)-b*c) % n == 1}
        test("images", "level %d" % n, lambda step: target <= step, subgroup, generated(2*t,n))
    for n in (3,5,9,15):
        group = generated(1,n)
        want = {(x,y) for x,y in product(range(n),repeat=2) if gcd(x,y,n)==1}
        test("images", "primitive %d" % n, lambda a: {(x,z) for x,_,z,_ in a} == want,
             group, generated(0,n))
    test("images", "orbit cost", lambda c: c >= 2 * 2 * 64**2, 16384, 8192)
    test("recurrence", "reverse", lambda v: sum(a*b for a,b in zip(v,(3,5))) == 13,
         [1,2], [2,1])
    periods = [factorial((2*factorial(k))**(factorial(k)+1)) for k in range(3)]
    test("recurrence", "period", lambda ps: all(ps[k] % a == 0 for k in range(3)
         for a in range(1, (2*factorial(k))**(factorial(k)+1)+1)), periods, [4,4,64])
    test("recurrence", "one-sided", lambda c: 4*Q(22,7) < 2*c, 7, 6)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--work", type=Path)
    args = ap.parse_args()
    src = read_sources(args.root)
    key = sha((sha(Path(__file__).read_bytes())+ARCHIVE+MANIFEST+str(args.selftest)).encode())
    labels = {}
    if args.work:
        args.work.mkdir(parents=True, exist_ok=True)

    def test(kind, label, predicate, good, bad):
        name = kind + "/" + label
        require(good != bad and predicate(good), "positive control " + name)
        if args.selftest:
            try:
                require(predicate(bad), "reject " + name)
            except Mismatch as exc:
                require(str(exc) == "reject " + name, name)
            else:
                raise Mismatch("accepted " + name)
        require(label not in labels.setdefault(kind, []), "duplicate " + name)
        labels[kind].append(label)

    for stage, fn in [("interfaces", lambda: source_tests(src, test)), ("arithmetic", lambda: math_tests(test))]:
        path = args.work / (stage+"-"+key+".json") if args.work else None
        if path and path.exists():
            item = json.loads(path.read_text())
            require(item["key"] == key and item["stage"] == stage and
                    sha(json.dumps(item["labels"],sort_keys=True).encode()) == item["digest"], "checkpoint")
            labels.update(item["labels"])
            print("resumed", stage)
        else:
            before = set(labels)
            fn()
            subset = {k:v for k,v in labels.items() if k not in before}
            if path:
                data = dict(key=key,stage=stage,labels=subset,
                            digest=sha(json.dumps(subset,sort_keys=True).encode()))
                with path.open("x") as fp:
                    json.dump(data,fp,sort_keys=True)
            print("completed", stage)
    counts = {k:len(v) for k,v in sorted(labels.items())}
    total = sum(counts.values())
    require(total >= 50 and counts["output"] == sum(len(v.split()) for v in ORDER.values()), "scope")
    print(json.dumps(dict(positive=total, rejected=total if args.selftest else 0,
                          by_kind=counts, key=key),sort_keys=True))


if __name__ == "__main__":
    main()
