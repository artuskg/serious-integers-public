#!/usr/bin/env python3
"""Read-only verification of the Round 3 archive interfaces and finite controls.

Run on the research worker. The manuscript root is a read-only openai/math
checkout at the pin in REV. The Lean executable is the standalone release.
Exported files and checkpoints live only under the explicit work directory.
No proof search, Lake jobs, upstream proof audit or kernel certification.
"""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb, factorial, gcd, prod
import os
from pathlib import Path
import re
import subprocess
import tarfile

BASE = "astra63_w20_trusted_imports_closer2_r3_priced_obs_domino_and_audits"
REPORT = "attacks/wave-20/" + BASE + ".md"
INBOX = "wiki/inbox/20261213-061500_astra63-w20_trusted-imports-closer2-r3_c2a3.md"
CHECKER = "attacks/checks/" + BASE + "_check.py"
REV = "0a7d702ba75db81ba09de7600adeefcd637588c1"
LEAN_REV = "5045d0056413266e57c625dcd7c365b10e377c52"
MANIFEST = "723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92"
TAR = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
PINS = {
    "attacks/lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean": "42610a9f2a642f597e79625ceb3fe03ce8858872dee52ac43104def006700b40",
    "attacks/wave-20/astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md": "fc6f1640706581b6a2e4056a51e9eedb573a4345937d492ff49d04b44862ed46",
    "attacks/wave-20/carbon_w20_ultrab_seat12_erh_classgroups_fable_r2_and_ls_g2.md": "1a0256017b7f16422c3e1c47d1e71fc82268a5c6e40711a8a843be7c2e5e5843",
    "attacks/wave-20/astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit.md": "19ba1c7433feefdcfe857da5319b0a9f9d232acca7d485c49a0166e11255090f",
    "attacks/wave-20/astra63_w20_effective_subspace_r2_formula15_and_4file_chain.md": "a4ea9a19407c94fb3f56c89306a30555bba299d4759bf8e53355f8178b48110d",
    "attacks/wave-20/astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md": "a73f9361fde37a23f86aea4ba3b0e5266bd5f5e86e59031653d721606c1ae6bd",
    "attacks/wave-20/carbon_w20_ultrab_seat6_fourterm_n7_deg37_artin_polyval.md": "31df3113444036c1528e948ea5e1fd57d5e4dd083d6a057fd5b97bbfe0f0642d",
    "attacks/wave-20/carbon_w20_ultrab_seat9_fourterm_m28_x7_and_polyval_ams.md": "ab5a0fa5aa595e28ec15e9ce18611743d49b504b92849cac464a34320a745117",
    "attacks/wave-20/astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md": "4c9d753675f689d3bc6b8c1d61e7ecf5247d2ee5dea55862cb006ce4380e516a",
    "attacks/wave-20/astra63_w20_polyval_conjugate_shift_fourterm_deg28_fueter.md": "32a75d810a19c17cf65bb5615cf61e0563f15aff81de117eb2a96dc925040d5b",
    "history/external-mining-20261212/brox-diophantine-z-q/README.md": "2aa3057a3d027420f1fe55efe3752342e22ce6e0f8dc2a0770e261260539fbf4",
    "history/external-mining-20261212/brox-diophantine-z-q/receiver.md": "75f4fe275b82495a1dc5675e57b7bcc2285d34b378811ea4746dc5834e866979",
    "history/external-mining-20261212/brox-diophantine-z-q/row19.md": "1443b71a785d01f7f9d8963ad2bf813889171b17ceda81cb25040aa94d493a5e",
    "history/external-mining-20261212/brox-diophantine-z-q/row21.md": "e4f858a02c3f388009986c7b3cd62dafcebd9066562faffb23d84aa0a9166c12",
    "history/external-mining-20261212/brox-diophantine-z-q/row39.md": "0bbcd2b4fbca498500d99493c5e55dcef54917110f116262fdd55b4c2ea032ec",
    "history/external-mining-20261212/brox-diophantine-z-q/verify_row21.py": "99394fdc07fa0a9a8b4fe9ea7be00f34c51241f07d0c7b1468a299bd1021f4cb",
    "history/external-mining-20261212/brox-diophantine-z-q/verify_sidon.py": "d227d429145130a32bab59492c2bce816a20394eff7a9d71bcdf8f6b9723141a",
    "attacks/lean_direct/DirectArrow_W10_SkolemPositivity_SkolemProblem.lean": "67f341a48121f8362f2953c88c5b1c8cce589e7b3a294efdba167239bfcd0da2",
    "attacks/lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean": "191b6da74422f7bdddfc277c8b59e6c597effea418a3a2e78bd9edfbf4c41c3d",
    "attacks/checks/astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit_check.py": "489aad39dbca701cdf220e32c172490a3c93dffb66fe823f3b79e944339a4fa0",
    "attacks/wave-20/carbon_w20_ultrab_seat11_audit_l4r11_batchcd_and_skolem_k6.md": "f6c11b0aa1e89713aeaaea3981f469835d18a0c812fc2fb6996865fee3827c79"
}
MANUSCRIPTS = {
    "Vojtas-conjecture-and-strong-Bombieri-Lang": (
        "b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a",
        "4db3eaad8ae5815550a79cc4557238422d28d919",
        ["thm:obs", "lem:thresholds", "aux:elimination", "probes:pairing"]),
    "The-abc-conjecture": (
        "107a60261f60a2e39ff4b4d6e007b571ad4a49a0401e7a17bc237d619539a4a7",
        "c6e8f56d4b1fc5666b332365ca69c2824d4130ac", ["interface:energy", "wit:count", "wit:stability"]),
}


MODULES = {
    "B4Row32.lean": "8e87dd0c23271bac5d2886d92400106936dd986eadf8b039c445339326a75905",
    "R2Power.lean": "9183266e8baa6061644e07a5bee50542b9776583f689e08a8606283dc8f3b930",
    "StandaloneEV.lean": "9ac2d8fb4195b52e46a32933567172760202add3aa89cc860d1afcc6d9b19150",
    "StandaloneTV.lean": "3529c40ae09a7d9e8a2389e77cba3e1f7b6404ff2b5c01136220c35abb80c72a"
}


PARSER = r'''import Lean
open Lean Elab Command
syntax:25 term:26 " →. " term:25 : term
syntax:10 term:11 " ⟶ " term:10 : term
syntax:25 term:26 " ≃ " term:25 : term
syntax:max "{" ident " | " term "}" : term
syntax:max "∑ " ident (" : " term)? ", " term:67 : term
syntax:max "∑ " ident " ∈ " term ", " term:67 : term
syntax:max "∀ᶠ " ident " in " term ", " term : term
syntax:max "|" term "|" : term
syntax:max "![" term,* "]" : term
syntax "by_contra! " ident : tactic
syntax "linarith" (" [" term,* "]")? : tactic
syntax "nlinarith" (" [" term,* "]")? : tactic
syntax "norm_num" (" [" term,* "]")? : tactic
syntax:max "∑ᶠ " "(" ident ")" "(" "_" " : " term ")" ", " term:67 : term
syntax "push " "Not " "at " ident : tactic
syntax "simp_rw " "[" term,* "]" : tactic
syntax "field_simp" : tactic
syntax "positivity" : tactic
syntax "ring" : tactic
syntax:max "Type*" : term
syntax "split_ifs " "with " ident : tactic
run_cmd do
  let paths ← IO.getEnv "BRIDGE_FILES"
  for path in (paths.getD "").splitOn ":" do
    let tree ← Lean.Parser.testParseFile (← getEnv) path
    if tree.hasMissing then throwError "missing syntax"
    IO.println s!"parse-ok {path} {tree[1].getNumArgs} commands"
'''


ROWS = {
    "10": "DedekindConjecture",
    "11": "EffectiveFaltings",
    "12": "EffectiveFaltingsCosets",
    "13": "EffectiveMordell",
    "14": "EffectiveMordellSharp",
    "15": "EffectiveRidout",
    "16": "EffectiveRoth",
    "17": "EffectiveShafarevich",
    "18": "EffectiveSubspace",
    "19": "ErdosSzemeredi",
    "20": "ExtendedRiemannHypothesis",
    "21": "FourTermEquation",
    "22": "FueterPolyaConjecture",
    "23": "FueterPolyaExplicit",
    "24": "HeightConjecture",
    "25": "LangSilvermanConjecture",
    "26": "MordellPlaneCurves",
    "27": "PolynomialValues",
    "28": "SerreUniformityQuestion",
    "29": "ShafarevichVarieties",
    "30": "SharpMordellConjecture",
    "31": "SkolemPositivity",
    "32": "SkolemProblem",
    "33": "SzpiroConjecture",
    "34": "SzpiroConjectureSharp",
    "35": "TorsionConjecture",
    "36": "UniformBombieriLang",
    "37": "UniformMordellCount",
    "38": "UniformMordellCountSharp",
    "39": "VojtaConjecture",
    "40": "ZilberPinkConjecture",
    "41": "ZilberPinkHeights",
    "01": "AbcInequalityFields",
    "02": "AbcInequalityRationals",
    "03": "AbcInequalityRelative",
    "04": "ArtinHolomorphy",
    "05": "BogomolovMiyaokaYau",
    "06": "BombieriLangConjecture",
    "07": "BombieriLangHeights",
    "08": "BombieriLangHypersurface",
    "09": "ClassGroupsAndFields"
}


def need(ok, why):
    if not ok:
        raise ValueError(why)


def digest(data):
    return sha256(data).hexdigest()


def check_seals(root):
    slots = {"report": REPORT, "inbox": INBOX, "verifier": CHECKER}
    md = [(root / slots[k]).read_bytes() for k in ("report", "inbox")]
    rx = rb'(?m)^(    (?:report|inbox): "[^"\n]+ )([0-9a-f]{64})"$'
    seals = []
    for b in md:
        norm, n = re.subn(rx, lambda m: m[1] + b'0' * 64 + b'"', b)
        need(n == 2, "dual-slot format")
        seals.append(digest(norm))
    seals.append(digest((root / CHECKER).read_bytes()))
    for page in md:
        for (key, name), h in zip(slots.items(), seals):
            line = f'    {key}: "{name} {h}"'.encode()
            need(page.splitlines().count(line) == 1, "seal " + key)
    need(digest(Path(__file__).read_bytes()) == seals[2], "checker identity")
    return md[0].decode(), seals


def sources(root, upstream):
    si = {}
    path = root / "attacks/wave-15r/statements_only.tar"
    need(digest(path.read_bytes()) == TAR, "archive")
    with tarfile.open(path) as tar:
        files = [p for p in tar if p.isfile()]
        need(len(files) == 41 and sum(p.size for p in files) == 314896, "inventory")
        for p in files:
            data = tar.extractfile(p).read()
            need(data == (root / "statements_only" / p.name).read_bytes(), p.name)
            si[Path(p.name).stem] = data.decode()
    need(len(si) == 41 and set(ROWS.values()) <= set(si), "SI stems")
    for key, h in PINS.items():
        need(digest((root / key).read_bytes()) == h, key)
    frozen = root / "trusted_imports"
    raw = (frozen / "MANIFEST.json").read_bytes()
    need(digest(raw) == MANIFEST, "manifest")
    entries = json.loads(raw)["files"]
    need(len(entries) == 106, "freeze inventory")
    for path, meta in entries.items():
        data = (frozen / path).read_bytes()
        need(len(data) == meta["bytes"] and digest(data) == meta["sha256"], path)
        if path.startswith("openai_math_0a7d702b/ComparatorChallenges/") and path.endswith(".lean"):
            si[Path(path).stem] = data.decode()
    for stem, (sha, blob, labels) in MANUSCRIPTS.items():
        rel = f"preprints/{stem}-December-11-2026/build/main.tex"
        data = (upstream / rel).read_bytes()
        need(digest(data) == sha, stem)
        tree = subprocess.check_output(["git", "-C", str(upstream), "rev-parse", REV + ":" + rel])
        need(tree.decode().strip() == blob, "upstream tree")
        need(all(("\\label{" + tag + "}").encode() in data for tag in labels), "theorem labels")
    return si


def expect_failure(valid, mutated, name):
    need(valid, name + " baseline")
    need(not mutated, name + " escaped")


def extract(report):
    pairs = re.findall(r"^#### `(\w+\.lean)`\n\n```lean\n(.*?)^```$", report, re.M | re.S)
    modules = dict(pairs)
    need(len(pairs) == len(modules) == len(MODULES), "module inventory")
    for name, sha in MODULES.items():
        source = modules[name]
        need(digest(source.encode()) == sha, name)
        need(not re.search(r"\b(?:sorry|axiom|admit|unsafe|native_decide)\b|\.statement\b", re.sub(r"--[^\n]*", "", source)),
             "prohibited shortcut " + name)
    return modules


def interface(si, payload, root):
    import itertools as it
    import math
    from fractions import Fraction as Fr

    muts = Counter()
    def norm(s):
        return ' '.join(s.split())
    def lines(s, i, j):
        return '\n'.join(s.splitlines()[i-1:j])
    def kill(ok, what):
        need(not ok, "survived " + what)
        muts[what] += 1
    sha = digest
    w10 = (root / next(p for p in PINS if 'W10_Skolem' in p)).read_text()
    w12 = (root / next(p for p in PINS if 'W12_FueterPolya' in p)).read_text()
    folder = root / "trusted_imports/openai_math_0a7d702b/ComparatorChallenges"
    cmp = {stem+ext: (folder / (stem+ext)).read_text()
           for stem in ("EffectiveVojta", "TruncatedVojta", "EffectiveABC")
           for ext in (".lean", ".json")}
    names=['StandaloneEV.lean','StandaloneTV.lean','R2Power.lean','B4Row32.lean']
    ev,tv,pw,rr=modules=[payload[name] for name in names]
    def no_stub(body):
        code=re.sub(r'--[^\n]*','',body)
        return not re.search(r'\b(?:sorry|sorryAx|axiom|admit|native_decide|unsafe|statement|solve_correct|prescribed_correct|coverage|truncated_height_inequality|log_radical_bound)\b|#(?:check|eval|print)|set_option\s+debug\.skipKernelTC',code)
    for mod in modules:
        need(no_stub(mod),'explicit proof ban')
        for token in ['sorry','SkolemProblem.statement','OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct','OAI.NumberTheory.ABC.Effective.log_radical_bound','OAI.NumberTheory.Vojta.truncated_height_inequality']:
            kill(no_stub(mod+'\nexample : False := '+token),'proof token')
    for sub,deck in [('EVSpec',ev),('TVSpec',tv),('RadicalSpec',pw),('EVCoverage',ev)]:
        cname,th={'EVSpec':('EffectiveVojta','solve_correct'),'TVSpec':('TruncatedVojta','truncated_height_inequality'),'RadicalSpec':('EffectiveABC','log_radical_bound'),'EVCoverage':('EffectiveVojta','coverage')}[sub]
        expected=cmp[cname+'.lean'].split('theorem '+th,1)[1].split(':= by',1)[0]
        if sub=='EVCoverage': expected=expected.replace(' (P : Problem) :','∀ P : Problem,')
        else: expected=expected.strip().removeprefix(':')
        got=deck.split('def '+sub+' : Prop :=',1)[1].split('\n\n',1)[0]
        need(norm(got)==norm(expected),'literal header')
        full=next(s for s in json.loads(cmp[cname+'.json'])['theorem_names'] if s.endswith('.'+th))
        need('[trusted_external_import | openai/math@0a7d702b | '+full+']' in deck,'grant tags')
        for j,tok in enumerate(got.split()):
            if tok in ['∀','∃','<','≤','∧','→','∈','∉','≠','⊆','0','1','2','→.','×','+','*','-','/','Prop','ℤ','ℝ','Field','Partrec','P.Solved','Weil','radical']:
                changed=got.split()
                changed[j]='∅'
                kill(' '.join(changed)==norm(expected),'header token')
    for i,j in [(17,42),(283,372),(655,834),(1043,1054),(1065,1082)]:
        need(lines(w10,i,j) in ev,'W10 adaptation')
    need('theorem noRatPairing_of_pencil_sections' in w12 and lines(w12,341,343).strip() in pw.replace('W12FueterPolya.',''),'W12 weak adapter')
    need('theorem explicit_to_ratInjective' in w12 and 'exact W12FueterPolya.explicit_to_ratInjective e' in pw,'W12 threshold adapter')
    need('theorem skolemProblem_statement_iff_three' in w10 and 'rw [W10Skolem.skolemProblem_statement_iff_three]' in rr,'W10 reduction')
    def asm(defn,txt): return txt.split('theorem '+defn+' ',1)[1].split(':=',1)[0]
    def order(items,header):
        return re.findall(r'\([a-z] : ([.\w]+)\)',norm(header))==items
    clauses=re.findall(r'Positivity\.(\w+)',lines(si['SkolemPositivity'],201,211))
    poly=re.findall(r'Deduction\.([.\w]+)',lines(si['PolynomialValues'],47,54))
    for items,block in [(clauses,asm('assemble31',ev)),(poly,asm('assemble27',ev)),(poly,asm('assemble27',tv))]:
        need(order(items,block) and len(items) in (10,3),'SI order')
        for i,j in it.combinations(range(len(items)),2):
            bad=items[:]; bad[i],bad[j]=bad[j],bad[i]
            kill(order(bad,block),'SI swaps')
    need(ev.split('def Side ',1)[1].split('end B4',1)[0]==tv.split('def Side ',1)[1].split('end B4',1)[0],'EV TV common proof')
    for key in ('arctan_lt_pi_div_two','IsRecList','Finset.sup_le','window_nonneg_primrec','Computable₂','decide_eq_true_eq','(hFL k H).trans hm','P.Correct Z C','P.b = 1','P.Encoded α u','P.exception α p e.2'):
        need(key in ev,'EV adapter signature')
    for key in ('FieldOfDefinition.num','ValuationRing.isLocalRing EuclideanDomain.toNontrivial','1 le_rfl ε hε','Module.finrank K P.F ≤ 1','(D.support : Set X) ⊆ Z','Weil (logCanonicalBundle π D) h_KD → Weil A h_A →'):
        need(key in tv,'TV adapter signature')
    guards=[
      (rr,'skolemExplicit N M < k',3),(rr,'signsExplicit k H ≤ m',3),
      (rr,'∃ m ≤ signsExplicit k H',2),(rr,'u m < 0',4),(rr,'m % skolemPeriod k = r',3),
      (ev,'L k H ≤ m ∧ m ≤ U k H',1),(ev,'T.card : ℝ',1),
      (pw,'^[6] 421 ≤ n',2),(pw,'g.natAbs ≤ 1',1),
      (si['SkolemProblem'],'B < k → B < k\'',1),
      (si['SkolemProblem'],'N k H ≤ m',1),(si['SkolemProblem'],'∀ m ≤ N k H',1),
      (si['SkolemProblem'],'^[7] (k.factorial + H + 490)',1),
      (si['FueterPolyaExplicit'],'^[6] z ≤ n',1),
      (si['FueterPolyaConjecture'],'N < n',1),
      (si['FueterPolyaConjecture'],'A = c',1)]
    for mod,t,k in guards:
        need(mod.count(t)==k,'endpoint '+t)
        for j,m in enumerate(re.finditer(re.escape(t),mod)):
            changed=mod[:m.start()]+'CHANGED'+mod[m.end():]
            kill(changed.count(t)==k,'endpoints')


    # Shell quotient and bounds in rational arithmetic. The p calculations below
    # give small independent controls, not exhaustive quantification over fields.
    def count_shell(u,s):
        return 2**s * 5**(3*s) * (2*Fr(1,u**2))**s < (Fr(1,2*u**4))**4
    for k in (128,129,150,512):
        u=2**k; A=u**12; E=u**8; j=u**10-100; d=u
        need(count_shell(u,12),'bilinear budget')
        kill(count_shell(u,8),'short Witt')
        need(4*u*8**12*u**8 < u**24,'binary budget')
        need((E-11)*(A-u**8-100)*u**4>=E*A*(u**4-2),'coord exponent')
        need(2*u**2*(E-11)*j>=E*A,'extra exponent')
        loss=Fr((2*E+22+11*(j+1))*10*d,E)+100*Fr(A,u**54)
        need(Fr(j-1,2*u)-loss>Fr(A,5*u**3)>30*u**8+10,'arch gain')
        kill(Fr(j-1,2*u)-loss-10*d*j>30*u**8,'full denominator')
        need(Fr(A,4*u**3)-30*u**8>10,'finite gain')
        need(6+(3+12*k)*2**44<k*2**52,'elimination log')
        need(200*u*A*(E+1)**2<u**100,'localized binary')
    need(12*3==36 and 2**12 * 2**12 * 5**36 * 16<2**112,'shell prefactor')
    need(4*12**2==576 and math.comb(14,3)==364 and 3*12**3*2**12==21233664,'transport constants')
    need(605*364<222000<10**6 and 10**6*1000<10**10,'threshold exponent')
    need(128*2**52*4==2**61 and 61+52==113 and 6*10**10<2**36,'tower prefix')
    need(113+36==149 and 190>149+20 and 190+36==226 and 226<300<2*5+120+440,'tower indices')
    kill(113>149+20,'one-scale substitution')
    kill(490**10*2**106<490**13,"initial price")
    for b in [490,491,500,1211,10**7]:
        need((b**10*2**54)*2**52<b**23 and b**23*6*10**10<b**28,'sign price')
        need(2*b**30<2**min(b,1000) and (b+1)**30<2*b**30,'sign tower')
        need(3*b*b+3<b**6 and b**10>b**6+50*b,'sign gap')
        need(10*b**14*b**14*b**18<2**min(b**10,1200),'face degree')

    # Exact graded Hilbert-series identity for a regular bilinear sequence.
    def hs(p,s,r,n):
        c=[1]+[0]*n
        for k in range(s):
            w=p**k
            for _ in range(r):
                for a0 in range(w,n+1): c[a0]+=c[a0-w]
        return c
    for p0,s0 in [(2,2),(3,3),(5,3),(7,2)]:
        n0=220; h=hs(p0,s0,4,n0); q0=hs(p0,s0,3,n0)
        for j in range(s0):
            w=p0**j
            for v in range(n0,2*w-1,-1): h[v]-=h[v-2*w]
            for v in range(n0,w-1,-1): q0[v]+=q0[v-w]
        for i0 in range(n0+1): need(h[i0]==q0[i0],'Hilbert coeff')
        # Z/p^sZ realizes W_s(F_p), invertible bilinear matrix [[1,2],[2,1]]
        # except at p=3. Use the identity matrix for that prime.
        if p0**s0<=27:
            q=p0**s0
            for x,y in it.product(range(q),repeat=2):
                e=math.gcd(x,y,q)
                nzero=sum(1 for z,w in it.product(range(q),repeat=2) if
                    ((x*z+y*w) if p0==3 else (x*z+y*w+2*x*w+2*y*z))%q==0)
                need(nzero==q*e,'Witt finite fibre')
    # Truncated nilpotent inverse coefficient and denominator exponent test.
    for e in (1,9,13,257,2**31):
        for j in range(12):
            coeff=sum(math.comb(e,k)*(-1)**(j-k)*math.comb(e+j-k-1,j-k) for k in range(j+1))
            need(coeff==int(j==0),'negative binomial')
        kill(sum(math.comb(e,k)*(-1)**(11-k)*math.comb(e+10-k,11-k) for k in range(1,12))==0,'truncated inverse')
        for p0 in (5,13,17):
            m=p0**12
            for z in (1+p0,2+p0**2,1+2*p0**3):
                a0=pow(z,p0**11,m)
                n1=(z-a0)%m
                inv=sum((-1)**i*math.comb(e+i-1,i)*pow(a0,11-i,m)*pow(n1,i,m) for i in range(12))
                need(pow(z,e,m)*inv%m==pow(a0,e+11,m),'Teich inverse')
    # A pi-adic face test over an arbitrary bounded valuation pair.
    def bez(x,y):
        if y==0: return abs(x), (1 if x>0 else -1),0
        g,r,s=bez(y,x%y)
        return g,s,r-x//y*s
    for x,y in it.product(range(-10,11),repeat=2):
        if not (x or y): continue
        g,r,s=bez(x,y); u,v=x//g,y//g
        need(x*r+y*s==g and -x*v+y*u==0 and r*u+s*v==1,'unimodular basis')
        need(len({(u*i+v*j,-s*i+r*j) for i,j in it.product(range(-3,4),repeat=2)})==49,'distinct exponent')
    for u,v,w in it.product(range(-5,6),repeat=3):
        t=[u,-u,v,-v,w]
        if t.count(max(t))<3: continue
        a1,b1,z=-(v+u),-(-v+u),-(w+u)
        j=z-min(0,a1)-min(0,b1)
        need(a1*b1==0 and j>=0 and (not (a1 or b1) or j==0),'quintic valuation')
    for n in range(1,50):
        for d in range(1,10):
            for a0 in range(0,n+3):
                w=max(0,(n-a0+d-1)//d)
                need(a0+d*w>=n and w<=n,'face rounding')
    # Gaussian residues, norm product and a helper translation congruence.
    def mul(x,y): return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]
    def add(*xs): return tuple(map(sum,zip(*xs)))
    def cj(x): return (x[0],-x[1])
    def power(x,n):
        r=(1,0)
        for i in range(n): r=mul(x,r)
        return r
    for p0 in [5,13,17,29,37,41]:
        a0=next(i for i in range(p0) if (i*i+1)%p0==0)
        for a1,b1 in it.product(range(-9,10),repeat=2):
            need(((a1+a0*b1)*(a1-a0*b1)-a1*a1-b1*b1)%p0==0,'split norm')
        kill((1+a0)**2%p0==2%p0,'repeated embedding')
    for n in range(81):
        t1=power((39,52),n); t2=power((25,60),n)
        t=add(t1,cj(t1),t2,cj(t2),t2,cj(t2))
        xx=mul(t1,t2); yy=mul(t1,cj(t2)); q=65**(2*n)
        f=add(mul(xx,yy),mul((2*q,0),xx),mul((2*q,0),yy),(q*q,0))
        need(f==mul((q*t[0],0),t1),'bilinear substitution')
        need(t[1]==0 and t[0]%2==0 and t[0]**2-1>0 and (n==0 or t[0]%5==pow(3,n,5)),'k10 sign')
    for P in range(1,35):
        def term(n): return 2*5**(n+P)-2*mul(power((3,4),n),power((3,-4),P))[0]-1
        for n in range(0,2*P+3):
            t=term(n)
            need((n==P and t==-1) or (n!=P and t>=1),'shift witness')
            need(sum(c*term(n+j) for j,c in enumerate([125,-180,66,-12,1]))==0,'forward convention')
        kill(term(P)>=0,'m=1')
    for p0 in [2,3,5,7]:
        s0=3
        for J in [2,3,6]:
            j0=J//2; cut=s0*(J+1-j0); mod=p0**cut
            z=3; y=z+2*p0**s0
            for n in range(J+1,J+13):
                for j in range(j0+1):
                    got=sum(math.comb(n,k)*z**(n-k)*math.comb(k,j)*(y-z)**(k-j) for k in range(j,J+1))
                    need((got-math.comb(n,j)*y**(n-j))%mod==0,'Taylor simulation')
    # Square support, derivative and height controls for order10.md.
    for q in range(1,12):
        for i,j in it.product(range(1-q,q),repeat=2):
            points={(q,q),(q,-q),(-q,q),(-q,-q),(i,q),(-i,-q),(q,j),(-q,-j),(0,0)}
            def hasface(k):
                row=[v[k] for v in points if v[k]!=q]
                return row.count(max(row))>1
            need(len(points)==9 and hasface(0)==(i==0) and hasface(1)==(j==0),'deleted edges')
            if i==1 and j==0: kill(hasface(0),'off center')
    for A,B,C,E in it.product(range(-4,5),repeat=4):
        if not A: continue
        g00,g10,g01,g11=A*A,2*A*B,2*A*C,2*(A*E+B*C)
        core=(4*g00*g00,2*g00*g10,2*g00*g01,2*g00*g11-g10*g01)
        need(core==tuple(4*A**3*t for t in (A,B,C,E)),'grid extraction')
        if A==1 and B*C!=0 and E==1:
            kill(2*g00*g11==4*A**3*E,'uncorrected mixed')
    for d1 in range(1,26):
        need(len({i+(d1+1)*j for i,j in it.product(range(d1+1),repeat=2)})==(d1+1)**2,'distinct weights')
        kill(len({i+d1*j for i,j in it.product(range(d1+1),repeat=2)})==(d1+1)**2,'merged weights')
    # In a permuted active cover the 9 images have normalized logarithms <=0.
    # A moved central class forces >=5 smaller classes (one per pair and itself).
    for center in (0,-1,-2):
        pairs=[(x,y) for x,y in it.product(range(-4,1),repeat=2) if x+y==2*center]
        for four in it.product(pairs,repeat=4):
            neg=int(center<0)+sum(x<0 for pair in four for x in pair)
            need((center==0 and neg==0) or (center<0 and neg>=5),'active pairs')
    # Evaluate the eight sign product as iterated quadratic norms.
    for c,t,u,v in it.product(range(-2,3),repeat=4):
        def r2(z):
            return (z*z-u*u-v*v)**2-4*u*u*v*v
        prod=math.prod(c+i*t+j*u+k*v for i,j,k in it.product((-1,1),repeat=3))
        need(prod==r2(c+t)*r2(c-t),'signed product')
    for bb in [490,491,1211,10**7]:
        need(300*bb.bit_length()+11<2**min(bb,1000) and 10**4*(bb**50+1)**4+30*(bb**50+1)<bb**300,'scalar tower')
    # Prefix and genuine periodic tails on a finite alphabet.
    for first in it.product([False,True],repeat=4):
        for tail in it.product([False,True],repeat=3):
            for bound in range(7):
                cyc=list(first)+list(tail)*4
                stable=all(cyc[bound:])
                early=not all(cyc[:bound+1])
                cof=not all(tail)
                need(((cof or stable) and (early or all(cyc)))==(stable or early and cof),'global signs')
    # The Lean parser alone can accept tactic keywords read as bare identifiers.
    def badterm(mod): return bool(re.search(r':=\s*\n\s*(?:unfold|rw|exact|intro|refine|apply|obtain)\b',mod))
    for mod in modules: need(not badterm(mod),'tactic term')
    kill(not badterm(ev.replace('dominantDegree β Q := by\n        unfold','dominantDegree β Q :=\n        unfold')),'lost by')
    collapse=root/'attacks/lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean'
    need(sha(collapse.read_bytes())=='42610a9f2a642f597e79625ceb3fe03ce8858872dee52ac43104def006700b40','W10Collapse pin')
    need('theorem polynomialValues_implies_two_integer_conjuncts' in collapse.read_text() and
         'W10Collapse.polynomialValues_implies_two_integer_conjuncts pv' in pw,'W10Collapse adapter')
    for key in ['set_option synthInstance.maxSize 1000','def NonnegativeCounts','theorem fewOfNonnegative','theorem fixedOfCoverage','theorem fromCovered27']:
        need(key in ev,'EV helper')
    for key in ['theorem zeroIffResidues','theorem positiveIffGlobal','SkolemProblem.Statement ↔ ZeroResidues ∧ GlobalSigns','firstOfPeriodic h.1']:
        need(key in rr,'Row32 helper')
    return dict(muts)



def binary():
    """Return positive cases, rejected changed numerical witnesses."""
    positive = killed = 0
    for J in (5, 19, 200, 600, 1200):
        for v in list(range(2, 200)) + [J**2-1, J**2, J**2+J-1, 17*J**2+5]:
            a, k = (v, 1) if v < J*J else (J, v//J)
            need(2 <= a < J*J and a*k <= v and ((a-1)*k-v+1)*J >= -2*v, "valuation grouping")
            positive += 1
        for v in (J*J+1, J*J+J-1):
            expect_failure(J*(v//J) <= v, J*(v//J+1) <= v, "rounding up the power group")
            killed += 1
    for r,u in product((3,4,6,11,147), (1,2,33,91)):
        eta = Fraction(1,u)
        eps = eta/(2000*r)
        J = 200*r*u
        # Endpoints for an affine loss, no instantiation of a tower.
        for h in (0, r-2-eta, r, r+Fraction(1,10**10*u)):
            need(eta/2-h/J-2*eps*h-eps*r > eta/3, "combined slack")
            positive += 1
        expect_failure(eta/2-r/J-3*eps*r > 0, eta/2-2*r/J-eta/2 > 0, "double spend")
        killed += 1
    for a, y, t, d in product((2,3,5), (2,4,7), (11,13), (6,10,15)):
        # The equality uses the moving factor at a nonprimitive label.
        e, power = 3*a+1, y*y
        m, mult, value = power*d, 19, a**3-1
        V = mult*e*value + t*17
        low = e*power*value
        check = lambda left,right: left*V-t*m*17 == right*mult*low
        expect_failure(check(m,d), check(d,d) or check(m,m), "gluing multipliers")
        killed += 1
        positive += 1
    return [positive,killed]


def gauss():
    positive = killed = 0
    for s, u, beta, gamma, A, loss, span in [
        (8,2**128,4,3,12,65,1600), (32,2**2048,7,1,16,257,2**36)]:
        bound = factorial(s)**4*(2*u**beta)**4*span**(3*s+1)*2**(s-1)
        need(bound < u**(gamma*(s-1)), "positive-slot codimension")
        need((2**s-2)*u**A <= 2**s*u**A and 8*s < loss, "implicit denominator")
        need((2*4*u**A).bit_length()*2**(4*(s-1)) <
             (u.bit_length()-1)*2**(34 if s==8 else 140), "elimination")
        if s == 32:
            need(10**4*400*2**135*u**4 < u**beta, "gradient cascade")
            need(6*10**9*s**4 < 2**53, "tower comparison")
        expect_failure(bound < u**(gamma*(s-1)), bound < u**(gamma*(s//2)), "drop half slots")
        killed += 1
        positive += 1
    x,y,z,w = 1,0,1,0
    for n in range(1,201):
        x,y = 2*x-y, x+2*y
        z,w = 3*z-2*w, 2*z+3*w
        q1,q2 = 5**n,13**n
        need(x*x+y*y == q1 and z*z+w*w == q2 and gcd(x,y)==gcd(z,w)==1,"Gaussian pair")
        v = (x*x-y*y)*q2+2*(z*z-w*w)*q1
        need(2*v%5 == pow(3,n,5) and 4*v*v-1>0, "integer certificate")
        dz,dw = 2*z*(3*x*x+y*y),-2*w*(x*x+3*y*y)
        choices = [dz+i*dw for i in range(4) if gcd(dz+i*dw,65)==1]
        need(choices and (5*abs(z*z-w*w)>3*q2 or 100*max(d*d for d in choices)>=q1*q1*q2),
             "gradient choice")
        r = x*pow(y,-1,q1) % q1
        need((r*r+1)%q1==0, "split prime substitution")
        # Manufacture a homogeneous relation and test reduction and norm exactly.
        a,b = y*z*w, -x*z*w
        need(a*x+b*y==0 and (a*a+b*b)%q1==0, "resultant reduction")
        if n<=24:
            expect_failure(2*v%5==pow(3,n,5), (2*v+1)%5==pow(3,n,5), "residue")
            killed += 1
        positive += 1
    # W_2(F_p) via Teichmuller lift modulo p^2. Recover one positive slot,
    # retaining all base slots, including tests of both mixed and zero increments.
    def f(v):
        x,y,z,w = v
        return (x*x-y*y)*(z*z+w*w)+2*(z*z-w*w)*(x*x+y*y)
    for p in (5,7,11):
        q = p*p
        for i in range(1,90):
            base = [i%p,(i*i+1)%p,(i**3+2)%p,(5*i+2)%p]
            x,y,z,w = base
            tau = i%4
            d = (2*z*(3*x*x+y*y)-2*tau*w*(x*x+3*y*y))%p
            if not d:
                continue
            lift = [pow(t,p,q)+p*((i+j*j)%p) for j,t in enumerate(base)]
            for u in range(p):
                pert = [lift[0],lift[1],lift[2]+u*p,lift[3]+tau*u*p]
                need((f(pert)-f(lift))%q==p*((u*d)%p), "Witt direction")
                positive += 1
            expect_failure((f(pert)-f(lift))%q==p*((u*d)%p),
                           (f(pert)-f(lift))%q==p*((u*(d+1))%p), "alter derivative")
            killed += 1
    return [positive,killed]


def rank_test():
    def allowed(m,b,j,w):
        return min(b,j,w,j+m-b,j+b-m+2*w)>=0
    def sign(m,b,j,w):
        return j+3*(b+w-m)<0
    def data(b,j,w):
        return (b+3*j+5*w,int(b%5!=0)+9*(j%5!=0)+25*(w%5!=0))
    targets = {1:{(3,9),(6,9)},2:{(4,10),(7,10),(5,25),(6,9),(9,9),(12,9),(15,0),(8,34),(11,34)}}
    total = killed = 0
    for m in (1,2,3):
        table = {}
        for b,j,w in product(range(9*m),range(3*m+1),range(2*m)):
            d,rank = data(b,j,w)
            if d>9*m-3 or not allowed(m,b,j,w):
                continue
            need(d+8*b+4*w-9*m==3*(j+3*(b+w-m)), "A5 identity")
            table.setdefault((d,rank),set()).add(sign(m,b,j,w))
            total += 1
        if m < 3:
            need({k for k,v in table.items() if True in v}==targets[m],"A5 failures")
            need(all(len(v)==1 for v in table.values()),"rank ambiguous too early")
        else:
            need(table[7,10]=={True,False}, "A5 collision")
    for h in range(1,17):
        q = 5**h
        m = 3*q//4+1
        first, second = (0,3*q-m,0),(q,q-m,q)
        view = lambda b,j,w:(b+3*j+5*w,(b-j+w)%q,(b-w)%q)
        need(allowed(m,*first) and allowed(m,*second) and view(*first)==view(*second), "lift")
        need(sign(m,*first)!=sign(m,*second), "boundary separates")
        # Remove the top digit from an otherwise valid input. The two
        # admissible packets at this smaller modulus now collapse.
        r = q//5
        m0 = 3*r//4+1
        u,v = (0,3*r-m0,0),(r,r-m0,r)
        need(4*m0<=3*q and allowed(m0,*u) and allowed(m0,*v)
             and sign(m0,*u)!=sign(m0,*v), "precision witness")
        def distinguishes(mod):
            keys = lambda b,j,w:(b+3*j+5*w,(b-j+w)%mod,(b-w)%mod)
            return keys(*u)!=keys(*v)
        expect_failure(distinguishes(q), distinguishes(r), "precision")
        killed += 1
        total += 1
    return [total,killed]



def primitive():
    from itertools import permutations
    from math import isqrt
    positive = killed = 0
    p = 16*41959**2+1
    need(all(p%d for d in range(2,isqrt(p)+1)), "prime sample")
    parts = (3,5,7,11)
    odds = [d for d in range(2,1156) if 1155%d==0]
    mu = lambda d:(-1)**sum(d%q==0 for q in (2,)+parts)
    U = [4*d for d in odds]
    V, last = [],[]
    for mult in (1,2):
        for a in (-1,1):
            off = [mult*d for d in odds if d%3 and mu(mult*d)==a]
            on = [mult*d for d in odds if d%3==0 and mu(mult*d)==-a]
            need(len(on)==4 and len(off) in (3,4), "pair capacities")
            V.extend(zip(off,on))
            last += on[len(off):]
    need(len(last)==2 and len(V)==14 and mu(last[0])!=mu(last[1]), "mixed pair")
    V.append(tuple(last))
    all_d = sorted(U+[a for pair in V for a in pair])
    need(all_d==[d for d in range(3,4621) if d!=4 and 4620%d==0], "factor partition")
    # Exact cyclotomic residues via the divisor recurrence.
    modulus = p**4
    vals = {}
    for d in range(1,4621):
        if 4620%d==0:
            partial = prod(t for j,t in vals.items() if d%j==0)
            vals[d] = (pow(p,d,modulus)-1)*pow(partial,-1,modulus)%modulus
    charges = [(vals[d],2) for d in U]+[(vals[a]*vals[b],3 if i<14 else 2)
                                             for i,(a,b) in enumerate(V)]
    for val,depth in charges:
        ok = lambda j: (val-1) % p**(j+1) in (p**j,(p-1)*p**j)
        expect_failure(ok(depth),ok(5-depth), "depth")
        killed += 1
        positive += 1
    need(2**15*comb(30,15)==5082890895360 and 5*10+1==51, "support bounds")
    # A four-column determinant in the cyclotomic group ring. Normalize one
    # primitive exponent to 1 by a Galois automorphism. No modular rounding.
    signs = [(perm,(-1)**sum(perm[i]>perm[j] for i,j in combinations(range(4),2)))
             for perm in permutations(range(4))]
    def nonzero(q,p,x,y,d):
        powers = (0,1,x,y)
        step = q//p
        terms = Counter()
        for (a,b,c,e),sign in signs:
            j = (powers[b]+d*powers[c]+(d+1)*powers[e])%q
            terms[j] += sign
        return any(co and any(terms[(j+k*step)%q]!=co for k in range(1,p))
                   for j,co in list(terms.items()))
    for p in (5,7):
        q = p**3
        for d in (1+p,p-1,1+p*p,p):
            for x,y in combinations((i for i in range(2,q) if i%p),2):
                if len({d%q,d*x%q,d*y%q})<3:
                    continue
                need(nonzero(q,p,x,y,d), "primitive cross ratio")
                positive += 1
        for x,y in combinations(range(2,p),2):
            expect_failure(nonzero(q,p,x,y,1+p),nonzero(q,p,x,y,1),"equal generators")
            killed += 1
    # At 9 independent nodes, a cubic parametrization with projections of
    # degrees 1 and 2 attains the extremal dimension. Mixed locators break it.
    def rank(rows, p):
        basis = {}
        for row in rows:
            x = [t%p for t in row]
            for i in range(len(x)):
                v = x[i]
                if not v:
                    continue
                if i in basis:
                    x = [(a-v*b)%p for a,b in zip(x,basis[i])]
                else:
                    basis[i] = [a*pow(v,-1,p)%p for a in x]
                    break
        return len(basis)
    for p in (23,31,37,41,43,47,53,59,61,67,71):
        B = [[pow(t,j,p) for t in range(1,10)] for j in range(4)]
        grow = lambda a:rank(B+[[v*t**a for t,v in enumerate(row,1)] for row in B],p)
        expect_failure(grow(1)==5,grow(2)==5,"pencil dimension")
        killed += 1
        positive += 1
    return [positive,killed]



def carbon():
    from itertools import permutations
    positive = killed = 0
    edges = list(combinations(range(4),2))
    pairings = [frozenset((frozenset((0,t)),frozenset(set(range(1,4))-{t}))) for t in range(1,4)]
    def act(g,s):
        return frozenset(g[i] for i in s)
    counts = Counter()
    for g in permutations(range(4)):
        fp = sum(i==g[i] for i in range(4))
        fe = sum(act(g,e)==frozenset(e) for e in edges)
        fixed = [frozenset(act(g,t) for t in s)==s for s in pairings]
        need(fe == sum(fixed)+fp-1, "edge permutation character")
        counts['edge'] += int(act(g,(0,1))==frozenset((0,1)))
        counts['meet'] += int(fixed[0] and g[0]==0)
        positive += 1
    expect_failure(counts=={'edge':4,'meet':2}, counts['edge']==counts['meet'], "compositum")
    killed += 1
    # Small local congruence and growth checks. At D=2^m the putative
    # substitution fails as soon as 14*2^m exceeds e*(m+1).
    for e in range(1,80):
        m = e.bit_length()+8
        need(14*2**m > e*(m+1), "exponential into polynomial")
        positive += 1
    need(2**4*3**4<2**11 and Fraction(1,3)*2<1, "torsion and age")
    need(6**2*2**8<2**14 and (1+Fraction(3,2))**4*(1+Fraction(7,4))**4<2**14, "Weil costs")
    for k in range(1,9):
        for l in (3,5,7,11,13):
            for j in range(2,l+1):
                need((comb(l,j)*l**(j*k))%l**(k+2)==0, "odd congruence")
                positive += 1
    return [positive,killed]


def brox():
    from itertools import combinations_with_replacement
    from math import isqrt
    P,M = 26006777474201,128768640
    offsets = [0,31,34,7,23,1,5,43]
    nums = [P+t*M for t in offsets]
    def stats(x):
        return len({i+j for i,j in combinations_with_replacement(x,2)})==36 and (
            x[0]*x[1]+x[2]*x[3] == x[4]*x[5]+x[6]*x[7])
    need(stats(offsets) and stats(nums), "Sidon")
    for p in nums:
        need(p%1680==41 and p<2*P and all(p%d for d in range(3,isqrt(p)+1,2)), "prime")
    products = [prod(nums[i] for i in range(8) if mask>>i & 1) for mask in range(256)]
    need(len(set(products))==256 and P**8>2**355,"cube")
    sums = Counter(a+b for a,b in combinations_with_replacement(products,2))
    need(sums[nums[0]*nums[1]+nums[2]*nums[3]]>=2, "collision")
    classes = {}
    for i,j in combinations_with_replacement(range(256),2):
        v = products[i]+products[j]
        if sums[v]>1:
            classes.setdefault(v,[]).append((i,j))
    templates = [(3,12,48,192),(12,20,34,144),(36,68,24,160)]
    predicted = set()
    for a,b,c,d in templates:
        pair = lambda t:[s for i,s in enumerate(offsets) if (1<<i)&t]
        for rule in (sum,prod):
            need(rule(pair(a))+rule(pair(b))==rule(pair(c))+rule(pair(d)), "template")
        for u in range(256):
            if (a|b|c|d)&u==0:
                predicted.add(tuple(sorted(((a|u,b|u),(c|u,d|u)))))
    need(len(classes)==len(predicted)==9 and set(map(tuple,classes.values()))==predicted,
         "all nine collisions")
    killed = 0
    for i in range(8):
        alt = nums[:]
        alt[i] += M
        expect_failure(stats(nums),stats(alt),"paired product")
        killed += 1
    need(13*717-10*932==1 and 3*927>Fraction(21,8)*932,"receiver")
    # The two endpoint tests are strict. No iteration of a factorial tower.
    need(Fraction(932-2)-Fraction(1,2)==Fraction(1859,2), "P1 lower bound")
    need(3*7**(4*4)//29==3437889369269, "degree 29 bound")
    points = list(combinations(range(7),4))
    def orbit(t):
        return {tuple(sorted((a*x+b)%7 for x in t)) for a in range(1,7) for b in range(7)}
    orbs = [orbit(t) for t in ((0,1,2,3),(0,1,2,4))]
    need(not orbs[0]&orbs[1] and orbs[0]|orbs[1]==set(points), "AGL orbits")
    return [len(sums),killed]



def archive(si):
    guards = [
        ("FourTermEquation","7 ≤ N → N ≠ 8"),
        ("FourTermEquation","HeightLe 29 N c x"),
        ("FourTermEquation","ack 13 28"),
        ("EffectiveRoth","2 ^ 64 * (n + 1) ^ 6"),
        ("EffectiveRoth","Real.log y"),
        ("EffectiveRidout","24 * (t + 1) ^ 2 + 2"),
        ("EffectiveSubspace","3 * n + 70"),
        ("EffectiveSubspace","4 ^ r * (r + 1) ^ 2"),
        ("EffectiveMordell","2 * 10 ^ 9 * d"),
        ("EffectiveMordellSharp","m + 1 = a * N"),
        ("EffectiveFaltings","def OffCosetsWith"),
        ("HeightConjecture","ack 28 (g + n + d + 5)"),
        ("SzpiroConjecture","tower 3 (12 * n + 90)"),
        ("SzpiroConjectureSharp","(d + 3).factorial ^ 160 * (36 * m + 42) ^ 2"),
        ("LangSilvermanConjecture","(2 * finrank ℚ K) ^ ack 32 A.dim"),
        ("LangSilvermanConjecture","CanonicalHeights.PolynomialBounds.OverGround"),
        ("ClassGroupsAndFields","tower 6 ((g + 2) ^ 27)"),
        ("ClassGroupsAndFields","fiveExponentialsConstant ((d + 1) * l) g"),
        ("SkolemProblem","B < k → B < k' → k % L = k' % L"),
        ("SkolemProblem","N + N + F + 440"),
        ("SkolemProblem","^[7] (k.factorial + H + 490)"),
        ("FueterPolyaExplicit","(fun x : ℕ => 2 ^ x)^[6] z ≤ n"),
        ("FueterPolyaExplicit","InjectiveFrom 421"),
        ("FueterPolyaConjecture","Odd n → N < n → Function.Injective"),
    ]
    for name, phrase in guards:
        need(phrase in si[name], "SI clause "+name+" "+phrase)
    return len(guards)


def field():
    F = Fraction
    counts = Counter()
    def check(k, value):
        need(value, k)
        counts[k] += 1

    def prices():
        # Replacement by monomial envelopes at the minimum v, all decay thereafter.
        for v in (2**20,2**20+1,2**40,2**200):
            E=v**6
            tau=F(1,v**20)
            for m in (2,3):
                gamma=4*m*(8*m/tau)**2/F(v**200,2)**2
                ratio=(v**3+(3*v*E)**2)*gamma*(11*E)**m / ((tau/(2*m))**m/2)
                check("shell",ratio< F(1,2**1000))
                # (1+tau) shell slack and loss after translation, s>=v^200, A=s^20.
                t=v**200
                check("shell",(4*E+1)*tau+(2*E+t)*F(2*m*t+1,t**20)<F(1,v**4))
                check("shell",2*m*(t-1)**2/F(t**20)<tau/(8*m))
                check("shell",(1-tau)*(1-tau-F(2*m*t+1,t**20))-F(1,t**20)>1-4*tau)
                check("arch_finite",10*v*tau+F(10*v,E)+F(2*v,v**4)+F(2,t**20)<F(1,2*v))
                check("arch_finite",2*m*m*tau+2*m*(m+4)*tau+F(10,t**20)+F(20,t**5)<F(1,2*v))
                check("shell",2*3*v+4 < v**200)
            for s in (8,32,2**20):
                # Log_R envelope for V, R>=2^64, s<R, s is not materialized.
                L0=4*s*s
                W0=comb(s+2,3)
                U=3*s**3*2**s if s<1000 else None
                if U:
                    check("V", (2*U).bit_length()*s < 10*s*s)
                check("V", 400*W0<1000*s**3 and L0<8*s*s)
                check("V", 100000*s**4*1000<10**9*s**4)
            R=2**64
            check("V",F(2,R**200)*R**100<F(1,2*R**20))
            check("V",F(1,2*R**20)-F(3*R**100,R**200)-F(2,R**1000)>F(R**100+1,R**200))
        # Five tower levels per elementary operation in the report, no Ackermann materialization.
        def budget(v,d):
            s=v+5
            L=s+5
            R=max(d,L,v)+5
            B=max(R,s)+5
            K=B+5
            n=K+5
            X=max(n,B)+5
            return L,X+5
        L,_=budget(2,2)
        U=L+5
        D=max(U,2)+5
        v1=L+5
        _,T1=budget(v1,D)
        W=max(T1,U,D)+5
        _,T0=budget(2,W)
        check("tower",T0+5<128)
        check("tower",budget(2,2)[1]<60)
        check("tower",2**(1+12)>2*(128+1+100))
        check("tower",2**(7+11)>2*(128+7+100))

    def valuations():
        # Exhaust bounded exponents in a smaller-E instance of the joint finite rounding.
        for E in (2,7,25):
            for x,y in product(range(180),repeat=2):
                if not x+y:continue
                a=max(1,max(x,y)//E)
                v=x//a,y//a
                check("pattern",0<max(v)<=2*E and a<=1+F(max(x,y),E))
                check("pattern",x+y-a*sum(v)<=F(2*max(x,y),E))
        # Model O=Z[sqrt(2)] at p=17. Frob fixes both roots.
        p=17
        roots=[i for i in range(p) if i*i%p==2]
        check("field_norm",len(roots)==2)
        for a,b in product(range(p),repeat=2):
            check("field_norm",((a+roots[0]*b)*(a+roots[1]*b)-(a*a-2*b*b))%p==0)
        # One ramified cusp and one unramified sheet in the local product model.
        for e in range(1,8):
            for coeff in range(1,10):
                for power in (7,8,9,10,11,12,105):
                    N=power//gcd(power,coeff)
                    for z in range(1,81):
                        if z%e:continue
                        u=z//e
                        check("contact",(coeff*u%power==0)==(u%N==0))
        # Integrality cannot just be dropped in the contact argument.
        check("negative_control",F(1,2)<1 and F(1,2)*2==1)
        for e in list(range(1,128))+[1000,2**20]:
            r=e*(e-1)+4*e
            b=10**5*(e+1)**4
            check("curve",F(e*r+2*e*e+e,e*b)<F(1,1000*e))
            check("curve",F(1,27*e)-F(1,1000*e)-F(1,(e+2**20)**10)>F(1,100*e))
            for k in (0,1,e*r*b):
                j=(k+e*e+e-1)//e+e
                check("curve",e*j+1-(e-1)*(e-2)//2>k and j<=10*(e+1)**2*(b+1))
        for N in range(7,1000):
            check("Wronskian_tail",(F(1,3)*(1-F(8,N))>=F(1,27))==(N>=9))
        check("negative_control",F(1,3)*(1-F(8,8))==0)
        check("negative_control",F(1,3)*(1-F(8,7))<0)

    def septics():
        cases=[]
        for a in range(1,7):
            slack=99-95-max(a-2,0)-max(5-a,0)
            check("degree35",slack==int(2<=a<=5))
            for k in range(1,6):
                check("degree35",7*k+a-2>=5*k+max(a-2,0))
        for d in range(1,6):
            check("degree35",3*d+2>2+F(2*d-2,3))
            check("degree35", (21*d-6>=20*d-1)==(d==5))
            check("degree35",21*d-6<20*d)
        for h,k in product(range(3),range(5)):
            if 3-h-k>=2:
                check("Frobenius_interpolation",6*(4-k)>13+7*h)
        check("Frobenius_interpolation",13+14-4*6==3<5)
        check("Frobenius_interpolation",2*13-2-4*5==4)
        # All vanishing exponents in the two determinant reductions.
        for j in range(-5,6):
            if j==0:continue
            for ell in range(1,6):
                check("leading_coeff",(ell*j*j)%7!=0)
        for n in range(1,6):
            for sig in (0,1):
                for ell in range(1,n+1):
                    j=n+3*ell-sig-3
                    if j and -5<=j<=n:
                        check("disc_slack",ell==1 and j>0 and n-j==sig)
                check("disc_slack",2*(n-1)+6>=n+4+sig)
                if n==5:
                    check("disc_slack",2*4-5-1>=0)
                    check("disc_slack",9>=n+4+sig if not sig else 9<n+4+sig)
        for p,q,h,s in product(range(6),range(5),range(2),range(2)):
            if p==q:continue
            if p>h:
                if h-p-3==s+3*q-4*p:
                    check("multiplicities",p==q+1 and s==h)
            else:
                k=3+s+3*q-4*p
                check("multiplicities",k<=0 or k>5-p)
        def compositions(n):
            if n==0:
                yield ()
            for i in range(1,n+1):
                for rest in compositions(n-i):
                    yield (i,)+rest
        for part in compositions(5):
            for sig in product((0,1),repeat=len(part)):
                if sum(n+4+s for n,s in zip(part,sig))<=9:
                    cases.append((part,sig))
            check("second_discs",sum(6*i-1 for i in part)>=25>9)
        check("disc_slack",cases==[((5,),(0,))])
        for i in range(1,6):
            for c in range(1,7):
                check("second_discs", (6*i*c)%7!=0 and 1<=i<=5 and i-3<3)
        orbs=[]
        for x in ((0,1,2,3),(0,1,2,4)):
            orbs.append({tuple(sorted((a*i+b)%7 for i in x)) for a in range(1,7) for b in range(7)})
        check("orbits",orbs[0].isdisjoint(orbs[1]) and orbs[0]|orbs[1]==set(combinations(range(7),4)))
        check("orbits",list(map(len,orbs))==[21,14])
        check("Brox",3*7**16//29==3437889369269)
        for m in range(29,36):
            q,r=divmod(m,7)
            bound=3*7**(4*q)//m if r else 1224*7**(4*q)//(98*m)
            if r: check("residue_floor",(q>=r+2)==(m in (29,30)))

    def side():
        roth=2**64*3**5
        sub=96**76*2**14
        check("other",roth==4482558809911421042688)
        check("other",roth<sub<2**515 and roth<2**73)
        check("other",24**160*42**2<2**(2**20))
        for u in range(1,1001):
            q=6+F(1,u)
            check("szpiro",F(5,6)+1/q==1-F(1,36*u+6))
            n=u-1
            qQ=6*F(n+7,n+1)
            check("szpiro",F(5,6)+1/qQ==F(n+6,n+7))
            check("height",1/(12*(F(1,6)-F(1,6+12*u)))==F(1,2)+F(1,4*u))
            check("other",6*u<2**64*u**6*3**5)
        for D in range(1,20):
            for n in range(40):
                check("szpiro",max(2**20,36*n+42)<2**(D+36*n+40))
    prices()
    valuations()
    septics()
    side()
    # Three negative boundary controls were included in the raw lane run.
    # Count them only here, after actually rejecting the changed tests.
    expect_failure(F(1,2) < 1, F(1,2)*2 < 1, "ignore contact inertia")
    for exponent in (7,8):
        test = lambda n: (1-F(8,n))/3 >= F(1,27)
        expect_failure(test(9), test(exponent), "extend the positive tail")
    return [sum(counts.values())-counts["negative_control"], 3]


def ordinary(root):
    """Check interval bookkeeping, conditional on the lane's analytic enclosures."""
    import ast
    c15 = root / next(name for name in PINS if "r15_41959" in name and name.endswith(".py"))
    tree = ast.parse(c15.read_text())
    nodes = [t.value for t in tree.body if isinstance(t,ast.Assign)
             and any(isinstance(v,ast.Name) and v.id=="NEW" for v in t.targets)]
    need(len(nodes)==1, "R15 literal schedule")
    schedule = ast.literal_eval(nodes[0])
    # Signed rounding outputs at the corresponding cuts, from ordered_v2.
    edges = {
        10: [97, 110, -254, -242, 264, 275, -464, -413, 484, 487, 667, 651],
        11: [-209, -333, -228, 284, 315, -371, -281, 366, 394, -543, -510, 537, 562, -701, -671, -258, -218, -307, -234, 298, 300, -345, -327, 384, 367],
        12: [218, 224, -232, -239],
        14: [180, 183, -310, -264, -405, -287, 393, 394, -551, -441, -623, -469, 183],
        23: [-63, -58, 242, 250, 342, -360, 330, 380, -484, -395, -636, -577, 599, 683, -56],
        25: [-144, -125, 150, 211, 213, 333, 300, 405, -436, -383, 386, 463, -604, -510, -139, -130, 154, 200, 227, 319, 303, 404, -408, -384, 390, 460, -674, -576, 669, 729, -730, -655, 724, 785, -919, -888, 1001, 1033, -138, -131, 156, 186, 243, 316, 307, 401, -403, -387, 392, 448, -586, -527, -670, -579, 678, 728, -132, 157, 179, 247, 314, 308, -400, -137, 158, 176, 251, 313, 309, 399, 393, 444, 767, 684, 727, 1006, 1029, 1199, 1222, -399, -388, -582, -528, -580, -717, -662, -912, -892, -1233, -1153, 1393, 1445, 1574, 1647, -136, 160, 173, 255, 302, 329, 398, 394, 436, -391, -569, -529, -669, -603, -708, -664, -908, -895, -1229, -1159, 1396, 1421, 1579, 1644, 161, 172, 288, 345, 433, -398, -556, -616, 695, 723, 730, 756, 1014, 1020, -906, -896, -1298, -1198, -1370, -1240, -1471, -1346, -133, 162, 171, 256, 279, 352, 430, -392, -549, -530, -622, 697, 718, 736, 755, -135, 164, 170, 257, 269, -393, 1015, 1019, 366, 395, 421, 701, 713, 740, 751, 1203, 1208, -905, -899, -694, -665, -668, -635, -541, -531, -1217, -1172, 1400, 1408, 165, -397, 267, 368, 420, 702, 711, 741, 750, 1207, -1215, -1175, -1266, -1200, -1339, -1255, -1467, -1384, -1531, -1456, -1771, -1706, -1844, -1755, 1599, 1642, 1622, 1683, 1686, 1725, 1990, 2029, 2045, 2134, 2182, 2247, 2241, 2291, -135, 168, -134, -396, -395, 1018, 258, 259, 391, 397, 396, 402, -902, -901, -673, -666, -667, -660, -532, -534],
    }
    goals = {10:(391,667,651,24),11:(418,384,367,28),12:(446,-232,-239,32),
             14:(487,183,183,20),23:(703,-56,-58,32),25:(739,-532,-534,88)}
    # Rounded down, with 10^-12 as unit. These are transcription checks of
    # independently computed enclosures. No L-function sums are evaluated.
    lower = {10:17257405842,11:7669888427,12:8298503804,
             14:15423825146,23:10167746335,25:8180432733}
    safe = {10:1725,11:766,12:829,14:1542,23:1016,25:818}
    need(set(schedule)==set(goals)==set(edges), "root roster")
    for i, end in goals.items():
        boxes, current = {}, 0
        need(safe[i]*10**7 < lower[i], "strict recorded slack")
        for length, start, records in schedule[i]:
            need(boxes.keys() <= {j for j,a,b in start}, "rolling labels")
            for j,lo,hi in start:
                need(lo<hi, "empty initial cell")
                boxes.setdefault(j,[lo,hi])
            need(len(boxes)==1+max(boxes)-min(boxes), "label gaps")
            for j,s,ref,w in records:
                t=edges[i][current]
                need(abs(t)<4000 and s in {-1,1} and s*(t-ref)>=0, "rounding direction")
                need(len(w)==2*(length//16-1) and max(map(abs,w))<10**13, "dual")
                lo,hi=boxes[j]
                if i==25 and current==241:
                    need((j,lo,hi,s)==(739,-532,-531,1), "last live cell")
                if s==1:
                    boxes[j][1]=min(hi,t)
                else:
                    boxes[j][0]=max(lo,t)
                current+=1
                if boxes[j][0]>=boxes[j][1]:
                    break
            if boxes[j][0]>=boxes[j][1]:
                break
        need(current==len(edges[i]) and (j,*boxes[j],2*len(boxes))==end, "final contradiction")
    need(sum(map(len,edges.values()))==311 and sum(t[-1] for t in goals.values())==224, "row counts")
    expect_failure(Fraction("0.01542") < Fraction(lower[14],10**12),
                   Fraction("0.01566") < Fraction("0.015477891"), "zero 14 overclaim")
    return [311,1]


def split_field():
    """An explicit totally real field, two simultaneous contacts over 17."""
    one, alpha, square = (1,0,0), (0,1,0), (0,0,1)
    basis = (one, alpha, square)
    def mul(x,y):
        a,b,c=x
        d,e,f=y
        return a*d-b*f-c*e,a*e+b*d+3*(b*f+c*e)-c*f,a*f+b*e+c*d+3*c*f
    def add(*a):
        return tuple(map(sum,zip(*a)))
    def sm(n,x):
        return tuple(n*i for i in x)
    def pw(x,n):
        y=one
        for _ in range(n):
            y=mul(x,y)
        return y
    def norm(x):
        a,b,c=x
        return a**3+6*a*a*c-3*a*b*b+3*a*b*c+9*a*c*c-b**3+3*b*c*c+c**3
    def ev(x,r):
        return x[0]+x[1]*r+x[2]*r*r
    def act(x,t):
        return add(sm(x[0],one),sm(x[1],t),sm(x[2],mul(t,t)))
    def sigma(x):
        return act(x,(-2,0,1))
    a,b=(1,-4,0),(3,1,0)
    A,B=mul(a,a),mul(b,b)
    x,y,z=mul(A,B),sm(-2,A),sm(-1,B)
    rows=x,y,z,add(x,y,z)
    need(norm(a)==norm(b)==17, "split factors")
    for r,which in [(-4,[0,1]),(-3,[0,2]),(7,[])]:
        need((r**3-3*r+1)%17==0 and
             [i for i,t in enumerate(rows) if ev(t,r)%17==0]==which, "joint pattern")
    d1,d2=pw(a,3),pw(b,3)
    left=mul((2725773,-327792,-946134),d1)
    need(add(left,sm(3926,d2))==one,"coprime ideals")
    expect_failure(add(left,sm(3926,d2))==one,add(left,sm(3927,d2))==one,"wrong glue")
    # Enclose the three real roots and bound each polynomial via the mean value theorem.
    for n,j in [(-1879386,1),(347296,2),(1532088,0)]:
        l,r=Fraction(n,10**6),Fraction(n+1,10**6)
        f=lambda x:x**3-3*x+1
        need(f(l)*f(r)<0,"cubic bracket")
        e=[(abs(t[1])+4*abs(t[2]))*(r-l) for t in rows]
        need(all(i==j or abs(ev(t,l))+e[i] < abs(ev(rows[j],l))-e[j]
                 for i,t in enumerate(rows)), "distinct frames")
    u=add(*(pw(t,4) for t in rows[:3]))
    h=mul(u,mul(d1,d2))
    need(norm(h)==16599875346296274949787503068552
         and norm(h)==norm(u)*17**6 and gcd(norm(u),5)==1,"norm price")
    need(mul(h,mul(sigma(h),sigma(sigma(h))))==sm(norm(h),one),"conjugate product")
    # Feasible dual residues use all three traces, not a single coordinate.
    gram=[[mul(i,j)[2] for j in basis] for i in basis]
    need(gram==[[0,0,1],[0,1,0],[1,0,3]],"codifferent")
    other=add(x,mul(alpha,y),mul(square,z))
    count=0
    for t in (5,3):
        by_dual=by_coord=0
        for w in product(range(t),repeat=3):
            v=add(w,other)
            dual=all(mul(mul(u,v),i)[2]%t==0 for i in basis)
            coord=all(i%t==0 for i in v)
            if t==5:
                need(dual==coord,"dual residue")
            by_dual+=dual
            by_coord+=coord
            count+=1
        need(by_coord==1,"unique")
        if t==5:
            need(by_dual==1,"unit")
        else:
            expect_failure(by_dual==27,by_dual==by_coord,"drop coprimality")
    # Inert Frobenius changes the embedding. A base perturbation loses all
    # terms of degree 1..4 on taking the fifth power in characteristic five.
    def residue(v):
        return tuple(i%5 for i in v)
    conj=[h,sigma(h),sigma(sigma(h))]
    need(len({residue(s) for s in conj})==3,"separated")
    need({residue(pw(s,5)) for s in conj}=={residue(s) for s in conj}, "Frobenius")
    for t in conj:
        for e in basis:
            for i in range(1,5):
                need(residue(sm(comb(5,i),mul(pw(t,5-i),pw(e,i))))==(0,0,0),"base jet")
                count+=1
    # Omitting one exceptional prime outright cannot be paid by its support.
    for N in (7,9,10,29,35,100,101,1024):
        a=N if N<=100 else 9
        order=10**9*N+1
        kept=a*(order//a)
        expect_failure(order-kept<=a-1,order-0<=a-1,"omit exceptional powers")
        rate=(Fraction(1,3)-Fraction(1,3*a)-Fraction(2,1000)-Fraction(1,10**6))
        rate*=1 if N<=100 else Fraction(93,101)
        need(rate>Fraction(269,1000), "exceptional charge")
        count+=1
    return [count,10]


def put(path, data):
    if path.exists():
        need(path.read_bytes() == data, "existing output mismatch " + path.name)
    else:
        with path.open("xb") as out:
            out.write(data)


def replay(args):
    need(__debug__, "use python3 without optimization")
    root, upstream = args.root.resolve(), args.upstream.resolve()
    report, seals = check_seals(root)
    si = sources(root, upstream)
    modules = extract(report)
    print("specific SI clauses",archive(si))
    lean = args.lean.resolve()
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    need("version 4.34.1," in version and LEAN_REV in version, "standalone parser")
    work = args.work.resolve()
    need(not work.is_relative_to(root) and not work.is_relative_to(upstream), "external work dir")
    key = digest(("|".join(seals+[version, MANIFEST, TAR, REV])).encode())
    inputs = work / key
    inputs.mkdir(exist_ok=True, parents=True)
    for name, data in modules.items():
        put(inputs / name, data.encode())
    put(inputs / "Parse.lean", PARSER.encode())
    print("pins: 41 SI, 106 manifest, 2 upstream manuscripts,", len(PINS), "local dependencies")
    print("key", key, "standalone", version)
    print("zero-seals and verifier", *seals)

    def stage(name, action):
        for i in range(1, 10000):
            record = inputs / f"{name}-{i:04d}.json"
            if not record.exists():
                break
            try:
                v = json.loads(record.read_text())
                if v["key"] == key and v["stage"] == name and v["sha"] == digest(json.dumps(v["result"], sort_keys=True).encode()):
                    print(name, "resumed", v["result"])
                    return v["result"]
            except (ValueError, KeyError, TypeError):
                continue
        else:
            raise ValueError("too many invalid checkpoints")
        result = action()
        body = {"stage": name, "key": key, "result": result, "sha": digest(json.dumps(result, sort_keys=True).encode())}
        put(record, (json.dumps(body, sort_keys=True) + "\n").encode())
        print(name, "fresh", result)
        return result

    def parse():
        env = dict(os.environ, BRIDGE_FILES=":".join(MODULES))
        run = subprocess.run([str(lean), "Parse.lean"], cwd=inputs, env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        need(run.returncode == 0, run.stdout)
        entries = dict(re.findall(r"parse-ok (\w+\.lean) (\d+) commands", run.stdout))
        need(entries.keys() == MODULES.keys(), run.stdout)
        # One malformed file must fail in the native parser, independently of source digests.
        put(inputs / "Negative.lean", b"theorem noBody (x : Nat : Nat := x\n")
        env["BRIDGE_FILES"] = "Negative.lean"
        neg = subprocess.run([str(lean), "Parse.lean"], cwd=inputs, env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        need(neg.returncode != 0 and "Negative.lean:" in neg.stdout and "error:" in neg.stdout,
             "malformed declaration accepted or wrong error")
        return entries

    syntax = stage("syntax", parse)
    headers = stage("headers", lambda: interface(si, modules, root))
    updates, overspend = stage("ordinary", lambda: ordinary(root))
    need(updates==311 and overspend==1, "ordinary transcript")
    count = 1 + sum(headers.values()) + overspend
    for op in (binary, gauss, rank_test, primitive, carbon, brox, field, split_field):
        p, n = stage(op.__name__, op)
        need(p>0 and n>0, "empty stage")
        count += n
    need(count>=60 and len(syntax)==len(MODULES), "coverage")
    print(f"PASS {count}/{count} mutations rejected including one native syntax negative")
    print("Finite and lexical checks. No Lean elaboration, universal proof or analytic summation certified.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--root", type=Path, required=True)
    cli.add_argument("--upstream", type=Path, required=True)
    cli.add_argument("--work", type=Path, required=True)
    cli.add_argument("--lean", type=Path, required=True)
    replay(cli.parse_args())
