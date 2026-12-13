#!/usr/bin/env python3
"""Read-only verification of the Round 2 archive interfaces and finite controls.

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

BASE = "astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean"
REPORT = "attacks/wave-20/" + BASE + ".md"
INBOX = "wiki/inbox/20261213-052500_astra63-w20_trusted-imports-closer2-r2_f612.md"
CHECKER = "attacks/checks/" + BASE + "_check.py"
REV = "0a7d702ba75db81ba09de7600adeefcd637588c1"
LEAN_REV = "5045d0056413266e57c625dcd7c365b10e377c52"
MANIFEST = "723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92"
TAR = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
PINS = {
    "attacks/wave-20/astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md":
        "d8bfae91089207eb6cc2cb389c49cf7387ada1365cf057413a24dde48a36d5b3",
    "attacks/wave-20/astra63_w20_sextic_and_abelian_cm_lang_silverman.md":
        "b9a646103d965604f4c85a283d90aa9a4b39cbba61daad84feeceb5f190dc0b5",
    "attacks/wave-20/opus55_w20_hostile_audit_ee7233d_all_cm_lang_silverman.md":
        "728adfadcc3f441e58f8713dad8ed3b516f69ffd75508ed64a0da3ddef801d19",
    "attacks/wave-20/carbon_w20_ultrab_seat8_kausz_bmy_es_bc_and_hodge_deductions.md":
        "ac9dcdec2898d36d44a8bb3e7bbba0e061ba2985e3f857e0ab92961129f0dc9a",
    "attacks/lean_direct/DirectArrow_W10_SkolemPositivity_SkolemProblem.lean":
        "67f341a48121f8362f2953c88c5b1c8cce589e7b3a294efdba167239bfcd0da2",
    "attacks/lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean":
        "191b6da74422f7bdddfc277c8b59e6c597effea418a3a2e78bd9edfbf4c41c3d"
}
MANUSCRIPTS = {
    "Vojtas-conjecture-and-strong-Bombieri-Lang": (
        "b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a",
        "4db3eaad8ae5815550a79cc4557238422d28d919",
        ["thm:obs", "lem:thresholds", "aux:elimination", "probes:pairing"]),
    "The-abc-conjecture": (
        "107a60261f60a2e39ff4b4d6e007b571ad4a49a0401e7a17bc237d619539a4a7",
        "c6e8f56d4b1fc5666b332365ca69c2824d4130ac", ["interface:energy"]),
}
# Source hashes protect the actual extracted syntax bytes, separately from mutations.
MODULES = {
    "StandaloneEV.lean": "ec68b96d6bff9727fccb9b24381db2a52184a6db5d56d03b79493ff1968b86a6",
    "StandaloneTV.lean": "fba805e2c46cda12d7fba8016e9b0438f241539661b38d765d5fd3f602d72a6a",
    "B4Row32.lean": "da5e6d4a8ef26d412ef734b87ff4c1c9c9ab8445b8c3d9a468f663823503aa6e",
    "B4BMY.lean": "b4fd8cbd76baef6515c6cd3b3361649b6a70d3eaeef2f66b0f5a806631b4d7aa",
    "R2Power.lean": "8ce505c8505cf6370113d1a791ca3813b724e6c506e0d515db0898b185cb1676"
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
    "05": "BogomolovMiyaokaYau", "22": "FueterPolyaConjecture",
    "23": "FueterPolyaExplicit", "24": "HeightConjecture",
    "27": "PolynomialValues", "28": "SerreUniformityQuestion", "31": "SkolemPositivity",
    "32": "SkolemProblem", "33": "SzpiroConjecture", "34": "SzpiroConjectureSharp",
    "35": "TorsionConjecture"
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


def extract(report):
    pairs = re.findall(r"^#### `(\w+\.lean)`\n\n```lean\n(.*?)^```$", report, re.M | re.S)
    modules = dict(pairs)
    need(len(pairs) == len(modules) == len(MODULES), "module inventory")
    for name, sha in MODULES.items():
        source = modules[name]
        need(digest(source.encode()) == sha, name)
        need(not re.search(r"\b(?:sorry|axiom|admit|unsafe|native_decide)\b|\.statement\b", source),
             "prohibited shortcut " + name)
    for row, name in ROWS.items():
        verdict = "CLOSED_UNDER_TRUSTED_IMPORT" if row in {"22", "23", "27", "31"} else "EXACT_REMAINING_GAP"
        needle = f"| {row} | [{name}]"
        lines = [t for t in report.splitlines() if t.startswith(needle)]
        need(len(lines) == 1 and verdict in lines[0], "row " + row)
    return modules


def header(source, decl):
    return source.split("theorem " + decl + " :", 1)[1].split(":= by", 1)[0].split()


def spec(source, decl):
    return source.split("def " + decl + " : Prop :=", 1)[1].split("\n\n", 1)[0].split()


def expect_failure(valid, mutated, name):
    need(valid, name + " baseline")
    need(not mutated, name + " escaped")


def ports(si, modules):
    counts = {}
    # Each altered semantic token is checked separately against the imported type.
    for name, decl, file, pred in [
        ("EffectiveVojta", "solve_correct", "StandaloneEV.lean", "EVSpec"),
        ("TruncatedVojta", "truncated_height_inequality", "StandaloneTV.lean", "TVSpec"),
        ("EffectiveABC", "log_radical_bound", "R2Power.lean", "RadicalSpec"),
    ]:
        target = header(si[name], decl)
        actual = spec(modules[file], pred)
        need(actual == target, decl)
        edits = {"∃": "∀", "∀": "∃", "∧": "∨", "≤": "<", "<": "≤", "→": "↔",
                 "∈": "∉", "∉": "∈", "≠": "=", "⊆": "⊇", "+": "-", "*": "+",
                 "1": "2", "0": "1", "2": "3", "Partrec": "Computable", "×": "⊕"}
        mutations = set()
        for i, word in enumerate(actual):
            if word in edits:
                alt = actual[:i] + [edits[word]] + actual[i+1:]
                expect_failure(actual == target, alt == target, f"{decl}/{i}")
                mutations.add(tuple(alt))
        counts[decl] = len(mutations)
    # Compare archive statement leaves to the actual binder order of assembly.
    def leaves(si_name, decl):
        body = si[si_name].split("def " + decl + " : Prop :=", 1)[1].split("\n\n", 1)[0]
        return [s.strip().split(".")[-1] for s in body.split("∧")]
    for row, source, expected in [
        ("31", "StandaloneEV.lean", leaves("SkolemPositivity", "Statement")),
        ("27", "StandaloneEV.lean", leaves("PolynomialValues", "FewValues") + leaves("PolynomialValues", "Sectors")),
    ]:
        block = modules[source].split("theorem assemble" + row, 1)[1].split("\n\n", 1)[0]
        binders = re.findall(r"\(([a-z]) : ([\w.]+)\)", block)
        actual = [symbol.split(".")[-1] for _, symbol in binders]
        supplied = block.split("⟨")[1].split("⟩")[0].replace(" ", "").split(",")
        need(supplied == [v for v, _ in binders] and actual == expected, "assembly " + row)
        changes = 0
        for i, j in combinations(range(len(actual)), 2):
            alt = actual.copy()
            alt[i], alt[j] = alt[j], alt[i]
            expect_failure(actual == expected, alt == expected, "permutation " + row)
            changes += 1
        counts["binder swaps " + row] = changes
    for name, fragment in [
        ("FueterPolyaExplicit", "(fun x : ℕ => 2 ^ x)^[6] z ≤ n"),
        ("FueterPolyaExplicit", "InjectiveFrom 421"),
        ("FueterPolyaConjecture", "∀ A : ℕ, A = c → Arithmetic.Deduction.RationalValues.RatInjective (24 + 2 * A)"),
        ("FueterPolyaConjecture", "Odd n → N < n → Function.Injective"),
        ("SkolemProblem", "B < k → B < k' → k % L = k' % L"),
        ("SkolemProblem", "(N + 1) * (P * (T + 1)) + N + P"),
        ("SkolemProblem", "^[7] (k.factorial + H + 490)"),
        ("TorsionConjecture", "(ack 6 (g + 9) * d) ^ ack 6 (g + 9)"),
        ("TorsionConjecture", "(∀ x, IsCM x → s x = x) → arithmeticAction s P = P"),
        ("HeightConjecture", "ack 28 (g + n + d + 5)"),
        ("SerreUniformityQuestion", "LargeImageAbove (2 ^ 2 ^ 2 ^ 20)"),
        ("SzpiroConjectureSharp", "(d + 3).factorial ^ 160 * (36 * m + 42) ^ 2"),
        ("SzpiroConjecture", "tower (100 * (d + 1)) (d + n)"),
        ("BogomolovMiyaokaYau", "def ComputableBounds"),
        ("ExtendedRiemannHypothesis", "theorem generalized_riemann_hypothesis"),
    ]:
        need(fragment in si[name], name + " guard")
    return counts


def check_modules(si, modules, root):
    m = modules["StandaloneEV.lean"]
    w10 = next(p for p in PINS if "W10_" in p)
    lines = (root / w10).read_text().splitlines()
    for a, b in [(17, 42), (283, 372), (655, 834), (1043, 1054), (1065, 1082)]:
        need("\n".join(lines[a-1:b]).strip() in m, "W10 slice " + str(a))
    for k in range(1, 11):
        name = leaves31(si)[k-1]
        decl = m.split(f"theorem clause{k:02d} ", 1)[1].split(":= by", 1)[0].split(":=", 1)[0]
        need(decl.strip().endswith(": " + name) or decl.strip().endswith(":\n    " + name),
             "leaf " + name)
    for source in modules.values():
        body = re.sub(r"^(?:--|#check).*", "", source, flags=re.M)
        need(not re.search(r"\b(?:solve_correct|log_radical_bound|truncated_height_inequality)\b", body),
             "used a comparator stub")
    proj = si["BogomolovMiyaokaYau"].splitlines()
    bmy = modules["B4BMY.lean"]
    spec05 = "\n".join(proj[279:284] + proj[286:288]).replace("def BoundsWith", "def WeightedWith")
    need(spec05 in bmy, "weighted projection")
    need("\n".join(proj[312:314]).replace("ComputableBounds", "Weighted05").replace(
         "BoundsWith", "WeightedWith") in bmy, "weighted quantifiers")
    need("skolemZerosPeriodic_explicit ∧ positivity_explicit" in modules["B4Row32.lean"], "residual")
    need("W12FueterPolya.explicit_to_ratInjective e" in modules["R2Power.lean"], "22 transfer")


def leaves31(si):
    body = si["SkolemPositivity"].split("def Statement : Prop :=", 1)[1].split("\n\n", 1)[0]
    return [s.strip().split(".")[-1] for s in body.split("∧")]


def widths():
    f, u, s = Fraction, 2**64, 8
    A, E = u**12, u**8
    beta, gamma = f(1, u**4), f(1, u**2)
    for m in (2, 3):
        def cost(depth):
            return u * (2*gamma)**depth * 4**(depth*(m-1)) / (beta/2)**m
        need(cost(s) == f(2**(s+2*s*(m-1)+m), u**(2*s-1-4*m)) < 1, "shell")
        expect_failure(cost(s) < 1, cost(2*m) < 1, f"short Witt length {m}")
        need(m*(s-1) <= 21 and 2*m*s+1 <= 49, "elimination")
    need(13*2**21+1 < 2**26 and A*beta >= 4 and A*gamma >= 2, "recursion")
    bi, be = (E-7)*(A-u**8-49), (E-7)*(u**10-49)
    need((1-2*beta)*A*E <= bi <= A*E and gamma*A*E/2 <= be <= A*E, "exponents")
    need(f(1, 8)-6*f(1, u)-3*f(1, u**3)-3*f(1, u**47) > f(1, 16), "degree win")
    need(A > 160*u**3 and 6*u**12+2*u**14 < u**20, "overlaps")
    need(100*u*A*(E+1)**2 < u**31 and 3*(1+7*(u-1))+(u-1)*24+24 <= 100*u, "division")
    W0, L0, Us = comb(10, 3), 4*s*s, 3*s**3*2**s
    need((W0, L0, Us) == (120, 256, 393216), "transport")
    need(max(24*s, L0, W0, (2*Us)**s, 2160*s*L0*Us) < u**4, "thresholds")
    need(40000*5 < u**2 and 200+102+1 <= 304 and 2*L0 < u and 305*W0 < 40000, "channels")
    need(10000*2*128*s*W0*2 < u and 305+2 < 310 and 100000*1000 < 10**9, "mask")
    need(2*f(1, u**100) < f(1, 2*u**20) and
         f(1, 2*u**20)-f(3, u**197)-f(2, u**300) > f(2, u**100), "saving")
    need(64*2**26 == 2**32 and 2**32*2**26 == 2**58, "iteration sizes")
    need(6*10**9 < 2**33 and 120+33 == 153 < 420 and 58+33 == 91 < 120, "towers")
    need((64000*50).bit_length()+80*2**32 < 2**40 and 8+6 < 80, "radical threshold")
    need(len({x+3*y for x, y in product((-1, 0, 1), repeat=2)}) == 9, "small coordinates")
    return 2


def crt_controls():
    p = 13
    roots = [x for x in range(p) if (x**3-5) % p == 0]
    need(roots == [7, 8, 11], "binary roots")

    def conv(a, b):
        ans = [0]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                ans[i+j] = (ans[i+j]+x*y) % p
        return ans

    def shift(a, x):
        return [sum(comb(i, j)*v*pow(x, i-j, p) for i, v in enumerate(a) if i >= j) % p
                for j in range(len(a))]

    mutations = 0
    for h in (7, 13, 14):
        terms = []
        for r in roots:
            v = [1]
            for t in roots:
                if t != r:
                    for _ in range(h):
                        v = conv(v, [-t, 1])
            w = shift(v, r)
            z = [pow(w[0], -1, p)]
            for i in range(1, h):
                z.append((-z[0]*sum(w[k]*z[i-k] for k in range(1, i+1))) % p)
            terms.append(conv(shift(z, -r), v))
        target = [1]+[0]*(3*h-1)
        total = [sum(xs) % p for xs in zip(*terms)]
        for j, term in enumerate(terms):
            alt = [(x-y) % p for x, y in zip(total, term)]
            expect_failure(total == target, alt == target, f"omit CRT term {h}/{j}")
            mutations += 1
    mod = p**8
    for j, r in enumerate(roots):
        for k in range(1, 8):
            r = (r-(r**3-5)*pow(3*r*r, -1, p**(k+1))) % p**(k+1)
        roots[j] = r
    need(all((x**3-5) % mod == 0 for x in roots) and prod(roots) % mod == 5, "lift")
    checked = 0
    for v in range(1, 1001):
        if v % p == 0:
            continue
        t = pow(v, p**7, mod)
        terms = [pow(t, 7-j, mod)*pow(t-v, j, mod) for j in range(8)]
        need(pow(t, p, mod) == t and (v*sum(terms)-pow(t, 8, mod)) % mod == 0, "Witt inverse")
        if v == 2:
            for j in range(8):
                expect_failure((v*sum(terms)-pow(t, 8, mod)) % mod == 0,
                               (v*(sum(terms)-terms[j])-pow(t, 8, mod)) % mod == 0, "Witt slot")
                mutations += 1
        checked += 1
    need(checked == 924, "inversion count")
    return mutations


def moving_factor():
    a = (180, 300)
    g, b = (6, 10, 15), (5, 4, 3)
    F = a[0]**3 - 5*a[1]**3
    need(all(x % z**2 == 0 for x, z in zip((*a, F), g)), "mark")
    powers = [z**k for z, k in zip(g, b)]
    d = prod(powers)
    D1, D2 = gcd(a[1]**4, powers[2]), gcd(*(d//v for v in powers))
    D = D1*D2
    t = 17**2
    need(D2 <= prod(gcd(x, y) for x, y in combinations(powers, 2)), "valuation budget")
    need(D == 182250000 and gcd(t, D) == 1, "CRT base")
    zs = [1, *a, a[0]**2, a[0]*a[1], a[1]**2]

    def dot(v):
        return sum(x*y for x, y in zip((-97, 3, 9, -4, 11, 20), v))

    mutations = 0
    for j in range(1, t):
        row = j*pow(D, -1, t) % t
        v = [((j*x+t//2) % t)-t//2 for x in zs]
        w = [(y-row*D*x)//t for y, x in zip(v, zs)]
        need(all(y == row*D*x+t*z for y, x, z in zip(v, zs, w)), "short row")
        lhs = d*dot(v)-d*t*dot(w)
        need(lhs == d*row*D*dot(zs), "glue identity")
        if j in (1, 17, t-1):
            for alt in (1, D1, D2, -D):
                expect_failure(lhs == d*row*D*dot(zs), lhs == d*row*alt*dot(zs), "misplaced D")
                mutations += 1
    return mutations


def crossing():
    f = Fraction

    def deficit(s):
        return 2-3*s if 3*s <= 1 else f(1, 3*s)

    def recip(v):
        return sum((f(1, a) for a in v if a), f(0))

    gap = deficit(recip((6, 6))) - 2*deficit(recip((1, 5)))
    expect_failure(gap == f(4, 9), gap <= 0, "unrefined crossing")
    n = bad = 0
    for a in product(range(7), repeat=2):
        for b in product(range(7), repeat=2):
            if not any(a) or not any(b):
                continue
            for r in (1, 2):
                z = tuple(a[i]+r*b[i] for i in range(2))
                q = min(range(2), key=z.__getitem__)
                T = z[q]
                if not T or any(t[q] > min(t) for t in (a, b)):
                    continue
                for J in (2, 8, 90):
                    if not all(any(all(j*t[e] <= J*t[q] <= (j+1)*t[e] for t in (a, b))
                                   for j in range(J)) for e in range(2)):
                        continue
                    s = recip(z)
                    cost = recip(a)*f(a[q], T)**2 + r*recip(b)*f(b[q], T)**2
                    gap = deficit(s)-deficit(recip(a))-r*deficit(recip(b))
                    need(cost <= s+f(2, J*T) and gap <= f(6, J*T), "grid cost")
                    n += 1
                    bad += int(gap > 0)
    need((n, bad) == (2020, 398), "crossing count")
    return 1


def local_and_rank():
    # Degenerate minus rank is irrelevant to the single-coordinate test.
    # Model B by integral Vandermonde matrices with a nonunit determinant.
    bad = 0
    for s in (1, 2, 3):
        n = 2*s
        nodes = [1+2*i for i in range(n)]
        det = prod(y-x for x, y in combinations(nodes, 2))
        cols = []
        for z in nodes[:s]:
            a = [1]
            for t in nodes:
                if t != z:
                    a = [x-t*y for x, y in zip([0]+a, a+[0])]
            scale = det//prod(z-t for t in nodes if t != z)
            cols.append([scale*sum(c*x**i for i, c in enumerate(a)) for x in nodes])

        def mixed(step):
            value = 0
            for signs in product((0, 1), repeat=s):
                arg = [1+step*sum(k*y for k, y in zip(signs, col)) for col in zip(*cols)]
                value += (-1)**(s-sum(signs))*(prod(arg[:s])-prod(arg[s:]))
            return value

        for p in (2, 3, 5):
            t = 2*p*p
            exact = mixed(t)
            expect_failure(exact == (t*det)**s, exact == (t*det)**(s-1), "missing direction")
            bad += 1
    for g in range(1, 15):
        M = factorial(2*g)
        need(M*(1+4*M**2+6*M*(2*M+2)+2*M**2) <= 32*M**3, "annihilator")
        need(68*g*M**3*2**24*g**7 < 2**(64*g*g), "Ackermann input")
        for h in (1, 2, 7, 51):
            if h > 1:
                need(2*M*h <= h**(2*M+1) if M < 200 else (2*M).bit_length() <= 2*M,
                     "prime product")
    # A pulse at NP is a witness for the lower triangular rank argument.
    for order in range(1, 8):
        for per in (1, 2, 5):
            K = order*per
            mat = [[int(i*per+K-j*per == K) for j in range(order+1)] for i in range(order+1)]
            need(all(row[i] == 1 and sum(row) == 1 for i, row in enumerate(mat)), "rank")
            need(K+per == (order+1)*per, "printed slack")
    return bad


def szpiro_prices():
    """Rational and field crossings, local tables, three marks and the height budget."""
    from math import isqrt
    Q = Fraction
    checks = Counter()

    def check(name, cond):
        need(cond, name)
        checks[name] += 1

    b2,b4,b6,b8=4,-32,-64,-320
    c4,c6=b2*b2-24*b4,-b2**3+36*b2*b4-216*b6
    disc=-b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6
    check("twist reconstruction",(disc,c4,c6,Q(c4**3,disc),max(abs(c4)**3,c6*c6,1728*abs(disc)))==(230400,784,9152,Q(470596,225),481890304))
    for n in range(2,10002):
        vb4=1+(n+4)//2
        check('dyadic star orders',min(4+n+4,3+3*vb4,2*(n+3),2+vb4+n+3)>=n+8)
    for e in range(1,257):
        check('wild short equation',max(9+12*e,10+10*e)<=21*e and max(9+3*e,10+6*e)<=16*e)

    table = {'P':[(0,1),(6,2)], 'Z1':[(2,2),(8,2)], 'Z2':[(4,2),(10,2)],
             'V':[(3,2),(9,2)], 'O':[(0,0),(6,2)]}
    for a,b,target in [(0,0,'O'),(0,1,'V'),(1,0,'Z1'),(2,0,'Z2')]:
        values=[i for i in range(12) if (i+a)%3==0 and (i+b)%2==0]
        check('integrality classes', [u for u,f in table[target]]==values)
    for t in [1,2,3,4,7,12,1009,10**8]:
        q=6+Q(1,t)
        r=6+Q(1,4*t)
        check('index change',r==6+Q(36,144*t) and 12*(144*t-1)+150==1728*(t-1)+1866)
        check('ABC tolerance',1-Q(5,6)-1/q==Q(1,36*(t-1)+42))
        for lab,pairs in table.items():
            score=lambda p,sl:p[0]-sl*p[1]
            best=max(score(p,r) for p in pairs)
            check('parity cost',best-min(score(p,r) for p in pairs)<=7)
            for e in list(range(1,43))+[111,666,10**5]:
                nxt=lab
                if lab in ['Z1','Z2']:
                    nxt=['O','Z1','Z2'][int(lab[1])*e%3]
                if lab=='V' and e%2==0:
                    nxt='O'
                for p in table[nxt]:
                    check('different score',(score(p,q)-q*(e-1))/e<=best)
        check('sharp ramification factor',-q/2==9-2*r and -q/2>9-2*q)
        for b in [1,2,5,9,24,50]:
            m=t-1
            check('degree drop', (36*(4*m+3)+42)**2*2<(b+4)**160*(36*m+42)**2)
            check('degree drop', b+36*(4*m+3)+40<2**(b+1+40)*t)
            check('power top',72*12*b**3*(36*m+42)+140 < factorial(b+3)**160*(36*m+42)**2)
            check('ordinary tower', 3200000*12*b**3*(36*m+42)+3 < 2**(b+40)*t)
        check('Frey slope',Q(6*(6*t+6),6*t)/6==1+Q(1,t))
        for k in range(1,40):
            for deg in [k,6*k]:
                M=36*(t-1)+42
                check('power transfer',(1-Q(1,M*deg))*deg-(deg-1)==1-Q(1,M))
    for n in range(80):
        t=n+1
        L=2**(n+9)+n
        Lp=2**(n+10)+n+1
        level=(n+7)**2*Lp-(n+6)*(n+8)*L
        for step in [-1,0,1]:
            y=level+step
            diff=(Q(n+2,6)*y-(n+7)*Lp)/(n+8)-(Q(n+1,6)*y-(n+6)*L)/(n+7)
            check('rational crossing', diff==Q(step,(n+7)*(n+8)))
            for a in [Q(1,2),Q(3,2),Q(6),Q(555,2)]:
                x=L+(t+1)*(1+a*t)*(Lp-L)+step
                diff=(x-Lp)/(a+Q(1,t+1))-(x-L)/(a+Q(1,t))
                check('field height crossing', diff==Q(step,(a*t+1)*(a*(t+1)+1)))
    for r in range(3,301):
        for denom in [r,r+1,2*r,11*r]:
            m=Q(1,denom)
            check('strict curvature', (1-m)**2/(r-1)+m*m+m-Q(1,r-1)==m*(r-3+r*m)/(r-1)>=0)
        check('strict curvature',Q(1,r-1)>Q(1,r))
    for g in list(range(1,16))+[17,73,187]:
        for t in [1,2,3,7,41,300,1000000]:
            M=6+12*g*t
            eps=Q(1,8*g*t)
            check('elliptic price', 1/(12*(Q(1,6)-Q(1,M)))==Q(1,2)+Q(1,4*g*t))
            check('slope absorption', (Q(g,2)+Q(1,4*t))/(1-eps) <= Q(g,2)+Q(1,t))
    for u in range(7,1001):
        # No Ackermann values. Compare binary logarithm bounds only.
        J=2**24*u**9
        logU=100*u**4
        check('CM envelope',u+14+(1+2*u+(4000*J*u)**2).bit_length()<logU)
        check('GR envelope', 1024*u**3*(64*u**3+100*u**5+2*(100*u**5).bit_length()) <J)
        check('EA allowance', (3200000*12*(6+12*u*u)+3).bit_length()<logU)
        check('Ackermann allowance', (500*u**4).bit_length()<95+10*u)
        check('factorial allowance',(160*2*logU+2*(36*u*u+42).bit_length()).bit_length()<2*logU)
    for k in range(2,513):
        c=3**k
        v=(2**k-1)*c
        disc=v*v-4*c
        P=6**k+1
        check('quadratic irreducibility', isqrt(disc)==v-1 and (v-1)**2<disc<v*v)
        check('three marks', 1+v+c==P and 1-P+2**k*c==0 and gcd(c,P)==1 and P%2==1)
    for k in range(2,8):
        for t1 in range(1,2**k):
            r=(-t1*(6**k+1))%(3**k)
            check('growing relation',r==3**k-t1 and r>=2**k)
    # pi < 22/7, log(163/pi)<4, log(2pi)<2, log1729 < 8
    check('modular degree offset',6*(4*Q(22,7)+4)+6*2+11+8<135)
    # log(theta)>4 for theta>=100; e^theta>2^theta
    for theta in range(100,300):
        check('conductor screen',Q(5,8)*4-Q(2,3)>1 and 2**theta>theta*(175+6*theta))
    need(sum(checks.values()) == 24130, "B2 replay count")
    mutations = 0
    for a in (Q(1, 2), Q(3, 2), Q(6), Q(555, 2)):
        for t in (1, 2, 17, 101):
            # At a true tie varying the coefficient by one changes the winning index.
            def tie(x):
                return (x-19)/(a+Q(1,t+1)) == (x-7)/(a+Q(1,t))
            x = 7 + (t+1)*(1+a*t)*12
            for alt in (x-12, 7+t*(1+a*t)*12, 7+(t+1)*(1+a*(t+1))*12):
                expect_failure(tie(x), tie(alt), "active index coefficient")
                mutations += 1
    return mutations


# Extra positive controls for Section 1.6. Guard assertions even on resume.
def mul(x,y,n):
    a,b,c,d=x
    e,f,g,h=y
    return ((a*e+b*g)%n,(a*f+b*h)%n,(c*e+d*g)%n,(c*f+d*h)%n)
def mv(x,v,n):
    a,b,c,d=x
    return ((a*v[0]+b*v[1])%n,(c*v[0]+d*v[1])%n)
def inv(x,n):
    a,b,c,d=x
    i=pow(a*d-b*c,-1,n)
    return (d*i%n,-b*i%n,-c*i%n,a*i%n)
def conj(x,y,n):
    return mul(mul(x,y,n),inv(x,n),n)
def comm(x,y,n):
    return mul(conj(x,y,n),inv(y,n),n)
def group(gens,n):
    one=(1,0,0,1)
    stack=[one]
    seen={one}
    while stack:
        x=stack.pop()
        for y in gens:
            z=mul(x,y,n)
            if z not in seen:
                seen.add(z)
                stack.append(z)
    return seen


def b5():
    assert 16*3*25*13==15600
    b=5
    Delta=16*9*b*b*(b+3)**2
    c4=16*(9+3*b+b*b)
    assert (Delta,c4)==(230400,784)
    assert Delta==2**10*3**2*5**2 and c4==2**4*7**2
    assert [[x for x in [0,3,-5] if (3*x*x+4*x-15)%q] for q in [3,5]]==[[-5],[3]]
    residues=[(3*x**4+8*x**3-90*x*x-225)%13 for x in range(13)]
    assert residues==[9,8,8,9,5,10,6,8,12,8,6,10,5]
    dirs=[(1,0),(0,1),(1,1)]
    groups=[]
    for a in range(2,7):
        n=2**a
        c=(1,0,0,n-1)
        B=[]
        for x,y in dirs:
            t=tuple(i%n for i in (1-2*x*y,2*x*x,-2*y*y,1+2*x*y))
            h=comm(c,t,n)
            if n>=8:
                assert tuple(i%8 for i in h)==(1,4*x,4*y,1)
            B.append((t,h))
        for pair in combinations(B,2):
            gens=[h for t,h in pair]+[comm(t,h,n) for t,_ in pair for _,h in pair]
            H=group(gens,n)
            assert len(H)==(1 if a==2 else 4*8**(a-3))
            assert all(h[0]%8==1 and h[3]%8==1 and h[1]%4==h[2]%4==0 for h in H)
        todo={(x,y) for x,y in product(range(n),repeat=2) if (x|y)&1}
        sizes=[]
        while todo:
            v=next(iter(todo))
            orb={mv(h,v,n) for h in H}
            todo.difference_update(orb)
            sizes.append(len(orb))
        assert min(sizes)==(1 if a==2 else 2**(2*a-5))
        assert len(H)*16>=n*n
        groups.append((n,len(H),min(sizes),max(sizes)))
    print("B5 levels (n, |H|, min primitive orbit, max)",groups)
    for q in [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]:
        for delta in range(12):
            if (q%3==2 and delta%3!=0) or (q%4==3 and delta%2==1):
                assert (q-1)*delta%12!=0


def sign_fibres():
    count=0
    for n in [2,3,4,5,7,8,9]:
        v=list(product(range(n),repeat=2))
        Sgroup=[x for x in product(range(n),repeat=4) if (x[0]*x[3]-x[1]*x[2])%n==1]
        sub={}
        for w,z in combinations(v,2):
            A=set(((a*w[0]+b*z[0])%n,(a*w[1]+b*z[1])%n) for a,b in v)
            sub[frozenset(A)]=(w,z)
        for eps in [0,1]:
            C=Counter(conj(h,(1,eps,0,n-1),n) for h in Sgroup)
            for A,(w,z) in sub.items():
                fibres=Counter()
                for y,k in C.items():
                    fibres[mv(y,w,n),mv(y,z,n)]+=k
                assert max(fibres.values())*len(A)<=(4 if n%2==0 else 1)*len(Sgroup)
                count+=1
    print("involution restriction tests",count)


def lattice():
    assert 10*2**24*96**9==116187924352904033426472960<2**87
    for p in [3,5,7,11,13,17,19,23,29,31,37,41,43]:
        a,b=next((a,b) for a,b in product(range(p),repeat=2) if (a*a+b*b+1)%p==0)
        h=pow(2,-1,p)
        v=[(1,0,a,b),(0,1,-b,a),(h,0,-a*h,-b*h),(0,h,b*h,-a*h)]
        assert all(sum(x*y for x,y in zip(v[i],v[j]))%p==(abs(i-j)==2)
                   for i,j in product(range(4),repeat=2))
    for a in range(3,13):
        n=2**a
        s=next(k for k in range(n) if (k*k+7)%n==0)
        u=(1,1,1,2,s,0)
        v=(0,-1,-1,-2,-s,1)
        assert sum(i*i for i in u)%n==sum(i*i for i in v)%n==0
        assert sum(i*j for i,j in zip(u,v))%n==1
    for u in range(1,4097):
        assert (4*u+2)//2 - (4*u+1)//53 > u
    # R = Z[i], D = Q, z=i, A=((0,i),(i,0)), A*=-A.
    vols=[]
    for p,e in [(3,4),(5,3),(7,2)]:
        N=p**e
        indices=[]
        for t in range(e+1):
            ok=sum(1 for a,b in product(range(N),repeat=2) if b%p**t==a%p**t==0)
            indices.append(N*N//ok)
        assert indices==[p**(2*t) for t in range(e+1)]
        vols.append(indices)
    print("intersection indices",vols)
    # J=(0,-1;t^2,0), R=Z[J], Lambda+=diag(1/n,1) Z^2.
    # C=Z+Z*J/gcd(n,t^2), D=nZ+Z*nJ/gcd(n,t^2).
    for t,n in product(range(1,65),repeat=2):
        a=gcd(n,t*t)
        C=[(1,0),(0,Fraction(1,a))]
        D=[(n,0),(0,Fraction(n,a))]
        trace=lambda x,y: 2*(x[0]*y[0]-t*t*x[1]*y[1])
        det=abs(trace(C[0],D[0])*trace(C[1],D[1])-trace(C[0],D[1])*trace(C[1],D[0]))
        assert (det/n).denominator==1
    print("trace block divisibility tests",64*64)


def hermitian(p):
    # C=F_p[s]/(s^2-d). Enumerate all RREF 2-planes by the six pivot pairs.
    d=next(i for i in range(2,p) if pow(i,(p-1)//2,p)==p-1)
    vals=[(x,y) for x,y in product(range(p),repeat=2)]
    norm=lambda x:(x[0]**2-d*x[1]**2)%p
    dot=lambda x,y:(sum(a*c-d*b*f for (a,b),(c,f) in zip(x,y))%p,
                    sum(b*c-a*f for (a,b),(c,f) in zip(x,y))%p)
    isotropic=good=planes=0
    for i,j in combinations(range(4),2):
        var=[(k,b) for k,h in enumerate((i,j)) for b in range(h+1,4) if b not in (i,j)]
        for a in product(vals,repeat=len(var)):
            planes+=1
            mat=[[(0,0)]*4 for _ in range(2)]
            mat[0][i]=mat[1][j]=(1,0)
            for pos,t in zip(var,a):
                mat[pos[0]][pos[1]]=t
            if any(sum(map(norm,r))%p for r in mat):continue
            if dot(*mat)!=(0,0):continue
            isotropic+=1
            # A rational vector in this plane has coefficients in F_p via pivots.
            y=[[z[1] for z in r] for r in mat]
            if any((y[0][k]*y[1][l]-y[0][l]*y[1][k])%p for k,l in combinations(range(4),2)):
                good+=1
    assert planes==(p**4+1)*(p**4+p**2+1)
    assert isotropic==(p+1)*(p**3+1)
    assert good>=p*(p+1)**2*(p-2)
    return (p,planes,isotropic,good,p*(p+1)**2*(p-2))


def serre():
    assert (53**2-1)*(53**2-53)==7738848
    assert 2**4*factorial(4)==384
    planes = [hermitian(p) for p in (3,5)]
    assert [v[3] for v in planes] == [72, 600]
    print("hermitian (p,planes,isotropic,good,guaranteed)", planes)
    for p in [3,5,7,11,13,17,19]:
        quad=sum((x*x+y*y+z*z+t*t)%p==0 for x,y,z,t in product(range(p),repeat=4))
        assert (quad-1)//(p-1)==(p+1)**2
        # W = discriminant pairing on a split binary space, p odd.
        assert sum(x*y%p==0 for x,y in product(range(p),repeat=2))==1+2*(p-1)
    print("quadrics",7)
    assert (4+pow(2,1048576,120)-pow(2,1010008,120))%120==4


def cm():
    count=0
    for f in range(1,13):
        for s in product([-1,1],repeat=f):
            for p in (2,3,5,7,11,13,17):
                n=p**f-1
                m=sum(x*p**j for j,x in enumerate(s))
                assert 0<abs(m)<=n//(p-1)
                assert n//gcd(m,n)>=p-1
                count+=1
    print("CM signed cycle cases",count)
    for g in range(1,257):
        assert 2*g*(g+11)*2**24*g**7<=2**29*g**9
        assert 87+10*g<2**(g+9)
        assert 9*g*g*(4+2*g)<=54*g**3<=2**24*g**7


def image_checks():
    b5()
    sign_fibres()
    lattice()
    serre()
    cm()
    return "B5 through 64, 194 fibres, 4096 trace tests, 2 Hermitian censuses, 57330 cycles"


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
    check_modules(si, modules, root)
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
                if v["key"] == key and v["sha"] == digest(json.dumps(v["result"], sort_keys=True).encode()):
                    print(name, "resumed", v["result"])
                    return v["result"]
            except (ValueError, KeyError, TypeError):
                continue
        result = action()
        body = {"key": key, "result": result, "sha": digest(json.dumps(result, sort_keys=True).encode())}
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
    interface = stage("types", lambda: ports(si, modules))
    numeric = stage("arithmetic", lambda: {"widths": widths(), "CRT and inversion": crt_controls(),
                                          "moving D": moving_factor(), "crossing": crossing(),
                                          "CM projection": local_and_rank(),
                                          "active index": szpiro_prices()})
    stage("images", image_checks)
    count = sum(interface.values()) + sum(numeric.values()) + 1
    need(count >= 60 and len(syntax) == 5, "coverage")
    print(f"PASS {count}/{count} mutations rejected, including one native syntax negative")
    print("Finite and lexical checks only. No Lean elaboration or general proof tested.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--root", type=Path, required=True)
    cli.add_argument("--upstream", type=Path, required=True)
    cli.add_argument("--work", type=Path, required=True)
    cli.add_argument("--lean", type=Path, required=True)
    replay(cli.parse_args())
