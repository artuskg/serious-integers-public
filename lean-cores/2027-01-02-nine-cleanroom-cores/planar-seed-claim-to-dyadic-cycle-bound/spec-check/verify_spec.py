#!/usr/bin/env python3
"""Mechanical checks behind REPORT.md for claim C1 (Frozen.Statement vs CLAIM.md).

Usage: python3 -I -B verify_spec.py <packet-root>
       python3 -I -B -O verify_spec.py <packet-root>

Reads only the packet folder given as argv[1]. Writes nothing. Prints a log to
stdout. Exit status 0 only if every check passes. No statement in this file is
stripped by -O: every check goes through check().
"""
import hashlib
import itertools
import random
import re
import sys
import unicodedata
from fractions import Fraction
from pathlib import Path

FAILS = []
COUNT = [0]


def check(cond, label, detail=""):
    COUNT[0] += 1
    status = "PASS" if cond else "FAIL"
    line = "[" + status + "] " + label
    if detail:
        line += " :: " + detail
    print(line)
    if not cond:
        FAILS.append(label)
    return bool(cond)


def section(title):
    print()
    print("== " + title + " ==")


def sha256_of(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    if len(sys.argv) != 2:
        print("usage: verify_spec.py <packet-root>")
        return 2
    root = Path(sys.argv[1])

    section("S0 interpreter mode")
    print("python " + ".".join(str(v) for v in sys.version_info[:3]))
    print("sys.flags.optimize = " + str(sys.flags.optimize))
    print("sys.flags.isolated = " + str(sys.flags.isolated))
    print("sys.dont_write_bytecode = " + str(sys.dont_write_bytecode))

    # ------------------------------------------------------------------
    section("S1 packet integrity")
    sums = {}
    for raw in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = raw.split(None, 1)
        sums[name.strip()] = digest
    listed = sorted(sums)
    print("listed files: " + ", ".join(listed))
    for name in listed:
        got = sha256_of(root / name)
        check(got == sums[name], "sha256 matches SHA256SUMS for " + name, got)
    on_disk = sorted(
        str(p.relative_to(root)) for p in root.rglob("*") if p.is_file()
    )
    check(
        on_disk == sorted(listed + ["SHA256SUMS"]),
        "packet holds exactly the listed files plus SHA256SUMS",
        ", ".join(on_disk),
    )
    claims_index = (root / "CLAIMS.md").read_text(encoding="utf-8")
    quoted = re.findall(r"SHA-256 `([0-9a-f]{64})`", claims_index)
    check(
        quoted == [sums["c1/Frozen.lean"]],
        "CLAIMS.md quotes the Frozen.lean digest that SHA256SUMS carries",
        ",".join(quoted),
    )
    check(
        len(re.findall(r"\*\*C(\d+):\*\*", claims_index)) == 1,
        "CLAIMS.md presents exactly one claim (C1)",
    )

    src = (root / "c1/Frozen.lean").read_bytes().decode("utf-8", "strict")
    claim = (root / "c1/CLAIM.md").read_bytes().decode("utf-8", "strict")
    types = (root / "c1/TYPES.txt").read_bytes().decode("utf-8", "strict")

    # ------------------------------------------------------------------
    section("S2 text hygiene (hidden or confusable characters)")
    bad_categories = {"Cf", "Co", "Cs", "Cn", "Zl", "Zp", "Mn", "Mc", "Me"}
    # Code points read one by one from the inventory printed below; anything
    # outside these sets is reported as a failure and needs a fresh look.
    reviewed = {
        "c1/Frozen.lean": {
            0x00AC, 0x03B4, 0x03B5, 0x03B8, 0x03B9, 0x03BC, 0x1DA0, 0x2013,
            0x2022, 0x2082, 0x2083, 0x2115, 0x211A, 0x211D, 0x2124, 0x2192,
            0x2200, 0x2203, 0x2208, 0x2211, 0x2227, 0x2264, 0x27E8, 0x27E9,
            0x1D4D5,
        },
        "c1/CLAIM.md": {
            0x03B4, 0x03B5, 0x03B7, 0x03B8, 0x2080, 0x2081, 0x2082, 0x2083,
            0x2090, 0x2211, 0x2212, 0x2264,
        },
    }
    for name, text in (("c1/Frozen.lean", src), ("c1/CLAIM.md", claim)):
        inventory = {}
        hidden = []
        for ch in text:
            if ord(ch) < 128:
                if ch != "\n" and (ord(ch) < 32 or ord(ch) == 127):
                    hidden.append("U+%04X" % ord(ch))
                continue
            inventory[ch] = inventory.get(ch, 0) + 1
            cat = unicodedata.category(ch)
            if cat in bad_categories or (cat == "Zs"):
                hidden.append("U+%04X" % ord(ch))
        print(name + ": non-ASCII inventory")
        for ch in sorted(inventory):
            print(
                "   U+%04X x%-3d %-2s %s"
                % (
                    ord(ch),
                    inventory[ch],
                    unicodedata.category(ch),
                    unicodedata.name(ch, "<unnamed>"),
                )
            )
        check(
            not hidden,
            name + " has no control, format, combining or odd-space characters",
            ",".join(sorted(set(hidden))),
        )
        extra = sorted(ord(ch) for ch in inventory if ord(ch) not in reviewed[name])
        check(
            not extra,
            name + " uses only the reviewed non-ASCII code points (Greek "
            "letters, double-struck and script capitals, subscripts, "
            "mathematical operators, brackets, dash)",
            ",".join("U+%04X" % cp for cp in extra),
        )

    code_lines = [ln.split("--", 1)[0] for ln in src.splitlines()]
    code = "\n".join(code_lines)
    check(
        "\u2013" not in code and "\u2212" not in src,
        "Frozen.lean: the en dash occurs only inside comments and the "
        "typographic minus sign nowhere, so every '-' in code is ASCII",
    )
    idents = sorted(
        {
            tok
            for tok in re.findall(r"[^\W\d_][\w'!?]*", code)
            if any(ord(c) > 127 for c in tok)
        }
    )
    print("non-ASCII identifier tokens in code: " + " ".join(idents))
    expected_idents = sorted(
        ["i₂₃", "ι", "δ", "ε", "θ", "μ", "ᶠ", "ℕ", "ℚ", "ℝ", "ℤ", "𝓕"]
    )
    check(
        idents == expected_idents,
        "non-ASCII identifier tokens are exactly the reviewed set",
        " ".join(expected_idents),
    )

    heads = {}
    for ln in code_lines:
        if ln and not ln[0].isspace():
            head = ln.split()[0]
            heads[head] = heads.get(head, 0) + 1
    print(
        "top-level command heads: "
        + ", ".join(k + " x" + str(heads[k]) for k in sorted(heads))
    )
    allowed_heads = {
        "import",
        "namespace",
        "variable",
        "def",
        "lemma",
        "theorem",
        "structure",
        "noncomputable",
        "abbrev",
        "example",
        "end",
    }
    check(
        set(heads) <= allowed_heads,
        "no top-level command other than import/namespace/variable/def/"
        "lemma/theorem/structure/abbrev/example/end",
        ", ".join(sorted(set(heads) - allowed_heads)),
    )
    banned = [
        "open",
        "notation",
        "macro",
        "syntax",
        "instance",
        "set_option",
        "attribute",
        "local",
        "scoped",
        "axiom",
        "sorry",
        "unsafe",
        "opaque",
        "implemented_by",
        "elab",
        "infix",
        "infixl",
        "infixr",
        "prefix",
        "postfix",
        "universe",
        "export",
        "native_decide",
        "admit",
        "extern",
    ]
    hits = [w for w in banned if re.search(r"(?<![\w.])" + w + r"(?![\w.])", code)]
    check(
        not hits,
        "no notation, instance, option, axiom or sorry appears in the code",
        ", ".join(hits),
    )
    imports = re.findall(r"^import (\S+)$", src, re.M)
    print("imports (" + str(len(imports)) + "):")
    for imp in imports:
        print("   " + imp)
    odd = [imp for imp in imports if imp.startswith("Mathlib.Basic.")]
    print(
        "NOTE import paths under Mathlib.Basic.* (cannot be resolved from "
        "inside the packet): " + (", ".join(odd) if odd else "none")
    )

    # ------------------------------------------------------------------
    section("S3 the indicator D")
    bodies = re.findall(
        r"if x (\d) = x (\d) ∧ x (\d) = x (\d) then 1 else 0", src
    )
    check(
        bodies == [("0", "2", "1", "3"), ("0", "2", "1", "3")],
        "crossing and oppositePairIndicator share the body "
        "'if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0'",
        str(bodies),
    )
    check(
        "Let D(x) be the integer 1 when x₀ = x₂ and x₁ = x₃, and 0 otherwise."
        in claim,
        "CLAIM.md defines D by x0 = x2 and x1 = x3",
    )
    pairs = [(int(bodies[0][0]), int(bodies[0][1])), (int(bodies[0][2]), int(bodies[0][3]))]

    def D(x):
        return 1 if all(x[a] == x[b] for a, b in pairs) else 0

    # ------------------------------------------------------------------
    section("S4 planar side: wiring and bounds, Lean source vs CLAIM.md")
    sq_blk = src[src.index("def IsSquare"): src.index("def IsThin")]
    check(
        "def IsSquare {N : ℕ} (ab bc cd da ac bd : ℕ) (F : (Fin 4 → Fin N) → ℤ) : Prop :="
        in sq_blk,
        "IsSquare takes its lengths in the order ab bc cd da ac bd",
    )
    fn_types = re.findall(
        r"\((\w) : Fin N → Fin (\w+) → Fin (\w+) → Fin (\w+) → Bool\)", sq_blk
    )
    check(len(fn_types) == 4, "four Boolean functions found in IsSquare", str(fn_types))
    m_b = re.search(
        r"F x = ∑ (\w), ∑ (\w), ∑ (\w), ∑ (\w), ∑ (\w), ∑ (\w),", sq_blk
    )
    m_i = re.search(
        r"if A \(x 0\) (\w) (\w) (\w) ∧ B \(x 1\) (\w) (\w) (\w) ∧ "
        r"C \(x 2\) (\w) (\w) (\w) ∧ D \(x 3\) (\w) (\w) (\w) then 1 else 0",
        sq_blk,
    )
    ok_parse = check(
        bool(m_b) and bool(m_i) and len(fn_types) == 4,
        "IsSquare sum binders and indicator parsed from the source",
    )
    sq_binders = list(m_b.groups()) if m_b else []
    uses = list(m_i.groups()) if m_i else []
    sq_factors = []
    sq_len = {}
    consistent = ok_parse
    for pos in range(4 if ok_parse else 0):
        name, l1, l2, l3 = fn_types[pos]
        idxs = uses[3 * pos: 3 * pos + 3]
        sq_factors.append((name, pos, idxs, [l1, l2, l3]))
        for idx, length in zip(idxs, [l1, l2, l3]):
            if sq_len.setdefault(idx, length) != length:
                consistent = False
    use_counts = {b: uses.count(b) for b in sq_binders}
    check(
        consistent and all(v == 2 for v in use_counts.values()) and len(sq_len) == 6,
        "every IsSquare index is bound once, used in exactly two functions, "
        "at one length",
        str(sorted(sq_len.items())),
    )
    lean_sum_lengths = [sq_len.get(b) for b in sq_binders]
    print("Lean  sum order -> lengths: " + str(list(zip(sq_binders, lean_sum_lengths))))
    for name, pos, idxs, lens in sq_factors:
        print("Lean  factor %s(x %d): %s" % (name, pos, list(zip(idxs, lens))))

    m_c = re.search(
        r"A\(x₀,(\w),(\w),(\w)\), B\(x₁,(\w),(\w),(\w)\), "
        r"C\(x₂,(\w),(\w),(\w)\), E\(x₃,(\w),(\w),(\w)\)",
        claim,
    )
    m_r = re.search(
        r"sum over (\w),(\w),(\w),(\w),(\w),(\w) in the finite ranges of "
        r"lengths (\w+),(\w+),(\w+),(\w+),(\w+),(\w+) respectively",
        claim,
    )
    ok_c = check(bool(m_c) and bool(m_r), "CLAIM.md wiring sentence parsed")
    if ok_c and ok_parse:
        c_idx = list(m_r.groups()[:6])
        c_lens = list(m_r.groups()[6:])
        c_len = dict(zip(c_idx, c_lens))
        c_uses = list(m_c.groups())
        print("Claim sum order -> lengths: " + str(list(zip(c_idx, c_lens))))
        check(
            lean_sum_lengths == c_lens,
            "summation order carries the same lengths ab,bc,cd,da,ac,bd",
        )
        phi = dict(zip(sq_binders, c_idx))
        same = True
        for name, pos, idxs, lens in sq_factors:
            want = c_uses[3 * pos: 3 * pos + 3]
            got = [phi[i] for i in idxs]
            got_lens = [c_len[w] for w in want]
            print(
                "Claim factor %d: %s lengths %s | Lean renamed: %s lengths %s"
                % (pos, want, got_lens, got, lens)
            )
            if got != want or got_lens != lens:
                same = False
        check(
            same,
            "all four functions take the same indices, in the same argument "
            "slots, at the same lengths (A,B,C,D <-> A,B,C,E)",
        )

    th_blk = src[src.index("def IsThin"): src.index("def CrossingBuilt")]
    check(
        "∃ (θ : ℝ) (ab bc cd da ac bd : ℕ), 0 ≤ θ ∧ θ ≤ 1 ∧ IsSquare ab bc cd da ac bd F ∧"
        in th_blk,
        "IsThin binds theta in [0,1] and passes the lengths to IsSquare "
        "in declaration order",
    )
    lean_bounds = {}
    for length, expo in re.findall(r"\((\w+) : ℝ\) ≤ 2 \^ \((.+?) \* k\)", th_blk):
        lean_bounds[length] = (
            expo.replace("(", "").replace(")", "").replace(" ", "")
            .replace("δ", "η").replace("-", "−")
        )
    claim_bounds = {}
    for a, b, expo in re.findall(
        r"^\s+(\w+), (\w+) ≤ 2\^\((.+?)n\)\.?$", claim, re.M
    ):
        norm = expo.replace("(", "").replace(")", "")
        claim_bounds[a] = norm
        claim_bounds[b] = norm
    print("Lean  bounds (delta renamed eta): " + str(sorted(lean_bounds.items())))
    print("Claim bounds:                     " + str(sorted(claim_bounds.items())))
    check(
        len(lean_bounds) == 6 and lean_bounds == claim_bounds,
        "the six length bounds carry the same exponents on the same lengths",
    )
    for needle, label in (
        (
            "∀ δ : ℝ, 0 < δ → ∀ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop, "
            "∃ 𝓕 : Finset ((Fin 4 → Fin (2 ^ k)) → ℤ),",
            "CrossingBuilt quantifies: all slack>0, all real C, eventually in k, "
            "exists a finite family",
        ),
        (
            "(𝓕.card : ℝ) ≤ 2 ^ (δ * k) ∧ (∀ F ∈ 𝓕, IsThin δ k F) ∧",
            "CrossingBuilt uses one slack for the cardinality and for thinness",
        ),
        (
            "ofInt ℚ (crossing (2 ^ k)) ∈ nearSpan ℚ (2 ^ (-(C * k))) 𝓕",
            "CrossingBuilt places D over Q in the rational near span at 2^(-(C*k))",
        ),
        (
            "∃ u ∈ Submodule.span ℝ (ofInt ℝ '' (𝓕 : Set (ι → ℤ))), ∀ i, |v i - u i| ≤ ε",
            "Near: one u in the real span, then all coordinates, non-strict",
        ),
        (
            "Submodule.span K (ofInt K '' {Z | Near ε 𝓕 (ofInt ℝ Z)})",
            "nearSpan: K-span of the casts of all near integer arrays",
        ),
        ("def Claim : Prop := ¬ CrossingBuilt", "Claim is the negation of all of CrossingBuilt"),
        (
            "def Statement : Prop := Claim → DyadicCycleLowerBound",
            "Statement is Claim -> DyadicCycleLowerBound",
        ),
    ):
        check(needle in src, label)

    # ------------------------------------------------------------------
    section("S5 dyadic side: wiring and constants, Lean source vs CLAIM.md")
    c_blk = src[
        src.index("noncomputable def DyadicFourCycleTable.contract"):
        src.index("def HasDyadicCycleApproximation")
    ]
    check(
        "table : Fin 4 → Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType"
        in src,
        "table field: Fin 4, Fin(2^N), Fin(2^p), Fin(2^(N-p)) -> SignType",
    )
    check("  hp : p ≤ N\n" in src, "structure carries hp : p <= N (N - p is exact)")
    m_cb = re.search(r"\(∑ (\S+), ∑ (\S+), ∑ (\S+), ∑ (\S+), ", c_blk)
    c_factors_raw = re.findall(
        r"\(t\.table (\d) \(x (\d)\) (\S+) (\S+) : ℝ\)", c_blk
    )
    ok_ct = check(
        bool(m_cb) and len(c_factors_raw) == 4,
        "contract sum binders and four factors parsed from the source",
        str(c_factors_raw),
    )
    check(
        bool(re.search(r": ℝ\)\) / 2 \^ t\.h\s*$", c_blk.strip())),
        "the whole parenthesised sum is divided by 2 ^ t.h",
    )
    c_binders = list(m_cb.groups()) if m_cb else []
    c_factors = [(int(v), int(xc), a3, a4) for v, xc, a3, a4 in c_factors_raw]
    kind = {}
    kinds_ok = ok_ct
    for v, xc, a3, a4 in c_factors:
        if kind.setdefault(a3, "p") != "p":
            kinds_ok = False
        if kind.setdefault(a4, "n-p") != "n-p":
            kinds_ok = False
    occ = {b: len(re.findall(r"(?<![\w.])" + re.escape(b) + r"(?![\w.])", c_blk)) for b in c_binders}
    check(
        kinds_ok and set(kind) == set(c_binders) and all(n == 3 for n in occ.values()),
        "each contract index is bound once and used exactly twice, always "
        "in one slot kind",
        str(sorted(occ.items())),
    )
    print("Lean  sum order -> range: " + str([(b, kind.get(b)) for b in c_binders]))
    for v, xc, a3, a4 in c_factors:
        print("Lean  factor t(%d, x %d, %s, %s)" % (v, xc, a3, a4))
    cl_factors = re.findall(r"t\((\d),x([₀₁₂₃]),(\w),(\w)\)", claim)
    m_cr = re.search(
        r"∑ (\w),(\w) in Fin\(2\^p\) and (\w),(\w) in Fin\(2\^\(n−p\)\),", claim
    )
    ok_cc = check(
        len(cl_factors) == 4 and bool(m_cr),
        "CLAIM.md contraction formula parsed",
        str(cl_factors),
    )
    if ok_cc and ok_ct:
        cl_idx = list(m_cr.groups())
        cl_kind = dict(zip(cl_idx, ["p", "p", "n-p", "n-p"]))
        phi = dict(zip(c_binders, cl_idx))
        sub = {"₀": 0, "₁": 1, "₂": 2, "₃": 3}
        same = [kind.get(b) for b in c_binders] == ["p", "p", "n-p", "n-p"]
        for (v, xc, a3, a4), (cv, cx, c3, c4) in zip(c_factors, cl_factors):
            print(
                "Claim factor t(%s,x%d,%s,%s) | Lean renamed: t(%d,x%d,%s,%s)"
                % (cv, sub[cx], c3, c4, v, xc, phi[a3], phi[a4])
            )
            if (v, xc, phi[a3], phi[a4]) != (int(cv), sub[cx], c3, c4):
                same = False
            if cl_kind[c3] != "p" or cl_kind[c4] != "n-p":
                same = False
        check(
            same,
            "contraction: same four factors, same shared indices, same ranges "
            "(i,k in Fin(2^p); l,j in Fin(2^(n-p)))",
        )
    for needle, label in (
        (
            "∃ (t : Fin J → DyadicFourCycleTable N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ), ∀ x,",
            "approximation: exists family of J tables and integer Z, then all x",
        ),
        (
            "|θ * oppositePairIndicator N x - ∑ j, (t j).contract x - Z x| ≤ acc",
            "approximation body: |scale*D - sum of contractions - Z| <= acc",
        ),
        (
            "∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, "
            "∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →",
            "lower bound: exists real delta>0 and natural C, frequently in N, "
            "all J with real comparison",
        ),
        (
            "¬ HasDyadicCycleApproximation N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))",
            "lower bound: scale 1/2^(C*N), tolerance 1/2^(2*C*N)",
        ),
    ):
        check(needle in src, label)

    # ------------------------------------------------------------------
    section("S6 TYPES.txt agrees with the source and settles the elaboration")
    decl_names = re.findall(
        r"^(?:noncomputable )?(?:def|lemma|theorem|structure|abbrev) (\S+)",
        src,
        re.M,
    )
    type_heads = re.findall(r"^@?(Frozen\.[^\s:]+) :", types, re.M)
    print("named declarations in Frozen.lean: " + str(len(decl_names)))
    check(
        len(decl_names) == len(set(decl_names))
        and sorted("Frozen." + n for n in decl_names) == sorted(type_heads),
        "TYPES.txt carries one #check entry for each named declaration of "
        "Frozen.lean and for nothing else",
        str(len(type_heads)) + " entries",
    )
    check(
        ["Frozen." + n for n in decl_names] == type_heads,
        "TYPES.txt lists them in the source order",
    )
    for needle, label in (
        ("↑cd ≤ 2 ^ ((θ + δ) * ↑k) ∧", "IsThin cd bound as a real power"),
        (
            "theorem Frozen.adapter : Frozen.Statement → Frozen.Consumer :=",
            "adapter has type Statement -> Consumer",
        ),
        ("Frozen.Statement : Prop\n", "Statement is a closed Prop, no binders"),
        (
            "Frozen.satisfier : Frozen.NontrivialCase Frozen.good ∧ Frozen.Hyp Frozen.good\n",
            "satisfier type",
        ),
        ("Frozen.excluded : ¬Frozen.Hyp Frozen.bad\n", "excluded type"),
        (
            "Frozen.boundary : Frozen.HasDyadicCycleApproximation 1 1 (1 / 2) (1 / 4)\n",
            "boundary type",
        ),
        (
            "|1 / 2 * ↑(Frozen.oppositePairIndicator 1 x) - Frozen.edgeTable.contract x - ↑(Z x)| ≤ 1 / 4",
            "Hyp body as elaborated",
        ),
        (
            "fun Z => (Z fun x => 0) = 1 ∧ Z ![0, 0, 1, 0] = 0 ∧ (Frozen.edgeTable.contract fun x => 0) < 0",
            "NontrivialCase body as elaborated",
        ),
        ("def Frozen.Statement : Prop :=\nFrozen.Claim → Frozen.DyadicCycleLowerBound", "Statement"),
        ("def Frozen.Claim : Prop :=\n¬Frozen.CrossingBuilt", "Claim"),
        ("∀ᶠ (k : ℕ) in Filter.atTop,", "CrossingBuilt uses Eventually atTop"),
        ("↑𝓕.card ≤ 2 ^ (δ * ↑k) ∧", "cardinality bound: real power, k cast to R"),
        ("(∀ F ∈ 𝓕, Frozen.IsThin δ k F) ∧", "thinness at the same slack and width"),
        (
            "Frozen.ofInt ℚ (Frozen.crossing (2 ^ k)) ∈ Frozen.nearSpan ℚ (2 ^ (-(C * ↑k))) 𝓕",
            "membership with tolerance 2 ^ (-(C * k)) as a real power",
        ),
        (
            "↑ab ≤ 2 ^ ((θ + δ) * ↑k) ∧",
            "IsThin ab bound as a real power",
        ),
        (
            "↑bc ≤ 2 ^ ((1 - θ + δ) * ↑k) ∧ ↑da ≤ 2 ^ ((1 - θ + δ) * ↑k) ∧ "
            "↑ac ≤ 2 ^ (δ * ↑k) ∧ ↑bd ≤ 2 ^ (δ * ↑k)",
            "IsThin bc, da, ac, bd bounds as real powers",
        ),
        ("Frozen.IsSquare ab bc cd da ac bd F ∧", "IsThin calls Frozen.IsSquare, not a root IsSquare"),
        (
            "if A (x 0) l i p = true ∧ B (x 1) i j q = true ∧ C (x 2) j k p = true ∧ "
            "D (x 3) k l q = true then 1",
            "IsSquare indicator as elaborated",
        ),
        (
            "fun {ι} ε 𝓕 v => ∃ u ∈ Submodule.span ℝ (Frozen.ofInt ℝ '' ↑𝓕), "
            "∀ (i : ι), |v i - u i| ≤ ε",
            "Near as elaborated",
        ),
        (
            "fun {ι} K [Field K] ε 𝓕 => Submodule.span K (Frozen.ofInt K '' "
            "{Z | Frozen.Near ε 𝓕 (Frozen.ofInt ℝ Z)})",
            "nearSpan as elaborated",
        ),
        (
            "Frozen.DyadicFourCycleTable.table : Fin 4 → Fin (2 ^ N) → "
            "Fin (2 ^ self.p) → Fin (2 ^ (N - self.p)) → SignType",
            "table field as elaborated",
        ),
        ("Frozen.DyadicFourCycleTable.hp : self.p ≤ N", "hp field as elaborated"),
        (
            "↑(t.table 0 (x 0) hAbel signType_10) * ↑(t.table 1 (x 1) hAbel signType_9) *",
            "contract factors 0 and 1 as elaborated",
        ),
        ("↑(t.table 2 (x 2) i₂₃ signType_9) *", "contract factor 2 as elaborated"),
        ("↑(t.table 3 (x 3) i₂₃ signType_10)) /", "contract factor 3, then the division"),
        (
            "∃ t Z, ∀ (x : Fin 4 → Fin (2 ^ N)), |θ * ↑(Frozen.oppositePairIndicator N x) - "
            "∑ j, (t j).contract x - ↑(Z x)| ≤ acc",
            "approximation body as elaborated",
        ),
        ("∃ᶠ (N : ℕ) in Filter.atTop,", "lower bound uses Frequently atTop"),
        (
            "∀ (J : ℕ), ↑J ≤ 2 ^ (δ * ↑N) → ¬Frozen.HasDyadicCycleApproximation N J "
            "(1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))",
            "lower bound body as elaborated: no cast on C, N or on the quotients",
        ),
        (
            "∀ (Certificate : Type), Frozen.Claim → (Frozen.DyadicCycleLowerBound → "
            "Nonempty Certificate) → Nonempty Certificate",
            "Consumer as elaborated",
        ),
        ("fun lower Certificate seed make => make (lower seed)", "adapter term applies the Statement"),
    ):
        check(needle in types, "TYPES.txt: " + label)
    check(
        "↑(1 / 2" not in types and "↑(2 ^" not in types,
        "TYPES.txt shows no natural-number quotient or power cast into R "
        "(no truncated division)",
    )
    b_term = types[types.index("theorem Frozen.boundary"): types.index("Frozen.adapter :")]
    check(
        "(congrArg (HSub.hSub (1 / 2 * ↑(Frozen.oppositePairIndicator 1 x)))" in b_term
        and "(Fin.sum_univ_one fun i => Frozen.edgeTable.contract x)" in b_term
        and "↑(Frozen.good x))))" in b_term,
        "boundary proof term: the sum body is the contraction alone; Z is "
        "subtracted outside the sum",
    )
    e_term = types[types.index("theorem Frozen.edgeValue"): types.index("Frozen.tight :")]
    sub_pos = [m.start() for m in re.finditer("isNat_natSub", e_term)]
    uni_pos = [m.start() for m in re.finditer("Fintype.card_unique", e_term)]
    check(
        len(sub_pos) == 2 and len(uni_pos) == 2 and max(sub_pos) < min(uni_pos),
        "edgeValue proof term: the two inner sums run over Fin (2 ^ (1 - 0)), "
        "the two outer sums over Fin (2 ^ 0)",
        "natSub at %s, card_unique at %s" % (sub_pos, uni_pos),
    )

    # ------------------------------------------------------------------
    section("S7 executable model built from the parsed wiring")

    def contract_num(tab, p, n, x):
        rng = {"p": range(2 ** p), "n-p": range(2 ** (n - p))}
        total = 0
        for vals in itertools.product(*[rng[kind[b]] for b in c_binders]):
            env = dict(zip(c_binders, vals))
            term = 1
            for v, xc, a3, a4 in c_factors:
                term *= tab(v, x[xc], env[a3], env[a4])
            total += term
        return total

    def square_num(funcs, lengths, x):
        total = 0
        for vals in itertools.product(*[range(lengths[sq_len[b]]) for b in sq_binders]):
            env = dict(zip(sq_binders, vals))
            good_term = True
            for name, pos, idxs, _lens in sq_factors:
                if not funcs[name](x[pos], *[env[i] for i in idxs]):
                    good_term = False
                    break
            if good_term:
                total += 1
        return total

    def points(n):
        return list(itertools.product(range(2 ** n), repeat=4))

    def has_approx(n, tables, Z, scale, acc):
        """tables: list of (tab, p, h). Returns (holds, worst, worst_point)."""
        worst = None
        worst_x = None
        for x in points(n):
            s = sum(
                (Fraction(contract_num(tab, p, n, x), 2 ** h) for tab, p, h in tables),
                Fraction(0),
            )
            val = abs(scale * D(x) - s - Z(x))
            if worst is None or val > worst:
                worst, worst_x = val, x
        return worst <= acc, worst, worst_x

    m_edge = re.search(
        r"def edgeTable : DyadicFourCycleTable 1 where\n  p := (\d+)\n"
        r"  hp := Nat\.zero_le _\n  h := (\d+)\n"
        r"  table := fun a _ _ _ => if a = 0 then -1 else 1\n",
        src,
    )
    check(bool(m_edge), "edgeTable parsed: p, h and the sign rule")
    e_p = int(m_edge.group(1)) if m_edge else 0
    e_h = int(m_edge.group(2)) if m_edge else 4
    print("edgeTable: N = 1, p = %d, h = %d, entry = -1 if v = 0 else 1" % (e_p, e_h))

    def edge_tab(v, xv, i, j):
        return -1 if v == 0 else 1

    def edge_T(x):
        return Fraction(contract_num(edge_tab, e_p, 1, x), 2 ** e_h)

    def good(x):
        return D(x)

    def bad(x):
        return 0

    section("S8 packet fixtures: satisfier, excluded, boundary")
    pts1 = points(1)
    check(len(pts1) == 16, "width 1 has 16 points")
    check(
        all(edge_T(x) == Fraction(-1, 4) for x in pts1),
        "edgeValue: edgeTable.contract x = -1/4 at all 16 points",
    )

    def hyp_val(Z, x):
        return abs(Fraction(1, 2) * D(x) - edge_T(x) - Z(x))

    check(
        all(hyp_val(good, x) == Fraction(1, 4) for x in pts1),
        "tight: |D/2 - T - good| = 1/4 at all 16 points",
    )
    zero_pt = (0, 0, 0, 0)
    probe = (0, 0, 1, 0)
    check(
        good(zero_pt) == 1 and good(probe) == 0 and edge_T(zero_pt) < 0,
        "satisfier, first half: NontrivialCase good (good(0000) = 1, "
        "good(0010) = 0, T(0000) < 0)",
    )
    check(
        all(hyp_val(good, x) <= Fraction(1, 4) for x in pts1),
        "satisfier, second half: Hyp good",
    )
    bad_fail = [x for x in pts1 if hyp_val(bad, x) > Fraction(1, 4)]
    check(
        len(bad_fail) == 4
        and all(D(x) == 1 and hyp_val(bad, x) == Fraction(3, 4) for x in bad_fail),
        "excluded: Hyp bad fails, exactly at the four points with D = 1, "
        "where the value is 3/4",
        str(bad_fail),
    )
    check(
        all(hyp_val(bad, x) == Fraction(1, 4) for x in pts1 if D(x) == 0),
        "excluded: bad meets the bound with equality wherever D = 0",
    )
    scale = Fraction(1, 2 ** (1 * 1))
    acc = Fraction(1, 2 ** (2 * 1 * 1))
    holds, worst, _wx = has_approx(1, [(edge_tab, e_p, e_h)], good, scale, acc)
    check(
        holds and worst == acc,
        "boundary: HasDyadicCycleApproximation 1 1 (1/2^(1*1)) (1/2^(2*1*1)) "
        "holds with t = edgeTable, Z = good, and the worst point equals the "
        "tolerance",
        "worst = " + str(worst),
    )
    forced = True
    for x in pts1:
        fits = [z for z in range(-6, 7) if abs(Fraction(1, 2) * D(x) - edge_T(x) - z) <= Fraction(1, 4)]
        if fits != [D(x)]:
            forced = False
    check(forced, "for edgeTable the only admissible carry is Z = D (searched z in -6..6)")
    eps = Fraction(1, 1000)
    holds_tighter, _w, _x = has_approx(1, [(edge_tab, e_p, e_h)], good, scale, acc - eps)
    check(
        not holds_tighter,
        "boundary is sharp: the same pair fails at tolerance 1/4 - 1/1000 "
        "(so a strict '<' would reject it)",
    )
    t_scale = Fraction(1 // (2 ** (1 * 1)))
    t_acc = Fraction(1 // (2 ** (2 * 1 * 1)))
    holds_trunc, _w, _x = has_approx(1, [(edge_tab, e_p, e_h)], good, t_scale, t_acc)
    check(
        t_scale == 0 and t_acc == 0 and not holds_trunc,
        "a truncated-division reading (1/2 -> 0, 1/4 -> 0) rejects the "
        "boundary pair (edgeTable, good)",
    )

    check(
        "example : HasDyadicCycleApproximation 1 1 (1 / 2 ^ (1 * 1 : ℕ)) "
        "(1 / 2 ^ (2 * 1 * 1 : ℕ)) := by" in src,
        "the file instantiates the lower-bound scale and tolerance at "
        "C = N = 1 with the same expression shape and closes it by boundary",
    )

    section("S9 own instances, dyadic side")

    def ones_tab(v, xv, i, j):
        return 1

    for p_try in (0, 1):
        holds1, worst1, _x1 = has_approx(1, [(ones_tab, p_try, 4)], bad, scale, acc)
        check(
            holds1 and worst1 == acc,
            "own instance: all-ones table (p = %d, h = 4) with zero carry "
            "satisfies the N = C = 1 inequalities" % p_try,
            "worst = " + str(worst1),
        )
    no_carry = True
    for x in pts1:
        if D(x) == 1:
            if [z for z in range(-6, 7) if abs(Fraction(1, 2) - z) <= Fraction(1, 4)]:
                no_carry = False
    check(
        no_carry,
        "own instance: J = 0 at N = C = 1 admits no carry at a point with "
        "D = 1 (searched z in -6..6; dist(1/2, Z) = 1/2 > 1/4 in general)",
    )
    for n in (0, 1, 2):
        holds0, worst0, _x0 = has_approx(n, [], bad, Fraction(1), Fraction(1))
        check(
            holds0,
            "own instance: C = 0 is useless as a witness: J = 0, Z = 0 "
            "satisfies |D - 0 - 0| <= 1 at N = %d" % n,
            "worst = " + str(worst0),
        )
    holds_n0, worst_n0, _x = has_approx(0, [], good, Fraction(1, 2 ** (1 * 0)), Fraction(1, 2 ** (2 * 1 * 0)))
    check(
        holds_n0 and len(points(0)) == 1,
        "own instance: N = 0 (one point, natural zero) is never a witness "
        "for C = 1: J = 0, Z = D gives error 0 <= 1",
        "worst = " + str(worst_n0),
    )
    holds_flip, worst_flip, _x = has_approx(1, [(edge_tab, e_p, e_h)], good, -scale, acc)
    check(
        not holds_flip,
        "sign sensitivity: negating the D term breaks the boundary pair",
        "worst = " + str(worst_flip),
    )

    # J = 2: two copies of the edge table at h = 5, each contracting to -1/8.
    two = [(edge_tab, e_p, 5), (edge_tab, e_p, 5)]
    check(
        all(
            Fraction(contract_num(edge_tab, e_p, 1, x), 2 ** 5) == Fraction(-1, 8)
            for x in pts1
        ),
        "own instance J = 2: each h = 5 copy of the edge table contracts to -1/8",
    )
    holds_two, worst_two, _x = has_approx(1, two, good, scale, acc)
    check(
        holds_two and worst_two == acc,
        "own instance J = 2: the pair of tables with the single carry Z = D "
        "satisfies the N = C = 1 inequalities (carry subtracted once)",
        "worst = " + str(worst_two),
    )
    per_table_ok = False
    for z in range(-6, 7):
        # misreading: the carry inside the sum, i.e. D/2 - sum_j (T_j - Z)
        val = abs(Fraction(1, 2) * 1 - 2 * (Fraction(-1, 8) - z))
        if val <= acc:
            per_table_ok = True
    check(
        not per_table_ok,
        "own instance J = 2: with the carry inside the sum (once per table) "
        "no carry in -6..6 works at a point with D = 1, so the two readings "
        "differ and the placement of Z matters",
    )

    # Width 2, C = 1: scale 1/4, tolerance 1/16.
    scale2 = Fraction(1, 2 ** (1 * 2))
    acc2 = Fraction(1, 2 ** (2 * 1 * 2))

    def rank_one(a, b):
        def tab(v, xv, third, fourth):
            want = a if v in (0, 2) else b
            return 1 if (xv == want and fourth == 0) else 0
        return tab

    fam16 = [(rank_one(a, b), 0, 2) for a in range(4) for b in range(4)]
    holds16, worst16, _x = has_approx(2, fam16, bad, scale2, acc2)
    check(
        holds16 and worst16 == 0,
        "own instance N = 2, C = 1: 16 = 2^(2N) rank-one tables (p = 0, "
        "h = 2, entries 0/1) give D/4 exactly with zero carry",
        "worst = " + str(worst16),
    )

    def route(a):
        def tab(v, xv, third, fourth):
            if v == 0 or v == 2:
                return 1 if (xv == a and third == fourth) else 0
            if v == 1:
                return 1 if xv == 2 * third + fourth else 0
            return 1 if xv == 2 * fourth + third else 0
        return tab

    fam4 = [(route(a), 1, 2) for a in range(4)]
    holds4, worst4, _x = has_approx(2, fam4, bad, scale2, acc2)
    check(
        holds4 and worst4 == 0,
        "own instance N = 2, C = 1: 4 = 2^N tables with p = 1, h = 2 give "
        "D/4 exactly with zero carry (so width 2 is no witness once "
        "delta >= 1)",
        "worst = " + str(worst4),
    )
    holds3, worst3, wx3 = has_approx(2, fam4[:3], bad, scale2, acc2)
    check(
        not holds3 and worst3 == scale2,
        "own instance N = 2, C = 1: dropping one of the 4 tables leaves an "
        "error of 1/4 > 1/16 with zero carry",
        "worst = %s at %s" % (worst3, wx3),
    )

    section("S10 own instance, planar side: tables as thin squares")
    rnd = random.Random(20261230)
    signs = list(itertools.product((1, -1), repeat=4))
    slot_of = {"ab": "p", "cd": "p", "bc": "n-p", "da": "n-p", "ac": "one", "bd": "one"}

    def make_funcs(tab, sigma):
        funcs = {}
        for name, pos, idxs, lens in sq_factors:
            def f(xv, s1, s2, s3, pos=pos, lens=lens):
                env = dict(zip([slot_of[length] for length in lens], (s1, s2, s3)))
                return tab(pos, xv, env["p"], env["n-p"]) == sigma[pos]
            funcs[name] = f
        return funcs

    kinds_per_factor = [sorted(slot_of[length] for length in lens) for _n, _p, _i, lens in sq_factors]
    check(
        all(k == ["n-p", "one", "p"] for k in kinds_per_factor),
        "each of A,B,C,D has one slot from {ab,cd}, one from {bc,da}, one "
        "from {ac,bd}",
    )
    bridge_ok = True
    cases = 0
    for n in (1, 2):
        for p in range(n + 1):
            lengths = {
                "ab": 2 ** p, "cd": 2 ** p,
                "bc": 2 ** (n - p), "da": 2 ** (n - p),
                "ac": 1, "bd": 1,
            }
            for _trial in range(3):
                store = {}

                def tab(v, xv, i, j, store=store):
                    key = (v, xv, i, j)
                    if key not in store:
                        store[key] = rnd.choice((-1, 0, 1))
                    return store[key]

                funcs_by_sigma = [(s, make_funcs(tab, s)) for s in signs]
                for x in points(n):
                    lhs = contract_num(tab, p, n, x)
                    rhs = 0
                    for s, funcs in funcs_by_sigma:
                        rhs += s[0] * s[1] * s[2] * s[3] * square_num(funcs, lengths, x)
                    if lhs != rhs:
                        bridge_ok = False
                cases += 1
    check(
        bridge_ok,
        "2^h * contract(x) = sum over 16 sign patterns of (+-1) * IsSquare-"
        "sum(x), with (ab,bc,cd,da,ac,bd) = (2^p, 2^(n-p), 2^p, 2^(n-p), 1, 1)",
        "%d random tables, widths 1 and 2, every p, every point" % cases,
    )
    thin_ok = True
    for n in (1, 2, 3, 5, 8):
        for p in range(n + 1):
            # theta = p/n, slack 0: 2^p <= 2^(theta*n) and 2^(n-p) <= 2^((1-theta)*n)
            if not ((2 ** p) ** n <= 2 ** (p * n) and (2 ** (n - p)) ** n <= 2 ** ((n - p) * n)):
                thin_ok = False
    check(
        thin_ok,
        "those lengths meet the thin bounds at theta = p/n already with "
        "slack 0 (exact integer comparison)",
    )

    def le_pow2(m, num, den):
        """m <= 2^(num/den) for naturals m, num >= 0, den > 0, exactly."""
        return m ** den <= 2 ** num

    # width k = 2, slack 1/2, theta = 1/4: exponents 3/2, 5/2, 1
    in_ok = (
        le_pow2(2, 3, 2) and le_pow2(5, 5, 2) and le_pow2(2, 1, 1)
        and not le_pow2(3, 3, 2) and not le_pow2(6, 5, 2) and not le_pow2(3, 1, 1)
    )
    check(
        in_ok,
        "real-power bounds at width 2, slack 1/2, theta 1/4: (ab,bc,ac) = "
        "(2,5,2) admitted, with ac = 2 = 2^1 on the boundary; 3, 6, 3 rejected",
    )

    section("S11 own instance, planar side: near span at width 1")
    edge_squares = {}
    lengths1 = {"ab": 1, "cd": 1, "bc": 2, "da": 2, "ac": 1, "bd": 1}
    for s in signs:
        funcs = make_funcs(edge_tab, s)
        vals = {square_num(funcs, lengths1, x) for x in pts1}
        edge_squares[s] = vals
    nonzero = {s: v for s, v in edge_squares.items() if v != {0}}
    check(
        nonzero == {(-1, 1, 1, 1): {4}},
        "edgeTable splits into one nonzero Boolean square: the constant "
        "array 4 (sign pattern -,+,+,+)",
        str(nonzero),
    )
    u = Fraction(-1, 2 ** e_h) * 4
    check(u == Fraction(-1, 4), "u = -(1/2^h) * 4 = -1/4 equals the contraction")
    cn = 1 * 1
    check(
        all(abs(good(x) - (-u)) <= Fraction(1, 2 ** (2 * cn)) + Fraction(1, 2 ** cn) for x in pts1),
        "carry Z = good lies within 2^(-2CN) + 2^(-CN) = 3/4 of -u",
    )
    W = {x: D(x) - (2 ** cn) * good(x) for x in pts1}
    check(
        all(abs(W[x] - (2 ** cn) * u) <= Fraction(1, 2 ** cn) for x in pts1),
        "W = D - 2^(CN) Z lies within 2^(-CN) = 1/2 of 2^(CN) u",
    )
    check(
        all(D(x) == W[x] + (2 ** cn) * good(x) for x in pts1),
        "D = W + 2^(CN) Z, a rational combination of two near arrays",
    )
    check(
        all(abs(D(x) - Fraction(1, 8) * 4) == Fraction(1, 2) for x in pts1),
        "D is within exactly 1/2 of (1/8) * (constant 4): near at tolerance "
        "1/2 = 2^(-1*1), on the boundary of '<='",
    )

    def near_const(zvals, tol):
        # some real c has |z - c| <= tol for all z  <=>  max - min <= 2 tol
        return max(zvals) - min(zvals) <= 2 * tol

    near_half = 0
    near_quarter = []
    for bits in itertools.product((0, 1), repeat=16):
        if near_const(bits, Fraction(1, 2)):
            near_half += 1
        if near_const(bits, Fraction(1, 4)):
            near_quarter.append(bits)
    check(
        near_half == 2 ** 16,
        "S = {constant 4}, tolerance 1/2: every 0/1 array is near, so D is "
        "in the rational near span (C = 1 at width 1)",
    )
    d_bits = tuple(D(x) for x in pts1)
    check(
        len(near_quarter) == 2
        and all(len(set(b)) == 1 for b in near_quarter)
        and len(set(d_bits)) == 2,
        "S = {constant 4}, tolerance 1/4: among 0/1 arrays only the two "
        "constants are near, and D is not constant (C = 2 at width 1)",
    )

    # ------------------------------------------------------------------
    section("S12 Consumer against Statement (propositional skeleton)")
    # Certificate enters Consumer only through Nonempty Certificate, which
    # takes both truth values (an empty type, a one-point type).
    rows = []
    for c_val in (False, True):
        for d_val in (False, True):
            statement = (not c_val) or d_val
            consumer = all(
                (not c_val) or (not ((not d_val) or n_val)) or n_val
                for n_val in (False, True)
            )
            rows.append((c_val, d_val, statement, consumer))
            print(
                "   Claim=%s Bound=%s -> Statement=%s Consumer=%s"
                % (c_val, d_val, statement, consumer)
            )
    check(
        all(s == c for _c, _d, s, c in rows),
        "Consumer and Statement have the same truth table in (Claim, "
        "DyadicCycleLowerBound): the Consumer is neither weaker nor stronger",
    )
    check(
        [r for r in rows if not r[2]] == [(True, False, False, False)],
        "both fail in exactly one row: Claim true, bound false",
    )

    # ------------------------------------------------------------------
    print()
    if FAILS:
        print("RESULT: %d of %d checks FAILED" % (len(FAILS), COUNT[0]))
        for label in FAILS:
            print("   failed: " + label)
        return 1
    print("RESULT: all %d checks passed" % COUNT[0])
    return 0


if __name__ == "__main__":
    sys.exit(main())
