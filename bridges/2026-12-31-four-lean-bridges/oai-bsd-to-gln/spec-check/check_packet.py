#!/usr/bin/env python3
"""Packet integrity and textual-alignment checks for oai-bsd-to-gln specification check.

Usage:  python3 -B [-O] check_packet.py <packet_dir>

Reads only the four staged packet files.  Standard library only.
No `assert` statements (the script must behave identically under -O).
Exit status 0 iff every check passes.
"""
import hashlib
import os
import re
import stat
import sys
import unicodedata

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok), detail))
    line = ("PASS" if ok else "FAIL") + " | " + name
    if detail:
        line += " | " + detail
    print(line)


def info(text):
    print("INFO | " + text)


def squash(text):
    """Collapse all whitespace runs to single spaces."""
    return " ".join(text.split())


EXPECTED_FILES = ["CLAIM.md", "Frozen.lean", "SHA256SUMS", "TYPES.txt"]

# Characters that must never occur (invisible / direction-changing / combining).
BAD_CATEGORIES = {"Cf", "Mn", "Mc", "Me", "Co", "Cn", "Cs", "Zl", "Zp"}


def unicode_scan(label, text):
    """Tabulate non-ASCII code points; fail on invisible, combining or look-alike letters."""
    counts = {}
    for ch in text:
        if ord(ch) > 127:
            counts[ch] = counts.get(ch, 0) + 1
    bad = []
    for ch in sorted(counts):
        cat = unicodedata.category(ch)
        name = unicodedata.name(ch, "<unnamed>")
        info("%s non-ASCII U+%04X %s cat=%s count=%d (%s)" % (label, ord(ch), ch, cat, counts[ch], name))
        if cat in BAD_CATEGORIES:
            bad.append("U+%04X %s" % (ord(ch), name))
        if cat == "Zs":
            bad.append("U+%04X %s (non-ASCII space)" % (ord(ch), name))
        if "CYRILLIC" in name or "ARMENIAN" in name or "FULLWIDTH" in name or "CHEROKEE" in name:
            bad.append("U+%04X %s (look-alike script)" % (ord(ch), name))
    ctrl = sorted(set(ch for ch in text if ord(ch) < 32 and ch not in "\n"))
    if ctrl:
        bad.append("control chars " + ",".join("U+%04X" % ord(c) for c in ctrl))
    check("%s: no invisible / combining / look-alike / control characters" % label, not bad, "; ".join(bad))
    return counts


def main(argv):
    if len(argv) != 2:
        print("usage: check_packet.py <packet_dir>")
        return 2
    pdir = argv[1]
    info("python %s optimize=%d" % (sys.version.split()[0], sys.flags.optimize))
    info("packet dir %s" % pdir)

    # ---- 1. inventory -------------------------------------------------------------
    names = sorted(os.listdir(pdir))
    check("inventory is exactly CLAIM.md, Frozen.lean, SHA256SUMS, TYPES.txt",
          names == EXPECTED_FILES, "found " + ",".join(names))
    for n in names:
        st = os.stat(os.path.join(pdir, n))
        info("mode %s %o size %d" % (n, stat.S_IMODE(st.st_mode), st.st_size))

    raw = {}
    for n in EXPECTED_FILES:
        with open(os.path.join(pdir, n), "rb") as fh:
            raw[n] = fh.read()

    # ---- 2. checksums -------------------------------------------------------------
    listed = {}
    for line in raw["SHA256SUMS"].decode("utf-8").splitlines():
        parts = line.split()
        if len(parts) == 2:
            listed[parts[1]] = parts[0]
    for n in ["CLAIM.md", "Frozen.lean", "TYPES.txt"]:
        got = hashlib.sha256(raw[n]).hexdigest()
        check("sha256 %s matches packet SHA256SUMS" % n, listed.get(n) == got, got)

    text = {}
    for n in ["CLAIM.md", "Frozen.lean", "TYPES.txt"]:
        try:
            text[n] = raw[n].decode("utf-8")
            check("%s decodes as strict UTF-8" % n, True)
        except UnicodeDecodeError as exc:
            check("%s decodes as strict UTF-8" % n, False, str(exc))
            return 1
        check("%s is NFC-normalised" % n, unicodedata.normalize("NFC", text[n]) == text[n])

    # ---- 3. unicode scan ----------------------------------------------------------
    for n in ["CLAIM.md", "Frozen.lean", "TYPES.txt"]:
        unicode_scan(n, text[n])
    check("CLAIM.md is pure ASCII", all(ord(c) < 128 for c in text["CLAIM.md"]))

    lean = text["Frozen.lean"]
    types = text["TYPES.txt"]
    claim = text["CLAIM.md"]

    # ---- 4. the Statement, three ways ----------------------------------------------
    m = re.search(r"^def Statement : Prop :=\n(.*?)\n\n", lean, re.S | re.M)
    lean_stmt = squash(m.group(1)) if m else None
    check("Frozen.lean has exactly one `def Statement : Prop :=`",
          m is not None and len(re.findall(r"\bdef Statement\b", lean)) == 1, str(lean_stmt))

    m = re.search(r"^def Frozen\.Statement : Prop :=\n(.*?)\n(?=Frozen\.Consumer : Prop)", types, re.S | re.M)
    types_stmt = squash(m.group(1)) if m else None
    check("TYPES.txt prints Frozen.Statement", m is not None, str(types_stmt))

    m = re.search(r"`([^`]*->[^`]*)`", claim)
    claim_ascii = m.group(1) if m else None
    claim_stmt = None
    if claim_ascii is not None:
        claim_stmt = squash(re.sub(r"\bQ\b", "\u211a", re.sub(r"\bR\b", "\u211d", claim_ascii)).replace("->", "\u2192"))
    check("CLAIM.md states exactly one implication in backticks",
          claim_ascii is not None and len(re.findall(r"`[^`]*->[^`]*`", claim)) == 1, str(claim_ascii))

    expected = "HasFlat (EuclideanSpace \u211d (Fin 2)) \u211a \u2192 GaussianFoundations.Seed.Claim"
    check("Statement body in Frozen.lean is the expected token string", lean_stmt == expected)
    check("Statement body: Frozen.lean == TYPES.txt #print", lean_stmt is not None and lean_stmt == types_stmt)
    check("Statement body: Frozen.lean == CLAIM.md (R->U+211D, Q->U+211A, '->'->U+2192)",
          lean_stmt is not None and lean_stmt == claim_stmt)
    if lean_stmt:
        odd = sorted(set(c for c in lean_stmt if ord(c) > 127 and c not in "\u211d\u211a\u2192"))
        check("Statement body non-ASCII is only U+211D, U+211A, U+2192", not odd,
              ",".join("U+%04X" % ord(c) for c in odd))
        check("Statement body has exactly one arrow and no binder",
              lean_stmt.count("\u2192") == 1 and not re.search(r"[\u2200\u2203\u03bb]|\bfun\b", lean_stmt))
    check("TYPES.txt: Frozen.Statement : Prop (closed proposition, no parameters)",
          "Frozen.Statement : Prop\n" in types)

    # ---- 5. Consumer and adapter ---------------------------------------------------
    check("Frozen.lean: Consumer := GaussianFoundations.Cost.SwapArrayLowerBound",
          "def Consumer : Prop := GaussianFoundations.Cost.SwapArrayLowerBound\n" in lean)
    check("TYPES.txt: Frozen.Consumer unfolds to GaussianFoundations.Cost.SwapArrayLowerBound",
          "def Frozen.Consumer : Prop :=\nGaussianFoundations.Cost.SwapArrayLowerBound\n" in types)
    m = re.search(r"^theorem adapter : Statement \u2192 Consumer := (.*?)\n\n", lean, re.S | re.M)
    adapter = squash(m.group(1)) if m else None
    exp_adapter = ("fun h => GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice."
                   "swapArrayLowerBound_of_claim (h (Dim.final_hasFlat 2))")
    check("adapter term is `fun h => ...swapArrayLowerBound_of_claim (h (Dim.final_hasFlat 2))`",
          adapter == exp_adapter, str(adapter))
    check("adapter term uses its hypothesis h (Statement is consumed, not discarded)",
          adapter is not None and len(re.findall(r"\bh\b", adapter)) == 2)
    check("TYPES.txt: Frozen.adapter : Frozen.Statement -> Frozen.Consumer",
          "Frozen.adapter : Frozen.Statement \u2192 Frozen.Consumer\n" in types)
    check("TYPES.txt: swapArrayLowerBound_of_claim takes Seed.Claim, returns SwapArrayLowerBound",
          squash("GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice.swapArrayLowerBound_of_claim\n"
                 "  (h : GaussianFoundations.Seed.Claim) : GaussianFoundations.Cost.SwapArrayLowerBound")
          in squash(types))
    check("TYPES.txt: Dim.final_hasFlat 2 : HasFlat (EuclideanSpace R (Fin 2)) Q",
          "Dim.final_hasFlat 2 : HasFlat (EuclideanSpace \u211d (Fin 2)) \u211a\n" in types)
    check("TYPES.txt: final_hasFlat is stated for every n (plane is the n = 2 instance)",
          "Dim.final_hasFlat (n : \u2115) : HasFlat (EuclideanSpace \u211d (Fin n)) \u211a\n" in types)

    # ---- 6. things the claim says are NOT reached, and things that would change meaning --
    check("Frozen.lean does not mention Seed.claim (lower-case c)",
          re.search(r"Seed\.claim\b", lean) is None)
    check("Frozen.lean does not mention PlanarCrossing", "PlanarCrossing" not in lean)
    imports = re.findall(r"^import (\S+)$", lean, re.M)
    check("Frozen.lean imports are Mathlib + one OAI module + one GaussianModel module",
          imports == ["Mathlib",
                      "OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.DimFinal",
                      "GaussianModel.Foundations.CostComplexityMeasures.SupportingFunctionalsPrice.Main"],
          ",".join(imports))
    banned = ["sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "opaque",
              "variable", "instance", "attribute", "notation", "macro", "syntax", "set_option",
              "local", "universe", "elab", "deriving", "extern", "partial"]
    hits = [w for w in banned if re.search(r"(?<![A-Za-z0-9_.])%s(?![A-Za-z0-9_])" % re.escape(w), lean)]
    check("Frozen.lean has no sorry/axiom/variable/instance/notation/macro/set_option/... keyword",
          not hits, ",".join(hits))
    check("Frozen.lean has no block comments and no `open ... in` / `omit` / `include`",
          "/-" not in lean and re.search(r"\b(omit|include)\b", lean) is None
          and re.search(r"^open .* in$", lean, re.M) is None)
    opens = re.findall(r"^open (.*)$", lean, re.M)
    check("Frozen.lean opens exactly the Flat namespace (before Statement) and Seed (after the tests section)",
          opens == ["OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat", "GaussianFoundations.Seed"], " ; ".join(opens))
    check("`open GaussianFoundations.Seed` comes after Statement, Consumer and adapter",
          lean.find("open GaussianFoundations.Seed") > lean.find("theorem adapter") > lean.find("def Consumer")
          > lean.find("def Statement") > lean.find("open OAI.") > 0)
    decls = re.findall(r"^(?:noncomputable )?(?:def|theorem|abbrev|lemma|structure|class|inductive)\s+(\S+)", lean, re.M)
    info("Frozen.lean declarations: " + ", ".join(decls))
    check("Frozen.lean does not redeclare HasFlat, TF, Claim, CrossingBuilt, IsThin, IsSquare, crossing, nearSpan",
          not (set(decls) & {"HasFlat", "TF", "Claim", "CrossingBuilt", "IsThin", "IsSquare", "crossing",
                             "nearSpan", "Near", "ofInt", "SwapArrayLowerBound"}))

    # ---- 7. unfoldings recorded in TYPES.txt -----------------------------------------
    check("TYPES.txt: HasFlat P K := exists F : TF P K, F.Modular /\\ F.dist = dist, classes [Dist P] [Field K]",
          squash("def OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat : (P K : Type) \u2192 [Dist P] \u2192 "
                 "[Field K] \u2192 Prop :=\nfun (P K : Type) [Dist P] [Field K] => \u2203 (F : TF P K), "
                 "F.Modular \u2227 F.dist = dist") in squash(types))
    check("Frozen.lean: `example : HasFlat Plane Q <-> exists F, Hyp F := Iff.rfl` present",
          "example : HasFlat Plane \u211a \u2194 \u2203 F : TF Plane \u211a, Hyp F := Iff.rfl\n" in lean)
    check("TYPES.txt: Seed.Claim := not CrossingBuilt",
          "def GaussianFoundations.Seed.Claim : Prop :=\n\u00acGaussianFoundations.Seed.CrossingBuilt\n" in types)
    m = re.search(r"^def GaussianFoundations\.Seed\.CrossingBuilt : Prop :=\n(.*?)\n(?=def )", types, re.S | re.M)
    built = squash(m.group(1)) if m else ""
    info("CrossingBuilt body: " + built)
    order = [built.find("\u2200 (\u03b4 : \u211d)"), built.find("0 < \u03b4"), built.find("\u2200 (C : \u211d)"),
             built.find("\u2200\u1da0 (k : \u2115) in Filter.atTop"), built.find("\u2203 (\U0001d4d5 : Finset"),
             built.find("\u2191\U0001d4d5.card \u2264 2 ^ (\u03b4 * \u2191k)"),
             built.find("GaussianFoundations.Seed.IsThin \u03b4 k F"),
             built.find("GaussianFoundations.Seed.nearSpan \u211a (2 ^ (-(C * \u2191k))) \U0001d4d5")]
    check("CrossingBuilt binder order: forall delta, 0 < delta, forall C, eventually k, exists family, card, thin, nearSpan",
          all(p >= 0 for p in order) and order == sorted(order), str(order))
    check("CrossingBuilt family type is Finset ((Fin 4 -> Fin (2 ^ k)) -> Z) and target is crossing (2 ^ k) over Q",
          "Finset ((Fin 4 \u2192 Fin (2 ^ k)) \u2192 \u2124)" in built
          and "GaussianFoundations.Seed.ofInt \u211a (GaussianFoundations.Seed.crossing (2 ^ k))" in built)

    # Instantiating the CrossingBuilt body at delta := 1, k := 1 must give the `boundary` statement verbatim.
    m = re.search(r"\u2200\u1da0 \(k : \u2115\) in Filter\.atTop, (.*)$", built)
    body = m.group(1) if m else ""
    inst = (body.replace("\U0001d4d5", "S").replace("\u2191k", "\u21911").replace("(2 ^ k)", "(2 ^ 1)")
            .replace("\u03b4 k F", "1 1 F").replace("(\u03b4 * ", "(1 * "))
    m = re.search(r"^Frozen\.boundary \(C : \u211d\) :\n(.*?)\n(?=Frozen\.boundary\n)", types, re.S | re.M)
    bnd = squash(m.group(1)) if m else None
    check("`Frozen.boundary C` is verbatim the CrossingBuilt body at delta = 1, k = 1",
          bool(body) and bnd is not None and inst == bnd, "instantiated: " + inst)

    # ---- 8. audit aid: every line of TYPES.txt with a subtraction, negation or division ----
    for i, line in enumerate(types.splitlines(), 1):
        if re.search(r"( - | / |\(-|\u207b\u00b9)", line):
            info("arith line %d: %s" % (i, line.strip()))
    nat_sub = [l for l in types.splitlines() if re.search(r"\b(Nat\.sub|Nat\.div|Nat\.pred|Int\.toNat|Int\.natAbs|\u230a|\u2308)", l)]
    check("TYPES.txt: no Nat.sub / Nat.div / pred / toNat / natAbs / floor / ceil", not nat_sub, " ; ".join(nat_sub))

    # ---- 9. every identifier quoted in CLAIM.md ------------------------------------
    for ident in re.findall(r"`([^`]+)`", claim):
        if "->" in ident or "@" in ident or " " in ident:
            continue
        info("CLAIM.md names `%s`: in Frozen.lean=%s, in TYPES.txt=%s" % (ident, ident in lean, ident in types))
    for ident in ["GaussianFoundations.Seed.Claim", "GaussianFoundations.Cost.SwapArrayLowerBound",
                  "GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice.swapArrayLowerBound_of_claim",
                  "Dim.final_hasFlat 2"]:
        check("CLAIM.md name `%s` is used by Frozen.lean" % ident, ident in claim and ident in lean)
    for ident in ["Frozen.satisfier", "Frozen.excluded", "Frozen.boundary", "Frozen.Consumer", "Frozen.adapter"]:
        short = ident.split(".", 1)[1]
        check("CLAIM.md control `%s` exists in Frozen.lean and TYPES.txt" % ident,
              ident in claim and re.search(r"^(def|theorem) %s\b" % short, lean, re.M) is not None
              and ident in types)

    failed = [r for r in RESULTS if not r[1]]
    print("SUMMARY | %d checks, %d failed" % (len(RESULTS), len(failed)))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
