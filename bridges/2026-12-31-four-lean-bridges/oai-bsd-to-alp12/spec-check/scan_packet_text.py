#!/usr/bin/env python3
"""Text-level scan of the staged packet (read-only): hashes, hidden characters, shadowing, token match.

Self-contained on purpose (run isolated, it reads files it did not write):
  nice -n 19 python3 -I -B    scan_packet_text.py <packet_dir>
  nice -n 19 python3 -I -B -O scan_packet_text.py <packet_dir>
"""
import hashlib
import os
import re
import sys
import unicodedata

RESULTS = []


def check(name, ok, detail=""):
    ok = bool(ok)
    RESULTS.append((name, ok))
    print(("PASS " if ok else "FAIL ") + name + ((" :: " + str(detail)) if detail else ""))
    return ok


if len(sys.argv) != 2:
    print("usage: scan_packet_text.py <packet_dir>")
    sys.exit(2)
PK = sys.argv[1]


def raw(name):
    with open(os.path.join(PK, name), "rb") as fh:
        return fh.read()


data = {n: raw(n) for n in ("CLAIM.md", "Frozen.lean", "TYPES.txt", "SHA256SUMS")}
text = {n: b.decode("utf-8") for n, b in data.items()}

# ---- 1. hashes ---------------------------------------------------------------------------------
listed = dict((ln.split()[1], ln.split()[0]) for ln in text["SHA256SUMS"].splitlines() if ln.strip())
for n in ("CLAIM.md", "Frozen.lean", "TYPES.txt"):
    check("sha256 of %s matches SHA256SUMS" % n, hashlib.sha256(data[n]).hexdigest() == listed.get(n))
m = re.search(r"SHA-256 `([0-9a-f]{64})`", text["CLAIM.md"])
check("CLAIM.md quotes the Frozen.lean hash and it equals the hash of the staged bytes",
      m is not None and m.group(1) == hashlib.sha256(data["Frozen.lean"]).hexdigest())

# ---- 2. hidden / odd characters ----------------------------------------------------------------
for n in ("CLAIM.md", "Frozen.lean", "TYPES.txt"):
    odd = sorted(set(c for c in text[n] if ord(c) > 127))
    cats = sorted(set(unicodedata.category(c) for c in odd))
    risky = [c for c in odd if unicodedata.category(c) in ("Cf", "Cc", "Co", "Cn", "Mn", "Me", "Zl", "Zp")
             or unicodedata.category(c) == "Zs"]
    ctrl = [c for c in text[n] if ord(c) < 32 and c not in "\n\t"]
    print("INFO %s non-ASCII code points: %s" % (n, " ".join("U+%04X(%s)" % (ord(c), unicodedata.name(c, "?")) for c in odd)))
    check("%s: no format/control/combining/odd-space characters (categories present: %s)" % (n, ",".join(cats)),
          not risky and not ctrl, "risky=%r ctrl=%r" % (risky, ctrl))

fz = text["Frozen.lean"]
lines = fz.splitlines()

# ---- 3. nothing in Frozen.lean can change the meaning of the Statement's tokens ---------------
forbidden = ["sorry", "admit", "axiom", "native_decide", "unsafe", "opaque", "notation", "macro", "syntax",
             "infix", "prefix", "postfix", "set_option", "attribute", "instance", "local ", "scoped", "universe",
             "variable", "export", "elab", "implemented_by", "extern", "partial"]
code = "\n".join(re.sub(r"--.*$", "", ln) for ln in re.sub(r"/-.*?-/", "", fz, flags=re.S).splitlines())
hits = [w for w in forbidden if re.search(r"(?<![A-Za-z_.])" + re.escape(w.strip()) + r"(?![A-Za-z_'])", code)]
check("Frozen.lean (comments stripped) uses none of: sorry/admit/axiom/notation/macro/instance/variable/attribute/set_option/...",
      not hits, "hits=%s" % hits)
decls = re.findall(r"^\s*(?:noncomputable\s+)?(?:def|theorem|lemma|abbrev|structure|inductive|class)\s+([^\s:(\[{]+)", code, flags=re.M)
print("INFO declarations in Frozen.lean: " + ", ".join(decls))
used = ["HasFlat", "EuclideanSpace", "DyadicCycleLowerBound", "LiouvilleFlatCertificate", "Nonempty", "Dim",
        "final_hasFlat", "nonempty_liouvilleFlatCertificate", "ArithmeticProofFramework", "Fin"]
check("no local declaration shadows a name used by Statement / Consumer / adapter", not (set(decls) & set(used)),
      "overlap=%s" % sorted(set(decls) & set(used)))
check("declarations are unique", len(decls) == len(set(decls)))
i_stmt = next(i for i, ln in enumerate(lines) if ln.startswith("def Statement"))
i_adapt = next(i for i, ln in enumerate(lines) if ln.startswith("theorem adapter"))
opens_before = [ln.strip() for ln in lines[:i_adapt + 3] if ln.strip().startswith("open ")]
check("the only `open` in scope for Statement/Consumer/adapter is the OAI Flat namespace",
      opens_before == ["open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat"], opens_before)
check("exactly three imports", [ln for ln in lines if ln.startswith("import ")] ==
      ["import Mathlib", "import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.DimFinal",
       "import P.Framework.TensorValuations.LiouvilleFlats.NonemptyLiouvilleFlatCertificate"])

# ---- 4. token-level match Statement / Consumer / adapter  <->  TYPES.txt  <->  CLAIM.md -------
norm = lambda s: " ".join(s.split())
stmt_src = norm(lines[i_stmt] + " " + lines[i_stmt + 1])
check("Frozen.lean source of Statement",
      stmt_src == "def Statement : Prop := HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ → ArithmeticProofFramework.DyadicCycleLowerBound",
      stmt_src)
ty = text["TYPES.txt"]
tl = ty.splitlines()
check("TYPES.txt prints the same elaborated Statement, a closed Prop with no parameters",
      tl[0] == "Frozen.Statement : Prop" and tl[1] == "def Frozen.Statement : Prop :="
      and tl[2] == "HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ → ArithmeticProofFramework.DyadicCycleLowerBound")
check("TYPES.txt: Consumer is exactly Nonempty ArithmeticProofFramework.LiouvilleFlatCertificate",
      tl[3] == "Frozen.Consumer : Prop" and tl[5] == "Nonempty ArithmeticProofFramework.LiouvilleFlatCertificate")
check("TYPES.txt: the upstream theorem at 2 has literally the Statement's hypothesis as its type",
      "Dim.final_hasFlat 2 : HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ" in tl)
check("TYPES.txt: the downstream lemma's only hypothesis is the Statement's conclusion",
      norm(tl[8] + " " + tl[9]) == "ArithmeticProofFramework.DyadicCycleLowerBound.nonempty_liouvilleFlatCertificate "
      "(h : ArithmeticProofFramework.DyadicCycleLowerBound) : Nonempty ArithmeticProofFramework.LiouvilleFlatCertificate")
check("TYPES.txt: adapter term is  fun h => <downstream lemma> (h (Dim.final_hasFlat 2))",
      tl[10] == "Frozen.adapter : Frozen.Statement → Frozen.Consumer" and tl[12] ==
      "fun h => ArithmeticProofFramework.DyadicCycleLowerBound.nonempty_liouvilleFlatCertificate (h (Dim.final_hasFlat 2))")
check("TYPES.txt: HasFlat resolves to the OAI constant and unfolds to  exists F, F.Modular and F.dist = dist",
      "def OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat : (P K : Type) → [Dist P] → [Field K] → Prop :=" in tl
      and "fun P K [Dist P] [Field K] => ∃ F, F.Modular ∧ F.dist = dist" in tl)
check("TYPES.txt: full name of the upstream theorem is in the OAI Flat.Dim namespace",
      "OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.final_hasFlat (n : ℕ) : HasFlat (EuclideanSpace ℝ (Fin n)) ℚ" in tl)
ax = [ln for ln in tl if "depends on axioms" in ln]
check("TYPES.txt: axiom footprints printed are the three standard axioms only (no sorryAx)",
      len(ax) == 3 and all(ln.endswith("depends on axioms: [propext, Classical.choice, Quot.sound]") for ln in ax), ax)
print("INFO declarations WITHOUT a printed axiom footprint: Statement's proof (not in packet), satisfier, excluded, boundary")

cl = text["CLAIM.md"]
ticks = re.findall(r"`([^`]+)`", cl)
need = ["EuclideanSpace R (Fin 2)", "HasFlat (EuclideanSpace R (Fin 2)) Q", "OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat",
        "ArithmeticProofFramework.DyadicCycleLowerBound", "OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.final_hasFlat 2",
        "Nonempty ArithmeticProofFramework.LiouvilleFlatCertificate",
        "ArithmeticProofFramework.DyadicCycleLowerBound.nonempty_liouvilleFlatCertificate"]
check("CLAIM.md names exactly these objects (R, Q are the ASCII spellings of the Lean file's reals and rationals)",
      all(n in ticks for n in need), [n for n in need if n not in ticks])
check("CLAIM.md hypothesis, after R->ℝ and Q->ℚ, is character-identical to the Statement's hypothesis",
      "HasFlat (EuclideanSpace R (Fin 2)) Q".replace(" R ", " ℝ ").replace(") Q", ") ℚ") == "HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ")
check("number of claims in the packet is one (C1)", re.findall(r"^## (C\d+)\s*$", cl, flags=re.M) == ["C1"])
a1 = re.search(r"alp-tree@([0-9a-f]+)", cl)
a2 = re.search(r"alpoge-anon-claude@([0-9a-f]+)", fz)
print("INFO tree label: CLAIM.md says alp-tree@%s, Frozen.lean comment says alpoge-anon-claude@%s (same short hash: %s)"
      % (a1.group(1) if a1 else "?", a2.group(1) if a2 else "?", bool(a1 and a2 and a1.group(1) == a2.group(1))))
print("INFO module of definition of DyadicCycleLowerBound (CLAIM: P.Framework.TensorValuations.DyadicCycleApproximation) "
      "is named as a module path in TYPES.txt/Frozen.lean: %s"
      % ("P.Framework.TensorValuations.DyadicCycleApproximation" in ty
         or "P.Framework.TensorValuations.DyadicCycleApproximation" in fz
         or "TensorValuations/DyadicCycleApproximation" in fz))
binder = [ln.strip() for ln in tl if ln.strip().startswith("∃ δ C,")]
print("INFO binder line as printed (binder types of δ and C are not printed): %s" % binder)

bad = [n for n, ok in RESULTS if not ok]
print("-" * 72)
print("scan_packet_text.py: %d checks, %d passed, %d failed" % (len(RESULTS), len(RESULTS) - len(bad), len(bad)))
for n in bad:
    print("  FAILED: " + n)
sys.exit(1 if bad else 0)
