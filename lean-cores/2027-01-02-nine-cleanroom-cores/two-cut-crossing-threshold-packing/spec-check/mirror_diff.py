#!/usr/bin/env python3
"""T5 blind specification check -- packet [packet id withheld] -- mirror fidelity.

Reads Frozen.lean and the refs/ files of the packet STRICTLY AS TEXT (nothing
is executed or imported from the packet; run with `python3 -I -B`, packet
directory as argv[1]).  For every mirrored declaration it extracts the block
from its first line to the next blank line in both files, normalises
whitespace and leading attributes, and requires the two texts to be equal
after an explicit, printed list of token substitutions.  No bare `assert`.
"""
import re
import sys

FAILS = []
COUNT = [0]


def check(cond, label):
    COUNT[0] += 1
    ok = bool(cond)
    print(("PASS  " if ok else "FAIL  ") + label)
    if not ok:
        FAILS.append(label)
    return ok


def block(text, start):
    lines = text.split("\n")
    for idx, ln in enumerate(lines):
        if start in ln:
            out = []
            for l2 in lines[idx:]:
                if l2.strip() == "":
                    break
                out.append(" ".join(l2.split()))
            s = " ".join(out)
            return re.sub(r"^@\[[^\]]*\]\s*", "", s)
    return None


if len(sys.argv) != 2:
    print("usage: mirror_diff.py <packet-dir>")
    sys.exit(2)
ROOT = sys.argv[1].rstrip("/")


def read(rel):
    with open(ROOT + "/" + rel, "r", encoding="utf-8") as fh:
        return fh.read()


FROZEN = read("Frozen.lean")
REF = {k: read("refs/" + v) for k, v in {
    "CD": "Flat/CrossingDefs.lean", "CX": "CAT/Crossing.lean", "HF": "H/HFormat.lean",
    "TD": "Flat/TensorDefs.lean", "GA": "Flat/Gate.lean", "TF": "Flat/TF.lean",
    "LD": "Flat/LiftDefs.lean", "RT": "Flat/CrossingImpl/Route.lean",
    "FX": "CAT/Rigidity/Flux.lean", "API": "Flat/CrossingAPI.lean", "DIM": "Flat/Dim/DimFinal.lean",
}.items()}

# (label, refs key, start in refs, start in Frozen, substitutions applied to the refs text)
ITEMS = [
    ("Crosses", "CD", "def Crosses (ι κ : Type*)", "def Crosses (ι κ : Type*)", []),
    ("CAT.CrossingIneq", "CX", "def CrossingIneq (X : Type*)", "def CrossingIneq (X : Type*)", []),
    ("H.Format", "HF", "structure Format (P I : Type*) where", "structure Format (P I : Type*) where", []),
    ("Format.On", "HF", "def On (t : Set P) : Prop", "def On (t : Set P) : Prop", []),
    ("Format.mix", "HF", "def mix (s : Set P) (i j : I) : I", "def mix (s : Set P) (i j : I) : I", []),
    ("Format.Local", "HF", "def Local (p : P) {A : Sort*}", "def Local (p : P) {A : Sort*}", []),
    ("Format.leg", "HF", "def leg (p : P) (I : Type*) : Format P I where", "def leg (p : P) (I : Type*) : Format P I where", []),
    ("Format.tiny", "HF", "def tiny (P I : Type*)", "def tiny (P I : Type*)", []),
    ("Format.prod", "HF", "def prod (F : Format P I) (G : Format P J)", "def prod (F : Format P I) (G : Format P J)", []),
    ("Format.pi", "HF", "def pi (F : ∀ l, Format P (ι l))", "def pi (F : ∀ l, Format P (ι l))", []),
    ("Format.legs", "HF", "def legs (x : L → P) : Format P (∀ l, ι l)", "def legs (x : L → P) : Format P (∀ l, ι l)", []),
    ("Format.Sep", "HF", "def Sep (F : Format P I)", "def Sep (F : Format P I)", []),
    ("Box", "TD", "structure Box (P : Type) where", "structure Box (P : Type) where", []),
    ("Ten", "TD", "structure Ten (P K : Type) extends Box P where", "structure Ten (P K : Type) extends Box P where", []),
    ("Box.of", "TD", "def of {I : Type} [Finite I] (f : Format P I) : Box P", "def of {I : Type} [Finite I] (f : Format P I) : Box P", []),
    ("Box.tensor", "TD", "abbrev tensor (b : Box P)", "abbrev tensor (b : Box P)", []),
    ("Box.On", "TD", "abbrev On (b : Box P) (s : Finset P)", "abbrev On (b : Box P) (s : Finset P)", []),
    ("Box.unit", "TD", "def unit (P : Type) : Box P", "def unit (P : Type) : Box P", []),
    ("Box.prod", "TD", "def prod (b c : Box P) : Box P", "def prod (b c : Box P) : Box P",
     [("⟨_,b.fmt.prod c.fmt⟩", "@Box.mk P _ (@finiteProd _ _ b.finite c.finite) (b.fmt.prod c.fmt)")]),
    ("Box.pi", "TD", "def pi [Finite L] (b : L → Box P) : Box P", "def pi [Finite L] (b : L → Box P) : Box P",
     [("⟨_,Format.pi fun l => (b l).fmt⟩",
       "@Box.mk P _ (@Pi.finite L (fun l => (b l).I) _ (fun l => (b l).finite)) (Format.pi fun l => (b l).fmt)")]),
    ("Box.leg", "TD", "def leg (p : P) (I : Type) [Finite I] : Box P", "def leg (p : P) (I : Type) [Finite I] : Box P", []),
    ("Box.legs", "TD", "def legs [Finite L] (x : L → P) (ι : L → Type)", "def legs [Finite L] (x : L → P) (ι : L → Type)", []),
    ("Ten.NZ", "TD", "def NZ [Zero K] (t : Ten P K) : Prop", "def NZ [Zero K] (t : Ten P K) : Prop", []),
    ("Ten.scalar", "TD", "def scalar (x : K) : Ten P K", "def scalar (x : K) : Ten P K", []),
    ("Ten.prod", "TD", "def prod [Mul K] (t u : Ten P K) : Ten P K", "def prod [Mul K] (t u : Ten P K) : Ten P K", []),
    ("Ten.pi", "TD", "def pi [CommMonoid K] [Finite L] (t : L → Ten P K) : Ten P K",
     "def pi [CommMonoid K] [Finite L] (t : L → Ten P K) : Ten P K", []),
    ("Ker", "TD", "structure Ker (b c : Box P) (K : Type) [CommMonoid K] where",
     "structure Ker (b c : Box P) (K : Type) [CommMonoid K] where", []),
    ("Ker.act", "TD", "def Ker.act {b c : Box P} [CommSemiring K]", "def Ker.act {b c : Box P} [CommSemiring K]", []),
    ("Ten.diag", "TD", "def Ten.diag (K : Type) [Zero K] [One K]", "def Ten.diag (K : Type) [Zero K] [One K]", []),
    ("Ten.wire", "TD", "def Ten.wire (K : Type) [Zero K] [One K]", "def Ten.wire (K : Type) [Zero K] [One K]", []),
    ("Gate", "GA", "structure Gate (K : Type) [CommGroupWithZero K] where",
     "structure Gate (K : Type) [CommGroupWithZero K] where", []),
    ("Gate.digital", "GA", "def digital (K : Type) [Field K] : Gate K where",
     "def Gate.digital (K : Type) [Field K] : Gate K where", [("def digital", "def Gate.digital")]),
    ("Ker.In", "GA", "def In (k : Ker b c K) (S : Gate K) : Prop",
     "def Ker.In {b c : Box P} [CommGroupWithZero K] (k : Ker b c K) (S : Gate K) : Prop",
     [("def In (k", "def Ker.In {b c : Box P} [CommGroupWithZero K] (k"),
      ("k.val i j ∈ S", "S.has (k.val i j)")]),
    ("LogVal", "TF", "structure LogVal (K : Type) [Field K] where", "structure LogVal (K : Type) [Field K] where", []),
    ("LogVal.trivial", "TF", "def trivial (K : Type) [Field K] : LogVal K where",
     "def trivial (K : Type) [Field K] : LogVal K where", []),
    ("TF", "TF", "structure TF (P K : Type) [Field K] where", "structure TF (P K : Type) [Field K] where",
     [("= logVal x", "= logVal.toFun x"), ("toFun (t * u)", "toFun (t.prod u)"),
      ("logVal (k.val i j)", "logVal.toFun (k.val i j)")]),
    ("TF.real", "TF", "def real (F : TF P K) (t : Ten P K) : ℝ", "def real (F : TF P K) (t : Ten P K) : ℝ",
     [("(F t).unbotD 0", "(F.toFun t).unbotD 0")]),
    ("TF.width", "TF", "def width (F : TF P K) (s : Finset P) : ℝ", "def width (F : TF P K) (s : Finset P) : ℝ", []),
    ("TF.dist", "TF", "def dist (F : TF P K) (p q : P) : ℝ", "def dist (F : TF P K) (p q : P) : ℝ", []),
    ("TF.Triv", "TF", "def Triv (F : TF P K) : Prop", "def Triv (F : TF P K) : Prop", []),
    ("Ker.Digital", "LD", "abbrev Ker.Digital", "abbrev Ker.Digital", []),
    ("Lift.Small", "LD", "def Small {I : Type}", "def Small {I : Type}", []),
    ("Lift.Whole", "LD", "def Whole {I : Type}", "def Whole {I : Type}", []),
    ("Lift.Torus", "LD", "def Torus {I : Type}", "def Torus {I : Type}", []),
    ("Lift.Combo", "LD", "def Combo {I : Type}", "def Combo {I : Type}", []),
    ("Lift.Term", "LD", "def Term (x : Ten P K)", "def Term (x : Ten P K)", []),
    ("Lift.Approx", "LD", "def Approx (x t : Ten P K)", "def Approx (x t : Ten P K)", []),
    ("Ten.Supplies", "LD", "def Ten.Supplies (x t : Ten P K)", "def Ten.Supplies (x t : Ten P K)",
     [("Lift.Approx (x^n) (t^n)", "Lift.Approx (x.power n) (t.power n)")]),
    ("TF.Modular", "LD", "structure TF.Modular (F : TF P K)", "structure TF.Modular (F : TF P K)",
     [("F t ≤ F x", "F.toFun t ≤ F.toFun x")]),
    ("HasFlat", "LD", "def HasFlat (P K : Type) [Dist P] [Field K]", "def HasFlat (P K : Type) [Dist P] [Field K]", []),
    ("Route.side", "RT", "def side {α : Sort*}", "def side {α : Sort*}", []),
    ("Route.Plate", "RT", "abbrev Plate (I J K : Type)", "abbrev Plate (I J K : Type)", []),
    ("Route.identity", "RT", "def identity (I J K : Type) [Zero K] [One K]", "def identity (I J K : Type) [Zero K] [One K]", []),
    ("Route.half", "RT", "def half (s : Bool) {n : ℕ}", "def half (s : Bool) {n : ℕ}", []),
]

identical = 0
substituted = []
for label, key, rstart, fstart, subs in ITEMS:
    r = block(REF[key], rstart)
    f = block(FROZEN, fstart)
    if r is None or f is None:
        check(False, "%s: block not found (refs %s, Frozen %s)" % (label, r is not None, f is not None))
        continue
    r2 = r
    applied = []
    for old, new in subs:
        if old in r2:
            r2 = r2.replace(old, new)
            applied.append("%s  ->  %s" % (old, new))
    if r == f:
        identical += 1
        check(True, "%s: identical text" % label)
    else:
        ok = (r2 == f) and len(applied) == len(subs)
        check(ok, "%s: equal after %d listed substitution(s)" % (label, len(applied)))
        for a in applied:
            print("        " + a)
        if ok:
            substituted.append(label)
        else:
            print("        refs  : " + r)
            print("        Frozen: " + f)

print("== supplier signatures ==")
api = block(REF["API"], "theorem eventually_crosses {t u p q : ℝ}")
sup = block(FROZEN, "def QuadraticSupply : Prop :=")
print("        refs  : " + str(api))
print("        Frozen: " + str(sup))
check(api is not None and "(ht : 0 < t) (hu : 0 < u) (hp : 0 < p) (hq : 0 < q)" in api
      and "(h : 2 * (t^2 + u^2) < p^2 + q^2)" in api
      and "∀ᶠ n : ℕ in atTop, Crosses (Fin ⌈Real.exp (n*t)⌉₊) (Fin ⌈Real.exp (n*u)⌉₊) ⌊Real.exp (n*p)⌋₊ ⌊Real.exp (n*q)⌋₊" in api,
      "upstream eventually_crosses: positivity, 2*(t^2+u^2) < p^2+q^2, eventual rounded Crosses")
check(sup is not None and "∀ {t u p q : ℝ}, 0 < t → 0 < u → 0 < p → 0 < q → 2 * (t^2 + u^2) < p^2 + q^2 → ∀ᶠ n : ℕ in atTop, AtScale t u p q n" in sup,
      "Frozen.QuadraticSupply: the same hypotheses and conclusion through AtScale")
ats = block(FROZEN, "def AtScale (t u p q : ℝ) (n : ℕ) : Prop :=")
check(ats is not None and ats.endswith(
    "Crosses (Fin ⌈Real.exp (n*t)⌉₊) (Fin ⌈Real.exp (n*u)⌉₊) ⌊Real.exp (n*p)⌋₊ ⌊Real.exp (n*q)⌋₊"),
    "Frozen.AtScale unfolds to exactly the rounded Crosses expression of eventually_crosses")
dim = block(REF["DIM"], "theorem final_hasFlat (n : ℕ)")
print("        refs  : " + str(dim))
check(dim is not None and "theorem final_hasFlat (n : ℕ) : HasFlat (EuclideanSpace ℝ (Fin n)) ℚ" in dim,
      "upstream final_hasFlat n : HasFlat (EuclideanSpace ℝ (Fin n)) ℚ")
check("abbrev Plane := EuclideanSpace ℝ (Fin 2)" in FROZEN, "Frozen.Plane := EuclideanSpace ℝ (Fin 2)  (final_hasFlat 2)")
check("abbrev SupPlane := ℝ × ℝ" in FROZEN and "abbrev TaxicabPlane := WithLp 1 (ℝ × ℝ)" in FROZEN,
      "Frozen.SupPlane := ℝ × ℝ and Frozen.TaxicabPlane := WithLp 1 (ℝ × ℝ)")

print("== flux / dual shape used by DualInput ==")
fx = REF["FX"]
check("(h : ∀ p > 0, ∀ q > 0, 2*(t^2+u^2)<p^2+q^2 → i ≤ p*a ∨ j ≤ q*b)" in fx,
      "upstream dual: last premise  ∀ p>0, ∀ q>0, 2(t^2+u^2) < p^2+q^2 → i ≤ p*a ∨ j ≤ q*b")
check("let K := t * dist x x' + u * dist y y'" in fx
      and "let i := K - (t*(dist x a+dist x' b) + u*(dist y a+dist y' b))" in fx
      and "let j := K - (t*(dist x c+dist x' d) + u*(dist y' c+dist y d))" in fx
      and "apply dual dist_nonneg dist_nonneg" in fx,
      "upstream flux: K, i, j as mirrored, dual applied with a = dist a b, b = dist c d")
dz = block(FROZEN, "def DualInput (z : Points X) (t u : ℝ) : Prop :=")
check(dz is not None
      and "let K := t * dist z.x z.x' + u * dist z.y z.y'" in dz
      and "let i := K - (t * (dist z.x z.a + dist z.x' z.b) + u * (dist z.y z.a + dist z.y' z.b))" in dz
      and "let j := K - (t * (dist z.x z.c + dist z.x' z.d) + u * (dist z.y' z.c + dist z.y z.d))" in dz
      and "∀ p > 0, ∀ q > 0, 2*(t^2+u^2) < p^2+q^2 → i ≤ p * dist z.a z.b ∨ j ≤ q * dist z.c z.d" in dz,
      "Frozen DualInput: the same K, i, j and premise at the packaged points")

print("== hygiene ==")
check("sorry" not in FROZEN and "axiom " not in FROZEN and "admit" not in FROZEN,
      "Frozen.lean contains no `sorry`, `admit` or `axiom` token")
check("attribute [instance] Box.finite" in REF["TD"] and "attribute [instance]" not in FROZEN,
      "noted: refs register Box.finite as an instance, Frozen passes it explicitly (Box.prod, Box.pi)")

print("identical: %d   equal after listed substitutions: %d (%s)"
      % (identical, len(substituted), ", ".join(substituted)))
print("-- %d checks, %d failed --" % (COUNT[0], len(FAILS)))
if FAILS:
    print("FAILED: " + "; ".join(FAILS))
    sys.exit(1)
print("ALL CHECKS PASSED")
sys.exit(0)
