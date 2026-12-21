import R09QuarticDet74Freeze
import R09QuarticDet74
import R09QuarticDet74Apply
open Matrix Finset R09 Polynomial
set_option maxHeartbeats 8000000
#check (@R09.cardCol : ∀ {l : ℕ} (_hl : 2 ≤ l), Fintype.card (Col l) = 2*l)
#check (@R09.commonKernel : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℤ) (_h : ∀ f : J → I, (M.submatrix f id).det = 0), ∃ c : J → ℤ, c ≠ 0 ∧ M *ᵥ c = 0)
#check (@R09.minorsToForm : ∀ {I : Type} [Fintype I] (l : ℕ) (X : I → Point)
    (_h : ∀ f : Col l → I, (mat l (X ∘ f)).det = 0), Common l X)
#check (@R09.consume : ∀ (_T : Target) {I : Type} [Fintype I] (l p : ℕ) (_hl : 2 ≤ l)
    (_hp : p.Prime) (X : I → Point) (_prim : ∀ i, Prim (X i)) (_hc : Chart p l X)
    (A B Z : ℝ) (_ha : 0 ≤ A) (_hb : 0 ≤ B) (_hz : 0 ≤ Z)
    (_box : ∀ i, Box A B Z (X i)) (_small : bound l A B Z < (p : ℝ)^q l), (∀ i, Prim (X i)) ∧ Common l X)
#check (@R09.sampleEntry : ∀ (s : ℤ) (i j : Col 2), mon 2 (sample s i) j = par s i ^ (idx j).val)
#check (@R09.sampleDet : ∀ (s : ℤ), (mat 2 (sample s)).det = 12*s^6)
#check (@R09.sampleSeries : ∀ (s : ℤ), Series 5 2 (sample s) (fun _ => 1) (fun i => ↑(par s i)) powers)
#check (@R09.attainable : (∀ i, Prim (sample 5 i)) ∧ Chart 5 2 (sample 5) ∧
    Fintype.card (Col 2) = 4 ∧ q 2 = 6 ∧ e 2 = 3 ∧
    (mat 2 (sample 5)).det = 187500 ∧
    (5 : ℤ)^q 2 ∣ (mat 2 (sample 5)).det ∧
    ¬ (5 : ℤ)^(q 2+1) ∣ (mat 2 (sample 5)).det)
#check (@R09.droppedParameter : (∀ i, Prim (sample 1 i)) ∧ (∀ i : Col 2, IsUnit ((fun _ : Col 2 => (1 : R 5 2)) i)) ∧
    Series 5 2 (sample 1) (fun _ => 1) (fun i => ↑(par 1 i)) powers ∧
    (∃ i, ¬ (5 : R 5 2) ∣ (par 1 i : R 5 2)) ∧
    ¬ (5 : ℤ)^q 2 ∣ (mat 2 (sample 1)).det)
#check (@R09.badScale : ¬ IsUnit (5 : R 5 2) ∧
    (5 : ℤ)^q 2 ∣ ((5^2 : ℤ) • mat 2 (sample 1)).det ∧
    ¬ (5 : ℤ)^q 2 ∣ (mat 2 (sample 1)).det)
#check (@R09.repeatedDegree : ∀ (t : Fin 4 → ℤ), (Matrix.of fun i j : Fin 4 => t i ^ (![0,1,2,2] : Fin 4 → ℕ) j).det = 0)
#check (@R09.strictBoundary : |(((5 : ℤ)^q 2 : ℤ) : ℝ)| ≤ (5 : ℝ)^q 2 ∧
    (5 : ℤ)^q 2 ∣ (5 : ℤ)^q 2 ∧ (5 : ℤ)^q 2 ≠ 0)
#check (@R09.shortClass : ∀ {I : Type} [Fintype I] (l : ℕ) (X : I → Point)
    (_hs : Fintype.card I < Fintype.card (Col l)), Common l X)
#check (@R09.legal : tiny 0 ≠ tiny 1 ∧ (∀ i, Prim (tiny i)) ∧
    (∀ i, Box 5 1 3 (tiny i)) ∧ Chart 5 2 tiny ∧
    bound 2 5 1 3 < (5 : ℝ)^q 2 ∧
    Fintype.card (Fin 2) < Fintype.card (Col 2) ∧ Common 2 tiny)
#check (@R09.fullLegal : 2 ≤ (2 : ℕ) ∧ Nat.Prime 17 ∧ Function.Injective full ∧
    (∀ i, Prim (full i)) ∧ (∀ i, Box 51 1 3 (full i)) ∧
    Chart 17 2 full ∧ bound 2 51 1 3 < (17 : ℝ)^q 2 ∧
    (mat 2 full).det = 0 ∧ Common 2 full)
#check (@R09.floorSum : ∀ (s : Finset ℕ), ∑ i ∈ range s.card, i ≤ ∑ i ∈ s, i)
#check (@R09.triangular : ∀ {l : ℕ} (_hl : 2 ≤ l) (f : Col l → ℕ) (_hf : Function.Injective f), q l ≤ ∑ i, f i)
#check (@R09.seriesDet : ∀ {l p : ℕ} (_hl : 2 ≤ l)
    (t : Col l → R p l) (_ht : ∀ i, (p : R p l) ∣ t i)
    (C : Col l → Polynomial (R p l)), (Matrix.of fun i j => (C j).eval (t i)).det = 0)
#check (@R09.divides : ∀ {l p : ℕ} (_hl : 2 ≤ l) (X : Col l → Point) (_hc : Chart p l X), (p : ℤ)^q l ∣ (mat l X).det)
#check (@R09.block : ∀ (n : ℕ) (A B : ℝ), (∏ i : Fin n, A ^ i.val * B ^ (n-1-i.val)) = (A*B)^(∑ k ∈ range n, k))
#check (@R09.majorProd : ∀ {l : ℕ} (_hl : 2 ≤ l) (A B Z : ℝ), ∏ i, major l A B Z i = (A*B)^e l * Z^(l-1))
#check (@R09.prodBound : ∀ {I : Type} (s : Finset I) (f g : I → ℝ)
    (_h : ∀ i, 0 ≤ f i) (_hg : ∀ i, f i ≤ g i), ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i)
#check (@R09.entryBound : ∀ {l : ℕ} {x : Point} {A B Z : ℝ} (_h : Box A B Z x) (j : Col l), |(mon l x j : ℝ)| ≤ major l A B Z j)
#check (@R09.arch : ∀ {l : ℕ} (_hl : 2 ≤ l) (X : Col l → Point) {A B Z : ℝ}
    (_box : ∀ i, Box A B Z (X i)), |((mat l X).det : ℝ)| ≤ bound l A B Z)
#check (@R09.certificate : Target)
#check (@R09.slope : ∀ {S : Type} [CommRing S] (H : Polynomial S) (y : S), ∃ G : Polynomial S, (∀ z, H.eval z - H.eval y = (z-y) * G.eval z) ∧
      G.eval y = (derivative H).eval y)
#check (@R09.reduceZero : ∀ {p l : ℕ} (ρ : R p l →+* ZMod p) {a : R p l}, ρ a = 0 ↔ (p : R p l) ∣ a)
#check (@R09.liftUnit : ∀ {p l : ℕ} (ρ : R p l →+* ZMod p)
    (_sur : Function.Surjective ρ) {a : R p l} (_ha : IsUnit (ρ a)), IsUnit a)
#check (@R09.solveCoordinate : ∀ {I : Type} {p l : ℕ} (ρ : R p l →+* ZMod p)
    (_sur : Function.Surjective ρ) (H K : Polynomial (R p l))
    (t y : I → R p l) (a : ZMod p) (_hy : ∀ i, ρ (y i) = a)
    (_smooth : IsUnit (((derivative H).map ρ).eval a))
    (_eqn : ∀ i, H.eval (y i) = K.eval (t i)), ∃ P : Polynomial (R p l), ∀ i, P.eval (t i) = y i)
#check (@R09.parametrize : ∀ {I : Type} {p l : ℕ} (ρ : R p l →+* ZMod p)
    (_sur : Function.Surjective ρ) (F : Polynomial (R p l))
    (x y : I → R p l) (a b : ZMod p) (_hx : ∀ i, ρ (x i) = a) (_hy : ∀ i, ρ (y i) = b)
    (_curve : ∀ i, y i ^ 2 = F.eval (x i))
    (_smooth : IsUnit (2*b) ∨ IsUnit ((derivative (F.map ρ)).eval a)), ∃ (t : I → R p l) (P Q : Polynomial (R p l)), (∀ i, (p : R p l) ∣ t i) ∧
      (∀ i, P.eval (t i) = x i) ∧ (∀ i, Q.eval (t i) = y i))
#check (@R09.homScale : ∀ {S : Type} [CommRing S] (u a b : S) (j d : ℕ) (_hj : j ≤ d), u^d * (a^j * b^(d-j)) = (u*a)^j * (u*b)^(d-j))
#check (@R09.curveScale : ∀ {S : Type} [CommRing S] (w : Point) (f : Fin 5 → ℤ) (r : Bool)
    (u : S) (_hu : u * den r w = 1) (_h : w.z^2 = quartic f w), (u^2 * w.z)^2 = (dehom S f r).eval (u * num r w))
#check (@R09.chartOfPolys : ∀ {I : Type} {l p : ℕ} (_hl : 2 ≤ l) (W : I → Point)
    (u t : I → R p l) (_hu : ∀ i, IsUnit (u i)) (_ht : ∀ i, (p : R p l) ∣ t i)
    (A B Z : Polynomial (R p l))
    (_ha : ∀ i, A.eval (t i) = u i * (W i).a) (_hb : ∀ i, B.eval (t i) = u i * (W i).b)
    (_hz : ∀ i, Z.eval (t i) = u i ^ 2 * (W i).z), Chart p l W)
#check (@R09.smoothChart : ∀ {I : Type} {l p : ℕ} (_hl : 2 ≤ l) (W : I → Point) (f : Fin 5 → ℤ)
    (r : Bool) (a b : ZMod p) (_h : SmoothClass p W f r a b)
    (_curve : ∀ i, (W i).z ^ 2 = quartic f (W i)), Chart p l W)
#check (@R09.commonEquation : ∀ {I : Type} [Fintype I] (l p : ℕ) (_hl : 2 ≤ l)
    (_hp : p.Prime) (X : I → Point) (_prim : ∀ i, Prim (X i)) (_hc : Chart p l X)
    (A B Z : ℝ) (_ha : 0 ≤ A) (_hb : 0 ≤ B) (_hz : 0 ≤ Z)
    (_box : ∀ i, Box A B Z (X i)) (_small : bound l A B Z < (p : ℝ)^q l), (∀ i, Prim (X i)) ∧ Common l X)
#check (@R09.growth : ∀ {l : ℕ} (_hl : 2 ≤ l), (2*l)^3 ≤ 4^(2*l-1))
#check (@R09.factorialSix : ∀ {l : ℕ} (_hl : 2 ≤ l), (((2*l).factorial : ℝ))^6 ≤ ((4 : ℝ)^4)^q l)
#check (@R09.sixthExponents : ∀ {l : ℕ} (_hl : 2 ≤ l), e l * 6 ≤ 3 * q l ∧ (l-1)*((l-1)*6) ≤ 3*q l)
#check (@R09.sizeStrict : ∀ {l p : ℕ} (_hl : 2 ≤ l) {A B Z : ℝ} (_ha : 1 ≤ A) (_hb : 1 ≤ B)
    (_hz : 0 < Z) (_hlog : Real.log Z ≤ ((l-1 : ℕ) : ℝ))
    (_hp : 4.2 * Real.sqrt (A*B) < p), bound l A B Z < (p : ℝ)^q l)
#check (@R09.squareRootClass : ∀ {I : Type} [Fintype I] (p : ℕ) (_hp : p.Prime)
    (W : I → Point) (_prim : ∀ i, Prim (W i))
    (f : Fin 5 → ℤ) (r : Bool) (a b : ZMod p) (_h : SmoothClass p W f r a b)
    (_curve : ∀ i, (W i).z ^ 2 = quartic f (W i))
    (A B Z : ℝ) (_ha : 1 ≤ A) (_hb : 1 ≤ B) (_hz : 3 ≤ Z)
    (_box : ∀ i, Box A B Z (W i)) (_large : 4.2 * Real.sqrt (A*B) < p), (∀ i, Prim (W i)) ∧ Common (⌈Real.log Z⌉₊ + 1) W)
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let coreMods : List Name := []
  let mods : List Name := [`R09QuarticDet74Freeze, `R09QuarticDet74, `R09QuarticDet74Apply]
  let expected : List (Name × List Name × List Name) := [
    (`R09QuarticDet74Freeze, [`R09.Col, `R09.q, `R09.e, `R09.Point, `R09.Prim, `R09.Box, `R09.mon, `R09.mat, `R09.bound, `R09.R, `R09.Series, `R09.Chart, `R09.Target, `R09.Common, `R09.cardCol, `R09.commonKernel, `R09.minorsToForm, `R09.consume, `R09.idx, `R09.par, `R09.sample, `R09.sampleEntry, `R09.sampleDet, `R09.powers, `R09.sampleSeries, `R09.attainable, `R09.droppedParameter, `R09.badScale, `R09.repeatedDegree, `R09.strictBoundary, `R09.tiny, `R09.shortClass, `R09.legal, `R09.full, `R09.fullLegal], [`R09.cardCol, `R09.commonKernel, `R09.minorsToForm, `R09.consume, `R09.sampleEntry, `R09.sampleDet, `R09.sampleSeries, `R09.attainable, `R09.droppedParameter, `R09.badScale, `R09.repeatedDegree, `R09.strictBoundary, `R09.shortClass, `R09.legal, `R09.fullLegal]),
    (`R09QuarticDet74, [`R09.floorSum, `R09.triangular, `R09.seriesDet, `R09.divides, `R09.major, `R09.block, `R09.majorProd, `R09.prodBound, `R09.entryBound, `R09.arch, `R09.certificate, `R09.slope, `R09.reduceZero, `R09.liftUnit, `R09.solveCoordinate, `R09.parametrize, `R09.quartic, `R09.den, `R09.num, `R09.dehom, `R09.SmoothClass, `R09.homScale, `R09.curveScale, `R09.chartOfPolys, `R09.smoothChart], [`R09.floorSum, `R09.triangular, `R09.seriesDet, `R09.divides, `R09.block, `R09.majorProd, `R09.prodBound, `R09.entryBound, `R09.arch, `R09.certificate, `R09.slope, `R09.reduceZero, `R09.liftUnit, `R09.solveCoordinate, `R09.parametrize, `R09.homScale, `R09.curveScale, `R09.chartOfPolys, `R09.smoothChart]),
    (`R09QuarticDet74Apply, [`R09.commonEquation, `R09.growth, `R09.factorialSix, `R09.sixthExponents, `R09.sizeStrict, `R09.squareRootClass], [`R09.commonEquation, `R09.growth, `R09.factorialSix, `R09.sixthExponents, `R09.sizeStrict, `R09.squareRootClass])]
  unless (env.getModuleIdx? `Mathlib).isSome do throwError "NO_MATHLIB"
  if mods.eraseDups != mods || mods.isEmpty || (expected.map (·.1)) != mods then
    throwError "BAD_MODULE_LIST"
  let imported := env.header.moduleNames.toList.filter fun n => n.toString.startsWith "R09QuarticDet74"
  unless imported.length == mods.length && imported.all (mods.contains ·) do
    throwError "MODULE_SET_MISMATCH"
  let allHeads := expected.flatMap fun x => x.2.1
  unless allHeads.eraseDups == allHeads do throwError "DUPLICATE_HEAD"
  unless (expected.map fun x => x.2.1.length) == ([35,25,6,1] : List Nat).take mods.length do
    throwError "MISSING_EXPECTED_HEAD"
  let mut count := 0
  let mut roots : Array Name := #[]
  for (m, hs, ts) in expected do
    let some idx := env.getModuleIdx? m | throwError "UNRESOLVED_MODULE {m}"
    if hs.isEmpty || ts.isEmpty then throwError "EMPTY_HEADS {m}"
    for n in hs do
      let some ci := env.find? n | throwError "MISSING_HEAD {n}"
      unless env.getModuleIdxFor? n == some idx do throwError "WRONG_OWNER {n}"
      if ts.contains n then
        unless (match ci with | .thmInfo _ => true | _ => false) do throwError "NOT_THEOREM {n}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "EMPTY_MODULE {m}"
    for n in names do
      let some ci := env.find? n | throwError "MISSING_DECL {n}"
      unless env.getModuleIdxFor? n == some idx do throwError "WRONG_DECL_OWNER {n}"
      if ci.isUnsafe || ci.isAxiom then throwError "UNTRUSTED_DECL {n}"
      let axs ← Lean.collectAxioms n
      for ax in axs do
        unless allowed.contains ax do throwError "UNEXPECTED_AXIOM {n} -> {ax}"
      IO.println s!"DECL {m} {n} {axs}"
      roots := roots.push n
      count := count + 1
    IO.println s!"MODULE {m} DECLS={names.size} HEADS={hs.length} THEOREMS={ts.length}"
  let mut seen : Std.HashSet Name := {}
  let mut bases : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "MISSING_DEP {n}"
    let some idx := env.getModuleIdxFor? n | throwError "MISSING_DEP_MODULE {n}"
    bases := bases.insert env.header.moduleNames[idx.toNat]!
    if n == `sorryAx || n == `SkolemPositivity.statement || n == `PolynomialValues.statement ||
        n == `Lean.ofReduceBool || n == `Lean.ofReduceNat || n == `Lean.trustCompiler then
      throwError "FORBIDDEN_DEP {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "UNEXPECTED_AXIOM {n}"
      axioms := axioms.insert n
    if mods.length == 4 then
      IO.println s!"NODE {n} {env.header.moduleNames[idx.toNat]!} {ci.getUsedConstantsAsSet.toList}"
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  for b in bases.toList do IO.println s!"BASE {b}"
  IO.println s!"PASS CORE={coreMods.length}/0 NEW={expected.length}/{mods.length} DECLS={count} HEADS={allHeads.length} CLOSURE={seen.size} BASES={bases.size} ALLOWED_AXIOMS={allowed} ACTUAL={axioms.toList} BAD_AXIOMS=0"
namespace R09
theorem verifiedApplication {I : Type} [Fintype I] (p : ℕ) (hp : p.Prime)
    (W : I → Point) (prim : ∀ i, Prim (W i))
    (f : Fin 5 → ℤ) (r : Bool) (a b : ZMod p) (h : SmoothClass p W f r a b)
    (curve : ∀ i, (W i).z ^ 2 = quartic f (W i))
    (A B Z : ℝ) (ha : 1 ≤ A) (hb : 1 ≤ B) (hz : 3 ≤ Z)
    (box : ∀ i, Box A B Z (W i)) (large : 4.2 * Real.sqrt (A*B) < p) :
    (∀ i, Prim (W i)) ∧ Common (⌈Real.log Z⌉₊ + 1) W :=
  squareRootClass p hp W prim f r a b h curve A B Z ha hb hz box large
end R09
