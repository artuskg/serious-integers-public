import SzpiroConjectureSharp
import SzpiroConjecture
import UniformMordellCountSharp
import UniformMordellCount

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

namespace W4L02
open Function NumberField Module

 theorem tower_eq (h x : ℕ) : SzpiroConjectureSharp.AbcStatement.tower h x =
    SzpiroConjecture.AbcStatement.tower h x := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [SzpiroConjectureSharp.AbcStatement.tower, SzpiroConjecture.AbcStatement.tower, ih]

 theorem integerConstant_eq (n : ℕ) :
    SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant n =
    SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant n := tower_eq _ _

 theorem minimal_eq (W : WeierstrassCurve ℤ) : SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W = SzpiroConjecture.Corollaries.IsGloballyMinimal W := rfl
 theorem sizeRoot_eq (e K : ℝ) (N : ℕ) : SzpiroConjectureSharp.Corollaries.sizeRoot e K N = SzpiroConjecture.Corollaries.sizeRoot e K N := rfl
 theorem minDisc_eq {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) :
    SzpiroConjectureSharp.Corollaries.logMinDisc W = SzpiroConjecture.Corollaries.logMinDisc W := rfl
 theorem tameCond_eq {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) :
    SzpiroConjectureSharp.Corollaries.logTameCond W = SzpiroConjecture.Corollaries.logTameCond W := rfl

 def kodairaToTarget : SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol → SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol
  | .typeI n => .typeI n
  | .typeII => .typeII
  | .typeIII => .typeIII
  | .typeIV => .typeIV
  | .typeIStar n => .typeIStar n
  | .typeIVStar => .typeIVStar
  | .typeIIIStar => .typeIIIStar
  | .typeIIStar => .typeIIStar
 def kodairaToSharp : SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol → SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol
  | .typeI n => .typeI n
  | .typeII => .typeII
  | .typeIII => .typeIII
  | .typeIV => .typeIV
  | .typeIStar n => .typeIStar n
  | .typeIVStar => .typeIVStar
  | .typeIIIStar => .typeIIIStar
  | .typeIIStar => .typeIIStar
 theorem kodaira_roundtrip (k : SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol) : kodairaToTarget (kodairaToSharp k) = k := by cases k <;> rfl
 theorem component_eq (k : SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol) :
    SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.componentCount k = SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.componentCount (kodairaToTarget k) := by cases k <;> rfl
 theorem tate_eq {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (k : SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol) :
    SzpiroConjectureSharp.Corollaries.ConductorCount.IsTateForm W k = SzpiroConjecture.Corollaries.ConductorCount.IsTateForm W (kodairaToTarget k) := by
  cases k with
  | typeIStar n => cases n <;> rfl
  | typeI n => rfl
  | typeII => rfl
  | typeIII => rfl
  | typeIV => rfl
  | typeIVStar => rfl
  | typeIIIStar => rfl
  | typeIIStar => rfl
 theorem ogg_eq {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]) :
    SzpiroConjectureSharp.Corollaries.ConductorCount.oggValues E = SzpiroConjecture.Corollaries.ConductorCount.oggValues E := by
  ext f
  change (∃ W k, SzpiroConjectureSharp.Corollaries.ConductorCount.IsModelOf W E ∧ SzpiroConjectureSharp.Corollaries.ConductorCount.IsTateForm W k ∧ f + SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.componentCount k = W.Δ.valuation + 1) ↔
    (∃ W k, SzpiroConjecture.Corollaries.ConductorCount.IsModelOf W E ∧ SzpiroConjecture.Corollaries.ConductorCount.IsTateForm W k ∧ f + SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.componentCount k = W.Δ.valuation + 1)
  constructor
  · rintro ⟨W,k,hm,ht,hc⟩
    exact ⟨W,kodairaToTarget k,hm,(tate_eq W k) ▸ ht,by rw [← component_eq]; exact hc⟩
  · rintro ⟨W,k,hm,ht,hc⟩
    refine ⟨W,kodairaToSharp k,hm,?_,?_⟩
    · rw [tate_eq, kodaira_roundtrip]; exact ht
    · rw [component_eq, kodaira_roundtrip]; exact hc
 theorem conductorExponent_eq {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]) :
    SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent E = SzpiroConjecture.Corollaries.ConductorCount.conductorExponent E := by
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent SzpiroConjecture.Corollaries.ConductorCount.conductorExponent
  rw [ogg_eq]
 theorem conductor_eq (E : WeierstrassCurve ℚ) : SzpiroConjectureSharp.Corollaries.ConductorCount.conductor E = SzpiroConjecture.Corollaries.ConductorCount.conductor E := by
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductor SzpiroConjecture.Corollaries.ConductorCount.conductor
  congr 1
  funext p
  let hp : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [@conductorExponent_eq p hp]

 theorem two_pow_mono {a b : ℕ} (h : a ≤ b) : (2 : ℕ)^a ≤ 2^b := by
  exact pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) h
 theorem self_le_two_pow (x : ℕ) : x ≤ 2^x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [pow_succ]
    have hp : 0 < (2 : ℕ)^x := pow_pos (by decide) _
    omega
 theorem square_le_two_pow (x : ℕ) (hx : 4 ≤ x) : x*x ≤ 2^x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hx
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4 + (k+1) = (4+k)+1 by omega, pow_succ]
    nlinarith [ih (by omega)]
 theorem factorial_le_fixed_pow (x n : ℕ) (h : n ≤ x) : n.factorial ≤ x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc
      (n+1) * n.factorial ≤ x * x^n := Nat.mul_le_mul h (ih (by omega))
      _ = x^n*x := Nat.mul_comm _ _
 theorem tower_step (h x : ℕ) : SzpiroConjecture.AbcStatement.tower h x ≤ SzpiroConjecture.AbcStatement.tower (h+1) x := by
  rw [SzpiroConjecture.AbcStatement.tower]
  exact self_le_two_pow _
 theorem tower_height_mono (x : ℕ) : Monotone (fun h => SzpiroConjecture.AbcStatement.tower h x) :=
  monotone_nat_of_le_succ (fun h => tower_step h x)

theorem constant_domination_gen (a b x H : ℕ) (hx : 40 ≤ x) (ha : a ≤ x) (hb : b ≤ 2 * x) (hH : 5 ≤ H) :
    7 * 2 ^ 2 ^ (a.factorial ^ 160 * b ^ 2) + 72 ≤
      7 * SzpiroConjecture.AbcStatement.tower H x + 72 := by
  have hfact : a.factorial ≤ 2 ^ (2 ^ x) := calc
    _ ≤ x ^ a := factorial_le_fixed_pow x a ha
    _ ≤ (2 ^ x) ^ a := Nat.pow_le_pow_left (self_le_two_pow x) a
    _ = 2 ^ (x * a) := by rw [pow_mul]
    _ ≤ 2 ^ (2 ^ x) := two_pow_mono (le_trans (Nat.mul_le_mul_left x ha) (square_le_two_pow x (by omega)))
  have hm_le : b ≤ 2 ^ (2 ^ x) := by
    have hxx : 2 * x ≤ x * x := Nat.mul_le_mul_right x (by omega)
    exact hb.trans (hxx.trans ((square_le_two_pow x (by omega)).trans (self_le_two_pow (2 ^ x))))
  have hx8 : x + 8 ≤ 2 ^ x := by
    exact (show x + 8 ≤ 2 * x by omega).trans ((Nat.mul_le_mul_right x (show 2 ≤ x by omega)).trans (square_le_two_pow x (by omega)))
  have h162 : 162 ≤ 2 ^ 8 := by decide
  have hpow162 : (2 ^ x) * 162 ≤ 2 ^ (x + 8) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left (2 ^ x) h162
  have hp : a.factorial ^ 160 * b ^ 2 ≤ 2 ^ (2 ^ (2 ^ x)) := calc
    _ ≤ (2 ^ (2 ^ x)) ^ 160 * (2 ^ (2 ^ x)) ^ 2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hfact 160) (Nat.pow_le_pow_left hm_le 2)
    _ = (2 ^ (2 ^ x)) ^ 162 := by rw [← pow_add]
    _ = 2 ^ ((2 ^ x) * 162) := by rw [pow_mul]
    _ ≤ 2 ^ (2 ^ (x + 8)) := two_pow_mono hpow162
    _ ≤ 2 ^ (2 ^ (2 ^ x)) := two_pow_mono (two_pow_mono hx8)
  have ht : 2 ^ 2 ^ (a.factorial ^ 160 * b ^ 2) ≤ SzpiroConjecture.AbcStatement.tower 5 x := by
    simp only [SzpiroConjecture.AbcStatement.tower]
    exact two_pow_mono (two_pow_mono hp)
  have hh : SzpiroConjecture.AbcStatement.tower 5 x ≤ SzpiroConjecture.AbcStatement.tower H x :=
    tower_height_mono x hH
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 7 (ht.trans hh)) 72

theorem constant_domination (d m : ℕ) :
    7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 ≤
      SzpiroConjecture.Corollaries.szpiroFieldSharpConst SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant d m := by
  unfold SzpiroConjecture.Corollaries.szpiroFieldSharpConst SzpiroConjecture.Corollaries.szpiroIndex SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant
  exact constant_domination_gen (d + 3) (36 * m + 42) (d + (36 * m + 40)) (100 * (d + 1)) (by omega) (by omega) (by omega) (by omega)

 theorem overField_arrow (h : SzpiroConjectureSharp.OverField) : SzpiroConjecture.OverField := by
  unfold SzpiroConjecture.OverField SzpiroConjecture.Corollaries.SzpiroFieldSharpWith
  intro d m F _ _ hd W hD
  have hs := (h _ rfl).1 d m F hd W hD
  rw [← minDisc_eq, ← tameCond_eq]
  exact hs.trans (add_le_add le_rfl (Nat.cast_le.mpr (constant_domination d m)))
 theorem overRationals_arrow (h : SzpiroConjectureSharp.OverRationals) : SzpiroConjecture.OverRationals := by
  intro n W hD hm B hB
  apply (h n W hD (by exact hm) B ?_).1
  rw [sizeRoot_eq, integerConstant_eq, conductor_eq]
  exact hB

 theorem constantComputable_candidate : SzpiroConjecture.ConstantComputable := by
  have hdouble : Primrec (fun w : ℕ => 2 * w) :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have hpowIter : Primrec (fun v : ℕ => (fun w : ℕ => 2 * w)^[v] 1) :=
    Primrec.id.nat_iterate (Primrec.const 1) (hdouble.comp₂ Primrec₂.right)
  have hpowEq (v : ℕ) : (fun w : ℕ => 2 * w)^[v] 1 = 2^v := by
    induction v with
    | zero => rfl
    | succ v ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ]
      exact Nat.mul_comm _ _
  have hpow : Primrec (fun v : ℕ => 2^v) := hpowIter.of_eq hpowEq
  have hs : Primrec (fun p : ℕ × ℕ => 100*(p.1+1)) :=
    Primrec.nat_mul.comp (Primrec.const 100) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
  have hx : Primrec (fun p : ℕ × ℕ => p.1+(36*p.2+40)) :=
    Primrec.nat_add.comp Primrec.fst (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.snd) (Primrec.const 40))
  have hstep : Primrec₂ (fun (_ : ℕ × ℕ) (v : ℕ) => 2^v) := hpow.comp₂ Primrec₂.right
  have hr := Primrec.nat_iterate hs hx hstep
  have ht : ∀ n x : ℕ, (fun v : ℕ => 2^v)^[n] x = SzpiroConjecture.AbcStatement.tower n x := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', SzpiroConjecture.AbcStatement.tower, ih]
  have hfinal := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7) hr) (Primrec.const 72)
  have hprim : Primrec (Function.uncurry (SzpiroConjecture.Corollaries.szpiroFieldSharpConst SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant)) := by
    apply hfinal.of_eq
    intro p
    simp only [ht, Function.uncurry, SzpiroConjecture.Corollaries.szpiroFieldSharpConst, SzpiroConjecture.Corollaries.szpiroIndex, SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant]
  unfold SzpiroConjecture.ConstantComputable
  exact hprim.to_comp

noncomputable def curveToSharp {F : Type} [Field F] (C : UniformMordellCount.Arithmetic.SmoothCurve F) : UniformMordellCountSharp.Arithmetic.SmoothCurve F :=
  { X := C.X, hom := C.hom, smooth := C.smooth, proper := C.proper, integral := C.integral }
noncomputable def curveToTarget {F : Type} [Field F] (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F) : UniformMordellCount.Arithmetic.SmoothCurve F :=
  { X := C.X, hom := C.hom, smooth := C.smooth, proper := C.proper, integral := C.integral }
 theorem curve_roundtrip_target {F : Type} [Field F] (C : UniformMordellCount.Arithmetic.SmoothCurve F) :
    curveToTarget (curveToSharp C) = C := by cases C; rfl
 theorem curve_roundtrip_sharp {F : Type} [Field F] (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F) :
    curveToSharp (curveToTarget C) = C := by cases C; rfl
 noncomputable def curveEquiv (F : Type) [Field F] : UniformMordellCount.Arithmetic.SmoothCurve F ≃ UniformMordellCountSharp.Arithmetic.SmoothCurve F :=
  ⟨curveToSharp, curveToTarget, curve_roundtrip_target, curve_roundtrip_sharp⟩
 theorem genus_eq {F : Type} [Field F] (C : UniformMordellCount.Arithmetic.SmoothCurve F) :
    (curveToSharp C).genus = C.genus := rfl
 noncomputable def pointEquiv {F : Type} [Field F] (C : UniformMordellCount.Arithmetic.SmoothCurve F) :
    (curveToSharp C).Point ≃ C.Point := Equiv.refl _
 theorem point_card_eq {F : Type} [Field F] (C : UniformMordellCount.Arithmetic.SmoothCurve F) :
    ENat.card (curveToSharp C).Point = ENat.card C.Point := rfl
 theorem iterate_inflationary (G : ℕ → ℕ) (h : ∀ b, b ≤ G b) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (h _)
 theorem jump_dominates (G : ℕ → ℕ) (h : ∀ b, b < G b) (b : ℕ) : G b ≤ UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump G b := by
  unfold UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump
  have hp : 0 < G^[99] b := by
    rw [show (99 : ℕ) = 98+1 by decide, Function.iterate_succ_apply']
    exact lt_of_le_of_lt (Nat.zero_le _) (h _)
  generalize he : G^[99] b = k at hp ⊢
  cases k with
  | zero => omega
  | succ k =>
    rw [Function.iterate_succ_apply]
    exact iterate_inflationary G (fun x => (h x).le) k (G b)
 theorem jump_chain (n : ℕ) (G : ℕ → ℕ) (h : ∀ b, b < G b) (b : ℕ) : G b ≤ UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump^[n] G b := by
  induction n generalizing G with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (jump_dominates G h b).trans (ih (UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump G) (fun x => (h x).trans_le (jump_dominates G h x)))
 theorem degree_domination (b : ℕ) : ack 11 (b+5) ≤ UniformMordellCount.Arithmetic.CurveBounds.degreeBound b := by
  unfold UniformMordellCount.Arithmetic.CurveBounds.degreeBound
  exact (ack_mono_left (b+5) (show 11 ≤ 4*b+21 by omega)).trans
    (jump_chain 16 (fun x => ack (4*x+21) (x+5)) (fun x => by
      exact (show x ≤ x+5 by omega).trans_lt (lt_ack_right _ _)) b)

end W4L02

 theorem szpiroSharp_implies_szpiro : SzpiroConjectureSharp.Statement → SzpiroConjecture.Statement := by
  intro h
  exact ⟨W4L02.overField_arrow h.1, W4L02.constantComputable_candidate, W4L02.overRationals_arrow h.2⟩

 theorem uniformMordellSharp_implies_uniformMordell : UniformMordellCountSharp.Statement → UniformMordellCount.Statement := by
  intro h F _ _ C hg
  have hc : UniformMordellCountSharp.Count := h.1
  have hs := hc F (W4L02.curveToSharp C) (by rw [W4L02.genus_eq]; exact hg)
  rw [W4L02.point_card_eq, W4L02.genus_eq] at hs
  exact hs.trans (by
    exact_mod_cast W4L02.degree_domination (C.genus + Module.finrank ℚ F))

#print axioms W4L02.tower_eq
#print axioms W4L02.integerConstant_eq
#print axioms W4L02.minimal_eq
#print axioms W4L02.sizeRoot_eq
#print axioms W4L02.minDisc_eq
#print axioms W4L02.tameCond_eq
#print axioms W4L02.kodaira_roundtrip
#print axioms W4L02.component_eq
#print axioms W4L02.tate_eq
#print axioms W4L02.ogg_eq
#print axioms W4L02.conductorExponent_eq
#print axioms W4L02.conductor_eq
#print axioms W4L02.two_pow_mono
#print axioms W4L02.self_le_two_pow
#print axioms W4L02.square_le_two_pow
#print axioms W4L02.factorial_le_fixed_pow
#print axioms W4L02.tower_step
#print axioms W4L02.tower_height_mono
#print axioms W4L02.constant_domination
#print axioms W4L02.overField_arrow
#print axioms W4L02.overRationals_arrow
#print axioms W4L02.constantComputable_candidate
#print axioms W4L02.curve_roundtrip_target
#print axioms W4L02.curve_roundtrip_sharp
#print axioms W4L02.genus_eq
#print axioms W4L02.point_card_eq
#print axioms W4L02.iterate_inflationary
#print axioms W4L02.jump_dominates
#print axioms W4L02.jump_chain
#print axioms W4L02.degree_domination
#print axioms szpiroSharp_implies_szpiro
#print axioms uniformMordellSharp_implies_uniformMordell
