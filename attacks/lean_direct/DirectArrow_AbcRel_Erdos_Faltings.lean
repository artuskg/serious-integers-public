import AbcInequalityRelative
import AbcInequalityFields
import ErdosSzemeredi
import EffectiveFaltingsCosets
import EffectiveFaltings

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
noncomputable section
open scoped Classical Pointwise
open NumberField Module Finset

namespace DirectBundle

theorem pow_mono_exp (a b c : ℕ) (ha : 1 ≤ a) (h : b ≤ c) : a^b ≤ a^c :=
  pow_le_pow_right₀ ha h

theorem self_le_two_pow (x : ℕ) : x ≤ 2^x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^x := pow_pos (by omega) _
    omega

theorem rat_log_discr : Real.log |(discr ℚ : ℝ)| = 0 := by
  have h := NumberField.rootDiscr_rat
  rw [NumberField.rootDiscr_def, Module.finrank_self] at h
  simp only [Nat.cast_one, inv_one, Real.rpow_one] at h
  rw [← Int.cast_abs, h, Real.log_one]

theorem discr_log_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := by
  apply div_nonneg (Real.log_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

theorem abc_fixed (h : AbcInequalityRelative.Statement) :
    AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree := by
  intro d n F _ _ hd x hx hx1
  have H := h.1 d n ℚ F (by simpa using hd) x hx hx1
  change AbcInequalityRelative.AbcStatement.absoluteLogHeight x ≤ _ at H
  simp only [rat_log_discr, Module.finrank_self, Nat.cast_one, Real.log_one,
    zero_div, add_zero, zero_add, one_pow, mul_one] at H
  rw [hd] at H
  exact H

theorem abc_constants (d n : ℕ) (hd : 1 ≤ d) :
    2 ^ 2 ^ ((d+3).factorial^160 * (n+2)^2) ≤
      2 ^ 2 ^ 2 ^ ((d+3).factorial^(80*(d+1)) * (n+2)^(d+1)) := by
  apply pow_mono_exp 2 _ _ (by omega)
  apply pow_mono_exp 2 _ _ (by omega)
  apply le_trans _ (self_le_two_pow _)
  exact Nat.mul_le_mul (pow_mono_exp _ _ _ (by have := Nat.factorial_pos (d+3); omega) (by omega))
    (pow_mono_exp _ _ _ (by omega) (by omega))

theorem slope_constants (t : ℕ) :
    2^(2^13*(t+2)) ≤ 2^2^(2^16*(t+2)) := by
  apply pow_mono_exp 2 _ _ (by omega)
  apply le_trans _ (self_le_two_pow _)
  exact Nat.mul_le_mul_right _ (by decide : (2:ℕ)^13 ≤ 2^16)

end DirectBundle

open DirectBundle

theorem abcRelative_implies_abcFields :
    AbcInequalityRelative.Statement → AbcInequalityFields.Statement := by
  intro H
  have hf := abc_fixed H
  refine ⟨?_, hf, ?_⟩
  · intro d n F _ _ hd x hx hx1
    have hp : 0 < finrank ℚ F := Module.finrank_pos
    have hc := abc_constants d n (by omega)
    have hcR : ((2 ^ 2 ^ ((d+3).factorial^160 * (n+2)^2) : ℕ) : ℝ) ≤
        ((2 ^ 2 ^ 2 ^ ((d+3).factorial^(80*(d+1)) * (n+2)^(d+1)) : ℕ) : ℝ) := Nat.cast_le.mpr hc
    exact (hf d n F hd x hx hx1).trans (add_le_add le_rfl hcR)
  · intro t F _ _ x hx hx1
    have hh := H.2.2 t F x hx hx1
    have hc : ((2^(2^13*(t+2)) : ℕ) : ℝ) ≤ ((2^2^(2^16*(t+2)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (slope_constants t)
    apply hh.trans
    change _ ≤ _ + ((2^2^(2^16*(t+2)) : ℕ) : ℝ) * _
    rw [mul_add]
    rw [add_assoc]
    exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right hc (discr_log_nonneg F)) le_rfl)

namespace DirectBundle
namespace FC
open CategoryTheory AlgebraicGeometry MonObj
abbrev toC {F : Type} [Field F] (A : EffectiveFaltings.AbelianSetting.AbelianVariety F) :
    EffectiveFaltingsCosets.AbelianSetting.AbelianVariety F :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }
abbrev toF {F : Type} [Field F] (A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety F) :
    EffectiveFaltings.AbelianSetting.AbelianVariety F :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }
theorem roundF {F : Type} [Field F] (A : EffectiveFaltings.AbelianSetting.AbelianVariety F) : toF (toC A) = A := by cases A; rfl
theorem roundC {F : Type} [Field F] (A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety F) : toC (toF A) = A := by cases A; rfl
abbrev chartsC {F : EffectiveFaltings.AbelianSetting.Ground} {A : EffectiveFaltings.AbelianSetting.AbelianVariety F}
    {m : ℕ} (c : A.Charts m) : (toC A).Charts m :=
  ⟨c.domain,c.ratio,c.affine,c.cover,c.ratio_self,c.inf_eq,c.ratio_mul,c.generate⟩
abbrev chartsF {F : EffectiveFaltingsCosets.AbelianSetting.Ground} {A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety F}
    {m : ℕ} (c : A.Charts m) : (toF A).Charts m :=
  ⟨c.domain,c.ratio,c.affine,c.cover,c.ratio_self,c.inf_eq,c.ratio_mul,c.generate⟩

theorem charts_roundF {F : EffectiveFaltings.AbelianSetting.Ground}
    {A : EffectiveFaltings.AbelianSetting.AbelianVariety F} {m : ℕ} (c : A.Charts m) :
    HEq (chartsF (chartsC c)) c := by cases A; cases c; rfl

theorem charts_roundC {F : EffectiveFaltingsCosets.AbelianSetting.Ground}
    {A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety F} {m : ℕ} (c : A.Charts m) :
    HEq (chartsC (chartsF c)) c := by cases A; cases c; rfl

theorem coordinates_transport {F : EffectiveFaltings.AbelianSetting.Ground}
    {A : EffectiveFaltings.AbelianSetting.AbelianVariety F} {m : ℕ} (c : A.Charts m)
    (P : A.Point (algebraMap F EffectiveFaltings.AbelianSetting.Algebraic))
    (y : Fin m → EffectiveFaltings.AbelianSetting.Algebraic) :
    (chartsC c).Coordinates P y ↔ c.Coordinates P y := Iff.rfl

theorem law_transport {F : EffectiveFaltings.AbelianSetting.Ground}
    {A : EffectiveFaltings.AbelianSetting.AbelianVariety F} {r n : ℕ} (c : A.Charts (r+1))
    (X : Set A.X.left)
    (law : Fin n → Fin (r+1) → MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) F) :
    (chartsC c).IsLawOn X law ↔ c.IsLawOn X law := Iff.rfl

theorem homogeneous_transport {F : Type} {I : Type} [Field F] {r : ℕ}
    (σ : I → MvPolynomial (Fin (r+1)) F) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.Homogeneous σ ↔
      EffectiveFaltings.Corollaries.LogCotangent.Homogeneous σ := Iff.rfl

theorem coeffHeight_transport {F τ : Type} [Field F] [NumberField F]
    (p : MvPolynomial τ F) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.coeffHeight p =
      EffectiveFaltings.Corollaries.LogCotangent.coeffHeight p := rfl

theorem off_transport (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ)
    (H : EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a B) :
    EffectiveFaltings.AbelianSetting.OffCosetsWith a B := by
  intro g F _ A r c X m n σ law hs he hl hg hd hdl P z hz hp
  exact H g F (toC A) r (chartsC c) X m n σ law hs he hl hg hd hdl P z hz hp

theorem laws_transport (H : EffectiveFaltingsCosets.AbelianSetting.AdditionLawsExist) :
    EffectiveFaltings.AbelianSetting.AdditionLawsExist := by
  intro F _ A r c X hx
  exact H F (toC A) r (chartsC c) X hx
end FC
end DirectBundle

theorem effectiveFaltingsCosets_implies_effectiveFaltings :
    EffectiveFaltingsCosets.Statement → EffectiveFaltings.Statement := by
  intro H
  let a : ℕ → ℕ := (EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump^[5])
    EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst
  refine ⟨⟨a, H.1.1 5, DirectBundle.FC.off_transport _ _ H.1.2.2.2.1, ?_⟩,
    DirectBundle.FC.laws_transport H.1.2.2.1⟩
  intro b
  exact H.1.2.1 5 b

namespace DirectBundle
namespace ES
open ErdosSzemeredi.Corollaries.SumProduct
open ErdosSzemeredi.AbcStatement (tower)

theorem tower_mono (k : ℕ) : Monotone (tower k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro x y h
    exact pow_mono_exp 2 _ _ (by omega) (ih h)

theorem tower_ge (k x : ℕ) : x ≤ tower k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (self_le_two_pow _)

theorem tower_square (k x : ℕ) :
    (tower (k+2) x)^2 ≤ tower (k+2) (x+1) := by
  induction k with
  | zero =>
    change (2 ^ (2 ^ x : ℕ) : ℕ)^2 ≤ 2 ^ (2 ^ (x+1) : ℕ)
    rw [← pow_mul, pow_succ (2:ℕ) x]
  | succ k ih =>
    change (2 ^ tower (k+2) x : ℕ)^2 ≤ 2 ^ tower (k+2) (x+1)
    rw [← pow_mul]
    apply pow_mono_exp 2 _ _ (by omega)
    apply le_trans _ ih
    have ht : 2 ≤ tower (k+2) x := by
      change 2 ≤ 2 ^ tower (k+1) x
      have hp : 1 ≤ tower (k+1) x := by
        change 1 ≤ 2 ^ tower k x
        exact Nat.one_le_two_pow
      exact pow_mono_exp 2 1 _ (by omega) hp
    have H := Nat.mul_le_mul_left (tower (k+2) x) ht
    simpa only [pow_two, Nat.mul_comm] using H

theorem twice_le_two_pow (x : ℕ) : 2*x ≤ 2^x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [pow_succ]
    cases x with
    | zero => decide
    | succ x => omega

theorem tower_budget_arith (t u h : ℕ) (ht : 2 ≤ t) (hh : 2*h ≤ t)
    (hu : t^2 ≤ u) : 2^h * (2^t)^h ≤ 2^u := by
  have hmul : t*(2*h) ≤ t*t := Nat.mul_le_mul_left t hh
  have hsmall : h ≤ t*h := by
    calc
      h = 1*h := by simp
      _ ≤ t*h := Nat.mul_le_mul_right h (by omega)
  have hbound : h+t*h ≤ t^2 := by nlinarith only [hmul, hsmall]
  rw [← pow_mul, ← pow_add]
  exact pow_mono_exp 2 _ _ (by omega) (hbound.trans hu)

theorem tower_budget (x h : ℕ) (hh : h ≤ x) :
    2^h * (tower 9 x)^h ≤ tower 9 (x+1) := by
  have hs := tower_square 6 x
  change (tower 8 x)^2 ≤ tower 8 (x+1) at hs
  have ht : 2 ≤ tower 8 x := by
    change 2 ≤ 2 ^ tower 7 x
    apply pow_mono_exp 2 1 _ (by omega)
    change 1 ≤ 2 ^ tower 6 x
    exact Nat.one_le_two_pow
  have hx2 : 2*h ≤ tower 8 x :=
    (Nat.mul_le_mul_left 2 hh).trans
      ((twice_le_two_pow x).trans (pow_mono_exp 2 _ _ (by omega) (tower_ge 7 x)))
  exact tower_budget_arith (tower 8 x) (tower 8 (x+1)) h ht hx2 hs

theorem sums_step {F : Type} [Field F] (A : Finset F) (k : ℕ) :
    sums (k+1) A = A + sums k A := by
  classical
  ext z
  simp only [sums, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_add]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f 0,hf 0,∑ i : Fin k, f i.succ,⟨fun i => f i.succ,fun i => hf i.succ,rfl⟩, (Fin.sum_univ_succ f).symm⟩
  · rintro ⟨a,ha,b,⟨f,hf,rfl⟩,rfl⟩
    refine ⟨Fin.cons a f,?_,?_⟩
    · intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [ha,hf]
    · rw [Fin.sum_univ_succ]; simp

theorem prods_step {F : Type} [Field F] (A : Finset F) (k : ℕ) :
    prods (k+1) A = A * prods k A := by
  classical
  ext z
  simp only [prods, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_mul]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f 0,hf 0,∏ i : Fin k, f i.succ,⟨fun i => f i.succ,fun i => hf i.succ,rfl⟩, (Fin.prod_univ_succ f).symm⟩
  · rintro ⟨a,ha,b,⟨f,hf,rfl⟩,rfl⟩
    refine ⟨Fin.cons a f,?_,?_⟩
    · intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [ha,hf]
    · rw [Fin.prod_univ_succ]; simp

theorem sums_one {F : Type} [Field F] (A : Finset F) : sums 1 A = A := by
  classical
  ext z
  simp only [sums, Finset.mem_image, Fintype.mem_piFinset, Fin.sum_univ_one]
  exact ⟨fun ⟨f,hf,hz⟩ => hz ▸ hf 0, fun hz => ⟨fun _ => z,fun _ => hz,rfl⟩⟩

theorem prods_one {F : Type} [Field F] (A : Finset F) : prods 1 A = A := by
  classical
  ext z
  simp only [prods, Finset.mem_image, Fintype.mem_piFinset, Fin.prod_univ_one]
  exact ⟨fun ⟨f,hf,hz⟩ => hz ▸ hf 0, fun hz => ⟨fun _ => z,fun _ => hz,rfl⟩⟩

theorem sums_card {F : Type} [Field F] (A : Finset F) (k : ℕ) :
    (sums k A).card ≤ A.card^k := by
  unfold sums
  exact Finset.card_image_le.trans (by simp [Fintype.card_piFinset])

theorem prods_card {F : Type} [Field F] (A : Finset F) (k : ℕ) :
    (prods k A).card ≤ A.card^k := by
  unfold prods
  exact Finset.card_image_le.trans (by simp [Fintype.card_piFinset])

theorem sums_nonempty {F : Type} [Field F] {A : Finset F} (ha : A.Nonempty) (k : ℕ) : (sums k A).Nonempty := by
  obtain ⟨a,ha⟩ := ha
  refine ⟨∑ _ : Fin k, a, Finset.mem_image.mpr ⟨fun _ => a, ?_, rfl⟩⟩
  exact Fintype.mem_piFinset.mpr (fun _ => ha)

theorem prods_nonempty {F : Type} [Field F] {A : Finset F} (ha : A.Nonempty) (k : ℕ) : (prods k A).Nonempty := by
  obtain ⟨a,ha⟩ := ha
  refine ⟨∏ _ : Fin k, a, Finset.mem_image.mpr ⟨fun _ => a, ?_, rfl⟩⟩
  exact Fintype.mem_piFinset.mpr (fun _ => ha)

theorem prods_nonzero {F : Type} [Field F] {A : Finset F} (ha : (0:F) ∉ A) (k : ℕ) : (0:F) ∉ prods k A := by
  intro hz
  obtain ⟨f,hf,he⟩ := Finset.mem_image.mp hz
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ hi => ha (hi ▸ Fintype.mem_piFinset.mp hf i))) he

theorem sums_mono {F : Type} [Field F] {A B : Finset F} (hab : A ⊆ B) (k : ℕ) : sums k A ⊆ sums k B := by
  intro z hz
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨f,Fintype.mem_piFinset.mpr (fun i => hab (Fintype.mem_piFinset.mp hf i)),rfl⟩

theorem prods_mono {F : Type} [Field F] {A B : Finset F} (hab : A ⊆ B) (k : ℕ) : prods k A ⊆ prods k B := by
  intro z hz
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨f,Fintype.mem_piFinset.mpr (fun i => hab (Fintype.mem_piFinset.mp hf i)),rfl⟩

theorem growth_pigeonhole (f : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q) (l : ℕ)
    (hf : f (l+1) < f 1 * q^l) : ∃ i, 1 ≤ i ∧ i ≤ l ∧ f (i+1) < q * f i := by
  by_contra H
  have hstep : ∀ i, 1 ≤ i → i ≤ l → q * f i ≤ f (i+1) := by
    intro i hi hil
    exact le_of_not_gt (fun hlt => H ⟨i,hi,hil,hlt⟩)
  have aux : ∀ k ≤ l, f 1 * q^k ≤ f (k+1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [pow_succ, ← mul_assoc]
      calc
        f 1 * q^k * q ≤ f (k+1) * q := mul_le_mul_of_nonneg_right (ih (by omega)) hq
        _ ≤ f (k+1+1) := by rw [mul_comm]; exact hstep (k+1) (by omega) (by omega)
  exact (not_lt_of_ge (aux l le_rfl)) hf

end ES
end DirectBundle

open ErdosSzemeredi.Corollaries.SumProduct in
open ErdosSzemeredi.AbcStatement (tower) in
open DirectBundle.ES in
theorem erdosSzemeredi_threeSets_implies_manyTerms :
    ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets →
    ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms := by
  classical
  intro H h d n hh F _ _ hd A hA
  let l : ℕ := h-1
  have hl : 1 ≤ l := by dsimp [l]; omega
  have hlh : l+1 = h := by dsimp [l]; omega
  let p : ℕ := l^2*(n+1)-1
  have hp : p+1 = l^2*(n+1) := by
    dsimp [p]
    have : 0 < l^2*(n+1) := Nat.mul_pos (pow_pos (by omega) _) (by omega)
    omega
  let K : ℕ := 10^9*h^4*(n+1)^2+d
  let T : ℕ := tower 9 (10^9*(p+1)^2+d)
  let C : ℕ := tower 9 (K+1)
  have hTK : T ≤ tower 9 K := by
    change tower 9 (10^9*(p+1)^2+d) ≤ tower 9 K
    apply tower_mono
    change 10^9*(p+1)^2+d ≤ 10^9*h^4*(n+1)^2+d
    rw [hp]
    have hpow : l^4 ≤ h^4 := Nat.pow_le_pow_left (by omega) _
    calc
      10^9*(l^2*(n+1))^2+d = 10^9*l^4*(n+1)^2+d := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)) _
  have hhK : h ≤ K := by
    dsimp [K]
    have h4 : h ≤ h^4 := by
      calc
        h = h^1 := by simp
        _ ≤ h^4 := pow_mono_exp _ _ _ (by omega) (by omega)
    have hn : 1 ≤ (n+1)^2 := Nat.one_le_pow 2 (n+1) (Nat.succ_pos n)
    have hL : h^4 ≤ 10^9*h^4 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (h^4) (by decide : 1 ≤ (10:ℕ)^9)
    have hR : 10^9*h^4 ≤ 10^9*h^4*(n+1)^2 := by
      simpa only [mul_one] using Nat.mul_le_mul_left (10^9*h^4) hn
    exact h4.trans (hL.trans (hR.trans (Nat.le_add_right _ _)))
  have hb := tower_budget K h hhK
  have hTC : T^h ≤ C := by
    apply le_trans (Nat.pow_le_pow_left hTK h)
    have hpow : 1 ≤ (2:ℕ)^h := Nat.one_le_two_pow
    have hmul : (tower 9 K)^h ≤ 2^h*(tower 9 K)^h := by
      simpa only [one_mul] using Nat.mul_le_mul_right ((tower 9 K)^h) hpow
    exact hmul.trans hb
  have h2C : 2^h ≤ C := by
    have ht : 1 ≤ (tower 9 K)^h := by
      exact pow_mono_exp (tower 9 K) 0 h ((by omega : 1 ≤ K).trans (tower_ge 9 K)) (by omega)
    have hmul : 2^h ≤ 2^h*(tower 9 K)^h := by
      simpa only [mul_one] using Nat.mul_le_mul_left (2^h) ht
    exact hmul.trans hb
  let B := A.erase 0
  let m := B.card
  have hAB : B ⊆ A := Finset.erase_subset _ _
  have hAm : A.card ≤ m+1 := by
    by_cases hz : (0:F) ∈ A
    · dsimp [m,B]; rw [Finset.card_erase_of_mem hz]; omega
    · have he : A.erase 0 = A := by
        first | exact Finset.erase_eq_of_notMem hz | exact Finset.erase_eq_of_not_mem hz
      dsimp [m,B]
      rw [he]
      omega
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr hA
  let e : ℝ := (h:ℝ)-1/((n:ℝ)+1)
  have he0 : 0 ≤ e := by
    dsimp [e]
    have hn : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hi : (1:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 hn
    have hhR : (2:ℝ) ≤ h := Nat.cast_le.mpr hh
    linarith
  have heh : e ≤ (h:ℝ) := by dsimp [e]; exact sub_le_self _ (by positivity)
  have hmax : (1:ℝ) ≤ max ((sums h A).card:ℝ) ((prods h A).card:ℝ) :=
    (by exact_mod_cast (Finset.card_pos.mpr (sums_nonempty hA h)) : (1:ℝ) ≤ _).trans (le_max_left _ _)
  change (A.card:ℝ)^e ≤ (C:ℝ)*max ((sums h A).card:ℝ) ((prods h A).card:ℝ)
  by_cases hmT : m < T
  · have hAT : A.card ≤ T := by omega
    calc
      (A.card:ℝ)^e ≤ (A.card:ℝ)^(h:ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hApos) heh
      _ = (A.card:ℝ)^h := Real.rpow_natCast _ _
      _ ≤ (T:ℝ)^h := pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hAT) _
      _ ≤ (C:ℝ) := by
        rw [← Nat.cast_pow]
        exact Nat.cast_le.mpr hTC
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg C)
  · have hmT' : T ≤ m := by omega
    have hm : 1 ≤ m := by
      apply le_trans _ hmT'
      exact (Nat.le_add_right _ _ |>.trans' (Nat.mul_pos (by decide : 0 < 10^9) (Nat.pow_pos (Nat.succ_pos p)))).trans (tower_ge 9 _)
    have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hmP : (0:ℝ) < m := by linarith
    have hB : B.Nonempty := Finset.card_pos.mp hm
    let N : ℕ := m^l
    have hmN : m ≤ N := by
      change m ≤ m^l
      simpa using pow_mono_exp m 1 l hm hl
    let q : ℝ := (m:ℝ)*(N:ℝ)^(-(1/((p:ℝ)+1)))
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hqeq : q = (m:ℝ)^(1-1/((l:ℝ)*((n:ℝ)+1))) := by
      have hpR : (p:ℝ)+1 = (l:ℝ)^2*((n:ℝ)+1) := by exact_mod_cast hp
      have hlR : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
      dsimp [q,N]
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (m:ℝ))]
      conv_lhs =>
        lhs
        rw [← Real.rpow_one (m:ℝ)]
      rw [← Real.rpow_add hmP, hpR]
      congr 1
      field_simp [ne_of_gt hlR, show (n:ℝ)+1 ≠ 0 by positivity]
      <;> ring
    have hqe : (m:ℝ)*q^l = (m:ℝ)^e := by
      have hlR : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
      have hlhR : (l:ℝ)+1 = h := by exact_mod_cast hlh
      rw [hqeq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (m:ℝ))]
      conv_lhs =>
        lhs
        rw [← Real.rpow_one (m:ℝ)]
      rw [← Real.rpow_add hmP]
      congr 1
      dsimp [e]
      rw [← hlhR]
      field_simp [ne_of_gt hlR, show (n:ℝ)+1 ≠ 0 by positivity]
      <;> ring
    have hgrowth : (m:ℝ)^e ≤ max ((sums h B).card:ℝ) ((prods h B).card:ℝ) := by
      by_contra Hbad
      have Hbad' : max ((sums h B).card:ℝ) ((prods h B).card:ℝ) < (m:ℝ)^e := lt_of_not_ge Hbad
      have hs : ((sums (l+1) B).card:ℝ) < ((sums 1 B).card:ℝ)*q^l := by
        rw [hlh, sums_one, show B.card = m from rfl, hqe]
        exact (le_max_left _ _).trans_lt Hbad'
      have ht : ((prods (l+1) B).card:ℝ) < ((prods 1 B).card:ℝ)*q^l := by
        rw [hlh, prods_one, show B.card = m from rfl, hqe]
        exact (le_max_right _ _).trans_lt Hbad'
      obtain ⟨i,hi,hil,his⟩ := growth_pigeonhole (fun k => ((sums k B).card:ℝ)) q hq l hs
      obtain ⟨j,hj,hjl,hjt⟩ := growth_pigeonhole (fun k => ((prods k B).card:ℝ)) q hq l ht
      have hzero : (0:F) ∉ B := Finset.notMem_erase _ _
      have hsi : (sums i B).card ≤ N := (sums_card B i).trans (pow_mono_exp m i l hm hil)
      have hpj : (prods j B).card ≤ N := (prods_card B j).trans (pow_mono_exp m j l hm hjl)
      have H3 := H d p F hd B (sums i B) (prods j B) N hB
        (sums_nonempty hB i) (prods_nonempty hB j) hzero (prods_nonzero hzero j)
        hmN hsi hpj (hmT'.trans hmN)
      change ((sums (i+1) B).card:ℝ) < q*((sums i B).card:ℝ) at his
      change ((prods (j+1) B).card:ℝ) < q*((prods j B).card:ℝ) at hjt
      rw [sums_step] at his
      rw [prods_step] at hjt
      rcases H3 with Hs | Ht
      · dsimp [q] at his
        change ((m:ℝ)*((sums i B).card:ℝ))*(N:ℝ)^(-(1/((p:ℝ)+1))) < _ at Hs
        rw [mul_right_comm] at Hs
        exact (not_lt_of_ge Hs.le) his
      · dsimp [q] at hjt
        change ((m:ℝ)*((prods j B).card:ℝ))*(N:ℝ)^(-(1/((p:ℝ)+1))) < _ at Ht
        rw [mul_right_comm] at Ht
        exact (not_lt_of_ge Ht.le) hjt
    have hAm2 : (A.card:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (show A.card ≤ 2*m by omega)
    have hmono : max ((sums h B).card:ℝ) ((prods h B).card:ℝ) ≤
        max ((sums h A).card:ℝ) ((prods h A).card:ℝ) :=
      max_le_max (Nat.cast_le.mpr (Finset.card_le_card (sums_mono hAB h)))
        (Nat.cast_le.mpr (Finset.card_le_card (prods_mono hAB h)))
    have h2e : (2:ℝ)^e ≤ (C:ℝ) := by
      calc
        (2:ℝ)^e ≤ (2:ℝ)^(h:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) heh
        _ = (2:ℝ)^h := Real.rpow_natCast _ _
        _ ≤ (C:ℝ) := by
          calc
            (2:ℝ)^h = ((2^h : ℕ):ℝ) := by simp
            _ ≤ (C:ℝ) := Nat.cast_le.mpr h2C
    calc
      (A.card:ℝ)^e ≤ (2*(m:ℝ))^e := Real.rpow_le_rpow (by positivity) hAm2 he0
      _ = (2:ℝ)^e*(m:ℝ)^e := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ (C:ℝ)*max ((sums h A).card:ℝ) ((prods h A).card:ℝ) :=
        mul_le_mul h2e (hgrowth.trans hmono) (Real.rpow_nonneg (Nat.cast_nonneg m) _) (Nat.cast_nonneg C)

#print axioms abcRelative_implies_abcFields
#print axioms erdosSzemeredi_threeSets_implies_manyTerms
#print axioms effectiveFaltingsCosets_implies_effectiveFaltings
