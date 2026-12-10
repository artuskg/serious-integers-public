import Mathlib
import DedekindConjecture
import ExtendedRiemannHypothesis

/-
W11-02 live verification, 2026-12-11 (Asia/Bangkok).
Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52);
Mathlib v4.34.1 (d13f23b723b8a846827a245b89c10fc7d3f11612).
Archive SHA-256:
fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8.
All 41 Lean members verified byte-for-byte; both original imported archive
modules compiled unchanged. Their existing admitted assertions are unused.
lean -j 2 -o W11_02_Zeta_Box_Reduction.olean W11_02_Zeta_Box_Reduction.lean
  exited 0: zero warnings and zero errors in this module.
leanchecker -v W11_02_Zeta_Box_Reduction
  exited 0, reporting "replaying W11_02_Zeta_Box_Reduction".
All 35 declarations below have axiom sets contained in
{propext, Classical.choice, Quot.sound}; every theorem is audited below.
Both locked results, eventual cofinality, both unbounded-subset variants,
and the two symbolic controls are complete. No remaining obligations.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace W11Zeta
open NumberField Filter
open scoped Topology

def Regularizes (F : Type) [Field F] [NumberField F] (z : ℂ → ℂ) : Prop :=
  Differentiable ℂ z ∧ ∀ s : ℂ, 1 < s.re → z s = (s - 1) * dedekindZeta F s

def Critical (z : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → z s = 0 → s.re = 1 / 2

theorem unique_from_right {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : ∀ s : ℂ, 1 < s.re → f s = g s) : f = g := by
  apply AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) (z₀ := (2 : ℂ))
  filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with s hs
  exact h s hs

theorem extend_up (q : DedekindConjecture.Quotient)
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    {z : ℂ → ℂ} (hz : Regularizes F z) :
    ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ Regularizes L (fun s => u s * z s) := by
  obtain ⟨u, hu, hEuler⟩ := q F L
  refine ⟨u, hu, hu.mul hz.1, ?_⟩
  intro s hs
  change u s * z s = _
  rw [hz.2 s hs, ← hEuler s hs]
  ring

theorem critical_descends (q : DedekindConjecture.Quotient)
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    {z w : ℂ → ℂ} (hz : Regularizes F z) (hw : Regularizes L w) (hcrit : Critical w) :
    Critical z := by
  obtain ⟨u, _, hprod⟩ := extend_up q F L hz
  have he := unique_from_right hprod.1 hw.1 (fun s hs => (hprod.2 s hs).trans (hw.2 s hs).symm)
  intro s hs hzero
  apply hcrit s hs
  rw [← he]
  simp [hzero]

theorem regularization_of_erh (h : ExtendedRiemannHypothesis.Statement)
    (F : Type) [Field F] [NumberField F] : ∃ z, Regularizes F z ∧ Critical z := by
  obtain ⟨z, hd, he, hc⟩ := h F
  exact ⟨z, ⟨hd, he⟩, hc⟩

open Polynomial in
noncomputable def boxPoly (m : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.range (m+1), ∏ a : Fin j → Fin (2*m+1) × Fin (m+1),
    (X^j + ∑ i : Fin j, C ((((a i).1.val : ℚ) - m) / ((a i).2.val + 1)) * X^i.val)

instance boxNumberField (m : ℕ) : NumberField (boxPoly m).SplittingField := {}

def BoxTest : Prop :=
  (∃ z, Regularizes ℚ z) ∧ ∀ m : ℕ,
    ∃ z, Regularizes (boxPoly m).SplittingField z ∧ Critical z

theorem box_forward (h : ExtendedRiemannHypothesis.Statement) : BoxTest := by
  obtain ⟨z, hz, _⟩ := regularization_of_erh h ℚ
  exact ⟨⟨z, hz⟩, fun m => regularization_of_erh h (boxPoly m).SplittingField⟩

theorem galois_reduction (q : DedekindConjecture.Quotient) :
    ExtendedRiemannHypothesis.Statement ↔
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
        ∃ z, Regularizes L z ∧ Critical z := by
  constructor
  · intro h L _ _ _
    exact regularization_of_erh h L
  · intro h F _ _
    obtain ⟨z, hz, _⟩ := h ℚ
    obtain ⟨u, _, hu⟩ := extend_up q ℚ F hz
    let L := IntermediateField.normalClosure ℚ F (AlgebraicClosure F)
    let : NumberField L := {}
    let : IsAlgClosure ℚ (AlgebraicClosure F) :=
      ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ F (AlgebraicClosure F)⟩
    let : IsGalois ℚ L := IsGalois.normalClosure ℚ F (AlgebraicClosure F)
    obtain ⟨w, hw, hcrit⟩ := h L
    exact ⟨_, hu.1, hu.2, critical_descends q F L hu hw hcrit⟩

theorem box_reduction_of_cover (q : DedekindConjecture.Quotient)
    (cover : ∀ (F : Type) [Field F] [NumberField F], ∃ m : ℕ,
      Nonempty (F →ₐ[ℚ] (boxPoly m).SplittingField)) :
    ExtendedRiemannHypothesis.Statement ↔ BoxTest := by
  refine ⟨box_forward, ?_⟩
  rintro ⟨⟨z, hz⟩, hbox⟩ F _ _
  obtain ⟨m, ⟨i⟩⟩ := cover F
  let : Algebra F (boxPoly m).SplittingField := i.toRingHom.toAlgebra
  obtain ⟨_, _, hv⟩ := extend_up q ℚ F hz
  obtain ⟨w, hw, hc⟩ := hbox m
  exact ⟨_, hv.1, hv.2, critical_descends q F (boxPoly m).SplittingField hv hw hc⟩

open Polynomial

theorem cover_of_divisors
    (divs : ∀ p : Polynomial ℚ, p.Monic → 0 < p.natDegree →
      ∃ m : ℕ, boxPoly m ≠ 0 ∧ p ∣ boxPoly m) (F : Type) [Field F] [NumberField F] :
    ∃ m : ℕ, Nonempty (F →ₐ[ℚ] (boxPoly m).SplittingField) := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ F
  let p := minpoly ℚ b.gen
  have hp : 0 < p.natDegree := minpoly.natDegree_pos b.isIntegral_gen
  obtain ⟨m, hm, hd⟩ := divs p (minpoly.monic b.isIntegral_gen) hp
  let L := (boxPoly m).SplittingField
  let i := algebraMap ℚ L
  have hsplit : (p.map i).Splits :=
    (Polynomial.SplittingField.splits (boxPoly m)).of_dvd
      ((Polynomial.map_ne_zero_iff i.injective).mpr hm) (Polynomial.map_dvd i hd)
  have hdeg : (p.map i).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact ne_of_gt ((Polynomial.natDegree_pos_iff_degree_pos).mp hp)
  obtain ⟨y, hy⟩ := hsplit.exists_eval_eq_zero hdeg
  exact ⟨m, ⟨b.lift y (by simpa [Polynomial.aeval_def, Polynomial.eval_map, i, p] using hy)⟩⟩

def CriticalBoxes : Prop :=
  ∀ m : ℕ, ∃ z, Regularizes (boxPoly m).SplittingField z ∧ Critical z

theorem box_zero : boxPoly 0 = 1 := by
  classical
  simp [boxPoly]

theorem anchor_of_first_box (q : DedekindConjecture.Quotient)
    (h : CriticalBoxes) : BoxTest := by
  obtain ⟨z, hz, _⟩ := h 0
  have hs : ((boxPoly 0).map (algebraMap ℚ ℚ)).Splits := by simp [box_zero]
  let i : (boxPoly 0).SplittingField →ₐ[ℚ] ℚ := Polynomial.SplittingField.lift (boxPoly 0) hs
  let : Algebra (boxPoly 0).SplittingField ℚ := i.toRingHom.toAlgebra
  obtain ⟨_, _, hr⟩ := extend_up q (boxPoly 0).SplittingField ℚ hz
  exact ⟨⟨_, hr⟩, h⟩

end W11Zeta

namespace W11Zeta
open Polynomial

theorem monic_factor (j : ℕ) (c : Fin j → ℚ) :
    (X ^ j + ∑ i : Fin j, C (c i) * X ^ i.val).Monic :=
  monic_X_pow_add (degree_sum_fin_lt c)

theorem boxPoly_monic (m : ℕ) : (boxPoly m).Monic := by
  classical
  apply monic_prod_of_monic
  intro j _
  apply monic_prod_of_monic
  intro a _
  exact monic_factor j _

theorem boxPoly_ne_zero (m : ℕ) : boxPoly m ≠ 0 := (boxPoly_monic m).ne_zero

theorem factor_dvd_boxPoly (m j : ℕ) (hj : j ≤ m)
    (a : Fin j → Fin (2*m+1) × Fin (m+1)) :
    (X^j + ∑ i : Fin j, C ((((a i).1.val : ℚ) - m) / ((a i).2.val + 1)) * X^i.val)
      ∣ boxPoly m := by
  classical
  refine dvd_trans (Finset.dvd_prod_of_mem
    (fun b : Fin j → Fin (2*m+1) × Fin (m+1) =>
      X^j + ∑ i : Fin j, C ((((b i).1.val : ℚ) - m) / ((b i).2.val + 1)) * X^i.val)
    (Finset.mem_univ a)) ?_
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem rational_code (r : ℚ) (m : ℕ)
    (hn : r.num.natAbs ≤ m) (hd : r.den ≤ m) :
    ∃ a : Fin (2*m+1) × Fin (m+1),
      (((a.1.val : ℚ) - m) / (a.2.val + 1)) = r := by
  have hneg : -(m : ℤ) ≤ r.num := by
    have h := Int.le_natAbs (a := -r.num)
    simp only [Int.natAbs_neg] at h
    omega
  have hpos : r.num ≤ (m : ℤ) := by
    have := Int.le_natAbs (a := r.num)
    omega
  have hn0 : 0 ≤ r.num + (m : ℤ) := by omega
  have hn2 : (r.num + (m : ℤ)).toNat < 2*m+1 := by omega
  have hd0 := r.den_pos
  have hd1 : r.den - 1 < m+1 := by omega
  refine ⟨(⟨(r.num + (m : ℤ)).toNat, hn2⟩, ⟨r.den - 1, hd1⟩), ?_⟩
  change (((r.num + (m : ℤ)).toNat : ℚ) - m) / ((r.den - 1 : ℕ) + 1 : ℚ) = r
  have hnum : (((r.num + (m : ℤ)).toNat : ℕ) : ℚ) = (r.num : ℚ) + m := by
    exact_mod_cast Int.natCast_toNat_eq_self.mpr hn0
  have hden : ((r.den - 1 : ℕ) : ℚ) + 1 = (r.den : ℚ) := by
    exact_mod_cast Nat.sub_add_cancel hd0
  rw [hnum, hden, add_sub_cancel_right, Rat.num_div_den]

theorem polynomial_code (p : Polynomial ℚ) (hp : p.Monic) (m : ℕ)
    (hn : ∀ i : Fin p.natDegree, (p.coeff i.val).num.natAbs ≤ m)
    (hd : ∀ i : Fin p.natDegree, (p.coeff i.val).den ≤ m) :
    ∃ a : Fin p.natDegree → Fin (2*m+1) × Fin (m+1),
      X ^ p.natDegree + ∑ i : Fin p.natDegree,
        C ((((a i).1.val : ℚ) - m) / ((a i).2.val + 1)) * X ^ i.val = p := by
  classical
  choose a ha using fun i : Fin p.natDegree =>
    rational_code (p.coeff i.val) m (hn i) (hd i)
  refine ⟨a, ?_⟩
  simp_rw [ha]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => C (p.coeff i) * X ^ i), ← hp.as_sum]

def boxBound (p : Polynomial ℚ) : ℕ :=
  max p.natDegree (Finset.univ.sup fun i : Fin p.natDegree =>
    max (p.coeff i.val).num.natAbs (p.coeff i.val).den)

theorem polynomial_dvd_boxPoly_of_bounds (p : Polynomial ℚ) (hp : p.Monic) (m : ℕ)
    (hj : p.natDegree ≤ m)
    (hn : ∀ i : Fin p.natDegree, (p.coeff i.val).num.natAbs ≤ m)
    (hd : ∀ i : Fin p.natDegree, (p.coeff i.val).den ≤ m) :
    p ∣ boxPoly m := by
  obtain ⟨a, ha⟩ := polynomial_code p hp m hn hd
  simpa only [ha] using factor_dvd_boxPoly m p.natDegree hj a

theorem polynomial_dvd_boxPoly (p : Polynomial ℚ) (hp : p.Monic) (m : ℕ)
    (hm : boxBound p ≤ m) : p ∣ boxPoly m := by
  have hj : p.natDegree ≤ m := (le_max_left _ _).trans hm
  have hc (i : Fin p.natDegree) :
      max (p.coeff i.val).num.natAbs (p.coeff i.val).den ≤ m := by
    exact (Finset.le_sup (f := fun k : Fin p.natDegree =>
      max (p.coeff k.val).num.natAbs (p.coeff k.val).den) (Finset.mem_univ i)).trans
        ((le_max_right _ _).trans hm)
  exact polynomial_dvd_boxPoly_of_bounds p hp m hj
    (fun i => (le_max_left _ _).trans (hc i))
    (fun i => (le_max_right _ _).trans (hc i))

theorem box_divisors_eventually (p : Polynomial ℚ) (hp : p.Monic) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → boxPoly m ≠ 0 ∧ p ∣ boxPoly m := by
  exact ⟨boxBound p, fun m hm => ⟨boxPoly_ne_zero m, polynomial_dvd_boxPoly p hp m hm⟩⟩

theorem box_divisors (p : Polynomial ℚ) (hp : p.Monic) (_hpos : 0 < p.natDegree) :
    ∃ m : ℕ, boxPoly m ≠ 0 ∧ p ∣ boxPoly m := by
  obtain ⟨N, hN⟩ := box_divisors_eventually p hp
  exact ⟨N, hN N le_rfl⟩

theorem box_cover (F : Type) [Field F] [NumberField F] :
    ∃ m : ℕ, Nonempty (F →ₐ[ℚ] (boxPoly m).SplittingField) :=
  cover_of_divisors box_divisors F

theorem box_reduction (q : DedekindConjecture.Quotient) :
    ExtendedRiemannHypothesis.Statement ↔ CriticalBoxes := by
  constructor
  · intro h
    exact ((box_reduction_of_cover q box_cover).1 h).2
  · intro h
    exact (box_reduction_of_cover q box_cover).2 (anchor_of_first_box q h)

theorem archive_box_reduction (h : DedekindConjecture.Statement) :
    ExtendedRiemannHypothesis.Statement ↔ CriticalBoxes :=
  box_reduction h.1

end W11Zeta

namespace W11Zeta
open NumberField Polynomial

theorem eventual_box_cover (F : Type) [Field F] [NumberField F] :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      Nonempty (F →ₐ[ℚ] (boxPoly m).SplittingField) := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ F
  let p := minpoly ℚ b.gen
  have hp : 0 < p.natDegree := minpoly.natDegree_pos b.isIntegral_gen
  obtain ⟨N, hN⟩ := box_divisors_eventually p (minpoly.monic b.isIntegral_gen)
  refine ⟨N, ?_⟩
  intro m hm
  obtain ⟨hm0, hd⟩ := hN m hm
  let L := (boxPoly m).SplittingField
  let i := algebraMap ℚ L
  have hsplit : (p.map i).Splits :=
    (Polynomial.SplittingField.splits (boxPoly m)).of_dvd
      ((Polynomial.map_ne_zero_iff i.injective).mpr hm0) (Polynomial.map_dvd i hd)
  have hdeg : (p.map i).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact ne_of_gt ((Polynomial.natDegree_pos_iff_degree_pos).mp hp)
  obtain ⟨y, hy⟩ := hsplit.exists_eval_eq_zero hdeg
  exact ⟨b.lift y (by simpa [Polynomial.aeval_def, Polynomial.eval_map, i, p] using hy)⟩

theorem unbounded_box_reduction (q : DedekindConjecture.Quotient)
    (S : Set ℕ) (hS : ∀ N : ℕ, ∃ m ∈ S, N ≤ m) :
    ExtendedRiemannHypothesis.Statement ↔
      (∃ z, Regularizes ℚ z) ∧
        ∀ m ∈ S, ∃ z, Regularizes (boxPoly m).SplittingField z ∧ Critical z := by
  constructor
  · intro h
    exact ⟨(box_forward h).1, fun m _ => regularization_of_erh h (boxPoly m).SplittingField⟩
  · rintro ⟨⟨z, hz⟩, hbox⟩ F _ _
    obtain ⟨N, hN⟩ := eventual_box_cover F
    obtain ⟨m, hmS, hm⟩ := hS N
    obtain ⟨i⟩ := hN m hm
    let : Algebra F (boxPoly m).SplittingField := i.toRingHom.toAlgebra
    obtain ⟨_, _, hv⟩ := extend_up q ℚ F hz
    obtain ⟨w, hw, hc⟩ := hbox m hmS
    exact ⟨_, hv.1, hv.2, critical_descends q F (boxPoly m).SplittingField hv hw hc⟩

theorem unbounded_zero_box_reduction (q : DedekindConjecture.Quotient)
    (S : Set ℕ) (hS : ∀ N : ℕ, ∃ m ∈ S, N ≤ m) :
    ExtendedRiemannHypothesis.Statement ↔
      ∀ m : ℕ, m = 0 ∨ m ∈ S →
        ∃ z, Regularizes (boxPoly m).SplittingField z ∧ Critical z := by
  constructor
  · intro h m _
    exact regularization_of_erh h (boxPoly m).SplittingField
  · intro h
    obtain ⟨z, hz, _⟩ := h 0 (Or.inl rfl)
    have hs : ((boxPoly 0).map (algebraMap ℚ ℚ)).Splits := by simp [box_zero]
    let i : (boxPoly 0).SplittingField →ₐ[ℚ] ℚ :=
      Polynomial.SplittingField.lift (boxPoly 0) hs
    let : Algebra (boxPoly 0).SplittingField ℚ := i.toRingHom.toAlgebra
    obtain ⟨_, _, hr⟩ := extend_up q (boxPoly 0).SplittingField ℚ hz
    exact (unbounded_box_reduction q S hS).2
      ⟨⟨_, hr⟩, fun m hm => h m (Or.inr hm)⟩

end W11Zeta


namespace W11Zeta
open Polynomial

theorem quadratic_control : (X ^ 2 - C (2 : ℚ)) ∣ boxPoly 2 := by
  have h := factor_dvd_boxPoly 2 2 (by omega)
    (![(0, 0), (2, 0)] : Fin 2 → Fin 5 × Fin 3)
  convert h using 1
  norm_num [Fin.sum_univ_succ]
  ring

theorem cubic_control :
    (X ^ 3 - C (3 / 2 : ℚ) * X + C (1 / 5 : ℚ)) ∣ boxPoly 5 := by
  have h := factor_dvd_boxPoly 5 3 (by omega)
    (![(6, 4), (2, 1), (5, 0)] : Fin 3 → Fin 11 × Fin 6)
  convert h using 1
  norm_num [Fin.sum_univ_succ]
  ring

end W11Zeta


#print axioms W11Zeta.Regularizes
#print axioms W11Zeta.Critical
#print axioms W11Zeta.unique_from_right
#print axioms W11Zeta.extend_up
#print axioms W11Zeta.critical_descends
#print axioms W11Zeta.regularization_of_erh
#print axioms W11Zeta.boxPoly
#print axioms W11Zeta.boxNumberField
#print axioms W11Zeta.BoxTest
#print axioms W11Zeta.box_forward
#print axioms W11Zeta.galois_reduction
#print axioms W11Zeta.box_reduction_of_cover
#print axioms W11Zeta.cover_of_divisors
#print axioms W11Zeta.CriticalBoxes
#print axioms W11Zeta.box_zero
#print axioms W11Zeta.anchor_of_first_box
#print axioms W11Zeta.monic_factor
#print axioms W11Zeta.boxPoly_monic
#print axioms W11Zeta.boxPoly_ne_zero
#print axioms W11Zeta.factor_dvd_boxPoly
#print axioms W11Zeta.rational_code
#print axioms W11Zeta.polynomial_code
#print axioms W11Zeta.boxBound
#print axioms W11Zeta.polynomial_dvd_boxPoly_of_bounds
#print axioms W11Zeta.polynomial_dvd_boxPoly
#print axioms W11Zeta.box_divisors_eventually
#print axioms W11Zeta.box_divisors
#print axioms W11Zeta.box_cover
#print axioms W11Zeta.box_reduction
#print axioms W11Zeta.archive_box_reduction
#print axioms W11Zeta.eventual_box_cover
#print axioms W11Zeta.unbounded_box_reduction
#print axioms W11Zeta.unbounded_zero_box_reduction
#print axioms W11Zeta.quadratic_control
#print axioms W11Zeta.cubic_control
