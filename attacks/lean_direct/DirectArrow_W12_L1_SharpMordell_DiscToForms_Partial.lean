/-
PARTIAL RESULT: the three locked theorem exports are not proved or declared.
Lean 4.34.1: 5045d0056413266e57c625dcd7c365b10e377c52.
Mathlib v4.34.1: d13f23b723b8a846827a245b89c10fc7d3f11612.
Archive: 346624 bytes, 41 Lean members, SHA-256
fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8.
SharpMordellConjecture was compiled unchanged, SHA-256
2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283;
its existing lowercase statement emits the archive's placeholder warning.
Wave12_Marked_Disc_To_Forms: compiled successfully with zero warnings;
leanchecker -v Wave12_Marked_Disc_To_Forms: successful kernel replay.
W12MarkedConsumer: all three literal target-type equalities and assemble_six pass.
AuditConsumer: all 86 stored declarations and 75489 transitive dependencies pass;
only propext, Classical.choice and Quot.sound occur, with no sorryAx or lowercase
archive statement dependency. The starter hash and all three literal locks match.
W12MarkedGateAConsumer: FAILS all three requested export checks (absent theorems).

Open positive implication: PairHeightAt must imply PoleHeightAt,
CanonicalHeightWith and DivisorFormsAt at the locked budget. The missing steps
are construction of the scheme expansion and reduced vanishing ideal with the
residue-degree dimension identity, followed by the actual scheme/ring mass and
logarithmic-derivative comparisons on a common field, including local degrees
and finite support. The proved SamePoints construction supplies no such estimate.
Open line implication: P.C.genus = 0 must yield a coordinate and reduced monic
polynomial satisfying P.IsPolynomial; then the literal CanonicalLe test family
must satisfy the diameter mass bound, including proof that the two-mark family
is empty. The polynomial certificate below does not prove this scheme bridge.
Consequently assemble_six remains conditional on the two unchanged targets.
-/

import Mathlib
import SharpMordellConjecture

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace W12Marked

open NumberField Module
open scoped LaurentSeries
open SharpMordellConjecture.Arithmetic
open SharpMordellConjecture.Arithmetic.SmoothCurve
open SharpMordellConjecture.Arithmetic.MilnorWood

abbrev TargetPositive : Prop :=
  ∀ s g n : ℕ, 0 < g → g + n ≤ s →
    PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5)) →
    PoleHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s) ∧
    CanonicalHeightWith g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1))
      (ack 19 (s + 5) + 4 * s) ∧
    DivisorFormsAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

abbrev TargetLine : Prop :=
  ∀ s n : ℕ, 2 ≤ n → n ≤ s →
    LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5)) →
    DivisorFormsAt 0 n s (1 / (s + 1)) (ack 16 (s + 5))

abbrev TargetSix : Prop :=
  (∀ s n : ℕ, n ≤ s →
    LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) →
  (∀ s g n : ℕ, 0 < g → g + n ≤ s →
    PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5))) →
  (∀ s g n : ℕ, 0 < g → g + n ≤ s →
    PoleHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)) ∧
    CanonicalAckermannBounds ∧ DivisorAckermannBounds ∧ DivisorForms

theorem avoids_bounded_mark {z a b : ℂ} {k : ℕ}
    (hk : 1 ≤ k) (hr : ‖z‖ < 1 / 16)
    (htail : ‖z ^ k * a - 1‖ ≤ ‖z‖ / (1 - ‖z‖)) (hb : ‖b‖ ≤ 1) :
    a ≠ b := by
  rintro rfl
  have hz := norm_nonneg z
  have htail' : ‖z ^ k * a - 1‖ < 1 / 2 := htail.trans_lt
    ((div_lt_iff₀ (by linarith : 0 < 1 - ‖z‖)).2 (by linarith))
  have hpow : ‖z‖ ^ k ≤ ‖z‖ := by
    simpa using pow_le_pow_of_le_one hz (by linarith : ‖z‖ ≤ 1) hk
  have hprod : ‖z ^ k * a‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) hb).trans hpow
  have htri := norm_add_le (1 - z ^ k * a) (z ^ k * a)
  rw [sub_add_cancel, norm_one, norm_sub_rev (1 : ℂ)] at htri
  linarith

theorem arch_loss_lt_four : Real.log (256 / Real.pi) / 2 < 4 := by
  have hquot : (256 : ℝ) / Real.pi ≤ 256 :=
    div_le_self (by norm_num) (by linarith [Real.pi_gt_three])
  have hlog := Real.log_le_log (by positivity) hquot
  have h256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [h256] at hlog
  linarith [Real.log_two_lt_d9]

theorem reindex_divisor_disc {F E : Type} [Field F] [Field E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} {n g : ℕ} {χ : Fin n → A →ₐ[F] E}
    {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (e : Equiv.Perm (Fin n)) :
    IsDivisorDisc g (χ ∘ e) v ι μ ↔ IsDivisorDisc g χ v ι μ := by
  constructor
  · rintro ⟨hμ, hi, h⟩
    refine ⟨hμ, hi, fun k hk => ?_⟩
    obtain ⟨c, f, hcf, ho, hl, hc, he⟩ := h k hk
    exact ⟨c, f, hcf, ho, hl, hc, fun i => by simpa using he (e.symm i)⟩
  · rintro ⟨hμ, hi, h⟩
    refine ⟨hμ, hi, fun k hk => ?_⟩
    obtain ⟨c, f, hcf, ho, hl, hc, he⟩ := h k hk
    exact ⟨c, f, hcf, ho, hl, hc, fun i => he (e i)⟩

theorem diameter_at_glb (hL : SharpMordellConjecture.Least)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (P : Pair F) (hst : 2 < 2 * P.C.genus + P.degree)
    {u : P.C.field} {f : Polynomial F} {n : ℕ} (α : Fin n → E)
    (hp : P.IsPolynomial u f)
    (hs : f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i))) :
    diffHeight α / (finrank ℚ E : ℝ) ≤ discHeight F P := by
  apply (hL F P hst).2
  intro h hh
  have hd : 0 < (finrank ℚ E : ℝ) := by exact_mod_cast Module.finrank_pos
  apply (div_le_iff₀ hd).2
  simpa only [mul_comm h] using hh.1 E u f n α hp hs

private theorem jump_ge {G : ℕ → ℕ} (hg : ∀ x, x < G x) (x : ℕ) :
    G x ≤ VojtaInequality.EffectiveForm.jump G x := by
  have hmono := Function.monotone_iterate_of_id_le (f := G) (fun a => (hg a).le)
  have h99 : G x ≤ G^[99] x := hmono (by decide : 1 ≤ 99) x
  have hpos : 1 ≤ G^[99] x := by have := hg x; omega
  exact hmono hpos x

private theorem iterated_jump_ge (r : ℕ) {G : ℕ → ℕ} (hg : ∀ x, x < G x) (x : ℕ) :
    G x ≤ VojtaInequality.EffectiveForm.jump^[r] G x := by
  induction r generalizing G with
  | zero => exact le_rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply]
      exact (jump_ge hg x).trans (ih (fun a => (hg a).trans_le (jump_ge hg a)))

theorem ack_le_nested (m r s : ℕ) (hm : m ≤ 21) : ack m (s + 5) ≤ nestedBound r s := by
  apply (ack_mono_left (s + 5) (show m ≤ 4 * s + 21 by omega)).trans
  apply iterated_jump_ge (G := fun b => ack (4 * b + 21) (b + 5))
  intro x
  exact (by omega : x ≤ x + 5).trans_lt (lt_ack_right _ _)

private theorem forms_mono {g n s : ℕ} {ε B B' : ℝ} (hBB : B ≤ B')
    (H : DivisorFormsAt g n s ε B) : DivisorFormsAt g n s ε B' := by
  intro F E _ _ _ _ _ P σ S hd hg hgood m hm t u a u' a' ht hu hu' hs
  apply (H F E P σ S hd hg hgood m hm t u a u' a' ht hu hu' hs).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold bound
  linarith

theorem assemble_six (positive : TargetPositive) (line : TargetLine) : TargetSix := by
  intro L H
  have atPos := fun s g n hg hgn => positive s g n hg hgn (H s g n hg hgn)
  have atLine := fun s n hn hns => line s n hn hns (L s n hns)
  refine ⟨fun s g n hg hgn => (atPos s g n hg hgn).1,
    fun s g n hg hgn => (atPos s g n hg hgn).2.1, ?_, ?_⟩
  · intro s n
    exact ⟨fun hn hns => forms_mono (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ 4 * s)) (atLine s n hn hns),
      fun g hg hgn => (atPos s g n hg hgn).2.2⟩
  · intro s n
    constructor
    · intro hn hns
      have h : ((ack 16 (s + 5) : ℕ) : ℝ) ≤ nestedBound 24 s := by
        exact_mod_cast ack_le_nested 16 24 s (by decide)
      exact forms_mono (by linarith) (atLine s n hn hns)
    · intro g hg hgn
      have h : ((ack 19 (s + 5) : ℕ) : ℝ) ≤ nestedBound 23 s := by
        exact_mod_cast ack_le_nested 19 23 s (by decide)
      exact forms_mono (add_le_add h le_rfl) (atPos s g n hg hgn).2.2


open scoped TensorProduct ENNReal

def coefficientEmbedding (F E : Type) [Field F] [Field E] [Algebra F E] :
    F⸨X⸩ →ₐ[F] E⸨X⸩ where
  toFun f := f.map (algebraMap F E)
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' x y := by ext; simp
  map_mul' x y := HahnSeries.map_mul (algebraMap F E).toNonUnitalRingHom
  commutes' r := by
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, Algebra.algebraMap_self, RingHom.id_apply]
    exact HahnSeries.map_C (Γ := ℤ) r (algebraMap F E)


@[simp] theorem coefficientEmbedding_apply {F E : Type} [Field F] [Field E] [Algebra F E]
    (f : F⸨X⸩) : coefficientEmbedding F E f = f.map (algebraMap F E) := rfl


def coefficientBaseChange {F E : Type} [Field F] [Field E] [Algebra F E]
    (A : Subalgebra F F⸨X⸩) : E ⊗[F] A →ₐ[E] E⸨X⸩ :=
  letI := IsScalarTower.of_algebraMap_eq' (R := F) (S := E) (A := E⸨X⸩) (by
    ext r
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, RingHom.coe_comp, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply])
  Algebra.TensorProduct.lift (Algebra.ofId E E⸨X⸩)
    ((coefficientEmbedding F E).comp A.val) (fun _ _ => .all _ _)

theorem coefficientBaseChange_injective {F E : Type} [Field F] [Field E] [Algebra F E]
    (A : Subalgebra F F⸨X⸩) : Function.Injective (coefficientBaseChange (E := E) A) := by
  classical
  apply (injective_iff_map_eq_zero (coefficientBaseChange (E := E) A)).2
  intro t ht
  let b := Module.Free.chooseBasis F E
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left b t
  rw [← hc] at ht ⊢
  suffices hzero : c = 0 by simp [hzero]
  apply Finsupp.ext
  intro i
  apply Subtype.ext
  apply HahnSeries.ext
  funext k
  by_cases hi : i ∈ c.support
  · have hrel : ∑ j ∈ c.support, ((c j).1.coeff k) • b j = 0 := by
      have hcoeff := congrArg (fun f : E⸨X⸩ => f.coeff k) ht
      simpa [Finsupp.sum, coefficientBaseChange, coefficientEmbedding_apply,
        LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
        Algebra.smul_def, mul_comm] using hcoeff
    exact linearIndependent_iff'.mp b.linearIndependent c.support
      (fun j => (c j).1.coeff k) hrel i hi
  · have hz : c i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [hz]


theorem coefficientBaseChange_range {F E : Type} [Field F] [Field E] [Algebra F E]
    (A : Subalgebra F F⸨X⸩) :
    (coefficientBaseChange (E := E) A).range = extend A E := by
  apply le_antisymm
  · rintro f ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul e a =>
        change algebraMap E E⸨X⸩ e * a.1.map (algebraMap F E) ∈ extend A E
        exact mul_mem (algebraMap_mem _ e) (Algebra.subset_adjoin ⟨a.1, a.2, rfl⟩)
    | add x y hx hy => simpa using add_mem hx hy
  · apply Algebra.adjoin_le
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨1 ⊗ₜ[F] (⟨a, ha⟩ : A), ?_⟩
    simp [coefficientBaseChange, coefficientEmbedding_apply]

theorem exists_samePoints {F E : Type} [Field F] [Field E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} {n : ℕ} (χ : Fin n → A →ₐ[F] F) :
    ∃ χ' : Fin n → extend A E →ₐ[E] E, SamePoints χ χ' := by
  classical
  let q := coefficientBaseChange (E := E) A
  let e : E ⊗[F] A ≃ₐ[E] extend A E :=
    (AlgEquiv.ofInjective q (coefficientBaseChange_injective A)).trans
      (Subalgebra.equivOfEq _ _ (coefficientBaseChange_range A))
  let ψ : Fin n → E ⊗[F] A →ₐ[E] E := fun i =>
    Algebra.TensorProduct.lift (AlgHom.id E E) ((Algebra.ofId F E).comp (χ i))
      (fun _ _ => .all _ _)
  refine ⟨fun i => (ψ i).comp e.symm.toAlgHom, ?_⟩
  intro i a a' ha
  have hea : e (1 ⊗ₜ[F] a) = a' := by
    apply Subtype.ext
    change q (1 ⊗ₜ[F] a) = a'.1
    simpa [q, coefficientBaseChange, coefficientEmbedding_apply] using ha.symm
  change ψ i (e.symm a') = algebraMap F E (χ i a)
  rw [← hea, AlgEquiv.symm_apply_apply]
  simp [ψ]

theorem divisor_disc_is_disc {F E : Type} [Field F] [Field E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} {n g : ℕ} {χ : Fin n → A →ₐ[F] E}
    {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsDivisorDisc g χ v ι μ) : IsDisc g v ι μ := by
  classical
  rcases h with ⟨hμ, hi, h⟩
  refine ⟨hμ, hi, fun k hk => ?_⟩
  obtain ⟨c, f, rfl, ho, hl, hc, _⟩ := h k hk
  refine ⟨c.sum (fun a e => e • ι a), ?_, ho, hl, hc⟩
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))

theorem marked_disc_is_disc {F E : Type} [Field F] [Field E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} {n g : ℕ} {χ : Fin n → A →ₐ[F] F}
    {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsMarkedDisc g χ v ι μ) : IsDisc g v ι μ := by
  classical
  rcases h with ⟨hμ, hi, h⟩
  refine ⟨hμ, hi, fun k hk => ?_⟩
  obtain ⟨c, f, rfl, ho, hl, hc, _⟩ := h k hk
  refine ⟨c.sum (fun a e => e • ι a), ?_, ho, hl, hc⟩
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))

theorem divisor_disc_two_witnesses {F E : Type} [Field F] [Field E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} {n g : ℕ} {χ : Fin n → A →ₐ[F] E}
    {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (hg : 0 < g) (h : IsDivisorDisc g χ v ι μ) :
    ∃ (c : Fin 2 → A →₀ E) (f : Fin 2 → E⸨X⸩), ∀ i,
      f i = ((c i).sum fun a e => e • ι a) ∧
      (f i).order = -((2 * g + i.val : ℕ) : ℤ) ∧ (f i).leadingCoeff = 1 ∧
      (∀ k, v ((f i).coeff k) ≤ 1) ∧
      ∀ j, v ((c i).sum fun a e => e * χ j a) ≤ 1 := by
  have hex := fun i : Fin 2 => h.2.2 (2 * g + i.val) (by
    constructor <;> omega)
  choose c f hf using hex
  exact ⟨c, f, hf⟩

theorem divisor_height_is_height {F : Type} [Field F] [NumberField F]
    {A : Subalgebra F F⸨X⸩} {g : ℕ} {I : Ideal A} {h : ℝ}
    (H : DivisorHeightLe g I h) : HeightLe g A h := by
  rcases H with ⟨E, hE, hNE, hFE, χ, μ, ν, _, _, hμ, hν, hs, hb⟩
  refine ⟨E, hE, hNE, hFE, μ, ν, ?_, ?_, hs, hb⟩
  · intro v
    obtain ⟨ι, hi⟩ := hμ v
    exact ⟨ι, divisor_disc_is_disc hi⟩
  · intro v
    obtain ⟨ι, hi⟩ := hν v
    exact ⟨ι, divisor_disc_is_disc hi⟩

theorem samePoints_unique {F E : Type} [Field F] [Field E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} {n : ℕ} {χ : Fin n → A →ₐ[F] F}
    {χ' χ'' : Fin n → extend A E →ₐ[E] E}
    (h' : SamePoints χ χ') (h'' : SamePoints χ χ'') : χ' = χ'' := by
  funext i
  apply AlgHom.adjoin_ext
  rintro z ⟨a, ha, rfl⟩
  exact (h' i ⟨a, ha⟩ _ rfl).trans (h'' i ⟨a, ha⟩ _ rfl).symm

theorem samePoints_injective {F E : Type} [Field F] [Field E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} {n : ℕ} {χ : Fin n → A →ₐ[F] F}
    {χ' : Fin n → extend A E →ₐ[E] E}
    (hχ : Function.Injective χ) (h : SamePoints χ χ') : Function.Injective χ' := by
  intro i j hij
  apply hχ
  apply AlgHom.ext
  intro a
  let a' : extend A E :=
    ⟨a.1.map (algebraMap F E), Algebra.subset_adjoin ⟨a.1, a.2, rfl⟩⟩
  apply (algebraMap F E).injective
  rw [← h i a a' rfl, ← h j a a' rfl, hij]

theorem pluriform_is_polarForm {F : Type} [Field F]
    {A : Subalgebra F F⸨X⸩} {n m : ℕ} {χ : Fin n → A →ₐ[F] F} {η : F⸨X⸩}
    (h : IsPluriform m A η) : IsPolarForm m χ η := by
  refine ⟨h.1, 0, fun c _ => ?_⟩
  simpa using h.2

theorem polarForm_no_marks_iff {F : Type} [Field F]
    {A : Subalgebra F F⸨X⸩} {m : ℕ} {χ : Fin 0 → A →ₐ[F] F} {η : F⸨X⸩} :
    IsPolarForm m χ η ↔ IsPluriform m A η := by
  constructor
  · rintro ⟨hη, N, h⟩
    refine ⟨hη, ?_⟩
    simpa using h 1 (fun i => Fin.elim0 i)
  · exact pluriform_is_polarForm

theorem laurent_map_order {E K : Type} [Field E] [Field K]
    (e : E →+* K) (f : E⸨X⸩) : (f.map e).order = f.order := by
  by_cases hf : f = 0
  · subst f
    have hz : (0 : E⸨X⸩).map e = 0 := by ext; simp
    rw [hz, HahnSeries.order_zero, HahnSeries.order_zero]
  have hnf : f.coeff f.order ≠ 0 := by simpa using hf
  have hnm : (f.map e).coeff f.order ≠ 0 := by
    change e (f.coeff f.order) ≠ 0
    exact (map_ne_zero e).2 hnf
  have hm : f.map e ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hnm
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hnm)
  apply HahnSeries.order_le_of_coeff_ne_zero
  intro hz
  apply hm
  apply HahnSeries.coeff_order_eq_zero.mp
  change e (f.coeff (f.map e).order) = 0
  rw [hz, map_zero]

theorem laurent_map_leadingCoeff {E K : Type} [Field E] [Field K]
    (e : E →+* K) (f : E⸨X⸩) : (f.map e).leadingCoeff = e f.leadingCoeff := by
  simp only [HahnSeries.leadingCoeff_eq, laurent_map_order, HahnSeries.map_coeff]

theorem divisor_disc_transport {F E K : Type} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra F K] (e : E →ₐ[F] K)
    {A : Subalgebra F F⸨X⸩} {n g : ℕ} {χ : Fin n → A →ₐ[F] E}
    {v : AbsoluteValue E ℝ} {w : AbsoluteValue K ℝ}
    {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (he : ∀ x, v x ≤ 1 → w (e x) ≤ 1) (h : IsDivisorDisc g χ v ι μ) :
    ∃ ι' : A →ₐ[F] K⸨X⸩, (∀ a, ι' a = (ι a).map e) ∧
      IsDivisorDisc g (fun i => e.comp (χ i)) w ι' (e μ) := by
  classical
  let j : E⸨X⸩ →ₐ[F] K⸨X⸩ := {
    toFun := fun f => f.map e
    map_zero' := by ext; simp
    map_one' := HahnSeries.map_one e.toRingHom.toMonoidWithZeroHom
    map_add' := fun _ _ => HahnSeries.map_add e.toLinearMap.toAddMonoidHom
    map_mul' := fun _ _ => HahnSeries.map_mul e.toRingHom.toNonUnitalRingHom
    commutes' := fun a => by
      simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        HahnSeries.ofPowerSeries_C]
      ext k
      by_cases hk : k = 0 <;> simp [HahnSeries.C, hk] }
  refine ⟨j.comp ι, fun _ => rfl, (map_ne_zero e).2 h.1, ?_, ?_⟩
  · intro a
    change ((ι a).map e).order = a.1.order ∧ _
    constructor
    · exact (laurent_map_order e.toRingHom (ι a)).trans (h.2.1 a).1
    · change ((ι a).map e.toRingHom).leadingCoeff =
        (e μ) ^ a.1.order * algebraMap F K a.1.leadingCoeff
      calc
        ((ι a).map e.toRingHom).leadingCoeff = e (ι a).leadingCoeff :=
          laurent_map_leadingCoeff e.toRingHom (ι a)
        _ = (e μ) ^ a.1.order * algebraMap F K a.1.leadingCoeff := by
          rw [(h.2.1 a).2, map_mul, map_zpow₀, e.commutes]
  · intro k hk
    obtain ⟨c, f, hf, ho, hl, hc, hm⟩ := h.2.2 k hk
    let c' : A →₀ K := c.mapRange e (map_zero e)
    have hs : c'.support = c.support := Finsupp.support_mapRange_of_injective (map_zero e) c e.injective
    refine ⟨c', f.map e, ?_, (laurent_map_order e.toRingHom f).trans ho,
      (laurent_map_leadingCoeff e.toRingHom f).trans (by rw [hl, map_one]), ?_, ?_⟩
    · rw [hf]
      ext l
      simp only [Finsupp.sum, hs, HahnSeries.map_coeff, HahnSeries.coeff_sum,
        HahnSeries.coeff_smul, map_sum, smul_eq_mul, map_mul]
      rfl
    · intro l
      change w (e (f.coeff l)) ≤ 1
      exact he _ (hc l)
    · intro i
      change w (c'.sum fun a b => b * e (χ i a)) ≤ 1
      have heval : c'.sum (fun a b => b * e (χ i a)) = e (c.sum fun a b => b * χ i a) := by
        simp only [Finsupp.sum, hs, map_sum, map_mul]
        rfl
      rw [heval]
      exact he _ (hm i)

theorem divisor_disc_transport_rpow {F E K : Type} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra F K] (e : E →ₐ[F] K)
    {A : Subalgebra F F⸨X⸩} {n g : ℕ} {χ : Fin n → A →ₐ[F] E}
    {v : AbsoluteValue E ℝ} {w : AbsoluteValue K ℝ}
    {ι : A →ₐ[F] E⸨X⸩} {μ : E} {c : ℝ} (hc : 0 < c)
    (he : ∀ x, w (e x) = (v x) ^ c) (h : IsDivisorDisc g χ v ι μ) :
    ∃ ι' : A →ₐ[F] K⸨X⸩, (∀ a, ι' a = (ι a).map e) ∧
      IsDivisorDisc g (fun i => e.comp (χ i)) w ι' (e μ) := by
  apply divisor_disc_transport e (h := h)
  intro x hx
  rw [he]
  exact Real.rpow_le_one (v.nonneg x) hx hc.le

/-- Coefficients bounded by one give an absolutely convergent scalar series in the unit disc. -/
theorem bounded_coefficients_summable {c : ℕ → ℂ}
    (hc : ∀ n, ‖c n‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => c n * z ^ n) := by
  apply (summable_geometric_of_lt_one (norm_nonneg z) hz).of_norm_bounded
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n) (hc n)

/-- The tail estimate follows from the coefficients themselves, by geometric-series comparison. -/
theorem bounded_coefficients_tail {c : ℕ → ℂ}
    (hc : ∀ n, ‖c n‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖∑' n : ℕ, c (n + 1) * z ^ (n + 1)‖ ≤ ‖z‖ / (1 - ‖z‖) := by
  have hgeom : HasSum (fun n : ℕ => ‖z‖ ^ (n + 1)) (‖z‖ / (1 - ‖z‖)) := by
    have h := (hasSum_geometric_of_norm_lt_one
      (by simpa only [norm_norm] using hz : ‖‖z‖‖ < 1)).mul_right ‖z‖
    simpa only [pow_succ, div_eq_mul_inv, mul_comm] using h
  apply tsum_of_norm_bounded hgeom
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) (n + 1)) (hc (n + 1))

/-- A leading coefficient equal to one identifies the analytic normalized tail. -/
theorem normalized_series_tail {c : ℕ → ℂ}
    (hc0 : c 0 = 1) (hc : ∀ n, ‖c n‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(∑' n : ℕ, c n * z ^ n) - 1‖ ≤ ‖z‖ / (1 - ‖z‖) := by
  have hsum := (bounded_coefficients_summable hc hz).tsum_eq_zero_add
  have htail : (∑' n : ℕ, c n * z ^ n) - 1 =
      ∑' n : ℕ, c (n + 1) * z ^ (n + 1) := by
    rw [hsum]
    simp only [hc0, pow_zero, mul_one, add_sub_cancel_left]
  rw [htail]
  exact bounded_coefficients_tail hc hz

/-- The scalar series is analytic throughout the unit disc, using its formal multilinear radius. -/
theorem bounded_coefficients_analytic {c : ℕ → ℂ}
    (hc : ∀ n, ‖c n‖ ≤ 1) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' n : ℕ, c n * z ^ n) (Metric.ball 0 1) := by
  have hr : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    have h := (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_bound
      (r := (1 : NNReal)) 1 (fun n => by
        simpa only [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one,
          one_pow, mul_one] using hc n)
    simpa only [ENNReal.coe_one] using h
  have heq : (FormalMultilinearSeries.ofScalars ℂ c).sum =
      fun z : ℂ => ∑' n : ℕ, c n * z ^ n := by
    funext z
    simpa only [FormalMultilinearSeries.ofScalarsSum, smul_eq_mul] using
      (FormalMultilinearSeries.ofScalars_sum_eq (E := ℂ) c z)
  rw [← heq]
  apply (FormalMultilinearSeries.ofScalars ℂ c).analyticOnNhd.mono
  intro z hz
  apply Metric.eball_subset_eball hr
  simpa only [Metric.mem_eball, edist_dist, dist_zero_right,
    ENNReal.ofReal_lt_one, Metric.mem_ball] using hz

/-- The specified nonzero point gives a strict marked-exclusion example. -/
theorem marked_exclusion_nontrivial :
    (1 : ℕ) ≤ 1 ∧ ‖(1 / 32 : ℂ)‖ < 1 / 16 ∧
    ‖(1 / 32 : ℂ) ^ (1 : ℕ) * 32 - 1‖ ≤
      ‖(1 / 32 : ℂ)‖ / (1 - ‖(1 / 32 : ℂ)‖) ∧
    ‖(1 : ℂ)‖ ≤ 1 ∧ (32 : ℂ) ≠ 1 := by
  norm_num [norm_div]

/-- Removing the normalized-tail hypothesis permits equal marked values. -/
theorem marked_exclusion_counterexample_without_tail :
    ∃ z a b : ℂ, ∃ k : ℕ,
      1 ≤ k ∧ 0 < ‖z‖ ∧ ‖z‖ < 1 / 16 ∧ ‖b‖ ≤ 1 ∧ a = b ∧
      ¬ ‖z ^ k * a - 1‖ ≤ ‖z‖ / (1 - ‖z‖) := by
  refine ⟨1 / 32, 1, 1, 1, ?_⟩
  norm_num [norm_div]

/-- Over a nonarchimedean field, leading-term domination excludes every bounded mark. -/
theorem nonarchimedean_avoids_bounded_mark {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) {z a b : K} {k : ℕ}
    (hk : 1 ≤ k) (hz : v z < 1)
    (htail : v (z ^ k * a - 1) < 1) (hb : v b ≤ 1) : a ≠ b := by
  have hunit : v (z ^ k * a) = 1 := by
    have h := hv.add_eq_right_of_lt (fun x => v.map_neg x)
      (by simpa using htail : v (z ^ k * a - 1) < v 1)
    simpa using h
  intro heq
  rw [heq, map_mul, map_pow] at hunit
  have hp : v z ^ k ≤ v z := by
    simpa using pow_le_pow_of_le_one (v.nonneg z) hz.le hk
  have hm : v z ^ k * v b ≤ v z ^ k :=
    mul_le_of_le_one_right (pow_nonneg (v.nonneg z) _) hb
  linarith

/-- The normalized coefficient bound gives the claimed tail bound on radius `1/8`. -/
theorem normalized_tail_le_one_seventh {z a : ℂ} {k : ℕ}
    (hr : ‖z‖ ≤ 1 / 8)
    (htail : ‖z ^ k * a - 1‖ ≤ ‖z‖ / (1 - ‖z‖)) :
    ‖z ^ k * a - 1‖ ≤ 1 / 7 := by
  apply htail.trans
  exact (div_le_iff₀ (by linarith : 0 < 1 - ‖z‖)).2 (by linarith)

/-- The ratio estimate uses the same two normalized values. -/
theorem normalized_ratio_le_one_twenty_fourth {z x y : ℂ}
    (hr : ‖z‖ ≤ 1 / 8) (hx : ‖x - 1‖ ≤ 1 / 7) (hy : ‖y - 1‖ ≤ 1 / 7) :
    ‖z * x / y - z‖ ≤ 1 / 24 := by
  have hden : (6 : ℝ) / 7 ≤ ‖y‖ := by
    have h := norm_sub_norm_le (1 : ℂ) y
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hy0 : y ≠ 0 := by
    intro heq
    simp only [heq, norm_zero] at hden
    norm_num at hden
  have hxy : ‖x - y‖ ≤ 2 / 7 := by
    have h := norm_sub_le (x - 1) (y - 1)
    have heq : x - 1 - (y - 1) = x - y := by ring
    rw [heq] at h
    linarith
  have heq : z * x / y - z = z * (x - y) / y := by field_simp
  rw [heq, norm_div, norm_mul]
  apply (div_le_iff₀ (by linarith : 0 < ‖y‖)).2
  have hmul : ‖z‖ * ‖x - y‖ ≤ (1 / 8 : ℝ) * (2 / 7) :=
    mul_le_mul hr hxy (norm_nonneg _) (by norm_num)
  nlinarith

/-- Apply the ratio bound directly to consecutive pole-order values. -/
theorem ratio_of_consecutive_pole_values {z a b : ℂ} {k : ℕ}
    (hz : z ≠ 0) (hr : ‖z‖ ≤ 1 / 8)
    (ha : ‖z ^ k * a - 1‖ ≤ ‖z‖ / (1 - ‖z‖))
    (hb : ‖z ^ (k + 1) * b - 1‖ ≤ ‖z‖ / (1 - ‖z‖)) :
    ‖a / b - z‖ ≤ 1 / 24 := by
  have h := normalized_ratio_le_one_twenty_fourth hr
    (normalized_tail_le_one_seventh hr ha) (normalized_tail_le_one_seventh hr hb)
  have heq : z * (z ^ k * a) / (z ^ (k + 1) * b) = a / b := by
    rw [pow_succ', ← mul_assoc]
    exact mul_div_mul_left a b (mul_ne_zero hz (pow_ne_zero _ hz))
  rwa [heq] at h

/-- Cauchy's estimate with the radii and error requested in the disc argument. -/
theorem cauchy_derivative_error {q : ℂ → ℂ}
    (hq : DiffContOnCl ℂ (fun z => q z - z) (Metric.ball 0 (1 / 8)))
    (hb : ∀ z, ‖z‖ ≤ 1 / 8 → ‖q z - z‖ ≤ 1 / 24)
    {c : ℂ} (hc : ‖c‖ ≤ 1 / 16) :
    ‖deriv (fun z => q z - z) c‖ ≤ 2 / 3 := by
  have hball : Metric.ball c (1 / 16) ⊆ Metric.ball (0 : ℂ) (1 / 8) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    have hz' : ‖z - c‖ < 1 / 16 := by simpa [dist_eq_norm] using hz
    have ht := norm_add_le (z - c) c
    rw [sub_add_cancel] at ht
    linarith
  have hb' : ∀ z ∈ Metric.sphere c (1 / 16), ‖q z - z‖ ≤ 1 / 24 := by
    intro z hz
    apply hb
    have hz' : ‖z - c‖ = 1 / 16 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have ht := norm_add_le (z - c) c
    rw [sub_add_cancel, hz'] at ht
    linarith
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 16) (hq.mono hball) hb'
  norm_num at h ⊢
  exact h

/-- The derivative error `2/3` is strictly below one, hence gives injectivity. -/
theorem injective_on_inner_disc {q : ℂ → ℂ}
    (hq : DiffContOnCl ℂ (fun z => q z - z) (Metric.ball 0 (1 / 8)))
    (hb : ∀ z, ‖z‖ ≤ 1 / 8 → ‖q z - z‖ ≤ 1 / 24) :
    Set.InjOn q (Metric.ball 0 (1 / 16)) := by
  intro x hx y hy heq
  have hi : Metric.ball (0 : ℂ) (1 / 16) ⊆ Metric.ball 0 (1 / 8) :=
    Metric.ball_subset_ball (by norm_num)
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 16),
      DifferentiableAt ℂ (fun w => q w - w) z := by
    intro z hz
    exact hq.differentiableAt Metric.isOpen_ball (hi hz)
  have hbound : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 16),
      ‖deriv (fun w => q w - w) z‖ ≤ 2 / 3 := by
    intro z hz
    apply cauchy_derivative_error hq hb
    exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have h := (convex_ball (0 : ℂ) (1 / 16)).norm_image_sub_le_of_norm_deriv_le
    hd hbound hx hy
  have hxy : q y - y - (q x - x) = -(y - x) := by rw [heq]; ring
  rw [hxy, norm_neg] at h
  have hz : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

/-- The literal difference height is unchanged by a change of affine coordinate. -/
theorem diffHeight_affine {F : Type} [Field F] [NumberField F] {n : ℕ}
    (α : Fin n → F) (a b : F) (ha : a ≠ 0) :
    diffHeight (fun i => a * α i + b) = diffHeight α := by
  unfold diffHeight
  have h : (fun p : Fin n × Fin n => (a * α p.1 + b) - (a * α p.2 + b)) =
      a • (fun p : Fin n × Fin n => α p.1 - α p.2) := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact Height.logHeight_smul_eq_logHeight _ ha

/-- The literal difference height does not depend on the enumeration of roots. -/
theorem diffHeight_reindex {F : Type} [Field F] [NumberField F] {n : ℕ}
    (α : Fin n → F) (e : Equiv.Perm (Fin n)) :
    diffHeight (α ∘ e) = diffHeight α := by
  unfold diffHeight
  exact Height.logHeight_comp_equiv (Equiv.prodCongr e e)
    (fun p : Fin n × Fin n => α p.1 - α p.2)

/-- The affine line chart is injective wherever its denominator is nonzero. -/
theorem line_chart_injective {E : Type} [Field E] (a l : E) (hl : l ≠ 0) :
    Set.InjOn (fun z : E => a + l / z) {z | z ≠ 0} := by
  intro z hz w hw heq
  have hdiv : l / z = l / w := add_left_cancel heq
  apply inv_injective
  exact mul_left_cancel₀ hl (by simpa [div_eq_mul_inv] using hdiv)

/-- A maximal difference defines a unit-disc chart missing all the marks. -/
theorem line_chart_avoids_marks {E : Type} [Field E] {n : ℕ}
    (α : Fin n → E) (i₀ : Fin n) (v : AbsoluteValue E ℝ) (l : E)
    (hl : l ≠ 0) (hmax : ∀ i, v (α i - α i₀) ≤ v l)
    {z : E} (hz₀ : z ≠ 0) (hz : v z < 1) :
    ∀ i, α i₀ + l / z ≠ α i := by
  intro i heq
  have hdiv : l / z = α i - α i₀ := by
    exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using heq)
  have hleq : l = (α i - α i₀) * z := (div_eq_iff hz₀).mp hdiv
  have hpos : 0 < v l := (v.pos_iff).mpr hl
  have hznonneg : 0 ≤ v z := v.nonneg _
  have hmul : v l ≤ v l * v z := by
    calc
      v l = v (α i - α i₀) * v z := by rw [hleq, map_mul]
      _ ≤ v l * v z := mul_le_mul_of_nonneg_right (hmax i) hznonneg
  have hlt : v l * v z < v l := by nlinarith
  exact (not_lt_of_ge hmul) hlt

theorem exists_maximal_difference {E : Type} [Field E] {n : ℕ}
    (α : Fin n → E) (v : AbsoluteValue E ℝ) (hn : 2 ≤ n)
    (hα : Function.Injective α) :
    ∃ i j, α i - α j ≠ 0 ∧ ∀ k l, v (α k - α l) ≤ v (α i - α j) := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n))
    (fun p => v (α p.1 - α p.2)) ⟨(i₀, i₁), Finset.mem_univ _⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hdiff : α i₀ - α i₁ ≠ 0 := sub_ne_zero.mpr (hα.ne hi)
  refine ⟨p.1, p.2, ?_, fun k l => hp (k, l) (Finset.mem_univ _)⟩
  intro hz
  have hpos : 0 < v (α i₀ - α i₁) := v.pos_iff.mpr hdiff
  have hle := hp (i₀, i₁) (Finset.mem_univ _)
  simp only [hz, map_zero] at hle
  linarith

theorem irreducible_X_sq_add_one_rat :
    Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · norm_num
  · intro x hx
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hx
    nlinarith [sq_nonneg x]

theorem nonsplit_cubic_polynomial_certificate :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra ℚ E)
      (α : Fin 3 → E),
      finrank ℚ E = 2 ∧ Function.Injective α ∧
      (Polynomial.X * (Polynomial.X ^ 2 + 1) : Polynomial ℚ).map
          (algebraMap ℚ E) = ∏ i, (Polynomial.X - Polynomial.C (α i)) ∧
      ¬ (Polynomial.X * (Polynomial.X ^ 2 + 1) : Polynomial ℚ).Splits := by
  let p : Polynomial ℚ := Polynomial.X ^ 2 + 1
  let : Fact (Irreducible p) := ⟨irreducible_X_sq_add_one_rat⟩
  let E := AdjoinRoot p
  let j : E := AdjoinRoot.root p
  have hj : j ^ 2 = -1 := by
    have h := AdjoinRoot.eval₂_root p
    simp only [p, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] at h
    exact eq_neg_of_add_eq_zero_left h
  have hj₀ : j ≠ 0 := by
    intro h
    rw [h] at hj
    norm_num at hj
  have hjneg : j ≠ -j := by
    intro h
    have ht : (2 : E) * j = 0 := by linear_combination h
    exact (mul_ne_zero (by norm_num) hj₀) ht
  refine ⟨E, inferInstance, inferInstance, inferInstance, ![0, j, -j], ?_, ?_, ?_, ?_⟩
  · change finrank ℚ (Polynomial ℚ ⧸ Ideal.span {p}) = 2
    rw [finrank_quotient_span_eq_natDegree]
    change (Polynomial.X ^ 2 + Polynomial.C (1 : ℚ)).natDegree = 2
    exact Polynomial.natDegree_X_pow_add_C
  · intro i k h
    fin_cases i <;> fin_cases k <;> simp_all
  · simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Polynomial.C_0, sub_zero, mul_one]
    have hC : Polynomial.C j ^ 2 = (-1 : Polynomial E) := by
      rw [← Polynomial.C_pow, hj, Polynomial.C_neg, Polynomial.C_1]
    simp only [Polynomial.C_neg]
    linear_combination Polynomial.X * hC
  · intro hs
    have h := hs.of_X_mul.degree_eq_one_of_irreducible irreducible_X_sq_add_one_rat
    change (Polynomial.X ^ 2 + Polynomial.C (1 : ℚ)).degree = 1 at h
    rw [Polynomial.degree_X_pow_add_C (by decide)] at h
    norm_num at h

theorem global_scalar_log_cancellation {F : Type} [Field F] [NumberField F]
    {a : F} (ha : a ≠ 0) :
    (∑ v : InfinitePlace F, v.mult * Real.log (v a)) +
      ∑ᶠ v : FinitePlace F, Real.log (v a) = 0 := by
  have hi : ∀ v : InfinitePlace F, v a ^ v.mult ≠ 0 := fun v =>
    pow_ne_zero _ (v.1.pos_iff.mpr ha).ne'
  have hf : ∀ v : FinitePlace F, 0 < v a := fun v => v.1.pos_iff.mpr ha
  have h := congrArg Real.log (NumberField.prod_abs_eq_one ha)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun v _ => hi v))
    (finprod_ne_zero (fun v => (hf v).ne')),
    Real.log_prod (fun v _ => hi v), Real.log_finprod hf, Real.log_one] at h
  simpa only [Real.log_pow] using h

/-- The whole extension tuple is fixed before choosing any tensor degree. -/
theorem exists_unique_samePoints {F E : Type} [Field F] [Field E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} {n : ℕ} (χ : Fin n → A →ₐ[F] F) :
    ∃! χ' : Fin n → extend A E →ₐ[E] E, SamePoints χ χ' := by
  obtain ⟨χ', hχ'⟩ := exists_samePoints (E := E) χ
  exact ⟨χ', hχ', fun χ'' hχ'' => samePoints_unique hχ'' hχ'⟩

/-- The actual Laurent coefficients supply an analytic normalized series and its tail bound. -/
theorem normalized_laurent_analytic_tail {f : ℂ⸨X⸩} {k : ℕ}
    (ho : f.order = -(k : ℤ)) (hl : f.leadingCoeff = 1)
    (hc : ∀ n, ‖f.coeff n‖ ≤ 1) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' n : ℕ, f.coeff ((n : ℤ) - k) * z ^ n)
      (Metric.ball 0 1) ∧
    ∀ z : ℂ, ‖z‖ < 1 →
      ‖(∑' n : ℕ, f.coeff ((n : ℤ) - k) * z ^ n) - 1‖ ≤ ‖z‖ / (1 - ‖z‖) := by
  refine ⟨bounded_coefficients_analytic (fun n => hc _), ?_⟩
  intro z hz
  apply normalized_series_tail (hc := fun n => hc _) (hz := hz)
  simpa [HahnSeries.leadingCoeff_eq, ho] using hl

end W12Marked

#print axioms W12Marked.TargetPositive
#print axioms W12Marked.TargetLine
#print axioms W12Marked.TargetSix
#print axioms W12Marked.avoids_bounded_mark
#print axioms W12Marked.arch_loss_lt_four
#print axioms W12Marked.reindex_divisor_disc
#print axioms W12Marked.diameter_at_glb
#print axioms W12Marked.jump_ge
#print axioms W12Marked.iterated_jump_ge
#print axioms W12Marked.ack_le_nested
#print axioms W12Marked.forms_mono
#print axioms W12Marked.assemble_six
#print axioms W12Marked.coefficientEmbedding
#print axioms W12Marked.coefficientEmbedding_apply
#print axioms W12Marked.coefficientBaseChange
#print axioms W12Marked.coefficientBaseChange_injective
#print axioms W12Marked.coefficientBaseChange_range
#print axioms W12Marked.exists_samePoints
#print axioms W12Marked.divisor_disc_is_disc
#print axioms W12Marked.marked_disc_is_disc
#print axioms W12Marked.divisor_disc_two_witnesses
#print axioms W12Marked.divisor_height_is_height
#print axioms W12Marked.samePoints_unique
#print axioms W12Marked.samePoints_injective
#print axioms W12Marked.pluriform_is_polarForm
#print axioms W12Marked.polarForm_no_marks_iff
#print axioms W12Marked.laurent_map_order
#print axioms W12Marked.laurent_map_leadingCoeff
#print axioms W12Marked.divisor_disc_transport
#print axioms W12Marked.divisor_disc_transport_rpow
#print axioms W12Marked.bounded_coefficients_summable
#print axioms W12Marked.bounded_coefficients_tail
#print axioms W12Marked.normalized_series_tail
#print axioms W12Marked.bounded_coefficients_analytic
#print axioms W12Marked.marked_exclusion_nontrivial
#print axioms W12Marked.marked_exclusion_counterexample_without_tail
#print axioms W12Marked.nonarchimedean_avoids_bounded_mark
#print axioms W12Marked.normalized_tail_le_one_seventh
#print axioms W12Marked.normalized_ratio_le_one_twenty_fourth
#print axioms W12Marked.ratio_of_consecutive_pole_values
#print axioms W12Marked.cauchy_derivative_error
#print axioms W12Marked.injective_on_inner_disc
#print axioms W12Marked.diffHeight_affine
#print axioms W12Marked.diffHeight_reindex
#print axioms W12Marked.line_chart_injective
#print axioms W12Marked.line_chart_avoids_marks
#print axioms W12Marked.exists_maximal_difference
#print axioms W12Marked.irreducible_X_sq_add_one_rat
#print axioms W12Marked.nonsplit_cubic_polynomial_certificate
#print axioms W12Marked.global_scalar_log_cancellation
#print axioms W12Marked.exists_unique_samePoints
#print axioms W12Marked.normalized_laurent_analytic_tail
