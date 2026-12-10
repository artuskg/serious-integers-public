import SkolemProblem
import TorsionConjecture
import LangSilvermanConjecture
import ShafarevichVarieties
import ErdosSzemeredi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-
W6-L5: uncompiled partial direct-archive proof file.

This file includes elementary Skolem reductions, elementary IsCM closure,
removal of OverGround clause (i), a finite polynomial-box count, an explicitly
conditional qualitative Szpiro consequence, and the Erdos-Szemeredi zero-guard
counterexample with its positive finite witness.

It does not claim the Skolem three-core equivalence, the Torsion reduction,
the OverGround regulator implication, or the quantitative Szpiro-to-Count
implication. All five imported archive files are unchanged.
-/


namespace DirectArrowRemaining.Skolem

open SkolemProblem.Arithmetic.Roth.Subspace

/-- The archive's period is unconditionally positive. -/
theorem skolemPeriod_pos (N : ℕ) : 0 < skolemPeriod N := by
  unfold skolemPeriod
  exact Nat.factorial_pos _

/-- Eventual periodicity gives a finite zero test through `B + L`.
The archive uses a strict threshold `B < k`. -/
theorem zerosPeriodicFrom_finite_test
    {f : ℕ → ℤ} {L B : ℕ} (hL : 0 < L)
    (hperiodic : ZerosPeriodicFrom f L B) :
    (∃ k, f k = 0) ↔ ∃ k ≤ B + L, f k = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hsmall : k ≤ B
    · exact ⟨k, by omega, hk⟩
    · let j := B + 1 + (k - (B + 1)) % L
      have hrem : (k - (B + 1)) % L < L := Nat.mod_lt _ hL
      have hjB : B < j := by dsimp [j]; omega
      have hjbound : j ≤ B + L := by dsimp [j]; omega
      have hdecomp : B + 1 + (k - (B + 1)) = k := by omega
      have hmod : j % L = k % L := by
        calc
          j % L = (B + 1 + (k - (B + 1))) % L := by
            simp only [j, Nat.add_mod, Nat.mod_mod]
          _ = k % L := congrArg (fun x : ℕ => x % L) hdecomp
      exact ⟨j, hjbound, (hperiodic k j (by omega) hjB hmod.symm).mp hk⟩
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-- A direct consequence with an enlarged bound; this does not assert
that `skolemExplicit` itself is a zero bound. -/
theorem skolemBound_add_period_of_periodic_explicit
    (h : skolemZerosPeriodic_explicit) :
    SkolemBound (fun N M => skolemExplicit N M + skolemPeriod N) := by
  intro N M c u0 hc hu hz
  rcases h N M c u0 hc hu with ⟨hL, hp⟩
  exact (zerosPeriodicFrom_finite_test hL hp).mp hz

/-- Finite exceptional zeros through the strict periodicity threshold. -/
def earlyZeros (f : ℕ → ℤ) (B : ℕ) : List ℕ :=
  (List.range (B + 1)).filter (fun j => decide (f j = 0))

/-- Progressions are recorded in precisely the `(start, period)` format
used by the archive's `SkolemZeroSet`. -/
def zeroProgressions (f : ℕ → ℤ) (L B : ℕ) : List (ℕ × ℕ) :=
  ((List.range (B + L + 1)).filter
    (fun j => decide (B < j ∧ f j = 0))).map (fun j => (j, L))

/-- The mathematical correctness of an explicit finite-list description.
This theorem does not claim the missing computability proof. -/
theorem zerosPeriodicFrom_zeroSet_description
    {f : ℕ → ℤ} {L B : ℕ} (hL : 0 < L)
    (hperiodic : ZerosPeriodicFrom f L B) (k : ℕ) :
    f k = 0 ↔ k ∈ earlyZeros f B ∨
      ∃ progression ∈ zeroProgressions f L B,
        progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2 := by
  constructor
  · intro hk
    by_cases hsmall : k ≤ B
    · left
      simp only [earlyZeros, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by omega, hk⟩
    · let j := B + 1 + (k - (B + 1)) % L
      have hrem : (k - (B + 1)) % L < L := Nat.mod_lt _ hL
      have hremle : (k - (B + 1)) % L ≤ k - (B + 1) := Nat.mod_le _ _
      have hjB : B < j := by dsimp [j]; omega
      have hjbound : j < B + L + 1 := by dsimp [j]; omega
      have hjk : j ≤ k := by dsimp [j]; omega
      have hdecomp : B + 1 + (k - (B + 1)) = k := by omega
      have hmod : j % L = k % L := by
        calc
          j % L = (B + 1 + (k - (B + 1))) % L := by
            simp only [j, Nat.add_mod, Nat.mod_mod]
          _ = k % L := congrArg (fun x : ℕ => x % L) hdecomp
      have hjzero : f j = 0 :=
        (hperiodic k j (by omega) hjB hmod.symm).mp hk
      right
      refine ⟨(j, L), ?_, hjk, hmod.symm⟩
      apply List.mem_map.mpr
      refine ⟨j, ?_, rfl⟩
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hjbound, hjB, hjzero⟩
  · rintro (hfinite | ⟨progression, hprogression, hstart, hmod⟩)
    · have h : k < B + 1 ∧ f k = 0 := by
        simpa only [earlyZeros, List.mem_filter, List.mem_range, decide_eq_true_eq]
          using hfinite
      exact h.2
    · rcases List.mem_map.mp hprogression with ⟨j, hj, rfl⟩
      have h : j < B + L + 1 ∧ B < j ∧ f j = 0 := by
        simpa only [List.mem_filter, List.mem_range, decide_eq_true_eq] using hj
      exact (hperiodic j k h.2.1 (lt_of_lt_of_le h.2.1 hstart) hmod.symm).mp h.2.2

private theorem zero_exists_iff_description_nonempty
    (Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ))
    (hZ : ∀ (p : List ℤ × List ℤ) (k : ℕ),
      recSeqList p.1 p.2 k = 0 ↔ k ∈ (Z p).1 ∨
        ∃ progression ∈ (Z p).2,
          progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2)
    (p : List ℤ × List ℤ) :
    (∃ k, recSeqList p.1 p.2 k = 0) ↔ (Z p).1 ≠ [] ∨ (Z p).2 ≠ [] := by
  constructor
  · rintro ⟨k, hk⟩
    rcases (hZ p k).mp hk with hfinite | ⟨progression, hmem, _, _⟩
    · left
      intro hempty
      simp only [hempty, List.not_mem_nil] at hfinite
    · right
      intro hempty
      simp only [hempty, List.not_mem_nil] at hmem
  · rintro (hfinite | hprogressions)
    · cases heq : (Z p).1 with
      | nil => exact False.elim (hfinite heq)
      | cons j _js =>
          exact ⟨j, (hZ p j).mpr (Or.inl (by simp only [heq, List.mem_cons_self]))⟩
    · cases heq : (Z p).2 with
      | nil => exact False.elim (hprogressions heq)
      | cons progression _progressions =>
          refine ⟨progression.1, (hZ p progression.1).mpr (Or.inr ?_)⟩
          exact ⟨progression, by simp only [heq, List.mem_cons_self], le_rfl, rfl⟩

/-- Progressions of period zero do not invalidate this existence test:
every recorded progression contains its start. -/
theorem skolemZeroSet_nonempty_criterion (h : SkolemZeroSet) :
    ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧
      ∀ p : List ℤ × List ℤ,
        (∃ k, recSeqList p.1 p.2 k = 0) ↔ (Z p).1 ≠ [] ∨ (Z p).2 ≠ [] := by
  rcases h with ⟨Z, hcomputable, hZ⟩
  exact ⟨Z, hcomputable, zero_exists_iff_description_nonempty Z hZ⟩

/-- The finite-test half of the actual explicit positivity assertion. -/
theorem positivity_explicit_finite_test (h : positivity_explicit)
    (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ)
    (hu : IsSimpleRecurrence k H a u) :
    (∀ m, 0 ≤ u m) ↔ ∀ m ≤ signsExplicit k H, 0 ≤ u m := by
  constructor
  · intro hall m _
    exact hall m
  · exact h.2 k H a u hu

/-- The exact three core propositions occurring in the archive. -/
theorem statement_implies_three_core (h : SkolemProblem.Statement) :
    skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit := by
  rcases h with ⟨_, _, hbound, _, _, hperiodic, hpositive⟩
  exact ⟨hbound, hperiodic, hpositive⟩

end DirectArrowRemaining.Skolem

namespace TorsionConjecture.TorsionPoints

/-- Rational elements satisfy the archive's universal conjugation condition. -/
theorem isCM_rat_direct (q : ℚ) : IsCM (q : AbelianSetting.Algebraic) := by
  refine ⟨(q : AbelianSetting.Algebraic), ?_⟩
  intro e
  simp

/-- Closure under addition for the literal archive predicate. -/
theorem isCM_add_direct {x y : AbelianSetting.Algebraic}
    (hx : IsCM x) (hy : IsCM y) : IsCM (x + y) := by
  rcases hx with ⟨u, hu⟩
  rcases hy with ⟨v, hv⟩
  refine ⟨u + v, ?_⟩
  intro e
  simp only [map_add, hu e, hv e]

/-- Closure under multiplication for the literal archive predicate. -/
theorem isCM_mul_direct {x y : AbelianSetting.Algebraic}
    (hx : IsCM x) (hy : IsCM y) : IsCM (x * y) := by
  rcases hx with ⟨u, hu⟩
  rcases hy with ⟨v, hv⟩
  refine ⟨u * v, ?_⟩
  intro e
  simp only [map_mul, hu e, hv e]

end TorsionConjecture.TorsionPoints

namespace LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron

/-- Increasing the bound preserves the archive's `DegreeBelow`. -/
theorem degreeBelow_mono_direct
    {L K L' : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    [Field L'] [NumberField L'] {g : ℕ}
    (m : TopFormModel L K g) (𝔞 : Set L')
    {H H' : ℝ} (hH : H ≤ H') (h : DegreeBelow m 𝔞 H) :
    DegreeBelow m 𝔞 H' := by
  rcases h with ⟨I, hI, hset, hbound⟩
  exact ⟨I, hI, hset, hbound.trans hH⟩

end LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron

namespace LangSilvermanConjecture.Arithmetic.AbelianHeights.RelativeForm

/-- Increasing the bound preserves the archive's `HeightBelow`. -/
theorem heightBelow_mono_direct
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (ω : TopFormModel K A.functionField A.dim)
    {H H' : ℝ} (hH : H ≤ H') (h : HeightBelow K A ω H) :
    HeightBelow K A ω H' := by
  refine ⟨Neron.degreeBelow_mono_direct ω _ hH h.1, ?_⟩
  intro 𝒩 h𝒩
  exact Neron.degreeBelow_mono_direct ω _ hH (h.2 𝒩 h𝒩)

end LangSilvermanConjecture.Arithmetic.AbelianHeights.RelativeForm

namespace LangSilvermanConjecture.CanonicalHeights

open Arithmetic.AbelianHeights

/-- The archive's `Generates` predicate is monotone in its set argument. -/
theorem generates_mono_direct
    {K : Ground} {A : AbelianVariety K}
    {S T : Set (RationalPoint A)}
    (hST : S ⊆ T) (hS : Generates S) : Generates T := by
  rcases hS with ⟨n, hn, hS⟩
  refine ⟨n, hn, ?_⟩
  intro O hO
  rcases hS O hO with ⟨Q, hQ, hmem⟩
  refine ⟨Q, ?_, hmem⟩
  apply (AddSubgroup.closure_mono ?_) hQ
  rintro _ ⟨P, hP, f, hf, heq⟩
  exact ⟨P, hST hP, f, hf, heq⟩

namespace PolynomialBounds

/-- Increasing the bound preserves the archive's `Over`. -/
theorem over_mono_direct
    {K : Ground} [NumberField K] {A : AbelianVariety K}
    {H H' : ℝ} (hH : H ≤ H') (h : Over A H) : Over A H' := by
  refine ⟨h.1.trans hH, ?_⟩
  intro ω hω
  exact RelativeForm.heightBelow_mono_direct A ω hH (h.2 ω hω)


/-- Pointwise removal of clause (i) using the literal clause (ii). -/
theorem overGround_clause1_of_clause2_at
    {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ}
    (c : Embedding A m) (B : ℕ)
    (h2 : ∀ t : ℝ, Generates {P | c.canon P ≤ t} → Over A (B * t)) :
    ∀ P : RationalPoint A, Generates {P} → Over A (B * c.canon P) := by
  intro P hP
  apply h2 (c.canon P)
  apply generates_mono_direct ?_ hP
  intro Q hQ
  have hQP : Q = P := Set.mem_singleton_iff.mp hQ
  subst Q
  exact le_refl (c.canon P)

/-- Uniform version, with the archive's exact bound supplied by `ForAllData`. -/
theorem overGround_clause1_of_clause2
    (h2 : ForAllData fun {_ _ A _} c B => A.dim ≠ 0 →
      ∀ t : ℝ, Generates {P | c.canon P ≤ t} → Over A (B * t)) :
    ForAllData fun {_ _ A _} c B => A.dim ≠ 0 →
      ∀ P, Generates {P} → Over A (B * c.canon P) := by
  intro K _ A m c hdim
  exact overGround_clause1_of_clause2_at c _ (h2 K A m c hdim)

/-- Removing only clause (i) is an unconditional exact archive equivalence. -/
theorem overGround_iff_clause2_and_clause3 :
    OverGround ↔
      ForAllData fun {_ _ A _} c B => A.dim ≠ 0 →
        (∀ t : ℝ, Generates {P | c.canon P ≤ t} → Over A (B * t)) ∧
        ∀ (r : ℕ) (P : Fin r → RationalPoint A), LinearIndependent ℤ P →
          Generates (Set.range P) → Over A ((B * r) ^ r * c.reg P) := by
  constructor
  · intro h K _ A m c hdim
    exact (h K A m c hdim).2
  · intro h K _ A m c hdim
    rcases h K A m c hdim with ⟨h2, h3⟩
    exact ⟨overGround_clause1_of_clause2_at c _ h2, h2, h3⟩

end PolynomialBounds
end LangSilvermanConjecture.CanonicalHeights

namespace ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase

open MvPolynomial NumberField IsDedekindDomain Module

/-- A concrete polynomial box has at most `V.card ^ D.card` elements. -/
theorem mvPolynomial_finite_coefficient_box
    {K : Type} [CommSemiring K] {n : ℕ}
    (D : Finset (Fin n →₀ ℕ)) (V : Finset K) :
    ∃ T : Finset (MvPolynomial (Fin n) K), T.card ≤ V.card ^ D.card ∧
      ∀ F : MvPolynomial (Fin n) K, F.support ⊆ D →
        (∀ α ∈ D, F.coeff α ∈ V) → F ∈ T := by
  classical
  let P := {F : MvPolynomial (Fin n) K //
    F.support ⊆ D ∧ ∀ α ∈ D, F.coeff α ∈ V}
  let encode : P → ({α // α ∈ D} → {x // x ∈ V}) :=
    fun F α => ⟨F.1.coeff α.1, F.2.2 α.1 α.2⟩
  have hencode : Function.Injective encode := by
    intro F G hFG
    apply Subtype.ext
    apply MvPolynomial.ext
    intro α
    by_cases hα : α ∈ D
    · exact congrArg Subtype.val (congrFun hFG ⟨α, hα⟩)
    · have hF : α ∉ F.1.support := fun h => hα (F.2.1 h)
      have hG : α ∉ G.1.support := fun h => hα (G.2.1 h)
      exact (Finsupp.notMem_support_iff.mp hF).trans
        (Finsupp.notMem_support_iff.mp hG).symm
  let : Finite P := Finite.of_injective encode hencode
  let : Fintype P := Fintype.ofFinite P
  refine ⟨Finset.univ.image (fun F : P => F.1), ?_, ?_⟩
  · calc
      (Finset.univ.image (fun F : P => F.1)).card ≤
          (Finset.univ : Finset P).card := Finset.card_image_le
      _ = Fintype.card P := Finset.card_univ
      _ ≤ Fintype.card ({α // α ∈ D} → {x // x ∈ V}) :=
        Fintype.card_le_of_injective encode hencode
      _ = V.card ^ D.card := by simp
  · intro F hsupport hcoeff
    exact Finset.mem_image.mpr
      ⟨⟨F, hsupport, hcoeff⟩, Finset.mem_univ _, rfl⟩

/--
A qualitative direct consequence of `Szpiro` once finite coefficient-height
boxes and a finite monomial-support box are supplied. This is not `Count`:
there is no claimed uniform exponential estimate here.
-/
theorem shafarevich_finite_representatives_of_szpiro_and_boxes
    (hSzpiro : Szpiro) {n d : ℕ} (hd : 3 ≤ d)
    (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (D : Finset (Fin n →₀ ℕ))
    (hD : ∀ F : MvPolynomial (Fin n) K, F.IsHomogeneous d →
      ∀ (a : Kˣ) (g : GL (Fin n) K),
        (C (a : K) * subst g.val F).support ⊆ D)
    (hcoeff : ∀ H : ℝ, ∃ V : Finset K,
      ∀ x : K, Height.logHeight₁ x ≤ H → x ∈ V) :
    ∃ T : Finset (MvPolynomial (Fin n) K),
      ∀ F : MvPolynomial (Fin n) K, F.IsHomogeneous d →
        (∀ v ∉ S, Quantitative.GoodReduction v F) →
        ∃ (a : Kˣ) (g : GL (Fin n) K), C (a : K) * subst g.val F ∈ T := by
  classical
  rcases hSzpiro with ⟨G, _, hG⟩
  obtain ⟨V, hV⟩ := hcoeff ((2 * finrank ℚ K) ^ G (n + d) * cond S)
  obtain ⟨T, _, hT⟩ := mvPolynomial_finite_coefficient_box D V
  refine ⟨T, ?_⟩
  intro F hF hgood
  obtain ⟨a, g, hheight⟩ := hG n d hd K S F hF hgood
  refine ⟨a, g, hT _ (hD F hF a g) ?_⟩
  intro α _
  exact hV _ (hheight α)

end ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase

namespace DirectArrowRemaining

open scoped Pointwise Classical

private theorem natIntervalQ_card (N : ℕ) :
    ((Finset.range N).image (fun i : ℕ => (i : ℚ) + 1)).card = N := by
  have hi : Function.Injective (fun i : ℕ => (i : ℚ) + 1) := by
    intro i j h
    exact_mod_cast (add_right_cancel h)
  simpa only [Finset.card_range] using
    Finset.card_image_of_injective (Finset.range N) hi

private theorem natIntervalQ_add_card (N : ℕ) (hN : 1 ≤ N) :
    (((Finset.range N).image (fun i : ℕ => (i : ℚ) + 1)) +
      ((Finset.range N).image (fun i : ℕ => (i : ℚ) + 1))).card = 2 * N - 1 := by
  have heq :
      ((Finset.range N).image (fun i : ℕ => (i : ℚ) + 1)) +
        ((Finset.range N).image (fun i : ℕ => (i : ℚ) + 1)) =
        (Finset.range (2 * N - 1)).image (fun i : ℕ => (i : ℚ) + 2) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      have hi' : i < N := Finset.mem_range.mp hi
      have hj' : j < N := Finset.mem_range.mp hj
      refine Finset.mem_image.mpr ⟨i + j, Finset.mem_range.mpr (by omega), ?_⟩
      push_cast
      ring
    · intro hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk' : k < 2 * N - 1 := Finset.mem_range.mp hk
      by_cases hkN : k < N
      · refine Finset.mem_add.mpr ⟨(k : ℚ) + 1,
          Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkN, rfl⟩, 1, ?_, ?_⟩
        · exact Finset.mem_image.mpr
            ⟨0, Finset.mem_range.mpr (by omega), by norm_num⟩
        · ring
      · have hi : N - 1 < N := by omega
        have hj : k - (N - 1) < N := by omega
        have hij : (N - 1) + (k - (N - 1)) = k := by omega
        refine Finset.mem_add.mpr ⟨((N - 1 : ℕ) : ℚ) + 1,
          Finset.mem_image.mpr ⟨N - 1, Finset.mem_range.mpr hi, rfl⟩,
          ((k - (N - 1) : ℕ) : ℚ) + 1,
          Finset.mem_image.mpr ⟨k - (N - 1), Finset.mem_range.mpr hj, rfl⟩, ?_⟩
        have hc : ((N - 1 : ℕ) : ℚ) + ((k - (N - 1) : ℕ) : ℚ) = (k : ℚ) := by
          exact_mod_cast hij
        linarith
  rw [heq]
  have hi : Function.Injective (fun i : ℕ => (i : ℚ) + 2) := by
    intro i j h
    exact_mod_cast (add_right_cancel h)
  simpa only [Finset.card_range] using
    Finset.card_image_of_injective (Finset.range (2 * N - 1)) hi

private theorem natIntervalQ_mul_zero_card (N : ℕ) (hN : 1 ≤ N) :
    (((Finset.range N).image (fun i : ℕ => (i : ℚ) + 1)) * {0}).card = 1 := by
  have heq : ((Finset.range N).image (fun i : ℕ => (i : ℚ) + 1)) * {0} =
      ({0} : Finset ℚ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, _, b, hb, hab⟩ := Finset.mem_mul.mp hx
      have hb' : b = 0 := Finset.mem_singleton.mp hb
      subst b
      simpa only [mul_zero, Finset.mem_singleton] using hab.symm
    · intro hx
      have hx' : x = 0 := Finset.mem_singleton.mp hx
      subst x
      refine Finset.mem_mul.mpr ⟨1, ?_, 0, by simp, by norm_num⟩
      exact Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr (by omega), by norm_num⟩
  rw [heq, Finset.card_singleton]

private theorem zero_guard_real_bounds (N : ℕ) (hN : 4 ≤ N) :
    ((2 * N - 1 : ℕ) : ℝ) ≤
      (N : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(1 / (1 + 1) : ℝ)) ∧
    (1 : ℝ) ≤ (N : ℝ) * 1 * (N : ℝ) ^ (-(1 / (1 + 1) : ℝ)) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hN0
  have hs2 : 2 ≤ Real.sqrt (N : ℝ) := by
    have hm := Real.sqrt_le_sqrt hN4
    norm_num at hm
    exact hm
  have hsne : Real.sqrt (N : ℝ) ≠ 0 := by linarith
  have hpow : (N : ℝ) ^ (-(1 / (1 + 1) : ℝ)) =
      (Real.sqrt (N : ℝ))⁻¹ := by
    have hhalf : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
    rw [hhalf, Real.rpow_neg hN0, ← Real.sqrt_eq_rpow]
  have hdiv : (N : ℝ) * (Real.sqrt (N : ℝ))⁻¹ = Real.sqrt (N : ℝ) := by
    rw [← div_eq_mul_inv]
    apply (div_eq_iff hsne).mpr
    simpa only [pow_two] using hs.symm
  simp only [hpow]
  constructor
  · calc
      ((2 * N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        exact_mod_cast (Nat.sub_le (2 * N) 1)
      _ ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hs2 hN0
      _ = (N : ℝ) * (N : ℝ) * (Real.sqrt (N : ℝ))⁻¹ := by
        rw [mul_assoc, hdiv]
  · rw [mul_one, hdiv]
    linarith

/-- The interval counterexample fails both strict bounds for every N at least four. -/
theorem sumProduct_zero_C_counterexample (N : ℕ) (hN : 4 ≤ N) :
    let A : Finset ℚ := (Finset.range N).image (fun i : ℕ => (i : ℚ) + 1)
    ¬ ((A.card * A.card : ℝ) * (N : ℝ) ^ (-(1 / (1 + 1) : ℝ)) < (A + A).card ∨
      (A.card * ({0} : Finset ℚ).card : ℝ) *
        (N : ℝ) ^ (-(1 / (1 + 1) : ℝ)) < (A * {0}).card) := by
  dsimp only
  simp only [natIntervalQ_card, natIntervalQ_add_card N (by omega),
    natIntervalQ_mul_zero_card N (by omega), Finset.card_singleton]
  intro h
  have hb := zero_guard_real_bounds N hN
  rcases h with h | h
  · exact (not_lt_of_ge hb.1) h
  · exact (not_lt_of_ge hb.2) (by simpa only [Nat.cast_one] using h)

/-- Deleting only the zero exclusion for C makes the universal archive formula false. -/
theorem sumProductWith_without_zero_C_false (N₀ : ℕ → ℕ → ℕ) :
    ¬ (∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty →
        (0 : F) ∉ A → A.card ≤ N → B.card ≤ N → C.card ≤ N → N₀ d n ≤ N →
        (A.card * B.card : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < (A + B).card ∨
        (A.card * C.card : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < (A * C).card) := by
  intro h
  let N : ℕ := max 4 (N₀ 1 1)
  let A : Finset ℚ := (Finset.range N).image (fun i : ℕ => (i : ℚ) + 1)
  have hN : 4 ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := by omega
  have hthreshold : N₀ 1 1 ≤ N := le_max_right _ _
  have hcard : A.card = N := natIntervalQ_card N
  have hsum : (A + A).card = 2 * N - 1 := natIntervalQ_add_card N hN1
  have hprod : (A * {0}).card = 1 := natIntervalQ_mul_zero_card N hN1
  have hne : A.Nonempty := by
    refine ⟨1, Finset.mem_image.mpr ?_⟩
    exact ⟨0, Finset.mem_range.mpr (by omega), by norm_num⟩
  have hz : (0 : ℚ) ∉ A := by
    intro hz
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    have hi0 : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
    linarith
  have hbad := h 1 1 ℚ (by simp) A A {0} N hne hne (by simp) hz
    (by omega) (by omega) (by simpa using hN1) hthreshold
  have hbounds := zero_guard_real_bounds N hN
  rcases hbad with hbad | hbad
  · apply not_lt_of_ge hbounds.1
    convert hbad using 1
    · rw [hcard]; simp
    · congr 1
      convert hsum.symm
  · apply not_lt_of_ge hbounds.2
    convert hbad using 1
    · rw [hcard, Finset.card_singleton]; simp
    · convert (show (1 : ℝ) = ((A * {0}).card : ℝ) by exact_mod_cast hprod.symm)

/-- A direct, finite witness for the nonzero guard and small sum/product sets. -/
theorem one_two_guard_and_cardinalities :
    (0 : ℚ) ∉ ({1, 2} : Finset ℚ) ∧
      (({1, 2} : Finset ℚ) + {1, 2}).card = 3 ∧
      (({1, 2} : Finset ℚ) * {1, 2}).card = 3 := by
  have hs : ({1, 2} : Finset ℚ) + {1, 2} = {2, 3, 4} := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_add.mpr ⟨1, by norm_num, 1, by norm_num, by norm_num⟩
      · exact Finset.mem_add.mpr ⟨1, by norm_num, 2, by norm_num, by norm_num⟩
      · exact Finset.mem_add.mpr ⟨2, by norm_num, 2, by norm_num, by norm_num⟩
  have hm : ({1, 2} : Finset ℚ) * {1, 2} = {1, 2, 4} := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_mul.mpr ⟨1, by norm_num, 1, by norm_num, by norm_num⟩
      · exact Finset.mem_mul.mpr ⟨1, by norm_num, 2, by norm_num, by norm_num⟩
      · exact Finset.mem_mul.mpr ⟨2, by norm_num, 2, by norm_num, by norm_num⟩
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [hs]
    norm_num
  · rw [hm]
    norm_num

/-- All literal ThreeSets input hypotheses hold for A = B = C = {1,2}. -/
theorem threeSets_nonvacuous_inputs :
    ∃ N : ℕ,
      Module.finrank ℚ ℚ ≤ 1 ∧
      ({1, 2} : Finset ℚ).Nonempty ∧
      (0 : ℚ) ∉ ({1, 2} : Finset ℚ) ∧
      ({1, 2} : Finset ℚ).card ≤ N ∧
      ErdosSzemeredi.AbcStatement.tower 9 (10 ^ 9 * (1 + 1) ^ 2 + 1) ≤ N := by
  let t := ErdosSzemeredi.AbcStatement.tower 9 (10 ^ 9 * (1 + 1) ^ 2 + 1)
  refine ⟨max 2 t, by simp, by norm_num, by norm_num, ?_, le_max_right _ _⟩
  have hc : ({1, 2} : Finset ℚ).card = 2 := by norm_num
  rw [hc]
  exact le_max_left _ _


end DirectArrowRemaining

-- Axiom inspection for every theorem declared in this file.
#print axioms DirectArrowRemaining.Skolem.skolemPeriod_pos
#print axioms DirectArrowRemaining.Skolem.zerosPeriodicFrom_finite_test
#print axioms DirectArrowRemaining.Skolem.skolemBound_add_period_of_periodic_explicit
#print axioms DirectArrowRemaining.Skolem.zerosPeriodicFrom_zeroSet_description
#print axioms DirectArrowRemaining.Skolem.zero_exists_iff_description_nonempty
#print axioms DirectArrowRemaining.Skolem.skolemZeroSet_nonempty_criterion
#print axioms DirectArrowRemaining.Skolem.positivity_explicit_finite_test
#print axioms DirectArrowRemaining.Skolem.statement_implies_three_core
#print axioms TorsionConjecture.TorsionPoints.isCM_rat_direct
#print axioms TorsionConjecture.TorsionPoints.isCM_add_direct
#print axioms TorsionConjecture.TorsionPoints.isCM_mul_direct
#print axioms LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.degreeBelow_mono_direct
#print axioms LangSilvermanConjecture.Arithmetic.AbelianHeights.RelativeForm.heightBelow_mono_direct
#print axioms LangSilvermanConjecture.CanonicalHeights.generates_mono_direct
#print axioms LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.over_mono_direct
#print axioms LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.overGround_clause1_of_clause2_at
#print axioms LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.overGround_clause1_of_clause2
#print axioms LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.overGround_iff_clause2_and_clause3
#print axioms ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.mvPolynomial_finite_coefficient_box
#print axioms ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.shafarevich_finite_representatives_of_szpiro_and_boxes
#print axioms DirectArrowRemaining.natIntervalQ_card
#print axioms DirectArrowRemaining.natIntervalQ_add_card
#print axioms DirectArrowRemaining.natIntervalQ_mul_zero_card
#print axioms DirectArrowRemaining.zero_guard_real_bounds
#print axioms DirectArrowRemaining.sumProduct_zero_C_counterexample
#print axioms DirectArrowRemaining.sumProductWith_without_zero_C_false
#print axioms DirectArrowRemaining.one_two_guard_and_cardinalities
#print axioms DirectArrowRemaining.threeSets_nonvacuous_inputs
