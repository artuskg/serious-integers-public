import DirectArrow_Tier1_SkolemPositivity_Row31_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
open NumberField IsDedekindDomain
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

open scoped Classical

/-- The finite-place price of an integral support condition. -/
def radical (n : ℕ) := ∏ p ∈ n.primeFactors, p

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
lemma support_radical {n : ℕ} (hn : 0 < n) (v : FinPlace F)
    (h : (n : 𝓞 F) ∈ v.asIdeal) : (radical n : 𝓞 F) ∈ v.asIdeal := by
  have hd : (n : 𝓞 F) ∣ (radical n : 𝓞 F)^n := by
    rw [← Nat.cast_pow]
    exact Nat.cast_dvd_cast (Nat.dvd_prod_primeFactors_pow_self hn.ne')
  exact v.isPrime.mem_of_pow_mem n (v.asIdeal.mem_of_dvd hd h)

/-- No assumptions about splitting or ramification. Distinct prime ideals
are coprime. The product norm is bounded by the absolute principal norm. -/
theorem log_price {n : ℕ} (hn : 0 < n) (S : Finset (FinPlace F))
    (h : ∀ v ∈ S, (n : 𝓞 F) ∈ v.asIdeal) :
    (∑ v ∈ S, Real.log v.asIdeal.absNorm) / Module.finrank ℚ F ≤ Real.log n := by
  let I := Ideal.span ({(n : 𝓞 F)} : Set (𝓞 F))
  have hd : (∏ v ∈ S, v.asIdeal) ∣ I := by
    apply Finset.prod_dvd_of_coprime
    · intro v _ w _ hne
      exact Ideal.isCoprime_of_isMaximal (fun he => hne (HeightOneSpectrum.ext he))
    · exact fun v hv => Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (h v hv))
  have hp (v : FinPlace F) : 0 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  have hprod := map_dvd Ideal.absNorm hd
  rw [map_prod,show Ideal.absNorm I = n ^ Module.finrank ℚ F by
    unfold I; rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank]] at hprod
  have hle : (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ≤ (n : ℝ) ^ Module.finrank ℚ F := by
    exact_mod_cast Nat.le_of_dvd (by positivity) hprod
  have hlog := Real.log_le_log (Finset.prod_pos fun v _ => hp v) hle
  rw [Real.log_prod (fun v _ => (hp v).ne'), Real.log_pow,mul_comm] at hlog
  exact (div_le_iff₀ (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))).mpr hlog

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    {π : X ⟶ Sp K} {D : Set X} (t : Solvers.Contact π D) (x : X.pt F)

/-- This is a hypothesis on *actual* hits of either solver contact model.
The index n may include a datum-dependent fixed factor. -/
def Supported (n : ℕ) : Prop := ∀ v : FinPlace F, t.hit x v → (n : 𝓞 F) ∈ v.asIdeal

theorem count_radical {n : ℕ} (hn : 0 < n) (h : Supported t x n) :
    t.count x ≤ Real.log (radical n) := by
  have hr : 0 < radical n := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd n) hn
  let I := Ideal.span ({(radical n : 𝓞 F)} : Set (𝓞 F))
  have hnz : I ≠ 0 := by
    exact Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hr.ne')
  have hf : {v : FinPlace F | t.hit x v}.Finite :=
    (Ideal.finite_factors hnz).subset fun v hv => Ideal.dvd_iff_le.mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr (support_radical hn v (h v hv)))
  let S := hf.toFinset
  have hs (v : FinPlace F) : v ∈ S ↔ t.hit x v := hf.mem_toFinset
  unfold Solvers.Contact.count
  rw [finsum_eq_sum_of_support_subset _ (s := S) (by
    intro v hv
    exact (hs v).mpr (by by_contra he; exact hv (ite_eq_right he)))]
  exact (div_le_div_of_nonneg_right (Finset.sum_le_sum fun v hv =>
    le_of_eq (ite_eq_left ((hs v).mp hv))) (Nat.cast_nonneg _)).trans
      (log_price hr S fun v hv => support_radical hn v (h v ((hs v).mp hv)))

theorem count_fixed {B m : ℕ} (hB : 0 < B) (hm : 0 < m)
    (h : Supported t x (B*m)) : t.count x ≤ Real.log B + Real.log m := by
  have hn := Nat.mul_pos hB hm
  have hr : 0 < radical (B*m) := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) hn
  refine (count_radical t x hn h).trans ?_
  rw [← Real.log_mul (by positivity) (by positivity),← Nat.cast_mul]
  exact Real.log_le_log (by positivity) (by
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd (B*m)))

theorem count_one (h : Supported t x 1) : t.count x = 0 := by
  have he (v : FinPlace F) : ¬ t.hit x v := by
    intro hv
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using h v hv))
  simp [Solvers.Contact.count,he]

end Row31.Ladder
end
