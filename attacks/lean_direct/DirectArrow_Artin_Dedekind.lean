import ArtinHolomorphy
import DedekindConjecture

open NumberField IsDedekindDomain Filter Asymptotics
open scoped Topology

noncomputable section

namespace ArtinDedekind

variable (K : Type) [Field K] [NumberField K]

/-- Absolute convergence on the half-plane in the two archive statements. -/
theorem dedekindZeta_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) s := by
  let c : ℕ → ℝ := fun n ↦ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
  have hlim : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.Icc 1 n, c j) / n)
      atTop (𝓝 (dedekindZeta_residue K)) := by
    apply ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
    intro n
    simp only [Function.comp_apply, Nat.cast_le, c, ← Nat.cast_sum]
    congr 2
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hh := LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := c)
    (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hlim))
    (fun n ↦ Nat.cast_nonneg _) zero_le_one hs
  simpa [c] using hh

def idealTerm (s : ℂ) (I : Ideal (𝓞 K)) : ℂ := (Ideal.absNorm I : ℂ) ^ (-s)

theorem idealTerm_mul (s : ℂ) (I J : Ideal (𝓞 K)) :
    idealTerm K s (I * J) = idealTerm K s I * idealTerm K s J := by
  simp only [idealTerm, map_mul, Nat.cast_mul]
  exact_mod_cast Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (Ideal.absNorm I))
    (Nat.cast_nonneg (Ideal.absNorm J)) (-s)

/-- Grouping integral ideals by absolute norm recovers the archived Dirichlet series. -/
theorem idealTerm_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (idealTerm K s) (dedekindZeta K s) := by
  classical
  let N := (Ideal.absNorm : Ideal (𝓞 K) →*₀ ℕ)
  let a : ℕ → ℂ := fun n ↦ Nat.card {I : Ideal (𝓞 K) // N I = n}
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hterm (n : ℕ) : LSeries.term a s n = a n * (n : ℂ) ^ (-s) := by
    by_cases hn : n = 0
    · simp [hn, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
    · simp [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]
  have hnorm (n : ℕ) :
      ∑' I : {I : Ideal (𝓞 K) // N I = n}, ‖idealTerm K s I‖ = ‖LSeries.term a s n‖ := by
    simp only [idealTerm, show ∀ I : {I : Ideal (𝓞 K) // N I = n}, Ideal.absNorm I.1 = n from
      fun I ↦ I.2, tsum_const, hterm, norm_mul, a, Complex.norm_natCast, nsmul_eq_mul]
  have hsum : Summable (fun I ↦ ‖idealTerm K s I‖) := by
    apply (Equiv.sigmaFiberEquiv N).summable_iff.mp
    apply (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).2
    constructor
    · intro n
      let : Finite {I : Ideal (𝓞 K) // N I = n} := Ideal.finite_setOfPred_absNorm_eq n
      exact Summable.of_finite
    · simpa only [Equiv.sigmaFiberEquiv_apply, hnorm] using (dedekindZeta_summable K hs).norm
  have grouped := hsum.of_norm.hasSum.tsum_fiberwise N
  have fiber (n : ℕ) : (∑' I : N ⁻¹' {n}, idealTerm K s I) = LSeries.term a s n := by
    change (∑' I : {I : Ideal (𝓞 K) // N I = n}, idealTerm K s I) = _
    simp only [idealTerm, show ∀ I : {I : Ideal (𝓞 K) // N I = n}, Ideal.absNorm I.1 = n from
      fun I ↦ I.2, tsum_const, hterm, a, nsmul_eq_mul]
  simp only [fiber] at grouped
  change HasSum _ (∑' n, LSeries.term a s n)
  rw [grouped.tsum_eq]
  exact hsum.of_norm.hasSum

/-- The ideal series with the multiples of the primes in `S` removed. -/
def sieveTerm (s : ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (𝓞 K)) : ℂ :=
  open Classical in
  if ∀ v ∈ S, ¬ v.asIdeal ∣ I then idealTerm K s I else 0

theorem sieveTerm_norm_le (s : ℂ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Ideal (𝓞 K)) : ‖sieveTerm K s S I‖ ≤ ‖idealTerm K s I‖ := by
  unfold sieveTerm
  split_ifs <;> simp

theorem sieveTerm_mul_prime (s : ℂ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (p : HeightOneSpectrum (𝓞 K)) (hp : p ∉ S) (I : Ideal (𝓞 K)) :
    sieveTerm K s S (p.asIdeal * I) = idealTerm K s p.asIdeal * sieveTerm K s S I := by
  have h : (∀ v ∈ S, ¬ v.asIdeal ∣ p.asIdeal * I) ↔ (∀ v ∈ S, ¬ v.asIdeal ∣ I) := by
    constructor
    · intro h v hv hd
      exact h v hv (dvd_mul_of_dvd_right hd _)
    · intro h v hv hd
      exact h v hv ((v.isCoprime_of_ne p (fun e ↦ hp (e ▸ hv))).dvd_of_dvd_mul_left hd)
  by_cases ht : ∀ v ∈ S, ¬ v.asIdeal ∣ I
  · simp only [sieveTerm, ite_eq_left ht, ite_eq_left (h.mpr ht), idealTerm_mul]
  · simp only [sieveTerm, ite_eq_right ht, ite_eq_right (mt h.mp ht), mul_zero]

theorem sieve_partial_product {s : ℂ} (hs : 1 < s.re) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑' I, sieveTerm K s S I =
      dedekindZeta K s * ∏ v ∈ S, (1 - idealTerm K s v.asIdeal) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [sieveTerm] using (idealTerm_hasSum K hs).tsum_eq
  | @insert p S hp ih =>
    let removed : Ideal (𝓞 K) → ℂ := fun I ↦ if p.asIdeal ∣ I then sieveTerm K s S I else 0
    have hinj : Function.Injective (p.asIdeal * ·) := mul_right_injective₀ p.ne_bot
    have hrem : ∑' I, removed I = idealTerm K s p.asIdeal * ∑' I, sieveTerm K s S I := by
      rw [← hinj.tsum_eq (f := removed) (by
        intro I hI
        by_contra! h
        apply hI
        have hd : ¬p.asIdeal ∣ I := fun ⟨J, hJ⟩ ↦ h ⟨J, hJ.symm⟩
        simp [removed, hd]), ← tsum_mul_left]
      apply tsum_congr
      intro I
      simp [removed, sieveTerm_mul_prime K s S p hp]
    have hsplit (I : Ideal (𝓞 K)) :
        sieveTerm K s (insert p S) I + removed I = sieveTerm K s S I := by
      by_cases h : p.asIdeal ∣ I <;> simp [sieveTerm, removed, h]
    have hnorm := (idealTerm_hasSum K hs).summable.norm
    have hu := hnorm.of_norm_bounded (sieveTerm_norm_le K s (insert p S))
    have hr : Summable removed := hnorm.of_norm_bounded fun I ↦ by
      by_cases hd : p.asIdeal ∣ I <;> simp [removed, hd, sieveTerm_norm_le]
    have he := hu.tsum_add hr
    simp only [hsplit, hrem] at he
    rw [Finset.prod_insert hp, mul_left_comm, ← ih]
    linear_combination -he

theorem dedekindZeta_eulerProduct {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦ (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (dedekindZeta K s) := by
  classical
  have hlim : Tendsto (fun S ↦ ∑' I, sieveTerm K s S I) atTop (𝓝 1) := by
    let limit : Ideal (𝓞 K) → ℂ := fun I ↦ if I = 1 then 1 else 0
    have ht : ∑' I, limit I = 1 := by simp [limit]
    rw [← ht]
    apply tendsto_tsum_of_dominated_convergence (idealTerm_hasSum K hs).summable.norm
    · intro I
      apply tendsto_const_nhds.congr'
      by_cases hI : I = 1
      · subst I
        exact Eventually.of_forall fun S ↦ by
          have h : ∀ v ∈ S, ¬v.asIdeal ∣ (1 : Ideal (𝓞 K)) := fun v _ ↦ v.prime.not_dvd_one
          simp only [sieveTerm, ite_eq_left h, limit, ite_eq_left rfl, idealTerm, map_one, Nat.cast_one,
            Complex.one_cpow]
      by_cases hz : I = 0
      · subst I
        have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
        exact Eventually.of_forall fun S ↦ by simp [sieveTerm, idealTerm, limit, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
      obtain ⟨P, hP, hdiv⟩ := WfDvdMonoid.exists_irreducible_factor
        (show ¬IsUnit I from fun hu ↦ hI ((Ideal.isUnit_iff.mp hu).trans Ideal.one_eq_top.symm)) hz
      let p := HeightOneSpectrum.ofPrime hP.prime
      filter_upwards [eventually_ge_atTop ({p} : Finset _)] with S hS
      have hm : p ∈ S := hS (Finset.mem_singleton_self _)
      have he : ¬∀ v ∈ S, ¬v.asIdeal ∣ I := fun h ↦ h p hm hdiv
      simp only [sieveTerm, limit, ite_eq_right hI, ite_eq_right he]
    · exact Eventually.of_forall (sieveTerm_norm_le K s)
  simp only [sieve_partial_product K hs] at hlim
  have hζ : dedekindZeta K s ≠ 0 := by
    intro hz
    simp [hz] at hlim
  have hprod := (tendsto_const_nhds (x := dedekindZeta K s)).div hlim one_ne_zero
  change Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) ↦
    ∏ p ∈ S, (1 - idealTerm K s p.asIdeal)⁻¹) atTop _
  change Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) ↦ dedekindZeta K s /
    (dedekindZeta K s * ∏ p ∈ S, (1 - idealTerm K s p.asIdeal))) atTop _ at hprod
  simpa [div_eq_mul_inv, hζ, Finset.prod_inv_distrib, mul_assoc, mul_left_comm, mul_comm] using hprod

section RelativeEulerProduct

variable (k E : Type) [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]

/-- Partition the nonzero primes upstairs by their unique contraction. -/
def primesAboveEquiv :
    (Σ v : HeightOneSpectrum (𝓞 k), v.asIdeal.primesOver (𝓞 E)) ≃ HeightOneSpectrum (𝓞 E) where
  toFun w := ⟨w.2.1, w.2.2.1, Ideal.ne_bot_of_mem_primesOver w.1.ne_bot w.2.2⟩
  invFun w := ⟨w.under (𝓞 k), w.asIdeal, w.isPrime, ⟨rfl⟩⟩
  left_inv := by
    rintro ⟨v, Q, hQ, ho⟩
    rcases v with ⟨p, hp, hp0⟩
    have hv : p = Q.under (𝓞 k) := ho.over
    subst p
    rfl
  right_inv _ := rfl

/-- Euler factors for a number field extension, indexed by the primes of its base. -/
theorem dedekindZeta_relative_eulerProduct {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 k) ↦
      ∏ w : v.asIdeal.primesOver (𝓞 E), (1 - (Ideal.absNorm w.1 : ℂ) ^ (-s))⁻¹)
      (dedekindZeta E s) := by
  have h := (primesAboveEquiv k E).hasProd_iff.mpr (dedekindZeta_eulerProduct E hs)
  exact h.sigma fun v ↦ hasProd_fintype _

end RelativeEulerProduct

section LocalFactor

open ArtinHolomorphy.ArtinLSeries
open scoped Pointwise

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]

local instance integerSmulComm (k E : Type) [Field k] [Field E] [Algebra k E] :
    SMulCommClass Gal(E/k) (𝓞 k) (𝓞 E) where
  smul_comm g a x := by
    apply Subtype.ext
    change g (algebraMap k E (a : k) * (x : E)) = algebraMap k E (a : k) * g (x : E)
    rw [map_mul, g.commutes]

/-- A single prime and arithmetic Frobenius lift can be used for every representation. -/
structure LocalData (v : HeightOneSpectrum (𝓞 k)) (E : Type) [Field E] [NumberField E]
    [Algebra k E] where
  prime : Ideal (𝓞 E)
  isPrime : prime.IsPrime
  under_eq : prime.under (𝓞 k) = v.asIdeal
  frob : Gal(E/k)
  isFrob : IsArithFrobAt (𝓞 k) frob prime

theorem localData_nonempty [IsGalois k E] (v : HeightOneSpectrum (𝓞 k)) :
    Nonempty (LocalData v E) := by
  let Q := Classical.arbitrary (v.asIdeal.primesOver (𝓞 E))
  have hQ : Q.1.under (𝓞 k) = v.asIdeal := Q.2.2.over.symm
  have hQp : Q.1.IsPrime := Q.2.1
  have hQo : Q.1.LiesOver v.asIdeal := Q.2.2
  have hQm : Q.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q.1 v.asIdeal
  have : Finite ((𝓞 E) ⧸ Q.1) := inferInstance
  have := IsGaloisGroup.of_isFractionRing Gal(E/k) (𝓞 k) (𝓞 E) k E
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 k) Gal(E/k) Q.1
  exact ⟨Q.1, hQp, hQ, σ, hσ⟩

variable {v : HeightOneSpectrum (𝓞 k)} (D : LocalData v E)
variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gal(E/k) V)

omit [NumberField k] in
theorem frobenius_preserves_invariants (x : V) (hx : x ∈ inertiaInvariants ρ D.prime) :
    ρ D.frob x ∈ inertiaInvariants ρ D.prime := by
  have := D.isPrime
  have hσ := D.isFrob.mem_stabilizer
  have hstab : D.frob⁻¹ • D.prime = D.prime := (MulAction.stabilizer Gal(E/k) D.prime).inv_mem hσ
  intro i
  have hconj : D.frob⁻¹ * i.1 * D.frob ∈ D.prime.inertia Gal(E/k) := by
    have heq := Ideal.inertia_smul D.frob⁻¹ D.prime
    rw [hstab] at heq
    apply (SetLike.ext_iff.mp heq _).mpr
    exact ⟨i, i.2, by simp⟩
  have he := hx (⟨_, hconj⟩ : D.prime.inertia Gal(E/k))
  change ρ (D.frob⁻¹ * i.1 * D.frob) x = x at he
  change ρ i.1 (ρ D.frob x) = ρ D.frob x
  calc
    _ = ρ D.frob (ρ (D.frob⁻¹ * i.1 * D.frob) x) := by
      simp only [← Module.End.mul_apply, ← map_mul]
      simp [mul_assoc]
    _ = _ := congrArg (ρ D.frob) he

def frobeniusOnInertia : Module.End ℂ (inertiaInvariants ρ D.prime) :=
  (ρ D.frob).restrict (frobenius_preserves_invariants D ρ)

def factor (z : ℂ) : ℂ := LinearMap.det (1 - z • frobeniusOnInertia D ρ)

omit [NumberField k] in
theorem isEulerFactor_factor : IsEulerFactor ρ v (factor D ρ) := by
  refine ⟨D.prime, D.isPrime, D.under_eq, D.frob, ?_, frobeniusOnInertia D ρ, fun _ ↦ rfl, fun _ ↦ rfl⟩
  intro x
  have h := D.isFrob x
  change D.frob • x - x ^ Nat.card ((𝓞 k) ⧸ D.prime.under (𝓞 k)) ∈ D.prime at h
  rwa [D.under_eq] at h

end LocalFactor

section Factorization

open ArtinHolomorphy.ArtinLSeries

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]
variable {v : HeightOneSpectrum (𝓞 k)} (D : LocalData v E)
variable {U W V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V] [Module ℂ V]
variable (τ : Representation ℂ Gal(E/k) U) (μ : Representation ℂ Gal(E/k) W)
  (ρ : Representation ℂ Gal(E/k) V)
variable (e : (U × W) ≃ₗ[ℂ] V)
  (he : ∀ (g : Gal(E/k)) (u : U) (w : W), e (τ g u, μ g w) = ρ g (e (u, w)))

/-- Taking inertia invariants commutes with an equivariant direct sum. -/
def inertiaProdEquiv :
    (inertiaInvariants τ D.prime × inertiaInvariants μ D.prime) ≃ₗ[ℂ]
      inertiaInvariants ρ D.prime := by
  let incl := (inertiaInvariants τ D.prime).subtype.prodMap (inertiaInvariants μ D.prime).subtype
  let f := (e.toLinearMap.comp incl).codRestrict (inertiaInvariants ρ D.prime) (by
    intro x i
    change ρ i.1 (e (x.1.1, x.2.1)) = e (x.1.1, x.2.1)
    rw [← he, show τ i.1 x.1.1 = x.1.1 from x.1.2 i,
      show μ i.1 x.2.1 = x.2.1 from x.2.2 i])
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    have hp : (x.1.1, x.2.1) = (y.1.1, y.2.1) := e.injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
  · intro y
    let x := e.symm y.1
    have hx : e x = y.1 := e.apply_symm_apply _
    have hi (i : D.prime.inertia Gal(E/k)) : (τ i.1 x.1, μ i.1 x.2) = x := by
      apply e.injective
      rw [he, Prod.mk.eta, hx]
      exact y.2 i
    exact ⟨(⟨x.1, fun i ↦ congrArg Prod.fst (hi i)⟩,
      ⟨x.2, fun i ↦ congrArg Prod.snd (hi i)⟩), Subtype.ext hx⟩

include e he in
omit [NumberField k] in
theorem factor_of_equivariant_prod [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] (z : ℂ) :
    factor D ρ z = factor D τ z * factor D μ z := by
  let eI := inertiaProdEquiv D τ μ ρ e he
  let A := (1 - z • frobeniusOnInertia D τ).prodMap (1 - z • frobeniusOnInertia D μ)
  have hact (x) : eI (A x) = (1 - z • frobeniusOnInertia D ρ) (eI x) := by
    apply Subtype.ext
    change e (x.1.1 - z • τ D.frob x.1.1, x.2.1 - z • μ D.frob x.2.1) =
      e (x.1.1, x.2.1) - z • ρ D.frob (e (x.1.1, x.2.1))
    rw [← he]
    exact (map_sub e (x.1.1, x.2.1) (z • (τ D.frob x.1.1, μ D.frob x.2.1))).trans
      (congrArg (e (x.1.1, x.2.1) - ·) (map_smul e z _))
  have hconj : eI.toLinearMap ∘ₗ A ∘ₗ eI.symm.toLinearMap = 1 - z • frobeniusOnInertia D ρ := by
    ext x : 1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hact, LinearEquiv.apply_symm_apply]
  unfold factor
  rw [← hconj, LinearMap.det_conj, LinearMap.det_prodMap]

end Factorization

section Maschke

open ArtinHolomorphy.ArtinLSeries

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]
variable (D : ∀ v : HeightOneSpectrum (𝓞 k), LocalData v E)

def HasEntireProduct {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gal(E/k) V) :
    Prop := ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v ↦ (factor (D v) ρ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)

/-- Maschke induction upgrades the archived irreducible assertion to every representation
whose only globally fixed vector is zero, with the same lifts at all primes. -/
theorem artin_entire_of_no_fixed [IsGalois k E] (h : ArtinHolomorphy.Statement)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(E/k) V) (hfixed : ∀ x : V, (∀ g, ρ g x = x) → x = 0) :
    HasEntireProduct D ρ := by
  classical
  induction d : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with
  | h d ih =>
    cases subsingleton_or_nontrivial V with
    | inl hzero =>
      refine ⟨fun _ ↦ 1, differentiable_const _, fun s _ ↦ ?_⟩
      simpa only [factor, LinearMap.det_eq_one_of_subsingleton, inv_one] using
        (hasProd_one : HasProd (fun _ : HeightOneSpectrum (𝓞 k) ↦ (1 : ℂ)) 1)
    | inr hn =>
      by_cases hirr : ∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤
      · have hnt : ∃ g, ρ g ≠ 1 := by
          by_contra! hall
          obtain ⟨x, hx⟩ := exists_ne (0 : V)
          exact hx (hfixed x (fun g ↦ by simp [hall g]))
        exact (h k E V ρ hn hirr hnt).2 (fun v ↦ factor (D v) ρ)
          (fun v ↦ isEulerFactor_factor (D v) ρ)
      · push Not at hirr
        obtain ⟨W, hw, hb, ht⟩ := hirr
        let S : Subrepresentation ρ := ⟨W, fun g _ hx ↦ hw g _ hx⟩
        obtain ⟨T, hST⟩ := exists_isCompl S
        have hc : IsCompl S.toSubmodule T.toSubmodule :=
          ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hST.inf_eq_bot),
            codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hST.sup_eq_top)⟩
        have ht' : T.toSubmodule ≠ ⊤ := fun hh ↦ hb (by
          have hh' := hc.inf_eq_bot
          rw [hh, inf_top_eq] at hh'
          exact hh')
        have sub_entire (B : Subrepresentation ρ) (hlt : B.toSubmodule ≠ ⊤) :
            HasEntireProduct D B.toRepresentation := by
          apply ih (Module.finrank ℂ B.toSubmodule) (d ▸ Submodule.finrank_lt hlt)
            B.toRepresentation
          · intro x hx
            exact Subtype.ext (hfixed x.1 (fun g ↦ congrArg Subtype.val (hx g)))
          · rfl
        obtain ⟨f, hf, pf⟩ := sub_entire S ht
        obtain ⟨g, hg, pg⟩ := sub_entire T ht'
        let e := S.toSubmodule.prodEquivOfIsCompl T.toSubmodule hc
        have he (γ : Gal(E/k)) (u : S.toSubmodule) (w : T.toSubmodule) :
            e (S.toRepresentation γ u, T.toRepresentation γ w) = ρ γ (e (u, w)) :=
          (map_add (ρ γ) u.1 w.1).symm
        refine ⟨fun s ↦ f s * g s, hf.mul hg, fun s hs ↦ ?_⟩
        simpa only [factor_of_equivariant_prod (D _) S.toRepresentation T.toRepresentation ρ e he,
          mul_inv_rev, mul_comm] using (pf s hs).mul (pg s hs)

end Maschke

section Permutation

variable {G X : Type} [Group G] [MulAction G X]

/-- The action on functions on a finite permutation set. -/
def permutation (G X : Type) [Group G] [MulAction G X] : Representation ℂ G (X → ℂ) where
  toFun g :=
    { toFun := fun f x ↦ f (g⁻¹ • x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_smul]

def constantFunctions (G X : Type) [Group G] [MulAction G X] :
    Subrepresentation (permutation G X) where
  toSubmodule := (LinearMap.pi fun _ : X ↦ LinearMap.id (R := ℂ) (M := ℂ)).range
  apply_mem_toSubmodule g := by
    rintro _ ⟨c, rfl⟩
    exact ⟨c, rfl⟩

theorem constant_of_fixed [MulAction.IsPretransitive G X] [Nonempty X] (f : X → ℂ)
    (hf : ∀ g, permutation G X g f = f) : f ∈ (constantFunctions G X).toSubmodule := by
  let x₀ := Classical.arbitrary X
  refine ⟨f x₀, funext fun x ↦ ?_⟩
  change f x₀ = f x
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x x₀
  simpa only [permutation, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, inv_inv, hg] using congrFun (hf g⁻¹) x

theorem trivial_factor {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E]
    [Algebra k E] {v : HeightOneSpectrum (𝓞 k)} (D : LocalData v E) (z : ℂ) :
    factor D (Representation.trivial ℂ Gal(E/k) ℂ) z = 1 - z := by
  let τ := Representation.trivial ℂ Gal(E/k) ℂ
  have hi : ArtinHolomorphy.ArtinLSeries.inertiaInvariants τ D.prime = ⊤ :=
    top_unique (fun _ _ _ ↦ rfl)
  have hr : Module.finrank ℂ (ArtinHolomorphy.ArtinLSeries.inertiaInvariants τ D.prime) = 1 := by
    rw [hi, finrank_top, Module.finrank_self]
  have ho : frobeniusOnInertia D τ = 1 := by ext x : 1; rfl
  change LinearMap.det (1 - z • frobeniusOnInertia D τ) = _
  have hlin : (1 : Module.End ℂ (ArtinHolomorphy.ArtinLSeries.inertiaInvariants τ D.prime)) -
      z • 1 = (1 - z) • (1 : Module.End ℂ (ArtinHolomorphy.ArtinLSeries.inertiaInvariants τ D.prime)) :=
    by simpa only [one_smul] using (sub_smul (1 : ℂ) z
      (1 : Module.End ℂ (ArtinHolomorphy.ArtinLSeries.inertiaInvariants τ D.prime))).symm
  rw [ho, hlin, LinearMap.det_smul, hr]
  simp

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]
variable [IsGalois k E] (D : ∀ v : HeightOneSpectrum (𝓞 k), LocalData v E)

/-- Splitting constants off a transitive permutation representation produces an entire
factor whose Euler product times that of the base field is the permutation Euler product. -/
theorem artin_permutation_quotient (h : ArtinHolomorphy.Statement) (X : Type)
    [Finite X] [Nonempty X] [MulAction Gal(E/k) X] [MulAction.IsPretransitive Gal(E/k) X] :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v ↦ (factor (D v) (permutation Gal(E/k) X)
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s * dedekindZeta k s) := by
  classical
  let G := Gal(E/k)
  let τ := Representation.trivial ℂ G ℂ
  let ρ := permutation G X
  let S := constantFunctions G X
  obtain ⟨T, hc⟩ := exists_isCompl S
  have hST : IsCompl S.toSubmodule T.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hc.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hc.sup_eq_top)⟩
  let C := LinearMap.pi fun _ : X ↦ LinearMap.id (R := ℂ) (M := ℂ)
  have hcInj : Function.Injective C := fun a b hab ↦ congrFun hab (Classical.arbitrary X)
  let c : ℂ ≃ₗ[ℂ] S.toSubmodule := LinearEquiv.ofInjective C hcInj
  let e := (c.prodCongr (LinearEquiv.refl ℂ T.toSubmodule)).trans
    (S.toSubmodule.prodEquivOfIsCompl T.toSubmodule hST)
  have he (g : G) (a : ℂ) (w : T.toSubmodule) :
      e (τ g a, T.toRepresentation g w) = ρ g (e (a, w)) := rfl
  have hfree (w : T.toSubmodule) (hw : ∀ g, T.toRepresentation g w = w) : w = 0 := by
    have hm : w.1 ∈ S.toSubmodule := constant_of_fixed w.1 (fun g ↦ congrArg Subtype.val (hw g))
    exact Subtype.ext (Submodule.disjoint_def.mp hST.disjoint _ hm w.2)
  obtain ⟨f, hf, hp⟩ := artin_entire_of_no_fixed D h T.toRepresentation hfree
  refine ⟨f, hf, fun s hs ↦ ?_⟩
  have split (v : HeightOneSpectrum (𝓞 k)) (z : ℂ) :
      factor (D v) ρ z = (1 - z) * factor (D v) T.toRepresentation z :=
    (factor_of_equivariant_prod (D v) τ T.toRepresentation ρ e he z).trans
      (congrArg (· * _) (trivial_factor (D v) z))
  change HasProd (fun v ↦ (factor (D v) ρ _)⁻¹) _
  simp only [split, mul_inv_rev]
  exact (hp s hs).mul (dedekindZeta_eulerProduct k hs)

end Permutation

section Arithmetic

variable (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

/-- A finite Galois overfield of the given extension, in the universe of the archive. -/
theorem exists_galois_overfield :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra k E) (_ : Algebra K E),
      IsScalarTower k K E ∧ IsGalois k E := by
  let f : K →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let E := IntermediateField.normalClosure k K (AlgebraicClosure k)
  let e : K →ₐ[k] E := f.codRestrict E.toSubalgebra fun x ↦ f.fieldRange_le_normalClosure ⟨x, rfl⟩
  let : Algebra K E := e.toRingHom.toAlgebra
  exact ⟨E, inferInstance, NumberField.of_module_finite k E, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm, inferInstance⟩

/-- Converting residue degrees to the complex parameters of the Dedekind Euler factors. -/
theorem prime_norm_parameter (v : HeightOneSpectrum (𝓞 k)) (w : v.asIdeal.primesOver (𝓞 K))
    (s : ℂ) : ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ w.1.inertiaDeg (𝓞 k) =
      (Ideal.absNorm w.1 : ℂ) ^ (-s) := by
  have := w.2.1
  have := w.2.2
  rw [← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul, ← Nat.cast_pow,
    Ideal.absNorm_pow_inertiaDeg]

variable (E : Type) [Field E] [NumberField E] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
  [IsGalois k E]

/-- The local comparison between a subfield permutation determinant and the residue degrees. -/
def PermutationEulerFactors (D : ∀ v : HeightOneSpectrum (𝓞 k), LocalData v E) : Prop :=
  let X := Gal(E/k) ⧸ (IsScalarTower.toAlgHom k K E).fieldRange.fixingSubgroup
  ∀ (v : HeightOneSpectrum (𝓞 k)) (z : ℂ), factor (D v) (permutation Gal(E/k) X) z =
    ∏ w : v.asIdeal.primesOver (𝓞 K), (1 - z ^ w.1.inertiaDeg (𝓞 k))

theorem quotient_witness_of_permutationEulerFactors (h : ArtinHolomorphy.Statement)
    (D : ∀ v : HeightOneSpectrum (𝓞 k), LocalData v E) (hf : PermutationEulerFactors k K E D) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
      f s * dedekindZeta k s = dedekindZeta K s := by
  let X := Gal(E/k) ⧸ (IsScalarTower.toAlgHom k K E).fieldRange.fixingSubgroup
  obtain ⟨f, hd, hp⟩ := artin_permutation_quotient D h X
  refine ⟨f, hd, fun s hs ↦ ?_⟩
  have H := hp s hs
  have he (v : HeightOneSpectrum (𝓞 k)) :
      (factor (D v) (permutation Gal(E/k) X) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ =
        ∏ w : v.asIdeal.primesOver (𝓞 K), (1 - (Ideal.absNorm w.1 : ℂ) ^ (-s))⁻¹ := by
    rw [hf v _, ← Finset.prod_inv_distrib]
    simp only [prime_norm_parameter k K]
  simp only [he] at H
  exact H.unique (dedekindZeta_relative_eulerProduct k K hs)

end Arithmetic

end ArtinDedekind

namespace ArtinDedekind

section GeometricFibers

open Polynomial

/-- A finite group acts transitively on geometric points above the fixed ring.
Using a polynomial parameter makes the argument valid over finite residue fields. -/
theorem geometric_fibers {A B C : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing C] [IsDomain C] (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [Algebra.IsInvariant A B G] (φ ψ : B →+* C)
    (h : ∀ a, φ (algebraMap A B a) = ψ (algebraMap A B a)) :
    ∃ g : G, ∀ b : B, φ (g • b) = ψ b := by
  classical
  let : Fintype G := Fintype.ofFinite G
  by_contra! hn
  choose b hb using hn
  let e := Fintype.equivFin G
  let t := Polynomial.ofFn (Fintype.card G) (b ∘ e.symm)
  let P := MulSemiringAction.charpoly G t
  have he : P.map (Polynomial.mapRingHom φ) = P.map (Polynomial.mapRingHom ψ) := by
    ext n j
    simp only [coeff_map, coe_mapRingHom, coeff_map]
    have hf (g : G) : g • ((P.coeff n).coeff j) = (P.coeff n).coeff j := by
      rw [← coeff_smul, MulSemiringAction.smul_coeff_charpoly]
    obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) _ hf
    rw [← ha, h]
  have hroot : (P.map (Polynomial.mapRingHom φ)).eval (t.map ψ) = 0 := by
    rw [he, ← Polynomial.coe_mapRingHom, Polynomial.eval_map_apply]
    simp [P, MulSemiringAction.eval_charpoly]
  simp only [P, MulSemiringAction.charpoly_eq, Polynomial.map_prod, Polynomial.map_sub,
    map_X, map_C, Polynomial.eval_prod, eval_sub, eval_X, eval_C, coe_mapRingHom,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero] at hroot
  obtain ⟨g, hg⟩ := hroot
  have hc := congrArg (fun p : Polynomial C ↦ p.coeff (e g)) hg
  simp [t, coeff_smul, Polynomial.ofFn_coeff_eq_val_of_lt _ (e g).isLt] at hc
  exact hb g hc.symm

end GeometricFibers

end ArtinDedekind

namespace ArtinDedekind

section Cycles

open Fin.NatCast

/-- Pullback by the inverse of a single cyclic permutation. -/
def cyclicShift (n : ℕ) [NeZero n] : Module.End ℂ (Fin n → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun i : Fin n ↦ i - 1)

theorem cyclicShift_pow (n : ℕ) [NeZero n] (j : ℕ) (u : Fin n → ℂ) (i : Fin n) :
    (cyclicShift n ^ j) u i = u (i - (j : Fin n)) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (cyclicShift n ^ j) u (i - 1) = _
    rw [ih, Nat.cast_succ]
    congr 1
    abel

open Polynomial in
theorem cyclicShift_charpoly (n : ℕ) [NeZero n] : (cyclicShift n).charpoly = X ^ n - 1 := by
  let T := cyclicShift n
  have hp : T ^ n = 1 := by ext u i; simp [T, cyclicShift_pow]
  have hi : LinearIndependent ℂ (fun j : Fin n ↦ T ^ j.val) := by
    let ev := LinearMap.applyₗ (R := ℂ) (M := Fin n → ℂ) (M₂ := Fin n → ℂ) (Pi.single 0 1)
    apply LinearIndependent.of_comp ev
    convert! Pi.linearIndependent_single_one (Fin n) ℂ using 1
    ext j i
    change (cyclicShift n ^ j.val) (Pi.single 0 1) i = (Pi.single j (1 : ℂ) : Fin n → ℂ) i
    rw [cyclicShift_pow, Fin.cast_val_eq_self]
    simp only [Pi.single_apply, sub_eq_zero]
  have hm : minpoly ℂ T = X ^ n - 1 := minpoly.eq_of_linearIndependent ℂ T
    (leadingCoeff_X_pow_sub_one (NeZero.pos n)) (by simp [hp]) n
    (degree_X_pow_sub_C (NeZero.pos n) _) hi
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (leadingCoeff_X_pow_sub_one (NeZero.pos n))
    (LinearMap.charpoly_monic _) (hm ▸ LinearMap.minpoly_dvd_charpoly T)
  change (cyclicShift n).charpoly.natDegree ≤ (X ^ n - C (1 : ℂ)).natDegree
  rw [Polynomial.natDegree_X_pow_sub_C, LinearMap.charpoly_natDegree]
  simp

theorem cyclicShift_det (n : ℕ) [NeZero n] (z : ℂ) :
    LinearMap.det (1 - z • cyclicShift n) = 1 - z ^ n := by
  by_cases hz : z = 0
  · simp [hz, (NeZero.ne n)]
  have he : (1 : Module.End ℂ (Fin n → ℂ)) - z • cyclicShift n =
      z • (z⁻¹ • 1 - cyclicShift n) := by simp [smul_sub, smul_smul, hz]
  rw [he, LinearMap.det_smul, ← Algebra.algebraMap_eq_smul_one, ← LinearMap.eval_charpoly, cyclicShift_charpoly]
  simp [inv_pow, hz, mul_sub]

end Cycles
end ArtinDedekind

namespace ArtinDedekind

theorem det_transport {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (A : Module.End ℂ V) (B : Module.End ℂ W)
    (h : ∀ x, e (A x) = B (e x)) : B.det = A.det := by
  have he : e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap = B := by
    ext x : 1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h, LinearEquiv.apply_symm_apply]
  rw [← he, LinearMap.det_conj]

def fiberEnd {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (A : ∀ i, Module.End ℂ (M i)) : Module.End ℂ (∀ i, M i) :=
  LinearMap.pi (fun i ↦ (A i).comp (LinearMap.proj i))

theorem fiberEnd_det (ι : Type) [Fintype ι] :
    ∀ (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
      [∀ i, FiniteDimensional ℂ (M i)] (A : ∀ i, Module.End ℂ (M i)),
      (fiberEnd A).det = ∏ i, (A i).det := by
  classical
  refine Fintype.induction_empty_option (P := fun ι ↦
    ∀ (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
      [∀ i, FiniteDimensional ℂ (M i)] (A : ∀ i, Module.End ℂ (M i)),
      (fiberEnd A).det = ∏ i, (A i).det) ?_ ?_ ?_ ι
  · intro α β _ e ih M _ _ _ A
    let : Fintype α := Fintype.ofEquiv _ e.symm
    let u := LinearEquiv.piCongrLeft' ℂ M e.symm
    have he (x) : u (fiberEnd A x) = fiberEnd (fun i ↦ A (e i)) (u x) := rfl
    rw [← det_transport u _ _ he, ih (fun i ↦ M (e i)) (fun i ↦ A (e i))]
    exact e.prod_comp (fun i ↦ (A i).det)
  · intro M _ _ _ A
    rw [LinearMap.det_eq_one_of_subsingleton, Fintype.prod_empty]
  · intro α _ ih M _ _ _ A
    let u := LinearEquiv.piOptionEquivProd (M := M) ℂ
    let B := (A none).prodMap (fiberEnd (fun i ↦ A (some i)))
    have he (x) : u (fiberEnd A x) = B (u x) := rfl
    rw [← det_transport u _ _ he, LinearMap.det_prodMap, ih (fun i ↦ M (some i)),
      Fintype.prod_option]
end ArtinDedekind

namespace ArtinDedekind

section ResiduePoints

attribute [local instance] Ideal.Quotient.field

variable {k : Type} [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k))
variable (K : Type) [Field K] [NumberField K] [Algebra k K]

abbrev ResidueClosure := AlgebraicClosure ((𝓞 k) ⧸ v.asIdeal)

def ResiduePoint := {φ : 𝓞 K →+* ResidueClosure v //
  ∀ a : 𝓞 k, φ (algebraMap (𝓞 k) (𝓞 K) a) =
    algebraMap ((𝓞 k) ⧸ v.asIdeal) (ResidueClosure v) (Ideal.Quotient.mk v.asIdeal a)}

variable {K}
def pointPrime (p : ResiduePoint v K) : v.asIdeal.primesOver (𝓞 K) :=
  ⟨RingHom.ker p.1, RingHom.ker_isPrime _, ⟨by
    ext a
    change a ∈ v.asIdeal ↔ p.1 (algebraMap (𝓞 k) (𝓞 K) a) = 0
    rw [p.2, map_eq_zero, Ideal.Quotient.eq_zero_iff_mem]⟩⟩

def residueEmbedding (w : v.asIdeal.primesOver (𝓞 K)) :
    ((𝓞 K) ⧸ w.1) →ₐ[(𝓞 k) ⧸ v.asIdeal] ResidueClosure v := IsAlgClosed.lift

def pointFromEmbedding (w : v.asIdeal.primesOver (𝓞 K))
    (e : ((𝓞 K) ⧸ w.1) →ₐ[(𝓞 k) ⧸ v.asIdeal] ResidueClosure v) : ResiduePoint v K :=
  ⟨e.toRingHom.comp (Ideal.Quotient.mk w.1), fun a ↦ e.commutes (Ideal.Quotient.mk _ a)⟩

omit [NumberField K] in
theorem pointPrime_fromEmbedding (w : v.asIdeal.primesOver (𝓞 K))
    (e : ((𝓞 K) ⧸ w.1) →ₐ[(𝓞 k) ⧸ v.asIdeal] ResidueClosure v) :
    pointPrime v (pointFromEmbedding v w e) = w := by
  apply Subtype.ext
  ext a
  change e (Ideal.Quotient.mk w.1 a) = 0 ↔ a ∈ w.1
  rw [map_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

def embeddingFromPoint (p : ResiduePoint v K) :
    ((𝓞 K) ⧸ (pointPrime v p).1) →ₐ[(𝓞 k) ⧸ v.asIdeal] ResidueClosure v where
  __ := RingHom.kerLift p.1
  commutes' a := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact p.2 a

variable (K)
omit [NumberField K] in
theorem pointFromEmbedding_bijective :
    Function.Bijective (fun x : Σ w : v.asIdeal.primesOver (𝓞 K),
      ((𝓞 K) ⧸ w.1) →ₐ[(𝓞 k) ⧸ v.asIdeal] ResidueClosure v ↦ pointFromEmbedding v x.1 x.2) := by
  constructor
  · rintro ⟨w, f⟩ ⟨w', f'⟩ h
    obtain rfl : w = w' := (pointPrime_fromEmbedding v w f).symm.trans
      ((congrArg (pointPrime v) h).trans (pointPrime_fromEmbedding v w' f'))
    congr 1
    ext a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact DFunLike.congr_fun (congrArg Subtype.val h) a
  · intro p
    exact ⟨⟨pointPrime v p, embeddingFromPoint v p⟩, Subtype.ext (RingHom.ext fun _ ↦ rfl)⟩


variable {K}
local notation "κ₀" => (𝓞 k) ⧸ v.asIdeal
local instance baseResidueFintype : Fintype κ₀ := Fintype.ofFinite _


def residueDegree (w : v.asIdeal.primesOver (𝓞 K)) : ℕ := Module.finrank κ₀ ((𝓞 K) ⧸ w.1)

local instance residueDegree_neZero (w : v.asIdeal.primesOver (𝓞 K)) : NeZero (residueDegree v w) :=
  ⟨Module.finrank_pos.ne'⟩

def frobEmbedding (w : v.asIdeal.primesOver (𝓞 K)) (i : Fin (residueDegree v w)) :
    ((𝓞 K) ⧸ w.1) →ₐ[κ₀] ResidueClosure v :=
  (residueEmbedding v w).comp (FiniteField.frobeniusAlgHom κ₀ ((𝓞 K) ⧸ w.1) ^ i.val)

theorem frobEmbedding_bijective (w : v.asIdeal.primesOver (𝓞 K)) :
    Function.Bijective (frobEmbedding v w) := by
  have hi : Function.Injective (frobEmbedding v w) := by
    intro i j h
    apply (FiniteField.bijective_frobeniusAlgHom_pow κ₀ ((𝓞 K) ⧸ w.1)).1
    apply AlgHom.ext
    intro x
    exact (residueEmbedding v w).injective (DFunLike.congr_fun h x)
  exact hi.bijective_of_nat_card_le ((card_algHom_le_finrank κ₀ ((𝓞 K) ⧸ w.1) (ResidueClosure v)).trans_eq
    (by simp [residueDegree]))

def cyclicPoint (w : v.asIdeal.primesOver (𝓞 K)) (i : Fin (residueDegree v w)) : ResiduePoint v K :=
  pointFromEmbedding v w (frobEmbedding v w i)

def cyclicPointsEquiv :
    (Σ w : v.asIdeal.primesOver (𝓞 K), Fin (residueDegree v w)) ≃ ResiduePoint v K :=
  (Equiv.sigmaCongrRight (fun w ↦ Equiv.ofBijective _ (frobEmbedding_bijective v w))).trans
    (Equiv.ofBijective _ (pointFromEmbedding_bijective v K))

open Fin.NatCast in
theorem cyclicPoint_succ (w : v.asIdeal.primesOver (𝓞 K)) (j : Fin (residueDegree v w))
    (x : 𝓞 K) : (cyclicPoint v w (j + 1)).1 x = ((cyclicPoint v w j).1 x) ^ Nat.card κ₀ := by
  let F := FiniteField.frobeniusAlgHom κ₀ ((𝓞 K) ⧸ w.1)
  have he : F ^ (j + 1).val = F ^ (j.val + 1) := by
    have ho : orderOf F = residueDegree v w := FiniteField.orderOf_frobeniusAlgHom _ _
    have hv : j + 1 = ((j.val + 1 : ℕ) : Fin (residueDegree v w)) := by
      simp [Nat.cast_succ]
    rw [hv, Fin.val_natCast]
    simpa only [ho] using (pow_mod_orderOf F (j.val + 1))
  change residueEmbedding v w ((F ^ (j + 1).val) (Ideal.Quotient.mk _ x)) = _
  rw [he, pow_succ', AlgHom.mul_apply]
  change residueEmbedding v w (((F ^ j.val) (Ideal.Quotient.mk _ x)) ^ Fintype.card κ₀) = _
  rw [map_pow, Nat.card_eq_fintype_card]
  rfl


variable (E : Type) [Field E] [NumberField E] [Algebra k E] [Algebra K E] [IsScalarTower k K E]

omit [NumberField E] [Algebra k E] [IsScalarTower k K E] in
theorem lift_residuePoint (p : ResiduePoint v K) :
    ∃ l : 𝓞 E →+* ResidueClosure v, ∀ x : 𝓞 K, l (algebraMap (𝓞 K) (𝓞 E) x) = p.1 x := by
  let w := pointPrime v p
  let Q := Classical.arbitrary (w.1.primesOver (𝓞 E))
  let e := embeddingFromPoint v p
  let : Algebra ((𝓞 K) ⧸ w.1) (ResidueClosure v) := e.toRingHom.toAlgebra
  let l : ((𝓞 E) ⧸ Q.1) →ₐ[(𝓞 K) ⧸ w.1] ResidueClosure v := IsAlgClosed.lift
  exact ⟨l.toRingHom.comp (Ideal.Quotient.mk Q.1), fun x ↦ l.commutes (Ideal.Quotient.mk w.1 x)⟩

variable {E} {v} (D : LocalData v E)
include D

def ambientPrime : v.asIdeal.primesOver (𝓞 E) := ⟨D.prime, D.isPrime, ⟨D.under_eq.symm⟩⟩

def reduction : 𝓞 E →+* ResidueClosure v :=
  (pointFromEmbedding v (ambientPrime D) (residueEmbedding v (ambientPrime D))).1

theorem reduction_eq_iff (x y : 𝓞 E) : reduction D x = reduction D y ↔ x - y ∈ D.prime := by
  change residueEmbedding v _ _ = residueEmbedding v _ _ ↔ _
  exact (residueEmbedding v (ambientPrime D)).injective.eq_iff.trans Ideal.Quotient.eq

theorem reduction_frob (x : 𝓞 E) :
    reduction D (D.frob • x) = (reduction D x) ^ Nat.card ((𝓞 k) ⧸ v.asIdeal) := by
  rw [← map_pow, reduction_eq_iff]
  have h := D.isFrob x
  change D.frob • x - x ^ Nat.card ((𝓞 k) ⧸ D.prime.under (𝓞 k)) ∈ D.prime at h
  rwa [D.under_eq] at h

abbrev fixedSubgroup (k K E : Type) [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] :=
  (IsScalarTower.toAlgHom k K E).fieldRange.fixingSubgroup

def conjugateReduction (g : Gal(E/k)) : 𝓞 E →+* ResidueClosure v :=
  (reduction D).comp (MulSemiringAction.toRingHom Gal(E/k) (𝓞 E) g)

variable (K)
def cosetPoint : (Gal(E/k) ⧸ fixedSubgroup k K E) → ResiduePoint v K :=
  Quotient.lift (fun g : Gal(E/k) ↦
    ⟨(conjugateReduction D g).comp (algebraMap (𝓞 K) (𝓞 E)), fun a ↦ by
      change reduction D (g • algebraMap (𝓞 K) (𝓞 E) (algebraMap (𝓞 k) (𝓞 K) a)) = _
      rw [← IsScalarTower.algebraMap_apply]
      have hf : g • algebraMap (𝓞 k) (𝓞 E) a = algebraMap (𝓞 k) (𝓞 E) a :=
        Subtype.ext (g.commutes (a : k))
      rw [hf]
      exact (pointFromEmbedding v (ambientPrime D) (residueEmbedding v (ambientPrime D))).2 a⟩)
    (by
      intro g g' h
      apply Subtype.ext
      apply RingHom.ext
      intro a
      apply congrArg (reduction D)
      apply Subtype.ext
      change g (algebraMap K E (a : K)) = g' (algebraMap K E (a : K))
      have hf := (IntermediateField.mem_fixingSubgroup_iff _ _).mp (QuotientGroup.leftRel_apply.mp h)
        _ ⟨(a : K), rfl⟩
      change (g⁻¹ * g') (algebraMap K E (a : K)) = algebraMap K E (a : K) at hf
      simpa only [AlgEquiv.mul_apply, AlgEquiv.coe_inv, AlgEquiv.apply_symm_apply] using (congrArg g hf).symm)


theorem cosetPoint_surjective [IsGalois k E] : Function.Surjective (cosetPoint K D) := by
  intro p
  obtain ⟨l, hl⟩ := lift_residuePoint v E p
  have ha (a : 𝓞 k) : reduction D (algebraMap (𝓞 k) (𝓞 E) a) = l (algebraMap (𝓞 k) (𝓞 E) a) := by
    rw [IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 K) (𝓞 E), hl, p.2]
    rw [← IsScalarTower.algebraMap_apply]
    exact (pointFromEmbedding v (ambientPrime D) (residueEmbedding v (ambientPrime D))).2 a
  obtain ⟨g, hg⟩ := geometric_fibers (A := 𝓞 k) Gal(E/k) (reduction D) l ha
  exact ⟨QuotientGroup.mk g, Subtype.ext (RingHom.ext fun x ↦ (hg _).trans (hl x))⟩

variable {K}
omit [NumberField K] in
theorem cosetPoint_inertia (i : D.prime.inertia Gal(E/k)) (x : Gal(E/k) ⧸ fixedSubgroup k K E) :
    cosetPoint K D (i.1 • x) = cosetPoint K D x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    apply Subtype.ext
    apply RingHom.ext
    intro a
    apply (reduction_eq_iff D _ _).2
    exact i.2 (g • algebraMap (𝓞 K) (𝓞 E) a)

theorem cosetPoint_fiber [IsGalois k E] (x y : Gal(E/k) ⧸ fixedSubgroup k K E)
    (h : cosetPoint K D x = cosetPoint K D y) :
    ∃ i : D.prime.inertia Gal(E/k), i.1 • y = x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    induction y using QuotientGroup.induction_on with
    | H g' =>
      have := IsGalois.tower_top_of_isGalois k K E
      obtain ⟨τ, hτ⟩ := geometric_fibers (A := 𝓞 K) Gal(E/K) (conjugateReduction D g)
        (conjugateReduction D g') (fun a ↦ DFunLike.congr_fun (congrArg Subtype.val h) a)
      let t := τ.restrictScalars k
      have ht : t ∈ fixedSubgroup k K E := by
        apply (IntermediateField.mem_fixingSubgroup_iff _ _).2
        rintro _ ⟨a, rfl⟩
        exact τ.commutes a
      let i := g * t * g'⁻¹
      have hi : i ∈ D.prime.inertia Gal(E/k) := by
        intro a
        apply (reduction_eq_iff D _ _).1
        have hp := hτ (g'⁻¹ • a)
        change reduction D (g • (t • (g'⁻¹ • a))) = reduction D (g' • (g'⁻¹ • a)) at hp
        simpa only [i, mul_smul, smul_inv_smul] using hp
      refine ⟨⟨i, hi⟩, ?_⟩
      change QuotientGroup.mk (i * g') = (QuotientGroup.mk g : Gal(E/k) ⧸ _)
      rw [show i * g' = g * t by simp [i]]
      exact QuotientGroup.mk_mul_of_mem g ht


omit [NumberField K] in
theorem cosetPoint_frob (x : Gal(E/k) ⧸ fixedSubgroup k K E) (a : 𝓞 K) :
    (cosetPoint K D (D.frob • x)).1 a = ((cosetPoint K D x).1 a) ^ Nat.card ((𝓞 k) ⧸ v.asIdeal) := by
  induction x using QuotientGroup.induction_on with
  | H g => exact reduction_frob D (g • algebraMap (𝓞 K) (𝓞 E) a)

variable (K)
def functionsOnResidues [IsGalois k E] :
    (ResiduePoint v K → ℂ) ≃ₗ[ℂ]
      ArtinHolomorphy.ArtinLSeries.inertiaInvariants
        (permutation Gal(E/k) (Gal(E/k) ⧸ fixedSubgroup k K E)) D.prime := by
  let P := cosetPoint K D
  let I := ArtinHolomorphy.ArtinLSeries.inertiaInvariants
    (permutation Gal(E/k) (Gal(E/k) ⧸ fixedSubgroup k K E)) D.prime
  let u := (LinearMap.funLeft ℂ ℂ P).codRestrict I (by
    intro f i
    funext x
    exact congrArg f (cosetPoint_inertia D i⁻¹ x))
  apply LinearEquiv.ofBijective u
  constructor
  · intro f g h
    exact funext fun p ↦ by
      obtain ⟨x, rfl⟩ := cosetPoint_surjective K D p
      exact congrFun (congrArg Subtype.val h) x
  · intro f
    let s := Function.surjInv (cosetPoint_surjective K D)
    refine ⟨f.1 ∘ s, Subtype.ext (funext fun x ↦ ?_)⟩
    obtain ⟨i, hi⟩ := cosetPoint_fiber D (s (P x)) x (Function.surjInv_eq _ _)
    have hfix := congrFun (f.2 i⁻¹) x
    change f.1 (s (P x)) = f.1 x
    rw [← hi]
    change f.1 ((i.1⁻¹)⁻¹ • x) = f.1 x at hfix
    simpa only [inv_inv] using hfix

theorem permutation_factor_at_prime [IsGalois k E] (z : ℂ) :
    factor D (permutation Gal(E/k) (Gal(E/k) ⧸ fixedSubgroup k K E)) z =
      ∏ w : v.asIdeal.primesOver (𝓞 K), (1 - z ^ w.1.inertiaDeg (𝓞 k)) := by
  classical
  let W := v.asIdeal.primesOver (𝓞 K)
  let n := fun w : W ↦ residueDegree v w
  let p := cyclicPointsEquiv (K := K) v
  let e := (LinearEquiv.piCurry ℂ (fun (w : W) (_ : Fin (n w)) ↦ ℂ)).symm.trans
    ((LinearEquiv.funCongrLeft ℂ ℂ p.symm).trans (functionsOnResidues K D))
  let A := fiberEnd (fun w : W ↦ 1 - z • cyclicShift (n w))
  let ρ := permutation Gal(E/k) (Gal(E/k) ⧸ fixedSubgroup k K E)
  have hv (f : ∀ w : W, Fin (n w) → ℂ) (x : Gal(E/k) ⧸ fixedSubgroup k K E)
      (w : W) (j : Fin (n w)) (h : cosetPoint K D x = p ⟨w, j⟩) : (e f).1 x = f w j := by
    change Sigma.uncurry f (p.symm (cosetPoint K D x)) = _
    rw [h, p.symm_apply_apply]
    rfl
  have hdet := det_transport e A (1 - z • frobeniusOnInertia D ρ) (by
    intro f
    apply Subtype.ext
    funext x
    let y := D.frob⁻¹ • x
    obtain ⟨⟨w,j⟩, hj⟩ := p.surjective (cosetPoint K D y)
    have hx : cosetPoint K D x = p ⟨w, j + 1⟩ := by
      apply Subtype.ext
      apply RingHom.ext
      intro a
      have hact := cosetPoint_frob D y a
      rw [show D.frob • y = x from smul_inv_smul .., ← hj] at hact
      exact hact.trans (cyclicPoint_succ v w j a).symm
    change (e (A f)).1 x = (e f).1 x - z * (e f).1 y
    rw [hv _ _ _ _ hx, hv _ _ _ _ hx, hv _ _ _ _ hj.symm]
    change f w (j + 1) - z * f w (j + 1 - 1) = _
    simp)
  unfold factor
  rw [hdet, fiberEnd_det]
  apply Finset.prod_congr rfl
  intro w _
  rw [cyclicShift_det, Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.1]
  rfl

end ResiduePoints
end ArtinDedekind

open ArtinDedekind in
theorem artinHolomorphy_implies_dedekindQuotient :
    ArtinHolomorphy.Statement → DedekindConjecture.Quotient := by
  intro h k K _ _ _ _ _
  obtain ⟨E, _, _, _, _, ht, hg⟩ := exists_galois_overfield k K
  let D := fun v : HeightOneSpectrum (𝓞 k) ↦ (localData_nonempty (E := E) v).some
  exact quotient_witness_of_permutationEulerFactors k K E h D
    (fun v z ↦ permutation_factor_at_prime K (D v) z)

namespace ArtinDedekind

section CosetSquare

variable {G : Type} [Group G] [Finite G]
local instance subgroupFintype (S : Subgroup G) : Fintype S := Fintype.ofFinite S

def rightPeriods (u : G → ℂ) : Subgroup G where
  carrier := {h | ∀ x, u (x * h) = u x}
  one_mem' := by simp
  mul_mem' {a b} ha hb x := by rw [← mul_assoc, hb, ha]
  inv_mem' {a} ha x := by simpa only [inv_mul_cancel_right] using (ha (x * a⁻¹)).symm

/-- Sum one coset function on the right translates by a subgroup. -/
def cosetTrace (H S : Subgroup G) : ((G ⧸ H) → ℂ) →ₗ[ℂ] ((G ⧸ S) → ℂ) where
  toFun f := Quotient.lift (fun g : G ↦ ∑ t : S, f (QuotientGroup.mk (g * t))) (by
    intro g g' h
    let j : S := ⟨g⁻¹ * g', QuotientGroup.leftRel_apply.mp h⟩
    have he (t : S) : g * ((j * t : S) : G) = g' * t := by simp [j, mul_assoc]
    exact (Equiv.sum_comp (Equiv.mulLeft j) (fun t : S ↦ f (QuotientGroup.mk (g * t)))).symm.trans
      (Finset.sum_congr rfl fun t _ ↦ congrArg (fun a : G ↦ f (QuotientGroup.mk a)) (he t)))
  map_add' f g := by
    funext x
    induction x using QuotientGroup.induction_on with
    | H x => exact Finset.sum_add_distrib
  map_smul' c f := by
    funext x
    induction x using QuotientGroup.induction_on with
    | H x => exact (Finset.mul_sum ..).symm

abbrev cosetRepresentation (H : Subgroup G) := permutation G (G ⧸ H)

/-- Map a pair of functions to their sum on the finer cosets and the trace of the first
function on the coarser cosets. This construction works for arbitrary subgroups. -/
def squareMap (H J : Subgroup G) :
    ((cosetRepresentation H).prod (cosetRepresentation J)).IntertwiningMap
      ((cosetRepresentation (H ⊓ J)).prod (cosetRepresentation (H ⊔ J))) := by
  let p := LinearMap.funLeft ℂ ℂ (Subgroup.quotientMapOfLE (show H ⊓ J ≤ H from inf_le_left))
  let q := LinearMap.funLeft ℂ ℂ (Subgroup.quotientMapOfLE (show H ⊓ J ≤ J from inf_le_right))
  let f := ((p.coprod q).prod ((cosetTrace H (H ⊔ J)).comp (LinearMap.fst ℂ _ _)))
  apply f.intertwiningMap_of_isIntertwiningMap
  intro g v
  apply Prod.ext
  · funext x
    induction x using QuotientGroup.induction_on with
    | H x => rfl
  · funext x
    induction x using QuotientGroup.induction_on with
    | H x =>
      change (∑ t : ↥(H ⊔ J), v.1 (QuotientGroup.mk (g⁻¹ * (x * t)))) =
        ∑ t : ↥(H ⊔ J), v.1 (QuotientGroup.mk (g⁻¹ * x * t))
      simp only [mul_assoc]

theorem squareMap_injective (H J : Subgroup G) : Function.Injective (squareMap H J) := by
  apply (LinearMap.ker_eq_bot (f := (squareMap H J).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨u,v⟩ h
  let S := H ⊔ J
  have hsum (x : G) : u (QuotientGroup.mk x) + v (QuotientGroup.mk x) = 0 :=
    congrFun (congrArg Prod.fst h) (QuotientGroup.mk x)
  have hS : S ≤ rightPeriods (fun x : G ↦ u (QuotientGroup.mk x)) := by
    apply sup_le
    · intro t ht x
      exact congrArg u (QuotientGroup.mk_mul_of_mem x ht)
    · intro t ht x
      change u (QuotientGroup.mk (x * t)) = u (QuotientGroup.mk x)
      rw [eq_neg_of_add_eq_zero_left (hsum (x*t)), eq_neg_of_add_eq_zero_left (hsum x),
        QuotientGroup.mk_mul_of_mem x ht]
  have hu (x : G) : u (QuotientGroup.mk x) = 0 := by
    have hz := congrFun (congrArg Prod.snd h) (QuotientGroup.mk x)
    change (∑ t : S, u (QuotientGroup.mk (x * t))) = 0 at hz
    have ht (t : S) : u (QuotientGroup.mk (x * t)) = u (QuotientGroup.mk x) := hS t.2 x
    simpa [ht, nsmul_eq_mul, Fintype.card_ne_zero] using hz
  apply Prod.ext
  · funext x
    exact QuotientGroup.induction_on x hu
  · funext x
    exact QuotientGroup.induction_on x (fun g ↦ by simpa [hu g] using hsum g)

theorem squareMap_contains_fixed (H J : Subgroup G)
    (y : (G ⧸ (H ⊓ J) → ℂ) × (G ⧸ (H ⊔ J) → ℂ))
    (hy : ∀ g, ((cosetRepresentation (H ⊓ J)).prod (cosetRepresentation (H ⊔ J))) g y = y) :
    y ∈ (squareMap H J).range.toSubmodule := by
  obtain ⟨a, ha⟩ := constant_of_fixed y.1 (fun g ↦ congrArg Prod.fst (hy g))
  obtain ⟨b, hb⟩ := constant_of_fixed y.2 (fun g ↦ congrArg Prod.snd (hy g))
  let c : ℂ := Fintype.card ↥(H ⊔ J)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(fun _ ↦ b / c, fun _ ↦ a - b / c), Prod.ext ?_ ?_⟩
  · funext x
    change b / c + (a - b / c) = y.1 x
    rw [← ha]
    change _ = a
    ring
  · funext x
    induction x using QuotientGroup.induction_on with
    | H g =>
      change (∑ _ : ↥(H ⊔ J), b / c) = y.2 (QuotientGroup.mk g)
      rw [← hb]
      change (∑ _ : ↥(H ⊔ J), b / c) = b
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change c * (b / c) = b
      field_simp

end CosetSquare

end ArtinDedekind

namespace ArtinDedekind

section Comparison

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]
  [IsGalois k E] (D : ∀ v : HeightOneSpectrum (𝓞 k), LocalData v E)

def HasEulerProduct {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gal(E/k) V) (a : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → HasProd (fun v ↦ (factor (D v) ρ
    ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (a s)

theorem permutation_hasEulerProduct (K : Type) [Field K] [NumberField K] [Algebra k K]
    [Algebra K E] [IsScalarTower k K E] :
    HasEulerProduct D (permutation Gal(E/k) (Gal(E/k) ⧸ fixedSubgroup k K E)) (dedekindZeta K) := by
  intro s hs
  have he (v : HeightOneSpectrum (𝓞 k)) :
      (factor (D v) (permutation Gal(E/k) (Gal(E/k) ⧸ fixedSubgroup k K E))
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ =
        ∏ w : v.asIdeal.primesOver (𝓞 K), (1 - (Ideal.absNorm w.1 : ℂ) ^ (-s))⁻¹ := by
    rw [permutation_factor_at_prime K (D v), ← Finset.prod_inv_distrib]
    simp only [prime_norm_parameter k K]
  simp only [he]
  exact dedekindZeta_relative_eulerProduct k K hs

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {τ : Representation ℂ Gal(E/k) V} {ρ : Representation ℂ Gal(E/k) W}
  {a b : ℂ → ℂ}

omit [IsGalois k E] in
theorem eulerProduct_prod (ha : HasEulerProduct D τ a) (hb : HasEulerProduct D ρ b) :
    HasEulerProduct D (τ.prod ρ) (fun s ↦ a s * b s) := by
  intro s hs
  have he (v : HeightOneSpectrum (𝓞 k)) (z : ℂ) :
      factor (D v) (τ.prod ρ) z = factor (D v) τ z * factor (D v) ρ z :=
    factor_of_equivariant_prod (D v) τ ρ _ (LinearEquiv.refl ℂ _) (fun _ _ _ ↦ rfl) z
  simpa only [he, mul_inv_rev, mul_comm] using (ha s hs).mul (hb s hs)

theorem artin_quotient_of_embedding (h : ArtinHolomorphy.Statement)
    (B : τ.IntertwiningMap ρ) (hB : Function.Injective B)
    (hfixed : ∀ w : W, (∀ g, ρ g w = w) → w ∈ B.range.toSubmodule)
    (ha : HasEulerProduct D τ a) (hb : HasEulerProduct D ρ b) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re → f s * a s = b s := by
  let S := B.range
  obtain ⟨T,hc⟩ := exists_isCompl S
  have hST : IsCompl S.toSubmodule T.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hc.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hc.sup_eq_top)⟩
  let c : V ≃ₗ[ℂ] S.toSubmodule := LinearEquiv.ofInjective B.toLinearMap hB
  let e := (c.prodCongr (LinearEquiv.refl ℂ T.toSubmodule)).trans
    (S.toSubmodule.prodEquivOfIsCompl T.toSubmodule hST)
  have he (g) (v : V) (w : T.toSubmodule) : e (τ g v, T.toRepresentation g w) = ρ g (e (v,w)) := by
    change B (τ g v) + ρ g w.1 = ρ g (B v + w.1)
    rw [B.isIntertwining, map_add]
  have ht (x : T.toSubmodule) (hx : ∀ g, T.toRepresentation g x = x) : x = 0 := by
    apply Subtype.ext
    exact Submodule.disjoint_def.mp hST.disjoint x.1
      (hfixed x.1 (fun g ↦ congrArg Subtype.val (hx g))) x.2
  obtain ⟨f,hf,hp⟩ := artin_entire_of_no_fixed D h T.toRepresentation ht
  refine ⟨f, hf, fun s hs ↦ ?_⟩
  have heq := hb s hs
  simp only [factor_of_equivariant_prod (D _) τ T.toRepresentation ρ e he, mul_inv_rev] at heq
  exact ((hp s hs).mul (ha s hs)).unique heq

end Comparison
end ArtinDedekind

namespace ArtinDedekind

/-- Embedding a subfield through a common overfield respects its image in that overfield. -/
theorem range_inclusion_comp {F L E : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    {K W : IntermediateField F L} (h : K ≤ W) (j : W →ₐ[F] E) :
    (j.comp (IntermediateField.inclusion h)).fieldRange = (IntermediateField.restrict h).map j := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x,rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩

end ArtinDedekind

open ArtinDedekind in
theorem artinHolomorphy_implies_dedekindCompositum :
    ArtinHolomorphy.Statement → DedekindConjecture.Compositum := by
  intro h K M _ _ _ _
  let W := K ⊔ M
  let U := K ⊓ M
  obtain ⟨E, _, _, _, _, ht, hG⟩ := exists_galois_overfield ℚ W
  let j := IsScalarTower.toAlgHom ℚ W E
  have hk : K ≤ W := le_sup_left
  have hm : M ≤ W := le_sup_right
  have hu : U ≤ W := inf_le_left.trans hk
  let embed {A : IntermediateField ℚ (AlgebraicClosure ℚ)} (ha : A ≤ W) :=
    j.comp (IntermediateField.inclusion ha)
  let : Algebra K E := (embed hk).toRingHom.toAlgebra
  let : Algebra M E := (embed hm).toRingHom.toAlgebra
  let : Algebra U E := (embed hu).toRingHom.toAlgebra
  have : IsScalarTower ℚ K E := .of_algebraMap_eq fun a ↦ ((embed hk).commutes a).symm
  have : IsScalarTower ℚ M E := .of_algebraMap_eq fun a ↦ ((embed hm).commutes a).symm
  have : IsScalarTower ℚ U E := .of_algebraMap_eq fun a ↦ ((embed hu).commutes a).symm
  let H := fixedSubgroup ℚ K E
  let J := fixedSubgroup ℚ M E
  have h1 : IntermediateField.restrict hk ⊔ IntermediateField.restrict hm = ⊤ := by
    apply IntermediateField.lift_injective W
    rw [IntermediateField.lift_sup, IntermediateField.lift_restrict, IntermediateField.lift_restrict,
      IntermediateField.lift_top]
  have h2 : IntermediateField.restrict hu = IntermediateField.restrict hk ⊓ IntermediateField.restrict hm := by
    apply IntermediateField.lift_injective W
    rw [IntermediateField.lift_inf, IntermediateField.lift_restrict, IntermediateField.lift_restrict,
      IntermediateField.lift_restrict]
  have hsup : fixedSubgroup ℚ W E = H ⊓ J := by
    change j.fieldRange.fixingSubgroup = (embed hk).fieldRange.fixingSubgroup ⊓ (embed hm).fieldRange.fixingSubgroup
    rw [← IntermediateField.fixingSubgroup_sup]
    congr 1
    rw [range_inclusion_comp hk, range_inclusion_comp hm, ← IntermediateField.map_sup, h1,
      ← AlgHom.fieldRange_eq_map]
  have hinf : fixedSubgroup ℚ U E = H ⊔ J := by
    change (embed hu).fieldRange.fixingSubgroup = (embed hk).fieldRange.fixingSubgroup ⊔ (embed hm).fieldRange.fixingSubgroup
    have hg : ∀ A B : IntermediateField ℚ E, (A ⊓ B).fixingSubgroup = A.fixingSubgroup ⊔ B.fixingSubgroup :=
      fun A B ↦ (IsGalois.intermediateFieldEquivSubgroup.map_inf A B)
    rw [← hg, range_inclusion_comp hk, range_inclusion_comp hm, range_inclusion_comp hu, h2,
      IntermediateField.map_inf]
  let D := fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (localData_nonempty (E := E) v).some
  have pa := eulerProduct_prod D (permutation_hasEulerProduct D K) (permutation_hasEulerProduct D M)
  have pb := eulerProduct_prod D (permutation_hasEulerProduct D W) (permutation_hasEulerProduct D U)
  rw [hsup, hinf] at pb
  exact artin_quotient_of_embedding D h (squareMap H J) (squareMap_injective H J)
    (squareMap_contains_fixed H J) pa pb

theorem artinHolomorphy_implies_dedekindConjecture :
    ArtinHolomorphy.Statement → DedekindConjecture.Statement :=
  fun h ↦ ⟨artinHolomorphy_implies_dedekindQuotient h, artinHolomorphy_implies_dedekindCompositum h⟩
