import SupportToMalle
import R09CGT
import TowerProof
noncomputable section
namespace Row09MasterReduction
open NumberField Module
open ClassGroupsAndFields.CountingFields (Subfields AtMost index)
open ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion
open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants
open scoped Classical
local notation "Ω" => AlgebraicClosure ℚ

/-- The binary five-fold support predicate exactly characterizes the archived target. -/
theorem supportIffStatement : UnramifiedOutsideWith fiveExponentialsConstant ↔
    ClassGroupsAndFields.Statement := by
  constructor
  · intro hu
    exact Tower09.adapter towerCore09 ⟨hu, EmbeddingIndex.universal fiveExponentialsConstant hu,
      support_to_CGT hu⟩
  · exact fun h => h.1.1

open IntermediateField

/-- The two automorphisms give the full trace of every element. -/
theorem tracePair (K : Type) [Field K] [NumberField K] (hk : finrank ℚ K = 2) :
    ∃ τ : K ≃ₐ[ℚ] K, (∀ x, τ (τ x) = x) ∧
      (∀ x, algebraMap ℚ K (Algebra.trace ℚ K x) = x + τ x) ∧
      ∀ x, algebraMap ℚ K (Algebra.norm ℚ x) = x * τ x := by
  let : Algebra.IsQuadraticExtension ℚ K := .mk hk
  let := Algebra.IsQuadraticExtension.isGalois ℚ K
  have hc : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hk]
  obtain ⟨τ, ht⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card (K ≃ₐ[ℚ] K)) 1
  have hall : (Finset.univ : Finset (K ≃ₐ[ℚ] K)) = {1, τ} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hc, Ne.symm ht]
  have hi : τ * τ = 1 := by
    have hm : τ * τ ∈ ({1, τ} : Finset (K ≃ₐ[ℚ] K)) := hall ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_right (fun he => ht (mul_left_cancel (he.trans (mul_one τ).symm)))
  refine ⟨τ, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [← AlgEquiv.mul_apply, hi, AlgEquiv.one_apply]
  · rw [trace_eq_sum_automorphisms, hall, Finset.sum_pair (Ne.symm ht), AlgEquiv.one_apply]
  · rw [Algebra.norm_eq_prod_automorphisms, hall, Finset.prod_pair (Ne.symm ht), AlgEquiv.one_apply]

theorem integralShape {K : Type} [Field K] [NumberField K] (τ : K ≃ₐ[ℚ] K)
    (ht : ∀ x, algebraMap ℚ K (Algebra.trace ℚ K x) = x + τ x)
    (hn : ∀ x, algebraMap ℚ K (Algebra.norm ℚ x) = x * τ x)
    (a b : 𝓞 K)
    (hd : (discr K : K) = ((a : K) * τ b - (b : K) * τ a) ^ 2) :
    ∃ t u : ℤ, discr K = t ^ 2 - 4 * u := by
  have htr (x : 𝓞 K) : (Algebra.trace ℤ (𝓞 K) x : K) = (x : K) + τ x := by
    have h := ht (algebraMap (𝓞 K) K x)
    rw [Algebra.trace_localization ℤ (nonZeroDivisors ℤ), ← IsScalarTower.algebraMap_apply,
      algebraMap_int_eq] at h
    exact h
  have hnorm (x : 𝓞 K) : (Algebra.norm ℤ x : K) = (x : K) * τ x := by
    have h := hn (algebraMap (𝓞 K) K x)
    rw [Algebra.norm_localization ℤ (nonZeroDivisors ℤ), ← IsScalarTower.algebraMap_apply,
      algebraMap_int_eq] at h
    exact h
  let T := Algebra.trace ℤ (𝓞 K)
  refine ⟨T a * T b - T (a * b), Algebra.norm ℤ a * Algebra.norm ℤ b, ?_⟩
  apply Int.cast_injective (α := K)
  simp only [hd, T, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, htr, hnorm,
    show ((a*b : 𝓞 K) : K) = (a : K) * (b : K) from map_mul (algebraMap (𝓞 K) K) a b, map_mul]
  ring

/-- Determinant of the two columns of conjugates, formed inside K. -/
theorem antiRoot (K : Type) [Field K] [NumberField K] (hk : finrank ℚ K = 2) :
    (∃ t u : ℤ, discr K = t ^ 2 - 4 * u) ∧
    ∃ r : K, r ≠ 0 ∧ r ^ 2 = (discr K : K) ∧ ∀ q : ℚ, algebraMap ℚ K q ≠ r := by
  obtain ⟨τ, hi, ht, hnm⟩ := tracePair K hk
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin 2 := Fintype.equivOfCardEq
    ((finrank_eq_card_basis (integralBasis K)).symm.trans (hk.trans (Fintype.card_fin 2).symm))
  let b := (integralBasis K) ∘ e.symm
  let r := b 0 * τ (b 1) - b 1 * τ (b 0)
  have hr : (discr K : K) = r ^ 2 := by
    calc
      _ = algebraMap ℚ K (Algebra.discr ℚ b) := by
        unfold b
        rw [Algebra.discr_reindex, ← coe_discr, map_intCast]
      _ = _ := by
        rw [Algebra.discr_def, Matrix.det_fin_two]
        simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, map_sub, map_mul, ht]
        unfold r
        ring
  refine ⟨integralShape τ ht hnm (RingOfIntegers.basis K (e.symm 0))
    (RingOfIntegers.basis K (e.symm 1)) ?_, ?_⟩
  · simpa only [r, b, Function.comp_apply, integralBasis_apply] using! hr
  have hn : r ≠ 0 := by
    intro hz
    have hn' : (discr K : K) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
    exact hn' (by rw [hr, hz, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  refine ⟨r, hn, hr.symm, fun q hq => ?_⟩
  have ha : τ r = -r := by
    simp only [r, map_sub, map_mul, hi]
    ring
  have hf : τ r = r := by rw [← hq, τ.commutes]
  have hz : (2 : K) * r = 0 := by
    rw [two_mul, ← sub_neg_eq_add, ← ha, hf, sub_self]
  exact hn ((mul_eq_zero.mp hz).resolve_left (by norm_num))

/-- The signed discriminant generates the specified embedded field via either root. -/
theorem generates (K : Subfields) (hk : finrank ℚ K.1 = 2) :
    ∃ r : Ω, r ≠ 0 ∧ r ^ 2 = (discr K.1 : Ω) ∧ ℚ⟮r⟯ = K.1 := by
  obtain ⟨x,hx,hs,hq⟩ := (antiRoot K.1 hk).2
  let r := K.1.val x
  have hr : r ∈ K.1 := x.property
  have hnot : r ∉ (⊥ : IntermediateField ℚ Ω) := by
    intro h
    obtain ⟨q,hq'⟩ := mem_bot.mp h
    exact hq q (K.1.val.injective ((K.1.val.commutes q).trans hq'))
  refine ⟨r, (map_ne_zero_iff _ K.1.val.injective).mpr hx, ?_, ?_⟩
  · unfold r
    rw [← map_pow, hs, map_intCast]
  · have hle := adjoin_simple_le_iff.mpr hr
    let : FiniteDimensional ℚ ℚ⟮r⟯ :=
      FiniteDimensional.of_injective (inclusion hle).toLinearMap (inclusion_injective hle)
    apply IntermediateField.eq_of_le_of_finrank_le hle
    have hpos : 0 < finrank ℚ ℚ⟮r⟯ := finrank_pos
    have hne : finrank ℚ ℚ⟮r⟯ ≠ 1 := by
      intro h
      exact hnot ((IntermediateField.finrank_eq_one_iff.mp h) ▸ mem_adjoin_simple_self ℚ r)
    omega

/-- A code refers to equality in the fixed closure. -/
def Rooted (K : Subfields) (z : ℤ) : Prop :=
  ∃ x : Ω, x ^ 2 = (z : Ω) ∧ ℚ⟮x⟯ = K.1

theorem discrRoot (K : Subfields) (hk : finrank ℚ K.1 = 2) : Rooted K (discr K.1) := by
  obtain ⟨x, _, hx, he⟩ := generates K hk
  exact ⟨x, hx, he⟩

theorem rootUnique {K L : Subfields} {z : ℤ} (hk : Rooted K z) (hl : Rooted L z) : K = L := by
  obtain ⟨x,hx,he⟩ := hk
  obtain ⟨y,hy,hf⟩ := hl
  apply Subtype.ext
  rw [← he, ← hf]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hy.symm) with h | h
  · rw [h]
  · apply le_antisymm
    · apply adjoin_simple_le_iff.mpr
      rw [h]
      exact IntermediateField.neg_mem _ (mem_adjoin_simple_self ℚ y)
    · apply adjoin_simple_le_iff.mpr
      rw [show y = -x by rw [h, neg_neg]]
      exact IntermediateField.neg_mem _ (mem_adjoin_simple_self ℚ x)

theorem rootNontrivial {K : Subfields} (hk : finrank ℚ K.1 = 2) : ¬ Rooted K 1 := by
  rintro ⟨x,hx,he⟩
  have h : x ^ 2 = (1 : Ω) ^ 2 := by rw [hx, Int.cast_one, one_pow]
  have hb : x ∈ (⊥ : IntermediateField ℚ Ω) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · rw [h]
      exact one_mem _
    · rw [h]
      exact IntermediateField.neg_mem _ (one_mem _)
  have hbot := bot_unique (adjoin_simple_le_iff.mpr hb)
  rw [← he, hbot, IntermediateField.finrank_bot] at hk
  contradiction

theorem removeSquare {K : Subfields} {z : ℤ} {b : ℕ} (hb : b ≠ 0)
    (h : Rooted K ((b : ℤ) ^ 2 * z)) : Rooted K z := by
  obtain ⟨x,hx,he⟩ := h
  have hn : (b : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hb
  refine ⟨x / b, ?_, ?_⟩
  · rw [div_pow, hx, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  · rw [← he]
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr (IntermediateField.div_mem _ (mem_adjoin_simple_self ℚ x) (IntermediateField.natCast_mem _ b))
    · apply adjoin_simple_le_iff.mpr
      have hm := (ℚ⟮x / (b : Ω)⟯).mul_mem (mem_adjoin_simple_self ℚ (x / (b : Ω)))
        ((ℚ⟮x / (b : Ω)⟯).natCast_mem b)
      rwa [div_mul_cancel₀ _ hn] at hm

def signValue (s : Bool) (a : ℕ) : ℤ := if s then -(a : ℤ) else a

def value (u : Bool × Finset ℕ) : ℤ := signValue u.1 (∏ p ∈ u.2, p)

def supported (d m : ℕ) : Set Subfields :=
  {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}

def codes (m : ℕ) : Finset (Bool × Finset ℕ) :=
  (Finset.univ ×ˢ m.primeFactors.powerset).erase (false, ∅)

theorem codeExists {m : ℕ} (hm : 0 < m) {K : Subfields} (hK : K ∈ supported 2 m) :
    ∃ u ∈ codes m, Rooted K (value u) ∧ ∃ c : ℤ, discr K.1 = c ^ 2 * value u := by
  obtain ⟨hk,hs⟩ := hK
  obtain ⟨b,a,hab,ha⟩ := exists_sq_mul_squarefree (discr K.1).natAbs
  have hb : b ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at hab
    exact Int.natAbs_ne_zero.mpr (discr_ne_zero K.1) hab.symm
  have hsub : a.primeFactors ⊆ m.primeFactors := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hd : p ∣ (discr K.1).natAbs := hab ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
    exact Nat.mem_primeFactors.mpr ⟨hp',hs p hp' (Int.natCast_dvd.mpr hd),hm.ne'⟩
  have hu : ∃ s, discr K.1 = (b : ℤ) ^ 2 * signValue s a := by
    rcases Int.natAbs_eq_iff.mp hab.symm with h | h
    · exact ⟨false, by simpa only [signValue, Bool.false_eq_true, ite_false, Nat.cast_mul,
        Nat.cast_pow] using h⟩
    · exact ⟨true, by simpa only [signValue, ite_true, mul_neg, Nat.cast_mul, Nat.cast_pow] using h⟩
  obtain ⟨s,hz⟩ := hu
  let u := (s, a.primeFactors)
  have hr : Rooted K (value u) := by
    change Rooted K (signValue s (∏ p ∈ a.primeFactors, p))
    rw [Nat.prod_primeFactors_of_squarefree ha]
    exact removeSquare hb (hz ▸ discrRoot K hk)
  refine ⟨u,Finset.mem_erase.mpr ⟨?_,Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_powerset.mpr hsub⟩⟩,hr,b,?_⟩
  · intro he
    rw [he, show value (false, ∅) = 1 by simp [value,signValue]] at hr
    exact rootNontrivial hk hr
  change discr K.1 = (b : ℤ) ^ 2 * signValue s (∏ p ∈ a.primeFactors, p)
  rwa [Nat.prod_primeFactors_of_squarefree ha]

theorem labelCount {ι : Type} (S : Set Subfields) (t : Finset ι) (v : ι → ℤ)
    (h : ∀ K ∈ S, ∃ i ∈ t, Rooted K (v i)) : S.Finite ∧ S.ncard ≤ t.card := by
  have hc (K : S) : ∃ i : t, Rooted K.val (v i) := by
    obtain ⟨i,hi,hr⟩ := h _ K.property
    exact ⟨⟨i, hi⟩, hr⟩
  choose f hf using hc
  have hinj : Function.Injective f := by
    intro K L he
    apply Subtype.ext
    have hK := hf K
    rw [he] at hK
    exact rootUnique hK (hf L)
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective f hinj), ?_⟩
  simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_le_card_of_injective f hinj

theorem quadraticCount (m : ℕ) (hm : 0 < m) :
    (supported 2 m).Finite ∧ (supported 2 m).ncard ≤ 2 * 2 ^ m.primeFactors.card - 1 := by
  have hc : (codes m).card = 2 * 2 ^ m.primeFactors.card - 1 := by
    unfold codes
    rw [Finset.card_erase_of_mem (by simp), Finset.card_product, Finset.card_powerset]
    simp
  rw [← hc]
  apply labelCount _ _ value
  intro K h
  obtain ⟨u,hu,hr,_⟩ := codeExists hm h
  exact ⟨u,hu,hr⟩

theorem squareFour (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rw [sq, Int.mul_emod]
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> norm_num

theorem signFour {z c t u : ℤ} (ha : c ^ 2 * z = t ^ 2 - 4 * u)
    (hb : ¬ (2 : ℤ) ∣ c ^ 2 * z) : z % 4 = 1 := by
  have ht := squareFour t
  have hr : (c ^ 2 * z) % 4 = 1 := by omega
  rw [Int.mul_emod] at hr
  rcases squareFour c with h | h <;> simp [h] at hr
  exact hr

def oddValue (s : Finset ℕ) : ℤ :=
  let z : ℤ := (∏ p ∈ s, p : ℕ)
  if z % 4 = 1 then z else -z

theorem oddCount (m : ℕ) (hm : 0 < m) (ho : ¬ 2 ∣ m) :
    (supported 2 m).Finite ∧ (supported 2 m).ncard ≤ 2 ^ m.primeFactors.card - 1 := by
  let t := m.primeFactors.powerset.erase ∅
  have hc : t.card = 2 ^ m.primeFactors.card - 1 := by
    unfold t
    rw [Finset.card_erase_of_mem (by simp), Finset.card_powerset]
  rw [← hc]
  apply labelCount _ _ oddValue
  intro K h
  obtain ⟨⟨s,S⟩,hu,hr,c,he⟩ := codeExists hm h
  obtain ⟨a,b,hab⟩ := (antiRoot K.1 h.1).1
  have hv : value (s,S) % 4 = 1 := by
    apply signFour (he.symm.trans hab)
    rw [← he]
    exact fun hd => ho (h.2 2 Nat.prime_two hd)
  have hv' : oddValue S = value (s,S) := by
    cases s
    · simp [value, signValue] at hv
      simp [oddValue, value, signValue, hv]
    · change (-((∏ p ∈ S, p : ℕ) : ℤ)) % 4 = 1 at hv
      have hh : ((∏ p ∈ S, p : ℕ) : ℤ) % 4 ≠ 1 := by omega
      simp only [oddValue, hh, ite_false]
      rfl
  rw [← hv'] at hr
  refine ⟨S, Finset.mem_erase.mpr ⟨?_,(Finset.mem_product.mp (Finset.mem_erase.mp hu).2).2⟩,hr⟩
  intro hs
  rw [hs, show oddValue ∅ = 1 by norm_num [oddValue]] at hr
  exact rootNontrivial h.1 hr

/-- Any integral pair has discriminant equal to the field discriminant times a square. -/
theorem pairIndex (K : Type) [Field K] [NumberField K] (hk : finrank ℚ K = 2)
    (v : Fin 2 → 𝓞 K) : ∃ k : ℤ, Algebra.discr ℤ v = k ^ 2 * discr K := by
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin 2 := Fintype.equivOfCardEq
    ((finrank_eq_card_basis (integralBasis K)).symm.trans (hk.trans (Fintype.card_fin 2).symm))
  let b := (RingOfIntegers.basis K).reindex e
  let P := b.toMatrix v
  refine ⟨P.det, ?_⟩
  have h : Matrix.vecMul b (P.map (algebraMap ℤ (𝓞 K))) = v := by
    funext j
    refine Eq.trans ?_ (b.sum_repr (v j))
    unfold Matrix.vecMul dotProduct
    apply Finset.sum_congr rfl
    intro i _
    change b i * algebraMap ℤ (𝓞 K) (b.repr (v j) i) = _
    rw [mul_comm, Algebra.smul_def]
  simpa only [h, discr_eq_discr] using Algebra.discr_of_matrix_vecMul (A := ℤ) b P

theorem pairDiscr (K : Type) [Field K] [NumberField K] (hk : finrank ℚ K = 2)
    (τ : K ≃ₐ[ℚ] K) (ht : ∀ x, algebraMap ℚ K (Algebra.trace ℚ K x) = x + τ x)
    (y : K) (hy : IsIntegral ℤ y) (D : ℤ) (hd : (y - τ y) ^ 2 = (D : K)) :
    ∃ k : ℤ, D = k ^ 2 * discr K := by
  let v : Fin 2 → 𝓞 K := ![1, ⟨y,hy⟩]
  obtain ⟨k,hk'⟩ := pairIndex K hk v
  refine ⟨k, ?_⟩
  rw [← hk']
  apply Int.cast_injective (α := K)
  have htr (x : 𝓞 K) : (Algebra.trace ℤ (𝓞 K) x : K) = (x : K) + τ x := by
    have h := ht (algebraMap (𝓞 K) K x)
    rw [Algebra.trace_localization ℤ (nonZeroDivisors ℤ), ← IsScalarTower.algebraMap_apply,
      algebraMap_int_eq] at h
    exact h
  have hm (a b : 𝓞 K) : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) :=
    map_mul (algebraMap (𝓞 K) K) a b
  rw [← hd, Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Int.cast_sub, Int.cast_mul,
    htr, hm, show (v 0 : K) = 1 from rfl, show (v 1 : K) = y from rfl, map_mul, map_one]
  ring

open Polynomial in
theorem halfIntegral {K : Type} [Field K] [NumberField K] {x : K} {z : ℤ}
    (hx : x ^ 2 = (z : K)) (hz : z % 4 = 1) : IsIntegral ℤ ((1+x)/2) := by
  obtain ⟨u,hu⟩ : (4 : ℤ) ∣ z-1 := by omega
  refine ⟨X ^ 2 - (X + C u), monic_X_pow_sub (by rw [degree_X_add_C]; norm_num), ?_⟩
  have he : (z : K) - 1 = 4 * (u : K) := by exact_mod_cast hu
  change aeval ((1+x)/2) (X ^ 2 - (X + C u)) = 0
  simp only [map_sub, map_pow, aeval_X, map_add, aeval_C, algebraMap_int_eq]
  linear_combination (hx + he) / 4

theorem quadraticRealization {z : ℤ} (hz : Squarefree z) (hne : z ≠ 1) :
    ∃ K : Subfields, finrank ℚ K.1 = 2 ∧
      (∃ k : ℤ, 4 * z = k ^ 2 * discr K.1) ∧ (z % 4 = 1 → discr K.1 ∣ z) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (z : Ω) (by decide : 0 < 2)
  have hns : ¬IsSquare (z : ℚ) := by
    rw [Rat.isSquare_intCast_iff]
    rintro ⟨a,ha⟩
    rcases Int.isUnit_iff.mp (hz a ha.symm.dvd) with h | h <;>
      exact hne (by rw [ha,h]; norm_num)
  have hnot : r ∉ (⊥ : IntermediateField ℚ Ω) := by
    intro h
    obtain ⟨q,hq⟩ := mem_bot.mp h
    apply hns
    refine ⟨q, (algebraMap ℚ Ω).injective ?_⟩
    rw [map_intCast, map_mul, hq, ← sq, hr]
  have hpow : r ^ 2 = algebraMap ℚ Ω (z : ℚ) := by rw [map_intCast, hr]
  have hint : IsIntegral ℚ r := IsIntegral.of_pow (by decide : 0 < 2)
    (hpow.symm ▸ isIntegral_algebraMap)
  let K : Subfields := ⟨ℚ⟮r⟯, adjoin.finiteDimensional hint⟩
  let _ : NumberField K.1 := @NumberField.mk _ _ inferInstance K.2
  have hk : finrank ℚ K.1 = 2 := by
    have hu : finrank ℚ ℚ⟮r⟯ ≤ 2 := by
      rw [adjoin.finrank hint]
      have hf : Polynomial.aeval r (Polynomial.X ^ 2 - Polynomial.C (z : ℚ)) = 0 := by simp [hr]
      simpa only [Polynomial.natDegree_X_pow_sub_C] using
        Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ r hf)
          (Polynomial.X_pow_sub_C_ne_zero (by decide : 0 < 2) (z : ℚ))
    have hp : 0 < finrank ℚ K.1 := finrank_pos
    have hn : finrank ℚ K.1 ≠ 1 := fun h =>
      hnot (adjoin_simple_eq_bot_iff.mp (IntermediateField.finrank_eq_one_iff.mp h))
    change finrank ℚ K.1 ≤ 2 at hu
    omega
  let x : K.1 := ⟨r, mem_adjoin_simple_self ℚ r⟩
  have hx : x ^ 2 = (z : K.1) := by
    apply K.1.val.injective
    rw [map_pow, map_intCast]
    exact hr
  obtain ⟨τ,_,ht,_⟩ := tracePair K.1 hk
  have ha : τ x = -x := by
    have h : τ x ^ 2 = x ^ 2 := by rw [← map_pow, hx, map_intCast]
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left fun he => ?_
    apply hnot
    apply mem_bot.mpr
    refine ⟨Algebra.trace ℚ K.1 x / 2, ?_⟩
    rw [← K.1.val.commutes, map_div₀, ht, he, map_ofNat, add_self_div_two]
    rfl
  refine ⟨K,hk,?_,?_⟩
  · have hi : IsIntegral ℤ x := IsIntegral.of_pow (by decide : 0 < 2)
      (hx.symm ▸ isIntegral_intCast z)
    apply pairDiscr K.1 hk τ ht x hi
    rw [ha, Int.cast_mul, Int.cast_ofNat, ← hx]
    ring
  · intro h
    obtain ⟨k,hk'⟩ := pairDiscr K.1 hk τ ht ((1+x)/2) (halfIntegral hx h) z (by
      rw [map_div₀, map_add, map_one, ha, map_ofNat, ← hx]
      ring)
    exact hk'.symm ▸ dvd_mul_left _ _

theorem productFacts {m : ℕ} {S : Finset ℕ} (hS : S ⊆ m.primeFactors) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S ∧ (∏ p ∈ S, p) ∣ m := by
  have hp : ∀ p ∈ S, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors (hS h)
  refine ⟨?_, Nat.primeFactors_prod hp,
    (Finset.prod_dvd_prod_of_subset _ _ (fun x => x) hS).trans (Nat.prod_primeFactors_dvd _)⟩
  clear hS
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    rw [Finset.prod_insert h, Nat.squarefree_mul_iff]
    have h' : ∀ q ∈ S, Nat.Prime q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hpp := hp p (Finset.mem_insert_self _ _)
    refine ⟨hpp.coprime_iff_not_dvd.mpr ?_, hpp.prime.squarefree, ih h'⟩
    intro hd
    have hn : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (h' q hq).pos
    exact h (Nat.primeFactors_prod h' ▸ Nat.mem_primeFactors.mpr ⟨hpp, hd, hn.ne'⟩)

theorem indexUnique {z w D k l : ℤ} (hz : Squarefree z) (hw : Squarefree w)
    (hk : 4 * z = k ^ 2 * D) (hl : 4 * w = l ^ 2 * D) : z = w := by
  have h : k ^ 2 * w = l ^ 2 * z := by
    apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
    linear_combination k ^ 2 * hl - l ^ 2 * hk
  have hn : k ≠ 0 := by
    intro he
    rw [he] at hk
    exact hz.ne_zero (by nlinarith)
  have hn' : l ≠ 0 := by
    intro he
    rw [he] at hl
    exact hw.ne_zero (by nlinarith)
  have hkn := Int.natAbs_ne_zero.mpr hn
  have hln := Int.natAbs_ne_zero.mpr hn'
  have hzn := Int.natAbs_ne_zero.mpr hz.ne_zero
  have hwn := Int.natAbs_ne_zero.mpr hw.ne_zero
  have he : k.natAbs = l.natAbs := by
    apply Nat.eq_of_factorization_eq hkn hln
    intro p
    have he' := congrArg (fun x : ℤ => x.natAbs.factorization p) h
    simp only [Int.natAbs_mul, Int.natAbs_pow, Nat.factorization_mul (pow_ne_zero _ hkn) hwn,
      Nat.factorization_mul (pow_ne_zero _ hln) hzn, Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul] at he'
    have hz' := (Nat.squarefree_iff_factorization_le_one hzn).mp
      (Int.squarefree_natAbs.mpr hz) p
    have hw' := (Nat.squarefree_iff_factorization_le_one hwn).mp
      (Int.squarefree_natAbs.mpr hw) p
    omega
  have hsq : k ^ 2 = l ^ 2 := by rw [← Int.natAbs_sq, ← Int.natAbs_sq l, he]
  rw [hsq] at hk
  exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (hk.trans hl.symm)

theorem realizeSupported {z : ℤ} {m : ℕ} (hz : Squarefree z) (hne : z ≠ 1)
    (hd : z.natAbs ∣ m) (ho : 2 ∣ m ∨ z % 4 = 1) :
    ∃ K ∈ supported 2 m, ∃ k : ℤ, 4 * z = k ^ 2 * discr K.1 := by
  obtain ⟨K,hK,⟨k,hk⟩,hu⟩ := quadraticRealization hz hne
  refine ⟨K, ⟨hK, fun p hp hpd => ?_⟩, k, hk⟩
  rcases ho with h2 | h
  · have hp' : p ∣ 4 * z.natAbs := by
      have hp4 : (p : ℤ) ∣ 4 * z := hk.symm ▸ dvd_mul_of_dvd_right hpd _
      simpa only [Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl] using Int.natCast_dvd.mp hp4
    rcases hp.dvd_mul.mp hp' with h4 | h'
    · exact (hp.dvd_of_dvd_pow (show p ∣ (2 : ℕ) ^ 2 from h4)).trans h2
    · exact h'.trans hd
  · exact (Int.natCast_dvd.mp (hpd.trans (hu h))).trans hd

theorem lowerCount {ι : Type} {m : ℕ} (hm : 0 < m) (t : Finset ι) (v : ι → ℤ)
    (hv : ∀ i ∈ t, Squarefree (v i) ∧ v i ≠ 1 ∧ (v i).natAbs ∣ m ∧
      (2 ∣ m ∨ v i % 4 = 1))
    (hinj : Set.InjOn v (↑t : Set ι)) : t.card ≤ (supported 2 m).ncard := by
  have h (i : t) : ∃ K : supported 2 m, ∃ k : ℤ, 4 * v i = k ^ 2 * discr K.val.1 := by
    obtain ⟨hz,hn,hd,ho⟩ := hv i i.property
    obtain ⟨K,hK,hk⟩ := realizeSupported hz hn hd ho
    exact ⟨⟨K,hK⟩,hk⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j he
    obtain ⟨k,hk⟩ := hf i
    obtain ⟨l,hl⟩ := hf j
    rw [he] at hk
    exact Subtype.ext (hinj i.property j.property
      (indexUnique (hv i i.property).1 (hv j j.property).1 hk hl))
  let _ := (quadraticCount m hm).1.to_subtype
  simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_le_card_of_injective f hi

theorem absValue (s : Bool) (S : Finset ℕ) : (value (s,S)).natAbs = ∏ p ∈ S, p := by
  cases s
  · rfl
  · exact Int.natAbs_neg _

theorem absOddValue (S : Finset ℕ) : (oddValue S).natAbs = ∏ p ∈ S, p := by
  unfold oddValue
  dsimp only
  split
  · rfl
  · exact Int.natAbs_neg _

theorem evenExact (m : ℕ) (hm : 0 < m) (h2 : 2 ∣ m) :
    (supported 2 m).ncard = 2 * 2 ^ m.primeFactors.card - 1 := by
  apply le_antisymm (quadraticCount m hm).2
  have hc : (codes m).card = 2 * 2 ^ m.primeFactors.card - 1 := by
    unfold codes
    rw [Finset.card_erase_of_mem (by simp), Finset.card_product, Finset.card_powerset]
    simp
  rw [← hc]
  apply lowerCount hm _ value
  · rintro ⟨s,S⟩ hu
    obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hu
    obtain ⟨hs,hf,hd⟩ := productFacts (Finset.mem_powerset.mp (Finset.mem_product.mp hp).2)
    refine ⟨Int.squarefree_natAbs.mp (by rwa [absValue]), ?_, by rwa [absValue], Or.inl h2⟩
    intro he
    dsimp only at hf
    have he' : S = ∅ := by rw [← hf, ← absValue s, he]; exact Nat.primeFactors_one
    subst S
    cases s
    · exact hne rfl
    · norm_num [value, signValue] at he
  · rintro ⟨s,S⟩ hu ⟨t,T⟩ hv he
    obtain ⟨hs,hf,_⟩ := productFacts
      (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp hu).2).2)
    obtain ⟨_,hf',_⟩ := productFacts
      (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp hv).2).2)
    dsimp only at hf hf'
    have hst : S = T := by rw [← hf, ← absValue s, he, absValue, hf']
    subst T
    have hn : (↑(∏ p ∈ S, p : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne_zero
    cases s <;> cases t
    · rfl
    · change ((∏ p ∈ S, p : ℕ) : ℤ) = -((∏ p ∈ S, p : ℕ) : ℤ) at he
      omega
    · change -((∏ p ∈ S, p : ℕ) : ℤ) = ((∏ p ∈ S, p : ℕ) : ℤ) at he
      omega
    · rfl

theorem oddExact (m : ℕ) (hm : 0 < m) (ho : ¬ 2 ∣ m) :
    (supported 2 m).ncard = 2 ^ m.primeFactors.card - 1 := by
  apply le_antisymm (oddCount m hm ho).2
  let t := m.primeFactors.powerset.erase ∅
  have hc : t.card = 2 ^ m.primeFactors.card - 1 := by
    unfold t
    rw [Finset.card_erase_of_mem (by simp), Finset.card_powerset]
  rw [← hc]
  apply lowerCount hm _ oddValue
  · intro S hu
    obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hu
    obtain ⟨hs,hf,hd⟩ := productFacts (Finset.mem_powerset.mp hp)
    refine ⟨Int.squarefree_natAbs.mp (by rwa [absOddValue]), ?_, by rwa [absOddValue], Or.inr ?_⟩
    · intro he
      apply hne
      rw [← hf, ← absOddValue, he]
      exact Nat.primeFactors_one
    · have hn : ¬ 2 ∣ (∏ p ∈ S, p) := fun h => ho (h.trans hd)
      unfold oddValue
      dsimp only
      split <;> omega
  · intro S hu T hv he
    have hf := (productFacts (Finset.mem_powerset.mp (Finset.mem_erase.mp hu).2)).2.1
    have hf' := (productFacts (Finset.mem_powerset.mp (Finset.mem_erase.mp hv).2)).2.1
    rw [← hf, ← absOddValue, he, absOddValue, hf']

/-- Exact count of embedded quadratic fields supported on the primes of m. -/
theorem quadraticExact (m : ℕ) (hm : 0 < m) :
    (supported 2 m).Finite ∧
      (supported 2 m).ncard = (if 2 ∣ m then 2 else 1) * 2 ^ m.primeFactors.card - 1 := by
  refine ⟨(quadraticCount m hm).1, ?_⟩
  split
  · exact evenExact m hm (by assumption)
  · rw [one_mul]
    exact oddExact m hm (by assumption)

theorem endpoints :
    (supported 2 1).ncard = 0 ∧ (supported 2 2).ncard = 3 := by
  constructor
  · rw [oddExact 1 (by decide) (by decide), Nat.primeFactors_one]; decide
  · rw [evenExact 2 (by decide) (by decide), Nat.prime_two.primeFactors]; decide

open ClassGroupsAndFields.AbcStatement (tower)

/-- Integer split, keeping 2 on the large side at n = 1. -/
theorem splitPrimes (m n : ℕ) (hm : 0 < m) :
    ∃ i j : ℕ, m.primeFactors.card = i + j ∧ i ≤ 2 ^ n - 2 ∧ (2 ^ j) ^ n ≤ m := by
  let A := m.primeFactors.filter (fun p => p < 2 ^ n)
  let B := m.primeFactors.filter (fun p => ¬ p < 2 ^ n)
  refine ⟨A.card, B.card, (Finset.card_filter_add_card_filter_not _).symm, ?_, ?_⟩
  · have hs : A ⊆ Finset.Ico 2 (2 ^ n) := by
      intro p hp
      obtain ⟨hp',hlt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Ico.mpr ⟨(Nat.prime_of_mem_primeFactors hp').two_le, hlt⟩
    exact (Finset.card_le_card hs).trans_eq (Nat.card_Ico _ _)
  · rw [Nat.pow_right_comm, ← Finset.prod_const]
    apply le_trans (b := ∏ p ∈ B, p)
    · exact Finset.prod_le_prod (fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
    · exact Nat.le_of_dvd hm ((Finset.prod_dvd_prod_of_subset B m.primeFactors
        (fun p => p) (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _))

theorem omegaBound (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (2 : ℝ) ^ m.primeFactors.card ≤ 2 ^ (2 ^ n : ℕ) * (m : ℝ) ^ (1 / (n : ℝ)) := by
  obtain ⟨i,j,hc,hi,hj⟩ := splitPrimes m n hm
  rw [hc, pow_add]
  have h : i ≤ 2 ^ n := hi.trans (Nat.sub_le _ _)
  apply mul_le_mul (pow_le_pow_right₀ (by norm_num) h) _ (by positivity) (by positivity)
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (by exact_mod_cast hn : 0 < (n : ℝ)), Real.rpow_natCast]
  exact_mod_cast hj

theorem towerAbove (k x : ℕ) : x ≤ tower k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans Nat.lt_two_pow_self.le

theorem budget (d g : ℕ) : 2 * 2 ^ (2 ^ (g + 1) : ℕ) ≤ fiveExponentialsConstant d g := by
  let u := 2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6
  have hu : g + 1 ≤ u := (Nat.le_self_pow (by decide : (6 : ℕ) ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have h2 : 2 ^ (g + 1) ≤ tower 3 u :=
    Nat.pow_le_pow_right (by decide) (hu.trans (towerAbove 2 u))
  have h3 : 2 ^ (g + 1) + 1 ≤ tower 4 u :=
    le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) h2)
  rw [Nat.mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) h3

theorem budgetReal (d g m : ℕ) (hm : 0 < m) :
    (↑(2 * 2 ^ m.primeFactors.card : ℕ) : ℝ) ≤
      fiveExponentialsConstant d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)) := by
  have h := omegaBound m (g+1) hm (Nat.succ_pos _)
  rw [Nat.cast_add, Nat.cast_one] at h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast budget d g) (by positivity)

theorem degreeZero (K : Subfields) : finrank ℚ K.1 ≠ 0 :=
  (finrank_pos : 0 < finrank ℚ K.1).ne'

theorem degreeOne (K : Subfields) (h : finrank ℚ K.1 = 1) : K.1 = ⊥ :=
  IntermediateField.finrank_eq_one_iff.mp h

theorem atMostOne (S : Set Subfields) (h : ∀ K ∈ S, finrank ℚ K.1 ≤ 1) :
    S.Finite ∧ S.ncard ≤ 1 := by
  have hb (K : Subfields) (hk : K ∈ S) : K.1 = ⊥ :=
    degreeOne K ((h K hk).antisymm (Nat.one_le_iff_ne_zero.mpr (degreeZero K)))
  have hs : S.Subsingleton := fun K hk L hl => Subtype.ext ((hb K hk).trans (hb L hl).symm)
  let _ := hs.finite.to_subtype
  exact ⟨hs.finite, Set.ncard_le_one_iff_subsingleton.mpr hs⟩

theorem lowCount (d m : ℕ) (hd : d ≤ 2) (hm : 0 < m) :
    (supported d m).Finite ∧ (supported d m).ncard ≤ 2 * 2 ^ m.primeFactors.card := by
  rcases hd.eq_or_lt with he | hl
  · subst d
    obtain ⟨hf,hb⟩ := quadraticCount m hm
    exact ⟨hf, hb.trans (Nat.sub_le _ _)⟩
  · obtain ⟨hf,hb⟩ := atMostOne (supported d m) (fun _ h => h.1.le.trans (Nat.le_of_lt_succ hl))
    exact ⟨hf, hb.trans (Nat.one_le_iff_ne_zero.mpr (by positivity))⟩

theorem lowSupport (d g : ℕ) (hd : d ≤ 2) (m : ℕ) (hm : 0 < m) :
    AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
      (fiveExponentialsConstant d g * (m : ℝ) ^ (1 / (g + 1 : ℝ))) := by
  obtain ⟨hf,hb⟩ := lowCount d m hd hm
  exact ⟨hf, (Nat.cast_le.mpr hb).trans (budgetReal d g m hm)⟩

theorem multiplicityTwo (d D : ℕ) (hd : d ≤ 2) :
    AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} 2 := by
  let S : Set Subfields := {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}
  rcases hd.eq_or_lt with he | hl
  · have hc := labelCount S Finset.univ (fun s => signValue s D) (by
      intro K h
      have hr := discrRoot K (h.1.trans he)
      rcases Int.natAbs_eq_iff.mp h.2 with hD | hD
      · exact ⟨false, Finset.mem_univ _, by rw [hD] at hr; exact hr⟩
      · exact ⟨true, Finset.mem_univ _, by rw [hD] at hr; exact hr⟩)
    have hle : S.ncard ≤ 2 := by simpa using hc.2
    exact ⟨hc.1, by exact_mod_cast hle⟩
  · obtain ⟨hf,hb⟩ := atMostOne S (fun _ h => h.1.le.trans (Nat.le_of_lt_succ hl))
    have hle : S.ncard ≤ 2 := hb.trans (by decide)
    exact ⟨hf, by exact_mod_cast hle⟩

theorem lowMultiplicity (d g : ℕ) (hd : d ≤ 2) (D : ℕ) (hD : 0 < D) :
    AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}
      (fiveExponentialsConstant d g * (D : ℝ) ^ (1 / (g + 1 : ℝ))) := by
  apply Tower09.restrictCount (lowSupport d g hd D hD)
  rintro K ⟨hk,h⟩
  refine ⟨hk, fun p _ hp => ?_⟩
  rw [← h]
  exact Int.natCast_dvd.mp hp

theorem lowSharpMalle (d a g : ℕ) (hd : d ≤ 2) (ha : 0 < a) (X : ℝ) (hX : 1 ≤ X) :
    AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧
      ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
      (fiveExponentialsConstant d g * X ^ ((1 + 1 / (g + 1 : ℝ)) / (a : ℝ))) :=
  EmbeddingIndex.sharp_count d a ha X hX (fiveExponentialsConstant d g)
    (1 / (g + 1 : ℝ)) (Nat.cast_nonneg _) (by positivity) (lowSupport d g hd)

theorem lowMalle (d a g : ℕ) (hd : d ≤ 2) (ha : 0 < a) (X : ℝ) (hX : 1 ≤ X) :
    AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧
      ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
      (fiveExponentialsConstant d g * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ))) :=
  EmbeddingIndex.count d a ha X hX (fiveExponentialsConstant d g)
    (1 / (g + 1 : ℝ)) (Nat.cast_nonneg _) (by positivity) (lowSupport d g hd)

theorem lowLinear (d g : ℕ) (hd : d ≤ 2) (X : ℝ) (hX : 1 ≤ X) :
    AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X}
      (fiveExponentialsConstant d g * X ^ (1 + 1 / (g + 1 : ℝ))) := by
  have h := lowMalle d 1 g hd Nat.one_pos X hX
  rw [Nat.cast_one, div_one] at h
  exact Tower09.restrictCount h (fun K hk => ⟨hk.1,hk.2,fun σ => Nat.eq_zero_or_pos (index K σ)⟩)

theorem quadraticIndexEmpty (a : ℕ) (ha : 2 ≤ a) (X : ℝ) :
    {K : Subfields | finrank ℚ K.1 = 2 ∧ |(discr K.1 : ℝ)| ≤ X ∧
      ∀ σ, index K σ = 0 ∨ a ≤ index K σ} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro K ⟨hk,_,hs⟩
  obtain ⟨σ,hp,hl⟩ := EmbeddingIndex.positive_below_degree K (by rw [hk]; decide)
  rw [hk] at hl
  exact hl.not_ge (ha.trans ((hs σ).resolve_left hp.ne'))

def HighSupport : Prop :=
  ∀ d g m : ℕ, 3 ≤ d → 0 < m →
    AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
      (fiveExponentialsConstant d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)))

theorem highIffSupport : HighSupport ↔ UnramifiedOutsideWith fiveExponentialsConstant := by
  constructor
  · intro h d g m hm
    rcases lt_or_ge d 3 with hd | hd
    · exact lowSupport d g (Nat.le_of_lt_succ hd) m hm
    · exact h d g m hd hm
  · exact fun hu d g m _ hm => hu d g m hm

theorem master : HighSupport ↔ ClassGroupsAndFields.Statement :=
  highIffSupport.trans supportIffStatement

theorem primePower (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    (supported 2 (p ^ k)).ncard = if p = 2 then 3 else 1 := by
  rw [(quadraticExact _ (pow_pos hp.pos k)).2, Nat.primeFactors_pow _ hk.ne',
    hp.primeFactors, Finset.card_singleton]
  by_cases he : p = 2
  · subst p
    simp [hk.ne']
  · have hn : ¬ 2 ∣ p ^ k := fun h => he (((Nat.dvd_prime hp).mp
      (Nat.prime_two.dvd_of_dvd_pow h)).resolve_left (by decide)).symm
    simp [he,hn]

theorem signedEight (z : ℤ) (hz : z = 2 ∨ z = -2) :
    ∃ K ∈ supported 2 2, discr K.1 = 4 * z := by
  have ha : z.natAbs = 2 := by rcases hz with h | h <;> rw [h] <;> rfl
  obtain ⟨K,hK,k,hk⟩ := realizeSupported (m := 2) (z := z)
    (Int.squarefree_natAbs.mp (by rw [ha]; exact Nat.squarefree_two)) (by omega)
    ha.dvd (Or.inl dvd_rfl)
  refine ⟨K,hK,?_⟩
  obtain ⟨t,u,ht⟩ := (antiRoot K.1 hK.1).1
  have ht' := squareFour t
  have hd : k.natAbs ∣ 8 := by
    have h : k ∣ 4 * z := by rw [hk, sq]; exact dvd_mul_of_dvd_left (dvd_mul_right k k) _
    have h' := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_mul, ha] at h'
    exact h'
  have hb := Nat.le_of_dvd (by decide : 0 < 8) hd
  have hlo : -8 ≤ k := by omega
  have hhi : k ≤ 8 := by omega
  interval_cases k <;> norm_num at hk <;> omega

theorem multiplicityAttained :
    {K : Subfields | finrank ℚ K.1 = 2 ∧ (discr K.1).natAbs = 8}.ncard = 2 := by
  obtain ⟨K,hK,h⟩ := signedEight 2 (Or.inl rfl)
  obtain ⟨L,hL,h'⟩ := signedEight (-2) (Or.inr rfl)
  have hne : K ≠ L := by
    intro he
    subst L
    omega
  have ht := multiplicityTwo 2 8 le_rfl
  refine le_antisymm (by exact_mod_cast ht.2) ?_
  refine (Set.ncard_pair hne).ge.trans (Set.ncard_le_ncard ?_ ht.1)
  rintro F (he | he)
  · subst F
    exact ⟨hK.1, by rw [h]; rfl⟩
  · rw [Set.mem_singleton_iff] at he
    subst F
    exact ⟨hL.1, by rw [h']; rfl⟩

theorem quadraticLinear (X : ℝ) :
    AtMost {K | finrank ℚ K.1 = 2 ∧ |(discr K.1 : ℝ)| ≤ X} (2 * (⌊X⌋₊ : ℝ)) := by
  let S : Set Subfields := {K | finrank ℚ K.1 = 2 ∧ |(discr K.1 : ℝ)| ≤ X}
  let t : Finset (Bool × ℕ) := Finset.univ ×ˢ Finset.Icc 1 ⌊X⌋₊
  have h : S.Finite ∧ S.ncard ≤ t.card := by
    apply labelCount _ _ (fun i => signValue i.1 i.2)
    rintro K ⟨hk,hx⟩
    rw [← Frozen.cast_discr] at hx
    have hm : (discr K.1).natAbs ∈ Finset.Icc 1 ⌊X⌋₊ :=
      Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr (discr_ne_zero K.1), Nat.le_floor hx⟩
    have hr := discrRoot K hk
    rcases Int.natAbs_eq (discr K.1) with he | he
    · exact ⟨(false,_), Finset.mem_product.mpr ⟨Finset.mem_univ _,hm⟩,
        by conv at hr => rhs; rw [he]
           exact hr⟩
    · exact ⟨(true,_), Finset.mem_product.mpr ⟨Finset.mem_univ _,hm⟩,
        by conv at hr => rhs; rw [he]
           exact hr⟩
  have hc : t.card = 2 * ⌊X⌋₊ := by simp [t, Nat.card_Icc]
  change AtMost S _
  exact ⟨h.1, by exact_mod_cast h.2.trans_eq hc⟩

/-- Restricting the last premise to radicals is lossless with exactly the same C. -/
def SquarefreeHigh : Prop :=
  ∀ d g m : ℕ, 3 ≤ d → 0 < m → Squarefree m →
    AtMost (supported d m) (fiveExponentialsConstant d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)))

theorem radicalMaster : SquarefreeHigh ↔ ClassGroupsAndFields.Statement := by
  refine Iff.trans ?_ master
  constructor
  · intro h d g m hd hm
    let u := ∏ p ∈ m.primeFactors, p
    obtain ⟨hs,_,hu⟩ := productFacts (m := m) (S := m.primeFactors) (Finset.Subset.refl _)
    have hp : 0 < u := Nat.pos_of_ne_zero hs.ne_zero
    have hb := h d g u hd hp hs
    have he : supported d m = supported d u := by
      apply Set.Subset.antisymm
      · rintro K ⟨hk,hp'⟩
        exact ⟨hk,fun p hpr he' => Finset.dvd_prod_of_mem (fun q : ℕ => q)
          (Nat.mem_primeFactors.mpr ⟨hpr,hp' p hpr he',hm.ne'⟩)⟩
      · rintro K ⟨hk,hp'⟩
        exact ⟨hk,fun p hpr he' => (hp' p hpr he').trans hu⟩
    change AtMost (supported d m) _
    rw [he]
    exact ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.le_of_dvd hm hu)) (by positivity)) (Nat.cast_nonneg _))⟩
  · exact fun h d g m hd hm _ => h d g m hd hm

end Row09MasterReduction
