import row31_phasetests.Presentation
import row31_phasetests.Orbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 1000

namespace Row31.Phase
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Module Row31List

def clearing (d : Datum) : ℕ :=
  let P := skolemPeriod d.1.1.length
  (d.1.1.headD 0).natAbs^P * (1 + inputHeight d.1)^(2*P)

def radius (d : Datum) (s : ℕ) := Walk.bound s d.1.1.length.factorial (clearing d)

theorem clearing_prim : Primrec clearing := by
  have h₀ : Primrec (fun d : Datum => d.1.1.headD 0) :=
    ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.const 0)).of_eq fun _ => List.headD_eq_getD.symm
  have hP := skolemPeriod_primrec.comp (Primrec.list_length.comp
    (Primrec.fst.comp (Primrec.fst (α := LIn) (β := ℕ))))
  exact Primrec.nat_mul.comp (primrec_nat_pow.comp (primrec_int_natAbs.comp h₀) hP)
    (primrec_nat_pow.comp (Primrec.nat_add.comp (Primrec.const 1)
      (inputHeight_primrec.comp Primrec.fst)) (Primrec.nat_mul.comp (Primrec.const 2) hP))

theorem radius_prim : Primrec₂ radius := by
  have hd : Primrec (fun p : Datum × ℕ => p.1.1.1.length.factorial) :=
    primrec_factorial.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  exact (Primrec.nat_mul.comp (primrec_nat_pow.comp hd (Primrec.const 2))
    (primrec_nat_pow.comp (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp
        (primrec_nat_pow.comp (Primrec.const 2) (Primrec.nat_add.comp hd (Primrec.const 1)))
        (primrec_nat_pow.comp (clearing_prim.comp Primrec.fst)
          (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) hd)))) hd)).to₂

noncomputable section

lemma splitting_degree (p : ℚ[X]) : finrank ℚ p.SplittingField ≤ p.natDegree.factorial := by
  let _ : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let _ : IsGalois ℚ p.SplittingField := { }
  have h := Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective p ℂ)
  rw [Nat.card_perm] at h
  rw [← IsGalois.card_aut_eq_finrank]
  exact h.trans (Nat.factorial_le (by simpa only [← Nat.card_coe_set_eq] using p.ncard_rootSet_le ℂ))

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

lemma equation {a : Fin (n+1) → ℤ} {z : K} (h : aeval z (recurrenceCharPoly a) = 0) :
    z^(n+1) = ∑ i, (a i : K)*z^(i : ℕ) := by
  simpa only [recurrenceCharPoly,map_sub,aeval_X_pow,map_sum,map_mul,aeval_C,map_intCast,
    sub_eq_zero] using h

lemma inverse_equation {a : Fin (n+1) → ℤ} {z : K} (h : aeval z (recurrenceCharPoly a) = 0)
    (hz : z ≠ 0) : (a 0 : K)*z⁻¹ = z^n - ∑ i : Fin n, (a i.succ : K)*z^(i : ℕ) := by
  have he := equation h
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, pow_succ] at he
  simp only [Fin.val_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul] at he
  rw [← div_eq_mul_inv, div_eq_iff hz,sub_mul]
  exact eq_sub_of_add_eq he.symm

lemma integral_root {a : Fin (n+1) → ℤ} {z : K} (h : aeval z (recurrenceCharPoly a) = 0) :
    IsIntegral ℤ z := by
  let p : ℤ[X] := ∑ i, C (a i) * X^(i : ℕ)
  have hd : p.natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).trans_le (Nat.le_of_lt_succ i.isLt))
  have hp : p.degree < ↑(n+1) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd))
  refine ⟨X^(n+1) - p,monic_X_pow_sub hp,?_⟩
  change aeval z (X^(n+1) - p) = 0
  simp only [p,map_sub,aeval_X_pow,map_sum,map_mul,map_intCast,eq_intCast,sub_eq_zero]
  exact equation h

lemma integral_inverse {a : Fin (n+1) → ℤ} {z : K} (h : aeval z (recurrenceCharPoly a) = 0)
    (hz : z ≠ 0) : IsIntegral ℤ (((a 0).natAbs : K)*z⁻¹) := by
  have hz' := integral_root h
  have hi : IsIntegral ℤ ((a 0 : K)*z⁻¹) := by
    rw [inverse_equation h hz]
    exact (hz'.pow _).sub (IsIntegral.sum _ fun _ _ => (isIntegral_intCast _).mul (hz'.pow _))
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_total 0 (a 0) with h₀|h₀
  · rwa [abs_of_nonneg h₀]
  · rw [abs_of_nonpos h₀,Int.cast_neg,neg_mul]
    exact hi.neg

lemma height_roots {a : Fin (n+1) → ℤ} {z : ℂ} (h : aeval z (recurrenceCharPoly a) = 0)
    (hz : z ≠ 0) (ha : a 0 ≠ 0) {H : ℕ} (hb : ∑ i, (a i).natAbs ≤ H) :
    ‖z‖ ≤ 1+(H : ℝ) ∧ ‖z⁻¹‖ ≤ 1+(H : ℝ) := by
  have hnorm (x : ℤ) : ‖(x : ℂ)‖ = (x.natAbs : ℝ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Complex.norm_intCast]
  have hb' : (∑ i, ‖(a i : ℂ)‖) ≤ (H : ℝ) := by
    simp_rw [hnorm]
    exact_mod_cast hb
  rcases le_total 1 ‖z‖ with h₁ | h₁
  · refine ⟨?_, by rw [norm_inv]; exact (inv_le_one_of_one_le₀ h₁).trans (by simp)⟩
    have ht : ‖z‖^(n+1) ≤ (H : ℝ) * ‖z‖^n := by
      rw [← norm_pow, equation h]
      apply (norm_sum_le _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right hb' (by positivity))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (Nat.le_of_lt_succ i.isLt)) (norm_nonneg _)
    rw [pow_succ'] at ht
    exact (le_of_mul_le_mul_right ht (pow_pos (norm_pos_iff.mpr hz) _)).trans (by linarith)
  · refine ⟨h₁.trans (by simp),?_⟩
    have ha' : 1 ≤ ‖(a 0 : ℂ)‖ := by
      rw [hnorm]
      exact_mod_cast Int.natAbs_pos.mpr ha
    have hsum : (∑ i : Fin n, ‖(a i.succ : ℂ)‖) ≤ (H : ℝ) := by
      rw [Fin.sum_univ_succ] at hb'
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans hb'
    calc
      _ ≤ ‖(a 0 : ℂ) * z⁻¹‖ := by
        rw [norm_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) ha'
      _ ≤ _ := by
        rw [inverse_equation h hz]
        apply (norm_sub_le _ _).trans
        apply add_le_add
        · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h₁
        · apply (norm_sum_le _ _).trans
          refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum
          rw [norm_mul,norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h₁)

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}

/-- All coordinates are indexed by the original pattern. Off the dominant
circle use 1, so no reindexing is needed, even for repeated moduli. -/
def phases (β : Fin s → ℂ) (b : Fin s) (i : Fin s) : ℂ :=
  β (if i ∈ dominantIndices β then i else b) / β b

def Admissible (z : Fin s → ℂ) (B : ℕ) (w : Fin s → ℂ) : Prop :=
  (∀ i, ‖w i‖ = 1) ∧ ∀ e, Walk.box e B → Walk.mono z e = 1 → Walk.mono w e = 1

lemma phase_unit (h : Presented d β Q) (b : Fin s) (hb : b ∈ dominantIndices β) (i : Fin s) :
    ‖phases β b i‖ = 1 := by
  have hβ := (sampled h).2.2.1
  have hr := rho_pos (sampled h).1 hβ
  have hm : (if i ∈ dominantIndices β then i else b) ∈ dominantIndices β := by
    split <;> assumption
  rw [phases,norm_div,(Finset.mem_filter.mp hm).2,(Finset.mem_filter.mp hb).2,div_self hr.ne']

lemma supplied_box {a : Fin (n+1) → ℤ} {H P : ℕ}
    (ha : a 0 ≠ 0) (hH : ∑ i, (a i).natAbs ≤ H)
    (x : Fin s → K) (hx : ∀ i, aeval (x i) (recurrenceCharPoly a) = 0)
    (hn : ∀ i, x i ≠ 0) (b i : Fin s) :
    let D := (a 0).natAbs^P * (1+H)^(2*P)
    IsIntegral ℤ ((D : K) * ((x i/x b)^P)⁻¹) ∧
      ∀ φ : K →+* ℂ, ‖φ (((x i/x b)^P)⁻¹)‖ ≤ D := by
  dsimp only
  constructor
  · have ht := ((integral_inverse (hx i) (hn i)).mul (integral_root (hx b))).pow P
    have ht' := ht.mul ((isIntegral_natCast (R := ℤ) (B := K) (1+H)).pow (2*P))
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,← inv_pow,inv_div,div_eq_mul_inv]
    convert ht' using 1
    ring
  · intro φ
    have bounds (j : Fin s) : ‖φ (x j)‖ ≤ 1 + (H : ℝ) ∧ ‖(φ (x j))⁻¹‖ ≤ 1 + (H : ℝ) := by
      apply height_roots _ ((map_ne_zero_iff φ φ.injective).mpr (hn j)) ha hH
      rw [← RingHom.toRatAlgHom_apply, aeval_algHom_apply,hx,map_zero]
    rw [← inv_pow,inv_div,map_pow,map_div₀,div_eq_mul_inv,norm_pow,norm_mul,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_one,pow_mul,sq]
    have h1 : (1 : ℝ) ≤ (a 0).natAbs := by exact_mod_cast Int.natAbs_pos.mpr ha
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1))
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (bounds b).1 (bounds i).2 (norm_nonneg _) (by positivity)) _

/-- Finite algebraic description of the orbit for the *given datum*, with no
supplied field, root list or denominator as an extra assumption. -/
theorem phase_closure (h : Presented d β Q) (b : Fin s) (hb : b ∈ dominantIndices β)
    (w : Fin s → ℂ) :
    w ∈ closure (Set.range fun m : ℕ => fun i => phases β b i ^ m) ↔
      Admissible (phases β b) (radius d s) w := by
  have hz := phase_unit h b hb
  have hk := presented_pos h
  obtain ⟨k,H,a,u,r,hu,_,rfl,hf,_⟩ := h
  simp only [dataOf,List.length_ofFn] at hk
  cases k with
  | zero => omega
  | succ n =>
    let p := recurrenceCharPoly a
    let F := IntermediateField.adjoin ℚ (p.rootSet ℂ)
    let _ : p.IsSplittingField ℚ F :=
      IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    let _ : FiniteDimensional ℚ F := Polynomial.IsSplittingField.finiteDimensional F p
    let _ : NumberField F := NumberField.mk
    have hd : finrank ℚ F ≤ (n+1).factorial := by
      rw [(Polynomial.IsSplittingField.algEquiv F p).toLinearEquiv.finrank_eq]
      exact (splitting_degree p).trans (Nat.factorial_le (recurrence_degree a))
    have hp : p ≠ 0 := fun he => hu.2.1 (by change p.coeff 0 = 0; rw [he,coeff_zero])
    have ha : a 0 ≠ 0 := by
      simpa only [List.ofFn_succ,List.headD_cons] using
        (CheckP5.head_iff a (Nat.succ_pos n)).mp hu.2.1
    let P := skolemPeriod (n+1)
    let J := inputHeight (dataOf a u r).1
    let D := (a 0).natAbs^P * (1+J)^(2*P)
    have hD : 0 < D := Nat.mul_pos (pow_pos (Int.natAbs_pos.mpr ha) _) (by positivity)
    have hJ : ∑ i, (a i).natAbs ≤ J := by
      simp only [J,inputHeight,dataOf,List.map_append,List.sum_append,List.map_ofFn,
        List.sum_ofFn,Function.comp_apply]
      exact Nat.le_add_right _ _
    have hclr : radius (dataOf a u r) s = Walk.bound s (n+1).factorial D := by
      simp only [radius,clearing,dataOf,List.length_ofFn,List.length_cons,List.ofFn_succ,List.headD_cons,
        D,P,J]
    choose z hz₀ hz₁ using lift_base hu hf
    let x (i : Fin s) : F := ⟨z i,IntermediateField.mem_adjoin_of_mem ℚ
      ((mem_rootSet_of_ne hp).mpr (hz₀ i))⟩
    have hx (i : Fin s) : aeval (x i) p = 0 := by
      apply F.val.injective
      change F.val (aeval (x i) p) = F.val 0
      rw [← aeval_algHom_apply F.val,map_zero]
      exact hz₀ i
    have hn (i : Fin s) : x i ≠ 0 := by
      intro he
      apply hf.2.1 i
      rw [← hz₁]
      change (F.val (x i))^P = 0
      rw [he,map_zero,zero_pow (show P ≠ 0 from (Nat.factorial_pos _).ne')]
    let pick (i : Fin s) := if i ∈ dominantIndices β then i else b
    let v (i : Fin s) := (x (pick i) / x b)^P
    let σ : F →+* ℂ := F.val.toRingHom
    have heq : σ ∘ v = phases β b := by
      funext i
      change σ ((x (pick i) / x b)^P) = _
      rw [map_pow,map_div₀,div_pow]
      exact congrArg₂ (· / ·) (hz₁ (pick i)) (hz₁ b)
    have hc (i : Fin s) := supplied_box (P := P) ha hJ x hx hn b (pick i)
    rw [hclr,← heq]
    rw [← heq] at hz
    exact Walk.closure_box σ v (fun i => hz i) hD hd (fun i => (hc i).1)
      (fun φ i => (hc i).2 φ) w

end
end Row31.Phase
