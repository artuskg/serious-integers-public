import row31_phasetests.Program

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000

namespace Row31.Phase
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial

/-- On guarded order-one data the progression has a single positive base
and a constant polynomial. Its first sample determines the answer. -/
def simpleAnswer (d : Datum) : Bool × ℕ := (decide (value d 0 < 0),0)

theorem simpleAnswer_comp : Computable simpleAnswer := by
  have h := Row31List.int_nonneg_primrec.decide.to_comp.comp
    (value_comp.comp Computable.id (Computable.const 0))
  exact ((Primrec.not.to_comp.comp h).pair (Computable.const 0)).of_eq fun d => by
    by_cases hx : 0 ≤ value d 0
    · simp [simpleAnswer,hx,not_lt.mpr hx]
    · simp [simpleAnswer,hx,lt_of_not_ge hx]

theorem order_one {d : Datum} (hlen : d.1.1.length = 1) {s : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (h : Presented d β Q) :
    (value d 0 < 0 → ¬FixedTop β Q) ∧
    (0 ≤ value d 0 → ∀ x : ℝ, ∀ m, 0 ≤ dominantPart β Q x m) := by
  have hsamp := sampled h
  obtain ⟨k,H,a,u,r,hu,_,hd,hf,hs⟩ := h
  have hk : k = 1 := by simpa only [hd,dataOf,List.length_ofFn] using hlen
  subst k
  have hcount := hsamp.2.2.2.2.1.trans_eq hlen
  have hs₁ : s = 1 := by
    have he : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree+1) :=
      Finset.sum_le_sum fun i _ => Nat.succ_pos _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he
    omega
  subst s
  have hu₁ : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  simp only [hu₁, Finset.sum_singleton] at hcount
  have hq : (Q 0).natDegree = 0 := by omega
  obtain ⟨z,hz,hp⟩ := lift_base hu hf 0
  have hz' : z = (a 0 : ℂ) := by
    simpa [recurrenceCharPoly,hu₁,sub_eq_zero] using hz
  have hc : (starRingEnd ℂ) (β 0) = β 0 := by rw [← hp,hz',map_pow,map_intCast]
  have hdom : dominantIndices β = {0} := by
    simp [dominantIndices,dominantModulus]
  have hbase := base_positive hu hf 0 (by rw [hdom]; simp) hc
  have hv := hsamp.2.2.2.2.2 0 (by rw [hlen]; decide)
  have hv' : (value d 0 : ℂ) = (Q 0).coeff 0 := by simpa [expPolySum,hu₁,coeff_zero_eq_eval_zero] using hv
  constructor
  · intro hneg
    rintro ⟨i,_,_,hpos⟩
    have hi : i = 0 := Subsingleton.elim _ _
    simp only [hi,dominantDegree,hdom,Finset.sup_singleton,hq,← hv',Complex.intCast_re] at hpos
    exact hneg.not_ge (by exact_mod_cast hpos.le)
  · intro hnn x m
    rw [dominantPart,hdom,Finset.sum_singleton,eq_C_of_natDegree_eq_zero hq,eval_C,← hv',
      hbase,← Complex.ofReal_pow,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
      Complex.ofReal_re,zero_mul,sub_zero]
    exact mul_nonneg (by exact_mod_cast hnn) (pow_nonneg (NNReal.coe_nonneg _) _)

/-- The first two branches of the actual classifier. `none` means continue
with the general closed queries. -/
def early (d : Datum) : Option (Bool × ℕ) :=
  if valid d then
    if d.1.1.length = 1 then some (simpleAnswer d) else none
  else some (false,0)

theorem early_spec {d : Datum} {a : Bool × ℕ} (he : early d = some a) :
    (a.1 = true → ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
      Presented d β Q ∧ ¬FixedTop β Q) ∧
    (a.1 = false → ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Presented d β Q →
      ∀ x : ℝ, ∀ m, 0 ≤ dominantPart β Q x m) := by
  unfold early at he
  split at he
  next hv =>
    split at he
    next hn =>
      obtain rfl := Option.some.inj he
      constructor
      · intro ht
        obtain ⟨s,β,Q,hp⟩ := (CheckP5.guard_iff d).mp ((valid_iff d).mp hv)
        exact ⟨s,β,Q,hp,(order_one hn hp).1 (of_decide_eq_true ht)⟩
      · intro hf _ _ _ hp
        exact (order_one hn hp).2 (by simpa [simpleAnswer] using hf)
    next => contradiction
  next hv =>
    obtain rfl := Option.some.inj he
    refine ⟨by simp,fun _ s β Q hp => ?_⟩
    exact (hv ((valid_iff d).mpr ((CheckP5.guard_iff d).mpr ⟨s,β,Q,hp⟩))).elim

end Row31.Phase
