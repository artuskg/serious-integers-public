import row31_phasetests.Normalize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial
open scoped Classical

/-- Equality of the two remaining list kernels to their mathematical
specifications. The input and the multipliers have unit denominator.
The intermediate monic polynomial t may have nontrivial denominators. -/
def KernelSpec : Prop :=
  ∀ (v : ℕ → ℝ) (p : Poly), Plain v p → read v p ≠ 0 → ∀ (k : Poly → QF),
    ∃ (t : Poly) (T : ℝ[X]), Reduced (read v p) T ∧
      (squarefree p k).eval v = (k t).eval v ∧
      ∀ (g : Poly), Plain v g → ∀ (l : ℤ → QF),
        (signature t g l).eval v =
          (l ((sigPos (Split.quadratic T (read v g)) : ℤ) -
            (sigNeg (Split.quadratic T (read v g)) : ℤ))).eval v

variable (v : ℕ → ℝ)

def hits (S : Finset ℝ) (ps : Family) (g : Poly) : ℤ :=
  ∑ x ∈ S, if accepts v ps x then 2^ps.length * node (signOf ((read v g).eval x)) else 0

lemma inv_step (s t : Fin 3) (b : ℤ) :
    inv2 s 0 * b + inv2 s 1 * (b * node t) + inv2 s 2 * (b * node t * node t) =
      if t = s then 2*b else 0 := by
  fin_cases s <;> fin_cases t <;> norm_num [node,inv2] <;> ring

lemma hits_cons (S : Finset ℝ) (ps : Family) (s : Fin 3) {g p : Poly}
    (hg : Plain v g) (hp : Plain v p) :
    inv2 s 0 * hits v S ps g + inv2 s 1 * hits v S ps (mul g p) +
      inv2 s 2 * hits v S ps (mul (mul g p) p) = hits v S ((p,s)::ps) g := by
  simp only [hits,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : accepts v ((p,s)::ps) x ↔
      signOf ((read v p).eval x) = s ∧ accepts v ps x := by simp [accepts]
  by_cases h : accepts v ps x
  · simp only [h,he,and_true,↓reduceIte,List.length_cons,read_mul v (plain_mul v hg hp) hp,
      read_mul v hg hp,eval_mul,node_mul,← mul_assoc]
    have hv := inv_step s (signOf ((read v p).eval x)) (2^ps.length * node (signOf ((read v g).eval x)))
    simp only [← mul_assoc] at hv
    rw [hv,pow_succ]
    split <;> ring
  · simp [h,he]

lemma continue_moments (t : Poly) (S : Finset ℝ) (ps : Family) (g : Poly)
    (h : ∀ k, (moments t ps g k).eval v = (k (hits v S ps g)).eval v)
    (a : ℤ) (k : ℤ → QF) :
    ((if a = 0 then (pure 0 : Branch ℤ) else moments t ps g) k).eval v =
      (k (if a = 0 then 0 else hits v S ps g)).eval v := by
  by_cases ha : a = 0
  · simp only [ha,↓reduceIte]; rfl
  · simp [ha,h]

lemma recover_spec (t : Poly) (S : Finset ℝ)
    (hs : ∀ g, Plain v g → ∀ l, (signature t g l).eval v =
      (l (∑ x ∈ S, node (signOf ((read v g).eval x)))).eval v)
    (ps : Family) (hp : Good v ps) (g : Poly) (hg : Plain v g) (k : ℤ → QF) :
    (moments t ps g k).eval v = (k (hits v S ps g)).eval v := by
  induction ps generalizing g k with
  | nil =>
    rw [moments,hs g hg]
    simp [hits,accepts]
  | cons a ps ih =>
    obtain ⟨p,s⟩ := a
    simp only [Good,List.forall_mem_cons] at hp
    have h₁ := plain_mul v hg hp.1.1
    have h₂ := plain_mul v h₁ hp.1.1
    have hstep : moments t ((p,s)::ps) g k = (if inv2 s 0 = 0 then (pure 0 : Branch ℤ) else moments t ps g) (fun a =>
      (if inv2 s 1 = 0 then (pure 0 : Branch ℤ) else moments t ps (mul g p)) (fun b =>
      moments t ps (mul (mul g p) p) (fun c => k (inv2 s 0 * a + inv2 s 1 * b + inv2 s 2 * c)))) := by
      rw [moments]
      by_cases ha : inv2 s 0 = 0 <;> by_cases hb : inv2 s 1 = 0 <;>
        simp only [ha,hb,↓reduceIte] <;> rfl
    rw [hstep]
    rw [continue_moments v t S ps g (ih hp.2 g hg),continue_moments v t S ps _ (ih hp.2 _ h₁),
      ih hp.2 _ h₂,← hits_cons v S ps s hg hp.1.1]
    split_ifs <;> simp_all only [zero_mul]

lemma count_test (S : Finset ℝ) (ps : Family) :
    0 < hits v S ps [scalar 1] ↔ ∃ x ∈ S, accepts v ps x := by
  have he : hits v S ps [scalar 1] = (2:ℤ)^ps.length * (S.filter (accepts v ps)).card := by
    unfold hits
    simp only [read,scalar_num,Int.cast_one,map_one,mul_zero,add_zero,eval_one]
    rw [← Finset.sum_filter]
    norm_num [signOf,node,mul_comm]
  rw [he,mul_pos_iff_of_pos_left (by positivity),Int.natCast_pos,Finset.card_pos]
  simp [Finset.Nonempty]

def rootTest (p : Poly) (ps : Family) : QF :=
  squarefree p (fun t => moments t ps [scalar 1] fun m => .flag (decide (0 < m)))

theorem root_spec (h : KernelSpec) (p : Poly) (hp : Plain v p) (hn : read v p ≠ 0)
    (ps : Family) (hps : Good v ps) :
    (rootTest p ps).eval v = true ↔ ∃ x ∈ (read v p).roots.toFinset, accepts v ps x := by
  obtain ⟨t,T,ht,he,hs⟩ := h v p hp hn
    (fun t => moments t ps [scalar 1] fun m => .flag (decide (0 < m)))
  simp only [trace_signature ht.1 (ht.separable hn),ht.roots hn] at hs
  rw [rootTest,he,recover_spec v t _ hs ps hps _ (by simp [Plain]),QF.eval,
    decide_eq_true_iff,count_test]

end Row31.Hermite.Sym
end
