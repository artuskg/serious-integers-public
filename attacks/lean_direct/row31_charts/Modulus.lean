import row31_charts.Separation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology

open Hermite.Sym

variable {v : ℕ → ℕ → ℝ} {b a : ℕ → ℝ}

lemma poly_control (h : Moderate v b) (p : Sym.Poly) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ x : ℝ, 0 < x → x * b n ^ n ≤ 1 →
      let f := fun u => (Sym.read (v n) p).eval u
      |f x| ≤ b n ^ k ∧ (f x ≠ 0 → x^p.length ≤ |f x|) ∧
        ∀ y : ℝ, 0 < y → y * b n ^ n ≤ 1 → signOf (f x) = signOf (f y) := by
  induction p with
  | nil => exact ⟨0,by simp [Sym.read]⟩
  | cons c p ih =>
    obtain ⟨i,hi⟩ := h.2 c.num
    obtain ⟨j,hj⟩ := ih
    refine ⟨i+j+1,?_⟩
    filter_upwards [h.1,hi,hj,eventually_ge_atTop (i+j+1)] with n hb hc ht hn
    have ho : 1 ≤ b n := by linarith
    let f := fun x => (Sym.read (v n) p).eval x
    intro x hx hxs
    have hxl : x ≤ 1 := (le_mul_of_one_le_right hx.le (one_le_pow₀ ho)).trans hxs
    have hx' := ht x hx hxs
    simp only [Sym.read,eval_add,eval_C,eval_mul,eval_X,List.length_cons]
    have hb' : |x*f x| ≤ b n ^ j := by
      rw [abs_mul,abs_of_pos hx]
      exact (mul_le_of_le_one_left (abs_nonneg _) hxl).trans hx'.1
    refine ⟨pow_sum hb hc.1 hb',?_⟩
    by_cases hz : c.num.val (v n) = 0
    · rw [hz,zero_add]
      constructor
      · intro hg
        rw [pow_succ',abs_mul,abs_of_pos hx]
        exact mul_le_mul_of_nonneg_left (hx'.2.1 (right_ne_zero_of_mul hg)) hx.le
      · intro y hy hys
        rw [zero_add,sign_mul hx,sign_mul hy]
        exact hx'.2.2 y hy hys
    · have aux (u : ℝ) (hu : 0 < u) (hus : u*b n^n ≤ 1) :
          signOf (c.num.val (v n) + u*f u) = signOf (c.num.val (v n)) ∧
          u ≤ |c.num.val (v n) + u*f u| := by
        obtain ⟨h₁,h₂⟩ := tiny_mul hb hu hus hn (i := i) (j := j) (ht u hu hus).1
        have h₃ := perturb (c := c.num.val (v n)) (hu.trans_le h₂)
          (by linarith [hc.2 hz]) h₁
        exact ⟨h₃.1,h₂.trans h₃.2⟩
      have h₁ := aux x hx hxs
      exact ⟨fun _ => (pow_le_of_le_one hx.le hxl (Nat.succ_ne_zero _)).trans h₁.2,
        fun y hy hys => h₁.1.trans (aux y hy hys).1.symm⟩

lemma moderate_small (h : Moderate v b) (ha : ∀ n, 0 < a n)
    (hs : ∀ n, a n * b n ^ n ≤ 1) :
    Moderate (fun n => push (a n) (v n)) (fun n => (a n)⁻¹) := by
  have aux (n : ℕ) (_hb : 2 ≤ b n) : b n^n ≤ (a n)⁻¹ := by
    rw [← one_div,le_div_iff₀ (ha n),mul_comm]
    exact hs n
  constructor
  · filter_upwards [h.1,eventually_ge_atTop 1] with n hb hn
    exact hb.trans ((le_self_pow₀ (by linarith : 1 ≤ b n) (by omega : n ≠ 0)).trans (aux n hb))
  · intro t
    let p := Sym.expand t
    obtain ⟨j,hj⟩ := poly_control h p
    refine ⟨p.length+1,?_⟩
    filter_upwards [h.1,hj,eventually_ge_atTop j] with n hb hh hn
    have h₁ : 1 ≤ b n := by linarith
    have hu : 1 ≤ (a n)⁻¹ := (one_le_pow₀ h₁).trans (aux n hb)
    have hl : a n ≤ 1 := (one_le_inv₀ (ha n)).mp hu
    rw [show t.val (push (a n) (v n)) = (Sym.read (v n) p).eval (a n)
      from (read_expand _ t _).symm]
    obtain ⟨h₂,h₃,_⟩ := hh (a n) (ha n) (hs n)
    refine ⟨h₂.trans ((pow_le_pow_right₀ h₁ hn).trans ((aux n hb).trans
      (le_self_pow₀ hu (Nat.succ_ne_zero _)))),fun hnz => ?_⟩
    rw [inv_pow,inv_inv]
    exact (pow_le_pow_of_le_one (ha n).le hl (by omega)).trans (h₃ hnz)

lemma qf_stable (h : Moderate v b) (p : QF) :
    ∀ᶠ n in atTop, ∀ x : ℝ, 0 < x → x*b n^n ≤ 1 →
      ∀ y : ℝ, 0 < y → y*b n^n ≤ 1 →
        p.eval (push x (v n)) = p.eval (push y (v n)) := by
  induction p with
  | flag a => exact Eventually.of_forall fun _ _ _ _ _ _ _ => rfl
  | atom t s =>
    obtain ⟨_,hp⟩ := poly_control h (Sym.expand t)
    filter_upwards [hp] with n hn
    intro x hx hs y hy ht
    have he := (hn x hx hs).2.2 y hy ht
    simp only [read_expand] at he
    exact congrArg (fun z => z == s) he
  | flip p ih =>
    filter_upwards [ih] with n hn
    intro x hx hs y hy ht
    rw [QF.eval,QF.eval,hn x hx hs y hy ht]
  | both p q ih jh | either p q ih jh =>
    filter_upwards [ih,jh] with n hn hm
    intro x hx hs y hy ht
    rw [QF.eval,QF.eval,hn x hx hs y hy ht,hm x hx hs y hy ht]

/-- Uniform three-variable separation for an arbitrary real formula with
fixed real parameters. Only its reflection, not the parameters, will be
needed by the terminating integer search. -/
theorem modulus (v : ℕ → ℝ) (p : Formula)
    (h : ∀ x δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ, 0 < y → y ≤ r →
      ¬ evalFormula (push y (push δ (push x v))) p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x δ : ℝ, (n : ℝ) ≤ x → 0 < δ → δ*x^n ≤ 1 →
      ¬ evalFormula (push (δ^n) (push δ (push x v))) p := by
  by_contra! hn
  choose k hk x δ hx hδ hs he using hn
  have hx' : Tendsto x atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.cast_le.mpr (hk n)).trans (hx n)) tendsto_natCast_atTop_atTop
  have hsmall (n : ℕ) : δ n * (x n)^n ≤ 1 := by
    by_cases hz : n = 0
    · subst n
      by_cases h₀ : k 0 = 0
      · simpa [h₀] using hs 0
      have h₁ : 1 ≤ x 0 := (show (1 : ℝ) ≤ k 0 by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₀).trans (hx _)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (hk _)) (hδ _).le).trans (hs _)
    have h₁ : 1 ≤ x n := (show (1 : ℝ) ≤ k n by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz).trans (hk n)).trans (hx _)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (hk _)) (hδ _).le).trans (hs _)
  have hm := moderate_small (moderate_large v hx') hδ hsmall
  obtain ⟨n,hq,hb⟩ := ((qf_stable hm (Sym.eliminate p)).and hm.1).exists
  have ha := hδ n
  have hl : δ n ≤ 1 := (one_le_inv₀ ha).mp (by dsimp at hb; linarith)
  obtain ⟨r,hr,hr'⟩ := h (x n) (δ n) ha
  let u := min r (δ n ^ k n)
  have hp : 0 < u := lt_min hr (pow_pos ha _)
  have htest : δ n ^ k n * (δ n)⁻¹ ^ n ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_one (pow_pos ha _)]
    exact pow_le_pow_of_le_one ha.le hl (hk n)
  have hu := hq (δ n ^ k n) (pow_pos ha _) htest u hp
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_pos (inv_pos.mpr ha) n).le).trans htest)
  have hqe := Sym.eliminate_spec (Sym.cells_of_kernels Sym.kernels_proved) p
  apply hr' u hp (min_le_left _ _)
  rw [← hqe,← hu,hqe]
  exact he n

end Row31.Ladder
end
