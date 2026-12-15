import row31_charts.Search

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

/-- Polynomial-sized nonzero values on a sequence of environments.
There is no assumed effective code for the real parameters. -/
def Moderate (v : ℕ → ℕ → ℝ) (b : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 2 ≤ b n) ∧
  ∀ t : Term, ∃ k : ℕ, ∀ᶠ n in atTop,
    |t.val (v n)| ≤ b n ^ k ∧ (t.val (v n) ≠ 0 → (b n ^ k)⁻¹ ≤ |t.val (v n)|)

lemma pow_sum {a b x : ℝ} {i j : ℕ} (hx : 2 ≤ x) (ha : |a| ≤ x^i) (hb : |b| ≤ x^j) :
    |a+b| ≤ x^(i+j+1) := by
  apply (abs_add_le _ _).trans
  have ho : 1 ≤ x := by linarith
  have h₁ := ha.trans (pow_le_pow_right₀ ho (Nat.le_add_right i j))
  have h₂ := hb.trans (pow_le_pow_right₀ ho (Nat.le_add_left j i))
  rw [pow_succ]
  nlinarith [one_le_pow₀ ho (n := i+j)]

lemma term_bound (v : ℕ → ℝ) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) (t : Term) :
    ∃ k : ℕ, ∀ᶠ n in atTop, |t.val (push (b n) v)| ≤ b n ^ k := by
  induction t with
  | lit z =>
    exact ⟨1,by simpa only [Term.val,pow_one] using hb.eventually (eventually_ge_atTop |(z : ℝ)|)⟩
  | var i =>
    refine ⟨1,?_⟩
    cases i with
    | zero =>
      filter_upwards [hb.eventually (eventually_ge_atTop 0)] with n hn
      exact (abs_of_nonneg hn).le.trans (pow_one _).symm.le
    | succ i =>
      filter_upwards [hb.eventually (eventually_ge_atTop |v i|)] with n hn
      exact hn.trans (pow_one _).symm.le
  | neg a h =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,by simpa only [Term.val,abs_neg] using hi⟩
  | add a c ha hc =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hc
    refine ⟨i+j+1,?_⟩
    filter_upwards [hb.eventually (eventually_ge_atTop 2),hi,hj] with n hn h₁ h₂
    exact pow_sum hn h₁ h₂
  | mul a c ha hc =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hc
    refine ⟨i+j,?_⟩
    filter_upwards [hi,hj] with n h₁ h₂
    rw [Term.val,abs_mul,pow_add]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

theorem moderate_large (v : ℕ → ℝ) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    Moderate (fun n => push (b n) v) b := by
  refine ⟨hb.eventually (eventually_ge_atTop 2),fun t => ?_⟩
  obtain ⟨i,hi⟩ := term_bound v hb t
  let p := Sym.read v (Sym.expand t)
  have he (x : ℝ) : t.val (push x v) = p.eval x := (read_expand v t x).symm
  have hl : ∀ᶠ n in atTop, p.eval (b n) ≠ 0 → (b n)⁻¹ ≤ |p.eval (b n)| := by
    by_cases hd : 0 < p.degree
    · have ht' : Tendsto (fun n => ‖b n‖) atTop atTop :=
        tendsto_atTop_mono (fun n => (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm) hb
      have h := p.tendsto_norm_atTop hd (z := b) ht'
      filter_upwards [hb.eventually (eventually_ge_atTop 1),
        h.eventually (eventually_ge_atTop 1)] with n hn hy
      rw [Real.norm_eq_abs] at hy
      exact fun _ => (inv_le_one_of_one_le₀ hn).trans hy
    · have h0 : p.natDegree = 0 := Nat.eq_zero_of_not_pos fun h =>
        hd (natDegree_pos_iff_degree_pos.mp h)
      have hc (x : ℝ) : p.eval x = p.coeff 0 := by
        conv_lhs => rw [eq_C_of_natDegree_eq_zero h0,eval_C]
      filter_upwards [hb.eventually (eventually_gt_atTop 0),
        hb.eventually (eventually_ge_atTop |p.coeff 0|⁻¹)] with n hn hy
      rw [hc]
      exact fun h => inv_le_of_inv_le₀ (abs_pos.mpr h) hy
  refine ⟨i+1,?_⟩
  filter_upwards [hi,hl,hb.eventually (eventually_ge_atTop 1)] with n hu hd hn
  refine ⟨hu.trans (pow_le_pow_right₀ hn (by omega)),?_⟩
  rw [he]
  exact fun h => (inv_anti₀ (zero_lt_one.trans_le hn)
    (le_self_pow₀ hn (Nat.succ_ne_zero i))).trans (hd h)

lemma sign_mul {a : ℝ} (ha : 0 < a) (x : ℝ) : signOf (a*x) = signOf x := by
  have hx : a*x < 0 ↔ x < 0 := by
    simpa using (show a*x < a*0 ↔ x < 0 from mul_lt_mul_iff_right₀ ha)
  simp [signOf,hx,ha.ne']

lemma perturb {c t y : ℝ} (hy : 0 < y) (hc : 2*y ≤ |c|) (ht : |t| ≤ y) :
    signOf (c+t) = signOf c ∧ y ≤ |c+t| := by
  rcases abs_cases c with ⟨h,h'⟩|⟨h,h'⟩
  · have hc' : 0 < c := by linarith
    have hct : y ≤ c+t := by linarith [(abs_le.mp ht).1]
    have hct' := hy.trans_le hct
    exact ⟨by simp [signOf,hc'.ne',hc'.not_gt,hct'.ne',hct'.not_gt],hct.trans (le_abs_self _)⟩
  · have hc' : c < 0 := by linarith
    have hct : c+t ≤ -y := by linarith [(abs_le.mp ht).2]
    have hct' : c+t < 0 := by linarith
    exact ⟨by simp [signOf,hc',hct'],by rw [abs_of_neg hct']; linarith⟩

/-- At scale a ≪ b^(-k), even a varying lower-order coefficient of size
b^(-k) dominates the whole tail on (0,a]. -/
lemma tiny_mul {b a t : ℝ} {i j n : ℕ} (hb : 2 ≤ b) (ha : 0 < a)
    (hs : a*b^n ≤ 1) (hn : i+j+1 ≤ n) (ht : |t| ≤ b^j) :
    |a*t| ≤ (b^i)⁻¹/2 ∧ a ≤ (b^i)⁻¹/2 := by
  have ho : 1 ≤ b := by linarith
  have hp := zero_lt_one.trans_le ho
  have h : a*b^j ≤ (b^i)⁻¹/2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2),← one_div,le_div_iff₀ (by positivity)]
    calc
      _ = a*(b^(i+j)*2) := by rw [pow_add]; ring
      _ ≤ a*b^(i+j+1) := by rw [pow_succ]; gcongr
      _ ≤ a*b^n := by gcongr
      _ ≤ 1 := hs
  rw [abs_mul,abs_of_pos ha]
  exact ⟨(mul_le_mul_of_nonneg_left ht ha.le).trans h,(le_mul_of_one_le_right ha.le
    (one_le_pow₀ ho)).trans h⟩

end Row31.Ladder
end
