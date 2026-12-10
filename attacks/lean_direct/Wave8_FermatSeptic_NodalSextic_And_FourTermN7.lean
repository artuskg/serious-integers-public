import Mathlib
import FourTermEquation

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
Wave8_FermatSeptic_NodalSextic_And_FourTermN7.lean

Candidate module: no Lean executable was available for this submission.
The algebraic statements below are distinct from the geometric arguments
in the accompanying report. The imported statement theorem is not used.
-/

noncomputable section
namespace Wave8FermatSeptic

open Polynomial
open scoped BigOperators

def det3 {A : Type*} [CommRing A]
    (a b c d e f g h i : A) : A :=
  a * (e * i - f * h) - b * (d * i - f * g) +
    c * (d * h - e * g)

theorem det3_eq_matrix_det {A : Type*} [CommRing A]
    (a b c d e f g h i : A) :
    det3 a b c d e f g h i =
      Matrix.det !![a, b, c; d, e, f; g, h, i] := by
  simp [det3, Matrix.det_fin_three]; ring

def W {R : Type*} [CommRing R] (f g h : R[X]) : R[X] :=
  det3 f g h f.derivative g.derivative h.derivative
    f.derivative.derivative g.derivative.derivative
    h.derivative.derivative

def T {R : Type*} [CommRing R] (f g h : R[X]) : R[X] :=
  det3 (f ^ 2) (g ^ 2) (h ^ 2)
    (f * f.derivative) (g * g.derivative) (h * h.derivative)
    (6 * f.derivative ^ 2 + f * f.derivative.derivative)
    (6 * g.derivative ^ 2 + g * g.derivative.derivative)
    (6 * h.derivative ^ 2 + h * h.derivative.derivative)

theorem seventh_power_factor {R : Type*} [CommRing R]
    (f g h : R[X]) :
    W (f ^ 7) (g ^ 7) (h ^ 7) =
      49 * (f * g * h) ^ 5 * T f g h := by
  simp [W, T, det3, derivative_pow, derivative_mul, map_ofNat]; ring

theorem W_swap_first {R : Type*} [CommRing R]
    (a b c : R[X]) :
    W b a c = -W a b c := by
  unfold W det3
  ring

theorem W_swap_last {R : Type*} [CommRing R]
    (a b c : R[X]) :
    W a c b = -W a b c := by
  unfold W det3
  ring

theorem W_omitted {R : Type*} [CommRing R]
    (a b c d : R[X]) (hs : a + b + c + d = 0) :
    W b c d = -W a b c ∧
      W a c d = W a b c ∧
      W a b d = -W a b c := by
  have hd : d = -(a + b + c) := by
    linear_combination hs
  rw [hd]
  simp only [W, det3, derivative_add, derivative_neg]
  constructor
  · ring
  · constructor <;> ring

theorem omitted_fifth_dvd {R : Type*} [CommRing R]
    (a b c d : R[X])
    (hs : a ^ 7 + b ^ 7 + c ^ 7 + d ^ 7 = 0) :
    d ^ 5 ∣ W (a ^ 7) (b ^ 7) (c ^ 7) := by
  have hs' :=
    (W_omitted (a ^ 7) (b ^ 7) (c ^ 7) (d ^ 7) hs).2.2
  have heq :
      W (a ^ 7) (b ^ 7) (c ^ 7) =
        -W (a ^ 7) (b ^ 7) (d ^ 7) := by
    linear_combination hs'
  refine ⟨-49 * (a * b) ^ 5 * T a b d, ?_⟩
  rw [heq, seventh_power_factor]
  ring

theorem product_fifth_dvd {R : Type*} [CommRing R]
    (a b c d : R[X])
    (hs : a ^ 7 + b ^ 7 + c ^ 7 + d ^ 7 = 0)
    (hcop : IsCoprime (a * b * c) d) :
    (a * b * c * d) ^ 5 ∣ W (a ^ 7) (b ^ 7) (c ^ 7) := by
  have ht :
      (a * b * c) ^ 5 ∣ W (a ^ 7) (b ^ 7) (c ^ 7) := by
    refine ⟨49 * T a b c, ?_⟩
    rw [seventh_power_factor]
    ring
  have hcp :
      IsCoprime ((a * b * c) ^ 5) (d ^ 5) := hcop.pow
  simpa only [mul_pow] using
    hcp.mul_dvd ht (omitted_fifth_dvd a b c d hs)

def polar {R : Type*} [CommRing R]
    (n : ℕ) (p : R[X]) : R[X] :=
  C (n : R) * p - p.derivative * X

private theorem drop_top {R : Type*} [CommRing R]
    (p : R[X]) (n : ℕ)
    (hdeg : p.natDegree ≤ n + 1)
    (hc : p.coeff (n + 1) = 0) :
    p.natDegree ≤ n := by
  by_contra h
  have hd : p.natDegree = n + 1 := by omega
  have hp : p ≠ 0 := by
    intro hz
    simp only [hz, natDegree_zero] at h
    omega
  apply (leadingCoeff_ne_zero.mpr hp)
  rw [← coeff_natDegree, hd]
  exact hc

theorem polar_degree {R : Type*} [CommRing R]
    (p : R[X]) (n : ℕ)
    (hp : p.natDegree ≤ n + 1) :
    (polar (n + 1) p).natDegree ≤ n := by
  have hd : p.derivative.natDegree ≤ n := by
    have hh := natDegree_derivative_le p
    omega
  have hc :
      (C ((n + 1 : ℕ) : R) * p).natDegree ≤ n + 1 := by
    calc
      _ ≤ (C ((n + 1 : ℕ) : R)).natDegree + p.natDegree :=
        natDegree_mul_le
      _ = p.natDegree := by simp
      _ ≤ n + 1 := hp
  have hx :
      (p.derivative * (X : R[X])).natDegree ≤ n + 1 := by
    exact
      (natDegree_mul_le).trans
        (Nat.add_le_add hd natDegree_X_le)
  apply drop_top (polar (n + 1) p) n
  · simpa only [polar, max_self] using
      natDegree_sub_le_of_le hc hx
  · simp only [polar, coeff_sub, coeff_C_mul, coeff_mul_X,
      coeff_derivative, Nat.cast_add, Nat.cast_one]
    ring

theorem polar_determinant {R : Type*} [CommRing R]
    (p q r : R[X]) :
    det3
      p.derivative.derivative
      q.derivative.derivative
      r.derivative.derivative
      (polar 42 p).derivative
      (polar 42 q).derivative
      (polar 42 r).derivative
      (polar 41 (polar 42 p))
      (polar 41 (polar 42 q))
      (polar 41 (polar 42 r)) =
      -(70602 : R[X]) * W p q r := by
  simp [polar, W, det3, derivative_sub, derivative_mul, map_ofNat]; ring

private theorem det3_degree40 {R : Type*} [CommRing R]
    (a b c d e f g h i : R[X])
    (ha : a.natDegree ≤ 40) (hb : b.natDegree ≤ 40)
    (hc : c.natDegree ≤ 40) (hd : d.natDegree ≤ 40)
    (he : e.natDegree ≤ 40) (hf : f.natDegree ≤ 40)
    (hg : g.natDegree ≤ 40) (hh : h.natDegree ≤ 40)
    (hi : i.natDegree ≤ 40) :
    (det3 a b c d e f g h i).natDegree ≤ 120 := by
  have h1 : (e * i - f * h).natDegree ≤ 80 := by
    simpa using natDegree_sub_le_of_le
      (natDegree_mul_le_of_le he hi)
      (natDegree_mul_le_of_le hf hh)
  have h2 : (d * i - f * g).natDegree ≤ 80 := by
    simpa using natDegree_sub_le_of_le
      (natDegree_mul_le_of_le hd hi)
      (natDegree_mul_le_of_le hf hg)
  have h3 : (d * h - e * g).natDegree ≤ 80 := by
    simpa using natDegree_sub_le_of_le
      (natDegree_mul_le_of_le hd hh)
      (natDegree_mul_le_of_le he hg)
  have h12 :
      (a * (e * i - f * h) -
        b * (d * i - f * g)).natDegree ≤ 120 := by
    simpa using natDegree_sub_le_of_le
      (natDegree_mul_le_of_le ha h1)
      (natDegree_mul_le_of_le hb h2)
  have hc3 :
      (c * (d * h - e * g)).natDegree ≤ 120 := by
    simpa using natDegree_mul_le_of_le hc h3
  exact natDegree_add_le_of_degree_le h12 hc3

theorem W_degree42 {K : Type*} [Field K] [CharZero K]
    (p q r : K[X])
    (hp : p.natDegree ≤ 42)
    (hq : q.natDegree ≤ 42)
    (hr : r.natDegree ≤ 42) :
    (W p q r).natDegree ≤ 120 := by
  have bounds (a : K[X]) (ha : a.natDegree ≤ 42) :
      a.derivative.derivative.natDegree ≤ 40 ∧
      (polar 42 a).derivative.natDegree ≤ 40 ∧
      (polar 41 (polar 42 a)).natDegree ≤ 40 := by
    have h1 : (polar 42 a).natDegree ≤ 41 :=
      polar_degree a 41 ha
    have hd1 := natDegree_derivative_le a
    have hd2 := natDegree_derivative_le a.derivative
    have hd3 := natDegree_derivative_le (polar 42 a)
    refine ⟨by omega, by omega, ?_⟩
    exact polar_degree (polar 42 a) 40 h1
  obtain ⟨hp1, hp2, hp3⟩ := bounds p hp
  obtain ⟨hq1, hq2, hq3⟩ := bounds q hq
  obtain ⟨hr1, hr2, hr3⟩ := bounds r hr
  have hb := det3_degree40 _ _ _ _ _ _ _ _ _
    hp1 hq1 hr1 hp2 hq2 hr2 hp3 hq3 hr3
  rw [polar_determinant] at hb
  by_cases hw : W p q r = 0
  · simp [hw]
  · have hn : -(70602 : K[X]) ≠ 0 := by norm_num
    rw [natDegree_mul hn hw] at hb
    simpa using hb

theorem W_sextic_degree_le {K : Type*} [Field K] [CharZero K]
    (a b c : K[X])
    (ha : a.natDegree ≤ 6)
    (hb : b.natDegree ≤ 6)
    (hc : c.natDegree ≤ 6) :
    (W (a ^ 7) (b ^ 7) (c ^ 7)).natDegree ≤ 120 := by
  apply W_degree42
  · simpa using natDegree_pow_le_of_le 7 ha
  · simpa using natDegree_pow_le_of_le 7 hb
  · simpa using natDegree_pow_le_of_le 7 hc

theorem scalar_of_dvd_degree_le {K : Type*} [Field K]
    (p w : K[X])
    (hp : p ≠ 0) (hw : w ≠ 0)
    (hdiv : p ∣ w)
    (hdeg : w.natDegree ≤ p.natDegree) :
    ∃ z : K, z ≠ 0 ∧ w = C z * p := by
  obtain ⟨q, hq⟩ := hdiv
  have hn : q ≠ 0 := by
    intro hz
    apply hw
    simpa [hz] using hq
  have hqdeg : q.natDegree = 0 := by
    rw [hq, natDegree_mul hp hn] at hdeg
    omega
  have he : q = C (q.coeff 0) :=
    eq_C_of_natDegree_eq_zero hqdeg
  refine ⟨q.coeff 0, ?_, ?_⟩
  · intro hz
    apply hn
    simpa [hz] using he
  · calc
      w = p * q := hq
      _ = p * C (q.coeff 0) :=
        congrArg (fun z => p * z) he
      _ = C (q.coeff 0) * p := mul_comm _ _

theorem sextic_rigidity {K : Type*} [Field K] [CharZero K]
    (a b c d : K[X])
    (ha : a.natDegree = 6) (hb : b.natDegree = 6)
    (hc : c.natDegree = 6) (hd : d.natDegree = 6)
    (hs : a ^ 7 + b ^ 7 + c ^ 7 + d ^ 7 = 0)
    (hcop : IsCoprime (a * b * c) d)
    (hw : W (a ^ 7) (b ^ 7) (c ^ 7) ≠ 0) :
    (W (a ^ 7) (b ^ 7) (c ^ 7)).natDegree = 120 ∧
    ((a * b * c * d) ^ 5).natDegree = 120 ∧
    ∃ z : K, z ≠ 0 ∧
      W (a ^ 7) (b ^ 7) (c ^ 7) =
        C z * (a * b * c * d) ^ 5 := by
  have nonzero (p : K[X]) (h : p.natDegree = 6) :
      p ≠ 0 := by
    intro hz
    simp [hz] at h
  have ha0 := nonzero a ha
  have hb0 := nonzero b hb
  have hc0 := nonzero c hc
  have hd0 := nonzero d hd
  have hab0 := mul_ne_zero ha0 hb0
  have habc0 := mul_ne_zero hab0 hc0
  have habcd0 := mul_ne_zero habc0 hd0
  have hp0 : (a * b * c * d) ^ 5 ≠ 0 :=
    pow_ne_zero _ habcd0
  have hpdeg : ((a * b * c * d) ^ 5).natDegree = 120 := by
    rw [natDegree_pow, natDegree_mul habc0 hd0,
      natDegree_mul hab0 hc0, natDegree_mul ha0 hb0,
      ha, hb, hc, hd]
  have hdiv := product_fifth_dvd a b c d hs hcop
  have hlow := natDegree_le_of_dvd hdiv hw
  have hupp :=
    W_sextic_degree_le a b c
      (le_of_eq ha) (le_of_eq hb) (le_of_eq hc)
  have heq :
      (W (a ^ 7) (b ^ 7) (c ^ 7)).natDegree = 120 := by
    rw [hpdeg] at hlow
    omega
  refine
    ⟨heq, hpdeg,
      scalar_of_dvd_degree_le _ _ hp0 hw hdiv ?_⟩
  omega

theorem sextic_reduced_rigidity
    {K : Type*} [Field K] [CharZero K]
    (a b c d : K[X])
    (ha : a.natDegree = 6) (hb : b.natDegree = 6)
    (hc : c.natDegree = 6) (hd : d.natDegree = 6)
    (hs : a ^ 7 + b ^ 7 + c ^ 7 + d ^ 7 = 0)
    (hcop : IsCoprime (a * b * c) d)
    (hw : W (a ^ 7) (b ^ 7) (c ^ 7) ≠ 0) :
    ∃ z : K, z ≠ 0 ∧
      T a b c = C z * d ^ 5 ∧
      (T a b c).natDegree = 30 := by
  obtain ⟨_, _, z, hz, hW⟩ :=
    sextic_rigidity a b c d ha hb hc hd hs hcop hw
  have nonzero (p : K[X]) (h : p.natDegree = 6) :
      p ≠ 0 := by
    intro hh
    simp [hh] at h
  have habc : (a * b * c) ^ 5 ≠ 0 :=
    pow_ne_zero _
      (mul_ne_zero
        (mul_ne_zero (nonzero a ha) (nonzero b hb))
        (nonzero c hc))
  have hT :
      (49 : K[X]) * T a b c = C z * d ^ 5 := by
    apply mul_left_cancel₀ habc
    calc
      (a * b * c) ^ 5 * (49 * T a b c) =
          W (a ^ 7) (b ^ 7) (c ^ 7) := by
        rw [seventh_power_factor]
        ring
      _ = C z * (a * b * c * d) ^ 5 := hW
      _ = (a * b * c) ^ 5 * (C z * d ^ 5) := by ring
  have hnum : z / (49 : K) * 49 = z := by field_simp
  have hscale :
      C (z / (49 : K)) * (49 : K[X]) = C z := by
    rw [← map_ofNat C 49, ← map_mul, hnum]
  have hn : z / (49 : K) ≠ 0 :=
    div_ne_zero hz (by norm_num)
  have hred :
      T a b c = C (z / (49 : K)) * d ^ 5 := by
    apply mul_left_cancel₀
      (show (49 : K[X]) ≠ 0 by norm_num)
    calc
      (49 : K[X]) * T a b c = C z * d ^ 5 := hT
      _ = 49 * (C (z / (49 : K)) * d ^ 5) := by
        rw [← hscale]
        ring
  refine ⟨z / 49, hn, hred, ?_⟩
  have hC : (C (z / (49 : K)) : K[X]) ≠ 0 := by
    intro hh
    apply hn
    simpa using congrArg (fun u : K[X] => u.coeff 0) hh
  rw [hred, natDegree_mul hC (pow_ne_zero 5 (nonzero d hd)),
    natDegree_C, natDegree_pow, hd]

theorem reduced_positive_control :
    T (X : ℚ[X]) (X - 1) (X - 2) = 12 := by
  norm_num [T, det3, derivative_sub]; ring

theorem line_negative_control {R : Type*} [CommRing R]
    (a b : R[X]) :
    a ^ 7 + (-a) ^ 7 + b ^ 7 + (-b) ^ 7 = 0 ∧
      W (a ^ 7) ((-a) ^ 7) (b ^ 7) = 0 := by
  constructor
  · ring
  · have hneg : (-a) ^ 7 = -(a ^ 7) := by ring
    rw [hneg]
    simp [W, det3, derivative_neg]; ring

/- These identities concern the specified binomial quadric families. -/

theorem segre_quadric {R : Type*} [CommRing R]
    (s₀ s₁ t₀ t₁ k : R) :
    (s₀ * t₀) * (k * s₁ * t₁) =
      k * (s₀ * t₁) * (s₁ * t₀) := by
  ring

theorem segre_septic_restriction {R : Type*} [CommRing R]
    (s₀ s₁ t₀ t₁ k : R) :
    (s₀ * t₀) ^ 7 + (s₀ * t₁) ^ 7 +
      (s₁ * t₀) ^ 7 + (k * s₁ * t₁) ^ 7 =
    (s₀ ^ 7 + s₁ ^ 7) * t₀ ^ 7 +
      (s₀ ^ 7 + k ^ 7 * s₁ ^ 7) * t₁ ^ 7 := by
  ring

theorem segre_exceptional_factorization
    {R : Type*} [CommRing R]
    (s₀ s₁ t₀ t₁ k : R) (hk : k ^ 7 = 1) :
    (s₀ * t₀) ^ 7 + (s₀ * t₁) ^ 7 +
      (s₁ * t₀) ^ 7 + (k * s₁ * t₁) ^ 7 =
    (s₀ ^ 7 + s₁ ^ 7) * (t₀ ^ 7 + t₁ ^ 7) := by
  rw [segre_septic_restriction, hk]
  ring

theorem segre_pencil_no_common_root
    {R : Type*} [CommRing R]
    (s k : R) (hk : k ^ 7 ≠ 1) :
    ¬ (s ^ 7 + 1 = 0 ∧ s ^ 7 + k ^ 7 = 0) := by
  rintro ⟨h₁, h₂⟩
  apply hk
  linear_combination h₂ - h₁

theorem cone_quadric {R : Type*} [CommRing R]
    (s t k : R) :
    s ^ 2 * (k * t ^ 2) = k * (s * t) ^ 2 := by
  ring

theorem cone_septic_restriction {R : Type*} [CommRing R]
    (s t z k : R) :
    (s ^ 2) ^ 7 + (s * t) ^ 7 +
      (k * t ^ 2) ^ 7 + z ^ 7 =
      s ^ 14 + s ^ 7 * t ^ 7 + k ^ 7 * t ^ 14 + z ^ 7 := by
  ring

theorem cone_discriminant_identity {R : Type*} [CommRing R]
    (t k : R) :
    4 * k ^ 7 * (1 + t ^ 7 + k ^ 7 * t ^ 14) -
      (1 + 2 * k ^ 7 * t ^ 7) ^ 2 = 4 * k ^ 7 - 1 := by
  ring

theorem cone_exceptional_square {R : Type*} [CommRing R]
    (s t z k : R) (hk : 4 * k ^ 7 = 1) :
    4 * ((s ^ 2) ^ 7 + (s * t) ^ 7 +
      (k * t ^ 2) ^ 7 + z ^ 7) =
      (2 * s ^ 7 + t ^ 7) ^ 2 + 4 * z ^ 7 := by
  calc
    _ = 4 * s ^ 14 + 4 * s ^ 7 * t ^ 7 +
        (4 * k ^ 7) * t ^ 14 + 4 * z ^ 7 := by ring
    _ = _ := by rw [hk]; ring

/- The hypothesis below quantifies over the actual displayed quadrics.
   The square-root assumptions are explicit algebraic hypotheses. -/

theorem octic_quartic_no_diagonal_septic
    {K : Type*} [Field K] [CharZero K]
    (a b c d i r : K)
    (hi : i ^ 2 = -1) (hr : r ^ 2 = -2)
    (hvan : ∀ B C X Z : K,
      B ^ 2 - C ^ 2 = 2 * X * Z →
      B * C = X ^ 2 - 2 * Z ^ 2 →
      a * B ^ 7 + b * C ^ 7 + c * X ^ 7 + d * Z ^ 7 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hp := hvan 1 1 1 0 (by norm_num) (by norm_num)
  have hm := hvan 1 1 (-1) 0 (by norm_num) (by norm_num)
  norm_num at hp hm
  have hc : c = 0 := by
    linear_combination (1 / 2 : K) * hp - (1 / 2 : K) * hm
  have hs : a + b = 0 := by
    linear_combination (1 / 2 : K) * hp + (1 / 2 : K) * hm
  have hthird :=
    hvan 1 (-1) i 0 (by ring) (by rw [hi]; ring)
  norm_num [hc] at hthird
  have ha : a = 0 := by
    linear_combination
      (1 / 2 : K) * hs + (1 / 2 : K) * hthird
  have hb : b = 0 := by
    linear_combination
      (1 / 2 : K) * hs - (1 / 2 : K) * hthird
  have hrr : r * r = (0 : K) ^ 2 - 2 * 1 ^ 2 := by
    calc
      r * r = r ^ 2 := by ring
      _ = _ := by rw [hr]; ring
  have hfourth := hvan r r 0 1 (by ring) hrr
  have hd : d = 0 := by
    simpa [ha, hb, hc] using hfourth
  exact ⟨ha, hb, hc, hd⟩

/- These next lemmas are explicit arithmetic consequences.
   The geometric inputs concerning genus and delta are proved in prose. -/

theorem quintic_excess_bound (pa delta e : ℕ)
    (hgenus : pa = delta + 1)
    (hCastelnuovo : pa ≤ 2)
    (hDifferential : e ≤ delta) :
    e ≤ 1 := by
  omega

theorem quintic_remaining_raw_cases (e raw : ℕ)
    (he : e ≤ 1) (hraw : raw + 2 * e = 5) :
    (e = 0 ∧ raw = 5) ∨ (e = 1 ∧ raw = 3) := by
  omega

theorem quadric_kummer_genus_arithmetic :
    2 * (36 : ℤ) - 2 = -2 * 7 + 14 * (7 - 1) ∧
    2 * (15 : ℤ) - 2 = -2 * 7 + 7 * (7 - 1) := by
  norm_num

theorem seventh_on_quadratic_algebra
    {R : Type*} [CommRing R]
    (a b y P : R) (hy : y ^ 2 = P) :
    (a + b * y) ^ 7 =
      (a ^ 7 + 21 * a ^ 5 * b ^ 2 * P +
        35 * a ^ 3 * b ^ 4 * P ^ 2 +
        7 * a * b ^ 6 * P ^ 3) +
      y * (7 * a ^ 6 * b + 35 * a ^ 4 * b ^ 3 * P +
        21 * a ^ 2 * b ^ 5 * P ^ 2 + b ^ 7 * P ^ 3) := by
  calc
    (a + b * y) ^ 7 =
      a ^ 7 + 7 * a ^ 6 * b * y +
        21 * a ^ 5 * b ^ 2 * y ^ 2 +
        35 * a ^ 4 * b ^ 3 * y * (y ^ 2) +
        35 * a ^ 3 * b ^ 4 * (y ^ 2) ^ 2 +
        21 * a ^ 2 * b ^ 5 * y * (y ^ 2) ^ 2 +
        7 * a * b ^ 6 * (y ^ 2) ^ 3 +
        b ^ 7 * y * (y ^ 2) ^ 3 := by ring
    _ = _ := by rw [hy]; ring

theorem different_inflection_controls
    {K : Type*} [Field K] [CharZero K] (r : K) :
    det3 (1 : K) 1 1 0 7 0 0 42 14 = 98 ∧
    det3 (1 : K) 0 (r / 3) 0 2 (2 * r)
      0 (-(14 / 3)) (-(14 * r / 3)) = 0 := by
  constructor <;> unfold det3 <;> ring

theorem octic_from_quadrics {R : Type*} [CommRing R]
    (B C X Z : R)
    (h₁ : B ^ 2 - C ^ 2 = 2 * X * Z)
    (h₂ : B * C = X ^ 2 - 2 * Z ^ 2) :
    B ^ 8 + C ^ 8 - 2 * X ^ 8 - 32 * Z ^ 8 = 0 := by
  calc
    B ^ 8 + C ^ 8 - 2 * X ^ 8 - 32 * Z ^ 8 =
        (B ^ 2 - C ^ 2) ^ 4 +
          4 * (B * C) ^ 2 * (B ^ 2 - C ^ 2) ^ 2 +
          2 * (B * C) ^ 4 - 2 * X ^ 8 - 32 * Z ^ 8 := by
      ring
    _ = (2 * X * Z) ^ 4 +
          4 * (X ^ 2 - 2 * Z ^ 2) ^ 2 *
            (2 * X * Z) ^ 2 +
          2 * (X ^ 2 - 2 * Z ^ 2) ^ 4 -
          2 * X ^ 8 - 32 * Z ^ 8 := by
      rw [h₁, h₂]
    _ = 0 := by ring

def mapB {R : Type*} [CommRing R] (q y : R) : R :=
  y * (q - 1) + 2 * (q + 13) * (q + 6)

def mapC {R : Type*} [CommRing R] (q y : R) : R :=
  y * (q - 1) - 2 * (q + 13) * (q + 6)

def mapX {R : Type*} [CommRing R] (q y : R) : R :=
  y * (q + 13)

def mapZ {R : Type*} [CommRing R] (q : R) : R :=
  4 * (q + 6) * (q - 1)

theorem elliptic_map_first_quadric
    {R : Type*} [CommRing R] (q y : R) :
    mapB q y ^ 2 - mapC q y ^ 2 =
      2 * mapX q y * mapZ q := by
  simp only [mapB, mapC, mapX, mapZ]
  ring

theorem elliptic_map_second_identity
    {R : Type*} [CommRing R] (q y : R) :
    mapB q y * mapC q y -
      (mapX q y ^ 2 - 2 * mapZ q ^ 2) =
      28 * (q + 6) *
        (q ^ 3 - 59 * q - 138 - y ^ 2) := by
  simp only [mapB, mapC, mapX, mapZ]
  ring

theorem elliptic_map_octic
    {R : Type*} [CommRing R] (q y : R)
    (hE : y ^ 2 = q ^ 3 - 59 * q - 138) :
    mapB q y ^ 8 + mapC q y ^ 8 -
      2 * mapX q y ^ 8 - 32 * mapZ q ^ 8 = 0 := by
  apply octic_from_quadrics
  · exact elliptic_map_first_quadric q y
  · apply sub_eq_zero.mp
    rw [elliptic_map_second_identity, hE, sub_self, mul_zero]

def octicCoefficients : Fin 4 → ℚ := ![1, 1, -2, -32]
def octicPoint : Fin 4 → ℚ := ![1, 1, 1, 0]

theorem octic_point_quadric_control :
    (1 : ℚ) ^ 2 - 1 ^ 2 = 2 * 1 * 0 ∧
      (1 : ℚ) * 1 = 1 ^ 2 - 2 * 0 ^ 2 := by
  norm_num

theorem octic_point_coefficients_nonzero :
    ∀ i : Fin 4, octicCoefficients i ≠ 0 := by
  intro i
  fin_cases i <;> norm_num [octicCoefficients]

theorem octic_point_equation :
    (∑ i : Fin 4,
      octicCoefficients i * octicPoint i ^ 8) = 0 := by
  norm_num [octicCoefficients, octicPoint, Fin.sum_univ_succ]

theorem octic_point_off_lines :
    ∀ i j : Fin 4, i ≠ j →
      octicCoefficients i * octicPoint i ^ 8 +
        octicCoefficients j * octicPoint j ^ 8 ≠ 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | contradiction | norm_num [octicCoefficients, octicPoint]

theorem missing_quadric_negative_control :
    (1 : ℚ) ^ 2 - 1 ^ 2 = 2 * 0 * 0 ∧
      (1 : ℚ) * 1 ≠ 0 ^ 2 - 2 * 0 ^ 2 ∧
      (1 : ℚ) ^ 8 + 1 ^ 8 -
        2 * 0 ^ 8 - 32 * 0 ^ 8 ≠ 0 := by
  norm_num

theorem elliptic_discriminant_and_j :
    (-16 : ℚ) * (4 * (-59) ^ 3 + 27 * (-138) ^ 2) =
      4917248 ∧
    (1728 : ℚ) * (4 * (-59) ^ 3) /
      (4 * (-59) ^ 3 + 27 * (-138) ^ 2) =
      11090466 / 2401 := by
  norm_num

theorem twist_point_and_double :
    (48 : ℚ) ^ 2 =
      (-6) ^ 3 - 236 * (-6) + 1104 ∧
    ((3 : ℚ) * (-6) ^ 2 - 236) / (2 * 48) =
      -4 / 3 ∧
    (-4 / 3 : ℚ) ^ 2 - 2 * (-6) = 124 / 9 ∧
    (-4 / 3 : ℚ) * (-6 - 124 / 9) - 48 =
      -584 / 27 ∧
    (-584 / 27 : ℚ) ^ 2 =
      (124 / 9) ^ 3 - 236 * (124 / 9) + 1104 := by
  norm_num

theorem twist_double_x_not_integral :
    ¬ ∃ z : ℤ, (z : ℚ) = 124 / 9 := by
  rintro ⟨z, hz⟩
  have hq : (9 : ℚ) * (z : ℚ) = 124 := by
    rw [hz]; norm_num
  have hi : (9 : ℤ) * z = 124 := by
    exact_mod_cast hq
  omega

theorem s4_univariate_obstruction
    {K : Type*} [Field K] [CharZero K]
    (t : K)
    (hp : t ^ 7 + 63 * t ^ 5 + 210 * t ^ 4 +
      735 * t ^ 3 + 1260 * t ^ 2 + 1281 * t + 546 = 0)
    (hq : 5 * t ^ 3 + 9 * t + 2 = 0) :
    False := by
  have hR : 6705 * t ^ 2 + 566 * t + 2313 = 0 := by
    linear_combination
      (125 / 16 : K) * hp -
      ((25 * t ^ 4 + 1530 * t ^ 2 +
        5240 * t + 15621) / 16) * hq
  have hL : 1027099 * t + 301437 = 0 := by
    linear_combination
      (8991405 / 64 : K) * hq -
      ((6705 * t - 566) / 64) * hR
  have hbad : (2874066642630000 : K) = 0 := by
    linear_combination
      1054932355801 * hR -
      (6886698795 * t - 1439797051) * hL
  norm_num at hbad

theorem s4_homogeneous_obstruction
    {K : Type*} [Field K] [CharZero K]
    (a b : K)
    (hp : a ^ 7 + 63 * a ^ 5 * b ^ 2 +
      210 * a ^ 4 * b ^ 3 + 735 * a ^ 3 * b ^ 4 +
      1260 * a ^ 2 * b ^ 5 +
      1281 * a * b ^ 6 + 546 * b ^ 7 = 0)
    (hq : b ^ 4 *
      (5 * a ^ 3 + 9 * a * b ^ 2 + 2 * b ^ 3) = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · have ha7 : a ^ 7 = 0 := by
      simpa [hb] using hp
    have ha : a = 0 := by
      by_contra hn
      exact (pow_ne_zero 7 hn) ha7
    exact ⟨ha, hb⟩
  · have hq0 :
        5 * a ^ 3 + 9 * a * b ^ 2 + 2 * b ^ 3 = 0 :=
      (mul_eq_zero.mp hq).resolve_left (pow_ne_zero 4 hb)
    have hp' :
        (a / b) ^ 7 + 63 * (a / b) ^ 5 +
        210 * (a / b) ^ 4 + 735 * (a / b) ^ 3 +
        1260 * (a / b) ^ 2 + 1281 * (a / b) + 546 = 0 := by
      field_simp [hb]; linear_combination hp
    have hq' :
        5 * (a / b) ^ 3 + 9 * (a / b) + 2 = 0 := by
      field_simp [hb]; linear_combination hq0
    exact (s4_univariate_obstruction (a / b) hp' hq').elim

def residualPlaneSextic {R : Type*} [CommRing R]
    (s y z : R) : R :=
  129 * s ^ 6 - 448 * s ^ 5 * y - 7 * s ^ 5 * z +
    672 * s ^ 4 * y ^ 2 + 21 * s ^ 4 * z ^ 2 -
    560 * s ^ 3 * y ^ 3 - 35 * s ^ 3 * z ^ 3 +
    280 * s ^ 2 * y ^ 4 + 35 * s ^ 2 * z ^ 4 -
    84 * s * y ^ 5 - 21 * s * z ^ 5 +
    14 * y ^ 6 + 7 * z ^ 6

theorem plane_sextic_factorization
    {R : Type*} [CommRing R] (s y z : R) :
    (2 * s - y) ^ 7 + y ^ 7 + (s - z) ^ 7 + z ^ 7 =
      s * residualPlaneSextic s y z := by
  unfold residualPlaneSextic
  ring

open NumberField IsDedekindDomain Height Module
open FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm

theorem literal_septic_counterexample_refutes
    (F : Type) [Field F] [NumberField F]
    (c x : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0)
    (he : ∑ i, c i * x i ^ 7 = 0)
    (hl : ∀ i j, i ≠ j →
      c i * x i ^ 7 + c j * x j ^ 7 ≠ 0)
    (hh :
      ¬ FourTermEquation.Arithmetic.PlaneOctic.HeightLe
        29 7 c x) :
    ¬ FourTermEquation.Statement := by
  intro hs
  have ho :
      FourTermEquation.Arithmetic.PlaneOctic.OffLines := hs
  exact hh
    (ho F 7 (by decide) (by decide) c x hc he hl)

theorem literal_unbounded_septic_family_refutes
    (F : Type) [Field F] [NumberField F]
    (c : Fin 4 → F) (x : ℕ → Fin 4 → F)
    (hc : ∀ i, c i ≠ 0)
    (he : ∀ n, ∑ i, c i * x n i ^ 7 = 0)
    (hl : ∀ n i j, i ≠ j →
      c i * x n i ^ 7 + c j * x n j ^ 7 ≠ 0)
    (hu : ∀ B : ℝ, ∃ n : ℕ, B < logHeight (x n)) :
    ¬ FourTermEquation.Statement := by
  intro hs
  have ho :
      FourTermEquation.Arithmetic.PlaneOctic.OffLines := hs
  let B : ℝ := logHeight c⁻¹ +
    (ack 13 28 *
      (count fun v : HeightOneSpectrum (𝓞 F) =>
        ∃ i, v.valuation F (c i) ≠ 1) +
      ack 13 (finrank ℚ F + 29) *
        (1 + Real.log |(discr F : ℝ)|))
  obtain ⟨n, hn⟩ := hu (B / 7)
  have hb :=
    ho F 7 (by decide) (by decide)
      c (x n) hc (he n) (hl n)
  change (7 : ℝ) * logHeight (x n) ≤ B at hb
  nlinarith

#print axioms det3_eq_matrix_det
#print axioms seventh_power_factor
#print axioms W_swap_first
#print axioms W_swap_last
#print axioms W_omitted
#print axioms omitted_fifth_dvd
#print axioms product_fifth_dvd
#print axioms polar_degree
#print axioms polar_determinant
#print axioms W_degree42
#print axioms W_sextic_degree_le
#print axioms scalar_of_dvd_degree_le
#print axioms sextic_rigidity
#print axioms sextic_reduced_rigidity
#print axioms reduced_positive_control
#print axioms line_negative_control
#print axioms segre_quadric
#print axioms segre_septic_restriction
#print axioms segre_exceptional_factorization
#print axioms segre_pencil_no_common_root
#print axioms cone_quadric
#print axioms cone_septic_restriction
#print axioms cone_discriminant_identity
#print axioms cone_exceptional_square
#print axioms octic_quartic_no_diagonal_septic
#print axioms quintic_excess_bound
#print axioms quintic_remaining_raw_cases
#print axioms quadric_kummer_genus_arithmetic
#print axioms seventh_on_quadratic_algebra
#print axioms different_inflection_controls
#print axioms octic_from_quadrics
#print axioms elliptic_map_first_quadric
#print axioms elliptic_map_second_identity
#print axioms elliptic_map_octic
#print axioms octic_point_quadric_control
#print axioms octic_point_coefficients_nonzero
#print axioms octic_point_equation
#print axioms octic_point_off_lines
#print axioms missing_quadric_negative_control
#print axioms elliptic_discriminant_and_j
#print axioms twist_point_and_double
#print axioms twist_double_x_not_integral
#print axioms s4_univariate_obstruction
#print axioms s4_homogeneous_obstruction
#print axioms plane_sextic_factorization
#print axioms literal_septic_counterexample_refutes
#print axioms literal_unbounded_septic_family_refutes

end Wave8FermatSeptic
