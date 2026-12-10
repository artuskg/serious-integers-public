import Mathlib
import AbcInequalityRationals
import ArtinHolomorphy

set_option autoImplicit false
set_option maxHeartbeats 1600000

/- W6-07 corrected concrete controls. Source only; not compiled here.
   The imported conjecture placeholders are never invoked.
   Formal coverage: integer Smith algebra from a normalized Bezout row;
   exact GT39 identities and real bounds; local expansions and gcd witnesses;
   actual degree-six derivative controls; finite character-cone vectors.
   This file does not claim the missing CP-070 class, the universal valuation
   bridge, the universal radical-family theorem, or the universal gcd theorem.
   Those distinctions are recorded in REPORT.md.
-/

namespace W607Contact

theorem smith_kernel (d a b u v x y : ℤ) (hd : d ≠ 0)
    (hbez : a*u+b*v=1) :
    d*a*x+d*b*y=0 ↔ ∃ t : ℤ, x = -b*t ∧ y = a*t := by
  constructor
  · intro h
    have hrow : a*x+b*y=0 := by
      have hmul : d*(a*x+b*y)=0 := by nlinarith [h]
      exact (mul_eq_zero.mp hmul).resolve_left hd
    refine ⟨u*y-v*x, ?_, ?_⟩
    · linear_combination u*hrow-x*hbez
    · linear_combination v*hrow-y*hbez
  · rintro ⟨t, hx, hy⟩
    rw [hx, hy]
    ring

theorem smith_image (d a b u v z : ℤ) (hbez : a*u+b*v=1) :
    (∃ x y : ℤ, d*a*x+d*b*y=z) ↔ d ∣ z := by
  constructor
  · rintro ⟨x,y,h⟩
    refine ⟨a*x+b*y, ?_⟩
    nlinarith [h]
  · rintro ⟨t,ht⟩
    refine ⟨u*t,v*t,?_⟩
    rw [ht]
    linear_combination d*t*hbez

theorem smith_determinant (a b u v : ℤ) (hbez : a*u+b*v=1) :
    u*a-(-b)*v=1 := by nlinarith [hbez]

theorem contact_exponent_budget (r g : ℕ) (hg : g ≤ r) :
    (r-g)+g=r := by omega

theorem contact_power_factor (p r g : ℕ) (hg : g ≤ r) :
    (p : ℤ)^r=(p : ℤ)^g*(p : ℤ)^(r-g) := by
  rw [← pow_add]
  congr 1
  omega

theorem contact_kernel_from_normalized_row
    (p r g : ℕ) (b u v x y : ℤ) (hg : g ≤ r)
    (hp : (p : ℤ)^g ≠ 0)
    (hbez : (p : ℤ)^(r-g)*u+b*v=1) :
    (p : ℤ)^r*x+(p : ℤ)^g*b*y=0 ↔
      ∃ t : ℤ, x = -b*t ∧ y = (p : ℤ)^(r-g)*t := by
  rw [contact_power_factor p r g hg]
  exact smith_kernel ((p : ℤ)^g) ((p : ℤ)^(r-g)) b u v x y hp hbez

theorem contact_positive_witness (x y : ℤ) :
    2*x+4*y=0 ↔ ∃ t : ℤ, x = -2*t ∧ y=t := by
  constructor
  · intro h
    refine ⟨y, ?_, rfl⟩
    omega
  · rintro ⟨t,hx,hy⟩
    omega

theorem contact_negative_witness :
    (2 : ℤ)*(-3)+3*2=0 ∧ ¬ ((2 : ℤ)*(-2)+3*1=0) ∧
    Nat.gcd 2 4=2 ∧ Nat.gcd 2 3=1 ∧
    (1 : ℕ)-1+1=1 := by decide

theorem reduced_short_vector_counterexample :
    (6 : ℝ)^2 < 1^2+9^2 ∧ ¬ ((72 : ℝ)^2 ≤ 1^2+9^2) ∧
    ¬ ((6 : ℝ)^2 ≤ 1^2+3^2) := by norm_num

theorem source_radical_witnesses :
    AbcInequalityRationals.AbcStatement.naturalRadical 72=6 ∧
    AbcInequalityRationals.AbcStatement.naturalRadical 6=6 ∧
    (72 : ℕ)/6 ≥ 2^(3-1) ∧ ¬ ((6 : ℕ)/6 ≥ 2^1) := by
  have hpf72 : (72 : ℕ).primeFactors = {2, 3} := by
    rw [show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow 2 (by norm_num), Nat.primeFactors_pow 3 (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
    rfl
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
    rfl
  refine ⟨?_, ?_, by decide, by decide⟩
  · simp [AbcInequalityRationals.AbcStatement.naturalRadical, hpf72]
  · simp [AbcInequalityRationals.AbcStatement.naturalRadical, hpf6]

end W607Contact

/- Exact GT39 algebraic control fragment. NOT compiler-tested in this sandbox. -/
namespace W6GT39

def f {R : Type*} [CommRing R] (x : R) : R :=
  x^4 + 10*x^3 - 12*x^2 + 4*x - 2

def F {R : Type*} [CommRing R] (a c : R) : R :=
  a^4 + 10*a^3*c - 12*a^2*c^2 + 4*a*c^3 - 2*c^4

def G {R : Type*} [CommRing R] (a c : R) : R :=
  a^4 - 14*a^3*c + 24*a^2*c^2 - 14*a*c^3 + c^4

theorem reflection {R : Type*} [CommRing R] (x : R) :
    f x - f (1-x) = 3*(2*x-1)^3 := by
  unfold f
  ring

theorem bezout_c {R : Type*} [CommRing R] (a c : R) :
    (16*a^3-216*a^2*c+282*a*c^2-161*c^3) * F a c +
    (-16*a^3-168*a^2*c+102*a*c^2-79*c^3) * G a c = 243*c^7 := by
  unfold F G
  ring

theorem bezout_a {R : Type*} [CommRing R] (a c : R) :
    (161*a^3-282*a^2*c+216*a*c^2-16*c^3) * F a c +
    (82*a^3-180*a^2*c+48*a*c^2-32*c^3) * G a c = 243*a^7 := by
  unfold F G
  ring

theorem local_expansions {R : Type*} [CommRing R] (c t : R) :
    F (-c+3*t) c =
      27*(-c^4+6*c^3*t-12*c^2*t^2+6*c*t^3+3*t^4) ∧
    G (-c+3*t) c =
      27*(2*c^4-12*c^3*t+24*c^2*t^2-18*c*t^3+3*t^4) := by
  constructor
  · unfold F; ring
  · unfold G; ring

theorem real_bounds (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) :
    c^4/2 ≤ max |F a c| |G a c| ∧
      max |F a c| |G a c| ≤ 29*c^4 := by
  let b : ℝ := c-a
  let t : ℝ := a*(c-a)
  have hb : 0 ≤ b := sub_nonneg.mpr hac
  have ht : 0 ≤ t := mul_nonneg ha (sub_nonneg.mpr hac)
  have htc : t ≤ c^2 := by
    dsimp [t]
    nlinarith [sq_nonneg (2*a-c), sq_nonneg c]
  have hprod : 0 ≤ t*(c^2-t) := mul_nonneg ht (sub_nonneg.mpr htc)
  have hprod' : 0 ≤ t*c^2 := mul_nonneg ht (sq_nonneg c)
  have hsumid : F a c + G a c = 2*t^2-10*t*c^2-c^4 := by
    dsimp [t, F, G]
    ring
  have hsum : F a c + G a c ≤ -c^4 := by
    rw [hsumid]
    nlinarith
  have hlF : -F a c ≤ max |F a c| |G a c| :=
    le_trans (neg_le_abs (F a c)) (le_max_left _ _)
  have hlG : -G a c ≤ max |F a c| |G a c| :=
    le_trans (neg_le_abs (G a c)) (le_max_right _ _)
  have hFm : 0 ≤ 29*c^4-F a c := by
    have hid : 29*c^4-F a c =
        28*a^4+126*a^3*b+186*a^2*b^2+120*a*b^3+31*b^4 := by
      dsimp [b, F]
      ring
    rw [hid]
    positivity
  have hFp : 0 ≤ 29*c^4+F a c := by
    have hid : 29*c^4+F a c =
        30*a^4+106*a^3*b+162*a^2*b^2+112*a*b^3+27*b^4 := by
      dsimp [b, F]
      ring
    rw [hid]
    positivity
  have hGm : 0 ≤ 29*c^4-G a c := by
    have hid : 29*c^4-G a c =
        31*a^4+120*a^3*b+186*a^2*b^2+126*a*b^3+28*b^4 := by
      dsimp [b, G]
      ring
    rw [hid]
    positivity
  have hGp : 0 ≤ 29*c^4+G a c := by
    have hid : 29*c^4+G a c =
        27*a^4+112*a^3*b+162*a^2*b^2+106*a*b^3+30*b^4 := by
      dsimp [b, G]
      ring
    rw [hid]
    positivity
  constructor
  · nlinarith
  · apply max_le
    · apply abs_le.mpr
      constructor <;> linarith
    · apply abs_le.mpr
      constructor <;> linarith

theorem integer_real_bounds (a c : ℤ) (ha : 0 < a) (hac : a < c) :
    (c : ℝ)^4/2 ≤ max |((F a c : ℤ) : ℝ)| |((G a c : ℤ) : ℝ)| ∧
    max |((F a c : ℤ) : ℝ)| |((G a c : ℤ) : ℝ)| ≤ 29*(c : ℝ)^4 := by
  have ha' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (le_of_lt ha)
  have hac' : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (le_of_lt hac)
  simpa [F, G] using real_bounds (a : ℝ) (c : ℝ) ha' hac'

theorem gcd_positive_witness : Int.gcd (F (1 : ℤ) 2) (G (1 : ℤ) 2) = 27 := by
  norm_num [F, G]

theorem gcd_negative_witness : Int.gcd (F (1 : ℤ) 3) (G (1 : ℤ) 3) = 1 := by
  norm_num [F, G]

def bad6 {R : Type*} [CommRing R] (x : R) : R :=
  x^6+13*x^5-13*x^4-9*x^3+12*x^2-3*x

def dBad6 {R : Type*} [CommRing R] (x : R) : R :=
  6*x^5+65*x^4-52*x^3-27*x^2+24*x-3

theorem bad6_reflection {R : Type*} [CommRing R] (x : R) :
    bad6 x-bad6 (1-x) = (2*x-1)^5 := by
  unfold bad6
  ring

theorem bad6_hasDerivAt (x : ℂ) :
    HasDerivAt (fun z : ℂ => bad6 z) (dBad6 x) x := by
  have hx := hasDerivAt_id x
  convert ((((((hx.pow 6).add ((hx.pow 5).const_mul 13)).sub
    ((hx.pow 4).const_mul 13)).sub ((hx.pow 3).const_mul 9)).add
    ((hx.pow 2).const_mul 12)).sub (hx.const_mul 3)) using 1
  · funext z; dsimp [bad6]
  · dsimp [dBad6]; ring

theorem bad6_bracket_identity {R : Type*} [CommRing R] (x : R) :
    dBad6 x*bad6 (1-x)+bad6 x*dBad6 (1-x) =
    396+(x^2-x+1)*(-32*x^8+128*x^7+544*x^6-2080*x^5+
      1798*x^4+20*x^3-3*x^2-375*x-399) := by
  unfold dBad6 bad6
  ring

theorem bad6_elliptic_counterexample (w : ℂ) (hw : w^2-w+1=0) :
    dBad6 w*bad6 (1-w)+bad6 w*dBad6 (1-w) = 396 := by
  rw [bad6_bracket_identity, hw]
  ring

def positive6 {R : Type*} [CommRing R] (x : R) : R :=
  (x^2-x+1)^3+(2*x-1)^5

def dPositive6 {R : Type*} [CommRing R] (x : R) : R :=
  3*(x^2-x+1)^2*(2*x-1)+10*(2*x-1)^4

theorem positive6_hasDerivAt (x : ℂ) :
    HasDerivAt (fun z : ℂ => positive6 z) (dPositive6 x) x := by
  have hx := hasDerivAt_id x
  have hh : HasDerivAt (fun z : ℂ => z^2-z+1) (2*x-1) x := by
    convert ((hx.pow 2).sub hx).add_const 1 using 1
    · funext z; dsimp
    · dsimp; ring
  have ha : HasDerivAt (fun z : ℂ => 2*z-1) 2 x := by
    convert (hx.const_mul 2).sub_const 1 using 1
    · funext z; dsimp
    · ring
  convert (hh.pow 3).add (ha.pow 5) using 1
  · funext z; dsimp [positive6]
  · dsimp [dPositive6]; ring

theorem positive6_bracket_identity {R : Type*} [CommRing R] (x : R) :
    dPositive6 x*positive6 (1-x)+positive6 x*dPositive6 (1-x) =
      -2*(2*x-1)^4*(x^2-x+1)^2*(2*x^2-2*x-7) := by
  unfold dPositive6 positive6
  ring

theorem positive6_elliptic_vanishing (w : ℂ) (hw : w^2-w+1=0) :
    dPositive6 w*positive6 (1-w)+positive6 w*dPositive6 (1-w) = 0 := by
  rw [positive6_bracket_identity, hw]
  ring

end W6GT39

namespace W6GT39

noncomputable def ellipticPoint : ℂ :=
  (1+Complex.I*(Real.sqrt (3 : ℝ) : ℂ))/2

theorem ellipticPoint_relation : ellipticPoint^2-ellipticPoint+1=0 := by
  have hs : (Real.sqrt (3 : ℝ) : ℂ)^2=3 := by
    exact_mod_cast (Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num))
  unfold ellipticPoint
  calc
    ((1+Complex.I*(Real.sqrt (3 : ℝ) : ℂ))/2)^2-
        (1+Complex.I*(Real.sqrt (3 : ℝ) : ℂ))/2+1 =
        (Complex.I^2*(Real.sqrt (3 : ℝ) : ℂ)^2+3)/4 := by ring
    _ = 0 := by rw [Complex.I_sq, hs]; norm_num

theorem nonvacuous_fixed_point_controls :
    dPositive6 ellipticPoint*positive6 (1-ellipticPoint)+
        positive6 ellipticPoint*dPositive6 (1-ellipticPoint)=0 ∧
    dBad6 ellipticPoint*bad6 (1-ellipticPoint)+
        bad6 ellipticPoint*dBad6 (1-ellipticPoint)=396 ∧
    (396 : ℂ) ≠ 0 := by
  exact ⟨positive6_elliptic_vanishing ellipticPoint ellipticPoint_relation,
    bad6_elliptic_counterexample ellipticPoint ellipticPoint_relation,
    by norm_num⟩

theorem three_defined_brackets_vanish (w : ℂ) (hw : w^2-w+1=0) :
    dPositive6 w*positive6 (1-w)+positive6 w*dPositive6 (1-w)=0 ∧
    (3*(w^2-w+1)^2*(2*w-1))*positive6 w-
        (w^2-w+1)^3*dPositive6 w=0 ∧
    (3*(w^2-w+1)^2*(2*w-1))*positive6 (1-w)+
        (w^2-w+1)^3*dPositive6 (1-w)=0 := by
  refine ⟨positive6_elliptic_vanishing w hw, ?_, ?_⟩
  · rw [hw]
    ring
  · rw [hw]
    ring

end W6GT39

-- Merge this concrete-vector fragment into the requested single module.
-- No imported source theorem is used. No Lean compilation was available.
namespace W607Cone

def dot5 (x y : Fin 5 → ℤ) : ℤ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4

def a5Rows : Fin 17 → Fin 5 → ℤ :=
  ![![0, 0, 0, 0, 1], ![0, 0, 1, 1, 1], ![0, 1, 0, 1, 1],
    ![0, 1, 1, 0, 0], ![0, 1, 1, 1, 0], ![0, 1, 1, 1, 1],
    ![0, 1, 1, 1, 2], ![0, 2, 2, 2, 2], ![1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 1], ![1, 0, 0, 1, 0], ![1, 0, 0, 1, 1],
    ![1, 0, 0, 1, 2], ![1, 1, 1, 0, 1], ![1, 1, 1, 2, 1],
    ![1, 1, 1, 2, 3], ![1, 3, 3, 4, 5]]

def a5Self : Fin 4 → Fin 5 → ℤ :=
  ![![1, 1, 0, 0, 1], ![1, 0, 1, 0, 1],
    ![1, 1, 1, 1, 1], ![1, 1, 1, 2, 2]]

def a5Pairs : Fin 10 → Fin 5 → ℤ :=
  ![![1, 1, 0, 0, 1], ![0, 0, 0, 1, 1], ![0, 0, 1, 1, 1],
    ![0, 1, 1, 1, 1], ![1, 0, 1, 0, 1], ![0, 1, 0, 1, 1],
    ![0, 1, 1, 1, 1], ![1, 1, 1, 1, 1], ![0, 1, 1, 1, 2],
    ![1, 1, 1, 2, 2]]

def a5w3 : Fin 5 → ℤ := ![1, 1, 1, -1, 0]
def a5w4 : Fin 5 → ℤ := ![0, -1, 1, 1, 0]
def a5w5 : Fin 5 → ℤ := ![0, -1, 1, 0, 1]

theorem a5_degree_three_certificate :
    (∀ i : Fin 17, 0 ≤ dot5 (a5Rows i) a5w3) ∧
    dot5 ![1, 3, 3, 4, 5] a5w3 = 3 ∧ a5w3 3 = -1 := by decide

theorem a5_degree_four_certificate :
    (∀ i : Fin 17, 0 ≤ dot5 (a5Rows i) a5w4) ∧
    dot5 ![1, 3, 3, 4, 5] a5w4 = 4 ∧
    a5w4 0 = 0 ∧ a5w4 1 = -1 := by decide

theorem a5_self_and_mixed_separation :
    (∀ i : Fin 4, 0 ≤ dot5 (a5Self i) a5w3) ∧
    dot5 (a5Pairs 1) a5w3 = -1 ∧
    dot5 (a5Self 0) a5w4 = -1 := by decide

theorem a5_degree_five_survival :
    (∀ i : Fin 17, 0 ≤ dot5 (a5Rows i) a5w5) ∧
    (∀ i : Fin 10, 0 ≤ dot5 (a5Pairs i) a5w5) ∧
    dot5 ![1, 3, 3, 4, 5] a5w5 = 5 ∧
    a5w5 0 = 0 ∧ a5w5 1 = -1 := by decide

theorem a5_isolated_pole_rejected :
    ¬ (∀ i : Fin 17, 0 ≤ dot5 (a5Rows i) ![0, -1, 0, 0, 0]) := by decide

-- An exact nonnegative 2-by-2 matrix with a negative quadratic value.
theorem entrywise_is_not_gram_positive :
    (∀ i j : Fin 2, (0 : ℤ) ≤ (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j) ∧
    (0 : ℤ) * 1 + 2 * 1 * (-1) + (-1) ^ 2 = -1 := by
  refine ⟨?_, by norm_num⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide

def dot7 (x y : Fin 7 → ℤ) : ℤ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 +
  x 4 * y 4 + x 5 * y 5 + x 6 * y 6

def sl23Rows : Fin 20 → Fin 7 → ℤ :=
  ![![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 2],
    ![0, 0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 1, 0],
    ![0, 0, 0, 2, 2, 2, 0], ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1], ![0, 0, 1, 1, 1, 0, 1],
    ![0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 1],
    ![0, 1, 0, 1, 0, 1, 1], ![1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 1, 1, 1],
    ![1, 1, 1, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0, 1],
    ![1, 1, 1, 0, 0, 0, 3], ![1, 1, 1, 2, 2, 2, 3]]

def sl23w : Fin 7 → ℤ := ![0, 0, 0, -1, 1, 1, 0]

theorem sl23_degree_two_certificate :
    (∀ i : Fin 20, 0 ≤ dot7 (sl23Rows i) sl23w) ∧
    dot7 ![1, 1, 1, 2, 2, 2, 3] sl23w = 2 ∧
    sl23w 0 = 0 ∧ sl23w 3 = -1 := by decide

theorem sl23_isolated_pole_rejected :
    ¬ (∀ i : Fin 20, 0 ≤ dot7 (sl23Rows i) ![0, 0, 0, -1, 0, 0, 0]) := by decide

end W607Cone

namespace W607Cone

-- These raw integer inequalities are exact selected rows of the concrete
-- matrices above; the positive and negative vector witnesses are in this file.
theorem a5_monomial_integer_lower_bound (a b c d e : ℤ)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hs : 0 ≤ b + c)
    (hsd : 0 ≤ b + c + d) (had : 0 ≤ a + d)
    (hbd : 0 ≤ b + d + e) (hcd : 0 ≤ c + d + e)
    (hneg : b < 0 ∨ c < 0 ∨ d < 0) :
    3 ≤ a + 3 * b + 3 * c + 4 * d + 5 * e := by
  rcases hneg with h | h | h <;> omega

theorem a5_zero_trivial_monomial_lower_bound (b c d e : ℤ)
    (he : 0 ≤ e) (hs : 0 ≤ b + c)
    (hbd : 0 ≤ b + d + e) (hcd : 0 ≤ c + d + e)
    (hneg : b < 0 ∨ c < 0) :
    4 ≤ 3 * b + 3 * c + 4 * d + 5 * e := by
  rcases hneg with h | h <;> omega

theorem a5_zero_trivial_self_lower_bound (b c d e : ℤ)
    (hd : 0 ≤ d) (hs : 0 ≤ b + c)
    (hbe : 0 ≤ b + e) (hce : 0 ≤ c + e)
    (hneg : b < 0 ∨ c < 0) :
    5 ≤ 3 * b + 3 * c + 4 * d + 5 * e := by
  rcases hneg with h | h <;> omega

theorem a5_nontrivial_tensor_lower_bound (a b c d e : ℤ)
    (hs : 0 ≤ b + c)
    (hsd : 0 ≤ b + c + d) (had : 0 ≤ a + d)
    (hbd : 0 ≤ b + d + e) (hcd : 0 ≤ c + d + e)
    (hbe : 0 ≤ a + b + e) (hce : 0 ≤ a + c + e)
    (hde : 0 ≤ d + e) (hneg : b < 0 ∨ c < 0 ∨ d < 0) :
    5 ≤ a + 3 * b + 3 * c + 4 * d + 5 * e := by
  rcases hneg with h | h | h <;> omega

theorem sl23_integer_lower_bound (a b c d e f g : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hde : 0 ≤ d + e) (hdf : 0 ≤ d + f) (hef : 0 ≤ e + f)
    (hneg : d < 0 ∨ e < 0 ∨ f < 0) :
    2 ≤ a + b + c + 2 * d + 2 * e + 2 * f + 3 * g := by
  rcases hneg with h | h | h <;> omega

end W607Cone

namespace W607Cone

def a5Symmetric : Fin 4 → Fin 5 → ℤ :=
  ![![1, 0, 0, 0, 1], ![1, 0, 0, 0, 1],
    ![1, 0, 0, 1, 1], ![1, 0, 0, 1, 2]]

theorem a5_symmetric_rows_already_monomial :
    ∀ i : Fin 4, ∃ j : Fin 17, a5Symmetric i = a5Rows j := by decide

theorem a5_symmetric_square_controls :
    (∀ i : Fin 4, 0 ≤ dot5 (a5Symmetric i) a5w3) ∧
    (∀ i : Fin 4, 0 ≤ dot5 (a5Symmetric i) a5w4) ∧
    dot5 (a5Symmetric 2) ![0, 0, 0, -1, 0] = -1 := by decide

end W607Cone

#print axioms W607Contact.smith_kernel
#print axioms W607Contact.smith_image
#print axioms W607Contact.smith_determinant
#print axioms W607Contact.contact_exponent_budget
#print axioms W607Contact.contact_power_factor
#print axioms W607Contact.contact_kernel_from_normalized_row
#print axioms W607Contact.contact_positive_witness
#print axioms W607Contact.contact_negative_witness
#print axioms W607Contact.reduced_short_vector_counterexample
#print axioms W607Contact.source_radical_witnesses
#print axioms W6GT39.reflection
#print axioms W6GT39.bezout_c
#print axioms W6GT39.bezout_a
#print axioms W6GT39.local_expansions
#print axioms W6GT39.real_bounds
#print axioms W6GT39.integer_real_bounds
#print axioms W6GT39.gcd_positive_witness
#print axioms W6GT39.gcd_negative_witness
#print axioms W6GT39.bad6_reflection
#print axioms W6GT39.bad6_hasDerivAt
#print axioms W6GT39.bad6_bracket_identity
#print axioms W6GT39.bad6_elliptic_counterexample
#print axioms W6GT39.positive6_hasDerivAt
#print axioms W6GT39.positive6_bracket_identity
#print axioms W6GT39.positive6_elliptic_vanishing
#print axioms W6GT39.ellipticPoint_relation
#print axioms W6GT39.nonvacuous_fixed_point_controls
#print axioms W6GT39.three_defined_brackets_vanish
#print axioms W607Cone.a5_degree_three_certificate
#print axioms W607Cone.a5_degree_four_certificate
#print axioms W607Cone.a5_self_and_mixed_separation
#print axioms W607Cone.a5_degree_five_survival
#print axioms W607Cone.a5_isolated_pole_rejected
#print axioms W607Cone.entrywise_is_not_gram_positive
#print axioms W607Cone.sl23_degree_two_certificate
#print axioms W607Cone.sl23_isolated_pole_rejected
#print axioms W607Cone.a5_monomial_integer_lower_bound
#print axioms W607Cone.a5_zero_trivial_monomial_lower_bound
#print axioms W607Cone.a5_zero_trivial_self_lower_bound
#print axioms W607Cone.a5_nontrivial_tensor_lower_bound
#print axioms W607Cone.sl23_integer_lower_bound
#print axioms W607Cone.a5_symmetric_rows_already_monomial
#print axioms W607Cone.a5_symmetric_square_controls
