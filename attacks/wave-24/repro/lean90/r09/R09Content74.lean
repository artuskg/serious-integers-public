import R09Content74Freeze

namespace R09Content74

variable {d : Model} {p q : Slot}

/-- The two integer polynomial identities suffice, even if given by evaluation
    on all integers. This is the interface to the external trace calculation. -/
def TraceIdentities (d : Model) : Prop :=
  (∀ L v : ℤ, d.F₀*L^3 + d.F₁*L^2*(d.j*v) + F₂ d*L*(d.j*v)^2 + (d.j*v)^3 =
    -d.ε*d.j^2*(d.G₀*L^3 + d.G₁*L^2*v + d.G₂*L*v^2 + d.G₃*v^3)) ∧
  (∀ z : ℤ, (shift d + z)^3 + d.A*(shift d + z) + d.B =
    z^3 + scale d*F₂ d*z^2 + scale d^2*d.F₁*z + scale d^3*d.F₀)

theorem coefficients (h : TraceIdentities d) : Coeff d := by
  obtain ⟨hG,hF⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hG 1 0
  · apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination hG 1 1 - hG 1 (-1) - 2 * hG 0 1
  · apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination hG 1 1 + hG 1 (-1) - 2 * hG 1 0
  · linear_combination hG 0 1
  · apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination hF 1 - hF (-1)
  · linear_combination hF 0

def a₂ (d : Model) : ℤ := 3 * shift d
def a₄ (d : Model) : ℤ := 3 * shift d^2 + d.A
def a₆ (d : Model) : ℤ := shift d^3 + d.A*shift d + d.B

theorem translation (h : Basis d) :
    a₂ d = scale d * F₂ d ∧ a₄ d = scale d^2*d.F₁ ∧ a₆ d = scale d^3*d.F₀ := by
  obtain ⟨_,_,_,_,_,_,_,hb,_,_,_,_,h4,h6⟩ := h
  refine ⟨?_, h4, h6⟩
  unfold a₂ shift scale F₂
  linear_combination 2*d.k * hb

theorem index_factors (h : Basis d) : d.j^2 ∣ d.F₀ ∧ d.j ∣ d.F₁ := by
  obtain ⟨_,_,_,_,hj,_,_,_,h0,h1,_⟩ := h
  refine ⟨⟨-d.ε*d.G₀, ?_⟩, ⟨-d.ε*d.G₁, ?_⟩⟩
  · linear_combination h0
  · apply mul_left_cancel₀ hj.ne'
    linear_combination h1

theorem factors (h : Basis d) {b : ℤ} (hb : b ∣ d.c) :
    b^2 ∣ J d ∧ b^2 ∣ a₂ d ∧ b^2*J d ∣ a₄ d ∧ b^2*J d^2 ∣ a₆ d := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := index_factors h
  obtain ⟨h2,h4,h6⟩ := translation h
  obtain ⟨_,_,_,_,_,_,hc,_⟩ := h
  obtain ⟨r,hr⟩ := hb
  rw [h2,h4,h6,hc,hu,hv]
  unfold J
  rw [hr]
  refine ⟨⟨r^2*d.j, ?_⟩, ⟨d.s*r^2*F₂ d, ?_⟩,
    ⟨d.s^2*r^2*v, ?_⟩, ⟨d.s^3*r^2*u, ?_⟩⟩ <;> ring

theorem sign_sq (h : Basis d) (hp : Lift d p) : sign d p ^ 2 = 1 := by
  unfold sign
  rw [mul_pow,neg_sq,h.2.2.2.2.2.1,hp.1,mul_one]

theorem level (h : Basis d) (hp : Lift d p) :
    (∃ m : ℤ, 0 < m ∧ V d p = m^2) ∧ p.L = sign d p * d.s * V d p := by
  have e := sign_sq h hp
  have sk := h.2.1.ne_zero
  have cp := h.2.2.2.1.ne'
  have hh := hp.2.2.2.1
  rw [h.2.2.2.2.2.2.1] at hh
  have cr : d.c ∣ p.r := by
    apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    exact ⟨sign d p*d.s*p.L, by linear_combination -hh⟩
  obtain ⟨z,hz⟩ := cr
  rw [hz] at hh
  have hsz : sign d p*d.s*p.L = z^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 cp)
    linear_combination hh
  obtain ⟨m,hm⟩ := h.2.1.isRadical 2 z ⟨sign d p*p.L, by linear_combination -hsz⟩
  rw [hm] at hsz
  have hl : sign d p * p.L = d.s * m^2 := by
    apply mul_left_cancel₀ sk
    linear_combination hsz
  have hv : V d p = m^2 := Int.ediv_eq_of_eq_mul_right sk hl
  have hl' : p.L = sign d p * d.s * V d p := by
    rw [hv]
    linear_combination sign d p * hl - p.L * e
  have hn : m ≠ 0 := by
    intro z0
    rw [hv,z0] at hl'
    exact hp.2.1 (by simpa using hl')
  exact ⟨⟨(m.natAbs : ℤ), by exact_mod_cast Int.natAbs_pos.mpr hn, hv.trans (Int.natAbs_sq m).symm⟩,hl'⟩

theorem positions (h : Basis d) (hp : Lift d p) :
    0 < V d p ∧ J d ∣ U d p ∧ x d p - shift d = (U d p : ℚ) / V d p := by
  obtain ⟨⟨m,hm,hv⟩,hl⟩ := level h hp
  have pos : 0 < V d p := hv.symm ▸ sq_pos_of_ne_zero hm.ne'
  refine ⟨pos, ⟨sign d p*p.v, by unfold U; ring⟩, ?_⟩
  have l : (p.L : ℚ) ≠ 0 := by exact_mod_cast hp.2.1
  have v : (V d p : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  unfold x
  rw [add_sub_cancel_left, div_eq_div_iff l v]
  norm_cast
  unfold U J
  rw [hl,h.2.2.2.2.2.2.1]
  linear_combination -d.s*d.c^2*d.j*p.v*V d p * sign_sq h hp

theorem determinant (h : Legal d p q) :
    d.s ∣ Δ p q ∧
    cross d p q = -(sign d p * sign d q) * J d * (Δ p q / d.s) ∧
    cross d p q ≠ 0 := by
  obtain ⟨hd,hp,hq,hn⟩ := h
  have jp : 0 < J d := mul_pos (sq_pos_of_ne_zero hd.2.2.2.1.ne') hd.2.2.2.2.1
  let w := sign d p * V d p * q.v - sign d q * V d q * p.v
  have hw : Δ p q = d.s*w := by
    unfold Δ w
    rw [(level hd hp).2,(level hd hq).2]
    ring
  have he : cross d p q = -(sign d p * sign d q) * J d * w := by
    unfold cross U w
    linear_combination J d * sign d q * V d p * q.v * sign_sq hd hp -
      J d * sign d p * V d q * p.v * sign_sq hd hq
  refine ⟨⟨w,hw⟩, ?_, ?_⟩
  · rw [Int.ediv_eq_of_eq_mul_right hd.2.1.ne_zero hw,he]
  · have nz (z : Slot) (hz : Lift d z) : sign d z ≠ 0 := by
      intro hs
      have eq := sign_sq hd hz
      rw [hs] at eq
      norm_num at eq
    rw [he]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (nz p hp) (nz q hq))) jp.ne')
      (fun hz => hn (by rw [hw,hz,mul_zero]))

theorem on_curve (h : Basis d) (hp : Lift d p) :
    y d p ^ 2 = (x d p - shift d)^3 + (a₂ d : ℚ)*(x d p - shift d)^2 +
    (a₄ d : ℚ)*(x d p - shift d) + a₆ d := by
  obtain ⟨h2,h4,h6⟩ := translation h
  obtain ⟨_,_,_,_,_,_,_,_,h0,h1,hF,h3,_⟩ := h
  have hg := hp.2.2.2.2
  unfold G at hg
  have ht : (d.j*p.v)^3 + F₂ d*(d.j*p.v)^2*p.L + d.F₁*(d.j*p.v)*p.L^2 +
      d.F₀*p.L^3 = sign d p * d.j^2 * p.n^2 := by
    unfold sign
    linear_combination p.L^3*h0 + p.L^2*p.v*h1 + p.L*p.v^2*hF + p.v^3*h3 - d.ε*d.j^2*hg
  have l : (p.L : ℚ) ≠ 0 := by exact_mod_cast hp.2.1
  unfold x y
  rw [add_sub_cancel_left,h2,h4,h6]
  push_cast
  field_simp
  norm_cast
  linear_combination -scale d^3*p.L*ht - scale d^2*d.j^2*p.n^2*hp.2.2.2.1

theorem gcd_transfer {k s z : ℤ} (h : k ∣ s*z) : k ∣ (k.gcd s : ℤ)*z := by
  rw [Int.gcd_eq_gcd_ab,add_mul,mul_assoc,mul_right_comm s]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left h _)

theorem common (h : Basis d) :
    0 < b₀ d ∧ b₀ d ∣ d.c ∧ d.k ∣ d.s * b₀ d ∧
    d.k ∣ (d.k.gcd d.g : ℤ)*d.s ∧
    ∀ z : ℤ, d.k ∣ d.s*z → b₀ d ∣ z := by
  have hk := h.1.ne_zero
  have hc : d.k * d.g = d.s * d.c^2 := h.2.2.2.2.2.2.1
  have ks : d.k ∣ d.s*d.c :=
    h.1.isRadical 2 _ ⟨d.g*d.s, by linear_combination -d.s*hc⟩
  have kd : d.k ∣ d.g*d.s := by
    apply (mul_dvd_mul_iff_left hk).mp
    rw [← sq,← mul_assoc,hc,show d.s*d.c^2*d.s = (d.s*d.c)^2 by ring]
    exact pow_dvd_pow_of_dvd ks 2
  have gp : (d.k.gcd d.s : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left d.s hk).ne'
  have eq : (d.k.gcd d.s : ℤ) * b₀ d = d.k.natAbs := by
    unfold b₀
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left d.k.natAbs d.s.natAbs)
  have all : ∀ z : ℤ, d.k ∣ d.s*z → b₀ d ∣ z := by
    intro z hz
    apply (mul_dvd_mul_iff_left gp).mp
    rw [eq,Int.natAbs_dvd]
    exact gcd_transfer hz
  have bp : b₀ d ≠ 0 := by
    intro hb
    rw [hb,mul_zero] at eq
    exact (Int.natAbs_ne_zero.mpr hk) (by exact_mod_cast eq.symm)
  refine ⟨lt_of_le_of_ne (by unfold b₀; positivity) (Ne.symm bp),all _ ks,?_,gcd_transfer kd,all⟩
  rw [← Int.natAbs_dvd,← eq]
  exact mul_dvd_mul_right (Int.gcd_dvd_right _ _) _

/-- Separate homogenization in the two input coordinate pairs. -/
def sumN (a f g X Z₁ Y Z₂ : ℤ) : ℤ :=
  2*(X*Z₂ + Y*Z₁)*(X*Y + f*Z₁*Z₂) + 4*a*X*Y*Z₁*Z₂ + 4*g*(Z₁*Z₂)^2

def prodN (a f g X Z₁ Y Z₂ : ℤ) : ℤ :=
  (X*Y - f*Z₁*Z₂)^2 - 4*g*Z₁*Z₂*(X*Z₂ + Y*Z₁ + a*Z₁*Z₂)

theorem bidegree_content {a f g X Z₁ Y Z₂ b I : ℤ}
    (hi : b^2 ∣ I) (ha : b^2 ∣ a) (hf : b^2*I ∣ f) (hg : b^2*I^2 ∣ g)
    (hx : I ∣ X) (hy : I ∣ Y) :
    (b*I)^2 ∣ sumN a f g X Z₁ Y Z₂ ∧ (b*I)^2 ∣ prodN a f g X Z₁ Y Z₂ := by
  obtain ⟨r,hr⟩ := hi
  obtain ⟨l,hl⟩ := ha
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  rw [hl,hm,hn,hu,hv]
  refine ⟨⟨2*(u*Z₂+v*Z₁)*(r*u*v+m*Z₁*Z₂)+4*l*u*v*Z₁*Z₂+4*n*(Z₁*Z₂)^2,?_⟩,
    ⟨b^2*(r*u*v-m*Z₁*Z₂)^2-4*n*Z₁*Z₂*(I*u*Z₂+I*v*Z₁+b^2*l*Z₁*Z₂),?_⟩⟩
  · unfold sumN
    rw [hr]
    ring
  · unfold prodN
    rw [hr]
    ring

theorem affine_chords (a f g u v w z : ℚ) (hu : w^2 = u^3+a*u^2+f*u+g)
    (hv : z^2 = v^3+a*v^2+f*v+g) (hne : u ≠ v) :
    let r := ((w-z)/(u-v))^2-u-v-a
    let s := ((w+z)/(u-v))^2-u-v-a
    (u-v)^2*(r+s) = 2*(u+v)*(u*v+f)+4*a*u*v+4*g ∧
    (u-v)^2*(r*s) = (u*v-f)^2-4*g*(u+v+a) := by
  intro r s
  let C := (u+v)*(u*v+f)+2*a*u*v+2*g
  have hh := sub_ne_zero.mpr hne
  have hr : (u-v)^2*r = C-2*w*z := by
    unfold r C
    field_simp
    linear_combination hu + hv
  have hs : (u-v)^2*s = C+2*w*z := by
    unfold s C
    field_simp
    linear_combination hu + hv
  constructor
  · rw [mul_add,hr,hs]
    unfold C
    ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 hh)
    rw [show (u-v)^2*((u-v)^2*(r*s)) = ((u-v)^2*r)*((u-v)^2*s) by ring,hr,hs]
    unfold C
    linear_combination -4*z^2*hu - 4*(u^3+a*u^2+f*u+g)*hv

theorem homogeneous_chords {a f g X Z₁ Y Z₂ : ℤ} {u v r s : ℚ}
    (hx : (X : ℚ) = u*Z₁) (hy : (Y : ℚ) = v*Z₂)
    (h : (u-v)^2*(r+s) = 2*(u+v)*(u*v+f)+4*a*u*v+4*g ∧
      (u-v)^2*(r*s) = (u*v-f)^2-4*g*(u+v+a)) :
    (((X*Z₂ - Y*Z₁)^2 : ℤ) : ℚ)*(r+s) = sumN a f g X Z₁ Y Z₂ ∧
    (((X*Z₂ - Y*Z₁)^2 : ℤ) : ℚ)*(r*s) = prodN a f g X Z₁ Y Z₂ := by
  unfold sumN prodN
  push_cast
  rw [hx,hy]
  constructor
  · linear_combination (Z₁:ℚ)^2*(Z₂:ℚ)^2*h.1
  · linear_combination (Z₁:ℚ)^2*(Z₂:ℚ)^2*h.2

def sumCoeff (d : Model) (p q : Slot) : ℤ :=
  sumN (a₂ d) (a₄ d) (a₆ d) (U d p) (V d p) (U d q) (V d q)
def prodCoeff (d : Model) (p q : Slot) : ℤ :=
  prodN (a₂ d) (a₄ d) (a₆ d) (U d p) (V d p) (U d q) (V d q)

theorem quadratic (h : Legal d p q) :
    ((cross d p q ^ 2 : ℤ) : ℚ)*((plus d p q - shift d)+(minus d p q - shift d)) =
      sumCoeff d p q ∧
    ((cross d p q ^ 2 : ℤ) : ℚ)*((plus d p q - shift d)*(minus d p q - shift d)) =
      prodCoeff d p q := by
  have hn := (determinant h).2.2
  obtain ⟨hd,hp,hq,_⟩ := h
  have repr (z : Slot) (hz : Lift d z) : (U d z : ℚ) = (x d z - shift d)*V d z := by
    obtain ⟨hv,_,hx⟩ := positions hd hz
    exact ((eq_div_iff (by exact_mod_cast hv.ne' : (V d z : ℚ) ≠ 0)).mp hx).symm
  have hu := repr p hp
  have hv := repr q hq
  have ne : x d p - shift d ≠ x d q - shift d := by
    intro he
    apply hn
    unfold cross
    have e : (U d p : ℚ)*V d q - (U d q : ℚ)*V d p = 0 := by
      rw [hu,hv,he]
      ring
    exact_mod_cast e
  have chords := affine_chords _ _ _ _ _ _ _ (on_curve hd hp) (on_curve hd hq) ne
  have ra : plus d p q - shift d =
      ((y d p-y d q)/((x d p-shift d)-(x d q-shift d)))^2 -
        (x d p-shift d)-(x d q-shift d)-a₂ d := by
    unfold plus a₂
    push_cast
    rw [sub_sub_sub_cancel_right]
    ring
  have rb : minus d p q - shift d =
      ((y d p+y d q)/((x d p-shift d)-(x d q-shift d)))^2 -
        (x d p-shift d)-(x d q-shift d)-a₂ d := by
    unfold minus a₂
    push_cast
    rw [sub_sub_sub_cancel_right]
    ring
  rw [ra,rb]
  exact homogeneous_chords hu hv chords

theorem bezout_cancel {a b n z : ℤ} (h : IsCoprime a b) (ha : n ∣ z*a) (hb : n ∣ z*b) :
    n ∣ z := by
  obtain ⟨u,v,he⟩ := h
  have eq : z = z*a*u + z*b*v := by linear_combination -z*he
  exact eq.symm ▸ dvd_add (dvd_mul_of_dvd_left ha u) (dvd_mul_of_dvd_left hb v)

/-- The primitive product lemma in coefficient form. There is no separability
    hypothesis on the two output roots and no mutual coprimality of denominators. -/
theorem primitive_product {A B C X Y M N : ℤ}
    (hx : IsCoprime X M) (hy : IsCoprime Y N)
    (hs : A*(X*N + M*Y) = B*(M*N)) (hp : A*(X*Y) = C*(M*N)) :
    M*N ∣ A := by
  apply bezout_cancel (hx.pow (m := 2) (n := 2))
  · apply bezout_cancel hy
    · exact ⟨C*X, by linear_combination X*hp⟩
    · exact ⟨B*X-C*M, by linear_combination X*hs - M*hp⟩
  · apply bezout_cancel hy
    · exact ⟨B*M-A*X, by linear_combination M*hs⟩
    · exact ⟨A*M, by ring⟩

theorem shifted (r : ℚ) (t : ℤ) :
    IsCoprime (r.num-t*Z r) (Z r) ∧ (r-t)*(Z r : ℚ) = ((r.num-t*Z r : ℤ) : ℚ) := by
  obtain ⟨u,v,h⟩ := r.isCoprime_num_den
  unfold Z
  refine ⟨⟨u,v+u*t,?_⟩,?_⟩
  · linear_combination h
  · push_cast
    rw [sub_mul,Rat.mul_den_eq_num]

theorem reduced_roots {A B C t : ℤ} {r s : ℚ}
    (hs : (A : ℚ)*((r-t)+(s-t)) = B) (hp : (A : ℚ)*((r-t)*(s-t)) = C) :
    Z r * Z s ∣ A := by
  obtain ⟨hr,er⟩ := shifted r t
  obtain ⟨hz,ez⟩ := shifted s t
  apply primitive_product (B := B) (C := C) hr hz
  · have e : (A : ℚ)*(((r.num-t*Z r : ℤ) : ℚ)*Z s + (Z r : ℚ)*((s.num-t*Z s : ℤ) : ℚ)) =
        (B : ℚ)*((Z r : ℚ)*Z s) := by
      rw [← er,← ez,← hs]
      ring
    exact_mod_cast e
  · have e : (A : ℚ)*(((r.num-t*Z r : ℤ) : ℚ)*((s.num-t*Z s : ℤ) : ℚ)) =
        (C : ℚ)*((Z r : ℚ)*Z s) := by
      rw [← er,← ez,← hp]
      ring
    exact_mod_cast e

/-- Cancel a factor of the entire quadratic, then invoke primitivity. -/
theorem divide_quadratic {A B C t D E : ℤ} {r s : ℚ} (hn : D ≠ 0)
    (he : A = D*E) (hb : D ∣ B) (hc : D ∣ C)
    (hs : (A : ℚ)*((r-t)+(s-t)) = B) (hp : (A : ℚ)*((r-t)*(s-t)) = C) :
    Z r * Z s ∣ E := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  rw [he,hb] at hs
  rw [he,hc] at hp
  push_cast at hs hp
  have nz : (D : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [mul_assoc] at hs hp
  exact reduced_roots (mul_left_cancel₀ nz hs) (mul_left_cancel₀ nz hp)

/-- Uniform cancellation for every common divisor, including composite ones. -/
theorem content_at (h : Legal d p q) {b w : ℤ} (hb : b ∣ d.c)
    (hw : Δ p q / d.s = b*w) : prodZ d p q ∣ w^2 := by
  obtain ⟨hi,ha,hf,hg⟩ := factors h.1 hb
  obtain ⟨hs,hc⟩ := bidegree_content (Z₁ := V d p) (Z₂ := V d q) hi ha hf hg
    (positions h.1 h.2.1).2.1 (positions h.1 h.2.2.1).2.1
  have bp : b ≠ 0 := by
    rintro rfl
    exact h.1.2.2.2.1.ne' (zero_dvd_iff.mp hb)
  have jp : 0 < J d := mul_pos (sq_pos_of_ne_zero h.1.2.2.2.1.ne') h.1.2.2.2.2.1
  have he : cross d p q ^ 2 = (b * J d)^2 * w^2 := by
    rw [(determinant h).2.1,hw,mul_pow,mul_pow,neg_sq,mul_pow,
      sign_sq h.1 h.2.1,sign_sq h.1 h.2.2.1]
    ring
  exact divide_quadratic (pow_ne_zero 2 (mul_ne_zero bp jp.ne')) he hs hc
    (quadratic h).1 (quadratic h).2

theorem raw (h : Legal d p q) (hk : d.k ∣ Δ p q) :
    prodZ d p q ∣ (Δ p q / d.k)^2 := by
  obtain ⟨_,hb,hkb,_,hcancel⟩ := common h.1
  have hs := (determinant h).1
  have hr := Int.mul_ediv_cancel' hs
  obtain ⟨w,hw⟩ := hcancel (Δ p q / d.s) (by rw [hr]; exact hk)
  have wd : w ∣ Δ p q / d.k := by
    rw [Int.dvd_ediv_iff_mul_dvd hk]
    rw [hw,← mul_assoc] at hr
    exact hr ▸ mul_dvd_mul_right hkb w
  exact (content_at h hb hw).trans (pow_dvd_pow_of_dvd wd 2)

theorem content : Target := by
  intro d p q h
  have hs := (determinant h).1
  have hr := Int.mul_ediv_cancel' hs
  have hd := (common h.1).2.2.2.1
  have hd' : d.k ∣ (d.k.gcd d.g : ℤ)*Δ p q := by
    have e := dvd_mul_of_dvd_left hd (Δ p q / d.s)
    rwa [mul_assoc,hr] at e
  have hg := Int.gcd_dvd_right d.k d.g
  have hgg := mul_dvd_mul_right hg (Δ p q)
  have hk := hd'.trans hgg
  have c1 : Δ p q / d.s ∣ (d.k.gcd d.g : ℤ)*Δ p q / d.k := by
    rw [Int.dvd_ediv_iff_mul_dvd hd']
    have e := mul_dvd_mul_right hd (Δ p q / d.s)
    rwa [mul_assoc,hr] at e
  have c2 : (d.k.gcd d.g : ℤ)*Δ p q / d.k ∣ d.g * Δ p q / d.k := by
    rw [Int.dvd_ediv_iff_mul_dvd hk,Int.mul_ediv_cancel' hd']
    exact hgg
  refine ⟨hs,hd',hk,content_at h (one_dvd d.c) (one_mul _).symm,pow_dvd_pow_of_dvd c1 2,
    pow_dvd_pow_of_dvd c2 2,raw h,?_,?_⟩
  · intro he
    exact (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ((dvd_mul_right _ _).trans he)
  · intro he
    have z := mul_dvd_mul_left (d.k^2) (raw h he)
    rwa [← mul_pow,Int.mul_ediv_cancel' he] at z

end R09Content74
