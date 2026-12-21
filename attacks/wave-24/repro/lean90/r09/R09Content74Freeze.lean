import Mathlib

namespace R09Content74

structure Model where
  k : ℤ
  g : ℤ
  s : ℤ
  c : ℤ
  j : ℤ
  b : ℤ
  T : ℤ
  B₀ : ℤ
  F₀ : ℤ
  F₁ : ℤ
  ε : ℤ
  G₀ : ℤ
  G₁ : ℤ
  G₂ : ℤ
  G₃ : ℤ
  A : ℤ
  B : ℤ

structure Slot where
  L : ℤ
  v : ℤ
  σ : ℤ
  n : ℤ
  r : ℤ

def scale (d : Model) : ℤ := d.k * d.g
def J (d : Model) : ℤ := d.c^2 * d.j
def shift (d : Model) : ℤ := d.k * (2*d.b + d.g*d.B₀)
def F₂ (d : Model) : ℤ := 3*d.B₀ - 2*d.T
def G (d : Model) (p : Slot) : ℤ :=
  d.G₀*p.L^3 + d.G₁*p.L^2*p.v + d.G₂*p.L*p.v^2 + d.G₃*p.v^3

/-- Coefficients in order L³,L²v,Lv²,v³. The last two equations identify
    the linear and constant terms on translating the short equation. -/
def Coeff (d : Model) : Prop :=
  d.F₀ = -d.ε*d.j^2*d.G₀ ∧ d.j*d.F₁ = -d.ε*d.j^2*d.G₁ ∧
  d.j^2*F₂ d = -d.ε*d.j^2*d.G₂ ∧ d.j^3 = -d.ε*d.j^2*d.G₃ ∧
  3*shift d^2 + d.A = scale d^2*d.F₁ ∧
  shift d^3 + d.A*shift d + d.B = scale d^3*d.F₀

def Basis (d : Model) : Prop :=
  Squarefree d.k ∧ Squarefree d.s ∧ 0 < d.g ∧ 0 < d.c ∧ 0 < d.j ∧
  d.ε^2 = 1 ∧ scale d = d.s*d.c^2 ∧ 3*d.b = -d.g*d.T ∧ Coeff d

def sign (d : Model) (p : Slot) : ℤ := -d.ε * p.σ
def Lift (d : Model) (p : Slot) : Prop :=
  p.σ^2 = 1 ∧ p.L ≠ 0 ∧ p.n ≠ 0 ∧
  sign d p * scale d * p.L = p.r^2 ∧ G d p = p.σ*p.n^2

def Δ (p q : Slot) : ℤ := p.L*q.v - q.L*p.v
def Legal (d : Model) (p q : Slot) : Prop :=
  Basis d ∧ Lift d p ∧ Lift d q ∧ Δ p q ≠ 0

def x (d : Model) (p : Slot) : ℚ :=
  (shift d : ℚ) + (scale d : ℚ)*d.j*p.v / p.L
def y (d : Model) (p : Slot) : ℚ :=
  (scale d : ℚ)*d.j*p.n*p.r / (p.L : ℚ)^2
def plus (d : Model) (p q : Slot) : ℚ :=
  ((y d p - y d q)/(x d p - x d q))^2 - x d p - x d q
def minus (d : Model) (p q : Slot) : ℚ :=
  ((y d p + y d q)/(x d p - x d q))^2 - x d p - x d q
def Z (z : ℚ) : ℤ := z.den
def prodZ (d : Model) (p q : Slot) : ℤ := Z (plus d p q) * Z (minus d p q)
def b₀ (d : Model) : ℤ := (d.k.natAbs / d.k.gcd d.s : ℕ)
def U (d : Model) (p : Slot) : ℤ := sign d p * J d * p.v
def V (d : Model) (p : Slot) : ℤ := sign d p * p.L / d.s
def cross (d : Model) (p q : Slot) : ℤ := U d p * V d q - U d q * V d p

/-- All integer quotients in the chain have exact division hypotheses.
    The last equivalence also tests integrality of the unguarded assertion. -/
def Bounds (d : Model) (p q : Slot) : Prop :=
  d.s ∣ Δ p q ∧
  d.k ∣ (d.k.gcd d.g : ℤ) * Δ p q ∧ d.k ∣ d.g * Δ p q ∧
  prodZ d p q ∣ (Δ p q / d.s)^2 ∧
  (Δ p q / d.s)^2 ∣ ((d.k.gcd d.g : ℤ) * Δ p q / d.k)^2 ∧
  ((d.k.gcd d.g : ℤ) * Δ p q / d.k)^2 ∣ (d.g * Δ p q / d.k)^2 ∧
  (d.k ∣ Δ p q → prodZ d p q ∣ (Δ p q / d.k)^2) ∧
  (d.k^2 * prodZ d p q ∣ (Δ p q)^2 ↔ d.k ∣ Δ p q)

def Target : Prop := ∀ (d : Model) (p q : Slot), Legal d p q → Bounds d p q

def scaledZ (u : ℤ) (z : ℚ) : ℤ := Z ((u : ℚ)^2 * z)
def Saving (d : Model) (p q : Slot) (u m : ℤ) : Prop :=
  m^2 * scaledZ u (minus d p q) ∣
    scaledZ u (plus d p q) * scaledZ u (minus d p q) ∧
  scaledZ u (plus d p q) * scaledZ u (minus d p q) ∣ (d.g * Δ p q / d.k)^2 ∧
  (m*d.k)^2 * scaledZ u (minus d p q) ∣ (3 * Δ p q)^2 ∧
  (m*d.k)^2 * scaledZ u (minus d p q) ≤ (3 * Δ p q)^2

theorem scaled_dvd (u : ℤ) (z : ℚ) : scaledZ u z ∣ Z z := by
  let w := (u : ℚ)^2 * z
  have hw : (w.num : ℚ) * z.den = u^2 * (z.num : ℚ) * w.den := by
    rw [← Rat.mul_den_eq_num w, ← Rat.mul_den_eq_num z]
    unfold w
    ring
  have hi : w.num * (z.den : ℤ) = u^2 * z.num * (w.den : ℤ) := by exact_mod_cast hw
  exact w.isCoprime_num_den.symm.dvd_of_dvd_mul_left
    (by unfold Z; rw [hi]; exact dvd_mul_left _ _)

theorem consumer (H : Target) (d : Model) (p q : Slot) (u m : ℤ)
    (h : Legal d p q) (hg : d.g ∣ 3) (hm : m^2 ∣ scaledZ u (plus d p q)) :
    Saving d p q u m := by
  obtain ⟨_, _, hk, hp, hc, hg', _, _⟩ := H d p q h
  have a := mul_dvd_mul_right hm (scaledZ u (minus d p q))
  have b := (mul_dvd_mul (scaled_dvd u (plus d p q)) (scaled_dvd u (minus d p q))).trans
    (hp.trans (hc.trans hg'))
  have c : (m*d.k)^2 * scaledZ u (minus d p q) ∣ (3 * Δ p q)^2 := by
    rw [mul_pow, mul_comm (m^2), mul_assoc]
    apply (mul_dvd_mul_left (d.k^2) (a.trans b)).trans
    rw [← mul_pow, Int.mul_ediv_cancel' hk]
    exact pow_dvd_pow_of_dvd (mul_dvd_mul_right hg _) _
  exact ⟨a, b, c, Int.le_of_dvd (sq_pos_of_ne_zero (mul_ne_zero (by decide) h.2.2.2)) c⟩

namespace Controls

def joint : Model :=
  ⟨-6,3,-2,3,6,0,0,0,-72,-186624,1,2,31104,0,-6,-60466176,419904⟩
def P : Slot := ⟨72,0,1,864,36⟩
def Q : Slot := ⟨72,5184,1,-864,36⟩

theorem joint_legal : Legal joint P Q := by
  refine ⟨⟨Int.squarefree_natAbs.mp ?_, (Int.prime_iff_natAbs_prime.mpr ?_).squarefree,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change Squarefree (2 * 3 : ℕ)
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
      ⟨(by decide : Nat.Prime 2).squarefree, (by decide : Nat.Prime 3).squarefree⟩
  · decide
  all_goals try unfold Coeff
  all_goals try unfold Lift
  all_goals decide +kernel

theorem joint_boundary :
    Legal joint P Q ∧ b₀ joint = 3 ∧ J joint = 54 ∧
    V joint P = 36 ∧ V joint Q = 36 ∧ cross joint P Q ≠ 0 ∧
    joint.k ∣ Δ P Q ∧ Δ P Q / joint.k = -62208 ∧
    plus joint P Q = 279937 / 36 ∧ minus joint P Q = 7776 ∧
    prodZ joint P Q = 36 ∧ (6 : ℤ)^2 ∣ scaledZ 1 (plus joint P Q) ∧
    (2 : ℤ)^2 ∣ prodZ joint P Q ∧ (3 : ℤ)^2 ∣ prodZ joint P Q ∧
    prodZ joint P Q ∣ (Δ P Q / joint.k)^2 := by
  refine ⟨joint_legal, ?_⟩
  decide +kernel

def wild : Model :=
  ⟨-2,1,-2,1,1,0,0,0,214,0,-1,214,0,0,1,0,-1712⟩
def R : Slot := ⟨-2,33,1,185,2⟩
def S : Slot := ⟨-2,36,1,212,2⟩

theorem unit_boundary :
    Legal wild R S ∧ b₀ wild = 1 ∧ cross wild R S ≠ 0 ∧
    Δ R S = -6 ∧ wild.k ∣ Δ R S ∧ plus wild R S = 12 ∧
    minus wild R S = 156988 / 9 ∧ prodZ wild R S = (Δ R S / wild.k)^2 ∧
    prodZ wild R S = 9 ∧ scaledZ 3 (minus wild R S) = 1 := by
  have hp : Squarefree wild.k := (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  refine ⟨⟨⟨hp, hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  all_goals try unfold Coeff
  all_goals try unfold Lift
  all_goals decide +kernel

def traceThree : Model :=
  ⟨3,3,1,3,14,-32,32,17,196,-42,1,-1,3,13,-14,-7965,-108432⟩
def A : Slot := ⟨1,0,-1,1,3⟩
def B : Slot := ⟨-25,1,1,131,15⟩
def bad : Slot := ⟨-25,1,1,130,15⟩

theorem obstruction :
    Legal traceThree A B ∧ traceThree.g = 3 ∧ traceThree.k = 3 ∧
    traceThree.b.gcd traceThree.g = 1 ∧ Δ A B = 1 ∧ cross traceThree A B ≠ 0 ∧
    plus traceThree A B = 96 ∧ minus traceThree A B = 23676 ∧
    prodZ traceThree A B = 1 ∧ ¬ traceThree.k ∣ Δ A B ∧
    ¬ b₀ traceThree * J traceThree ∣ cross traceThree A B ∧
    ¬ traceThree.k^2 * prodZ traceThree A B ∣ (Δ A B)^2 := by
  refine ⟨⟨⟨(Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree, squarefree_one,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  all_goals try unfold Coeff
  all_goals try unfold Lift
  all_goals decide +kernel

theorem excluded :
    Basis traceThree ∧ Lift traceThree A ∧ bad.σ^2 = 1 ∧ bad.L ≠ 0 ∧ bad.n ≠ 0 ∧
    sign traceThree bad * scale traceThree * bad.L = bad.r^2 ∧
    G traceThree bad ≠ bad.σ*bad.n^2 ∧ Δ A bad = 1 ∧ cross traceThree A bad ≠ 0 ∧
    ¬ Legal traceThree A bad ∧ prodZ traceThree A bad = 625 ∧
    ¬ prodZ traceThree A bad ∣ (Δ A bad / traceThree.s)^2 := by
  have h := obstruction.1
  refine ⟨h.1, h.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact fun l => (by decide : G traceThree bad ≠ bad.σ*bad.n^2) l.2.2.1.2.2.2.2
  all_goals decide +kernel

theorem same_sum_test :
    Legal joint P Q ∧ joint.g ∣ 3 ∧ (6 : ℤ)^2 ∣ scaledZ 1 (plus joint P Q) ∧
    Saving joint P Q 1 6 ∧ ¬ (6 : ℤ)^2 ∣ scaledZ 1 (minus joint P Q) := by
  refine ⟨joint_legal, ?_, ?_, ?_, ?_⟩
  all_goals try unfold Saving
  all_goals decide +kernel

def Qflip : Slot := ⟨72,5184,1,864,36⟩

theorem mismatched_sum :
    Legal joint P Qflip ∧ cross joint P Qflip ≠ 0 ∧
    (6 : ℤ)^2 ∣ scaledZ 1 (plus joint P Q) ∧
    ¬ (6 : ℤ)^2 ∣ scaledZ 1 (plus joint P Qflip) ∧ ¬ Saving joint P Qflip 1 6 := by
  refine ⟨⟨joint_legal.1, joint_legal.2.1, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals try unfold Lift
  all_goals try unfold Saving
  all_goals decide +kernel

end Controls
end R09Content74
