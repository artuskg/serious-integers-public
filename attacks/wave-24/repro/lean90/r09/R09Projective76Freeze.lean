import Mathlib

/-!
R09, Turn 76. Standalone statement and closed controls.
The coefficient map is fixed in a single ordered marking. The class labels
need only the ordinary square-class correspondence on the comparison domain.
-/
noncomputable section
namespace R09

universe u v w z

abbrev V := Fin 2 → ℚ
abbrev M := Matrix (Fin 2) (Fin 2) ℚ
def outer (s t : V) : M := Matrix.of fun i j => s i * t j
def RankOne (X : M) : Prop := ∃ s t : V, s ≠ 0 ∧ t ≠ 0 ∧ X = outer s t
def Form (X : M) : ℚ := X 0 1 ^ 2 + X 1 0 ^ 2 - (X 0 1 + X 1 0) ^ 2 +
  (X 0 0 + X 1 1) ^ 2 - X 0 0 ^ 2 - X 1 1 ^ 2

def Same {C : Type w} (a b : C × C) : Prop :=
  (a.1 = b.1 ∧ a.2 = b.2) ∨ (a.1 = b.2 ∧ a.2 = b.1)

def binary (u₁ u₂ u₃ x y : ℂ) : ℂ :=
  -u₂ * x^2 + (u₃ - u₁ - u₂) * x*y - u₁ * y^2

variable {E : Type u} {K : Type v} {C : Type w} {I : Type z}
  [Field E] [CharZero E] [Field K] [CharZero K]

structure Mark (E : Type u) (K : Type v) [Field E] [CharZero E] [Field K] [CharZero K] where
  degree : Module.finrank ℚ E = 3
  ι : Fin 3 → E →+* ℂ
  sum : ∀ y : E, ι 0 y + ι 1 y + ι 2 y = (Algebra.trace ℚ E y : ℂ)
  a : E
  a_ne : a ≠ 0
  B : E →ₗ[ℚ] K
  fixed : Function.Injective B

structure Base (m : Mark E K) where
  p : E
  q : E
  c : E
  pn : p ≠ 0
  qn : q ≠ 0
  tp : Algebra.trace ℚ E p = 0
  tq : Algebra.trace ℚ E q = 0
  product : p * q = c^2 * m.a
  positive : 0 < Algebra.norm ℚ c
  zeroTrace : Algebra.trace ℚ K (m.B c) = 0

structure Param (p : E) where
  Y : V → E
  e : V
  normalized : Y e = 1
  free : ∀ s, s ≠ 0 → Y s ≠ 0
  null : ∀ s, Algebra.trace ℚ E (p * (Y s)^2) = 0

structure Tensor {m : Mark E K} (P : Base m) where
  l : Param P.p
  r : Param P.q
  L : M ≃ₗ[ℚ] K
  atBase : L (outer l.e r.e) = 1
  poly : ∀ s t, m.B (P.c * (l.Y s * r.Y t)) = m.B P.c * L (outer s t)^2
  k : ℚ
  kn : k ≠ 0
  law : ∀ X : M, Algebra.trace ℚ K (m.B P.c * L X ^ 2) = k * X.det

variable {m : Mark E K} {P : Base m}

def Realizes (T : Tensor P) (x : K) (s t : V) : Prop :=
  let y := T.l.Y s
  let z := T.r.Y t
  let c := P.c * (y*z)
  let ε : ℚ := if 0 < Algebra.norm ℚ (y*z) then 1 else -1
  s ≠ 0 ∧ t ≠ 0 ∧ T.L.symm x = outer s t ∧ T.L (outer s t) = x ∧
  y ≠ 0 ∧ z ≠ 0 ∧ P.p*y^2 ≠ 0 ∧ P.q*z^2 ≠ 0 ∧
  Algebra.trace ℚ E (P.p*y^2) = 0 ∧ Algebra.trace ℚ E (P.q*z^2) = 0 ∧
  m.B c = m.B P.c * x^2 ∧
  ∃ d : E, 0 < Algebra.norm ℚ d ∧ (P.p*y^2)*(P.q*z^2) = d^2*m.a ∧
    c = (ε : E)*d ∧ m.B c = (ε : K)*m.B d

/-- Each fibre models all primes above one rational prime.
The different correction and all valuations take integer values, including negatives. -/
structure Fibre (E : Type u) [Field E] [CharZero E] (ℓ : ℕ) where
  n : ℕ
  e : Fin n → ℕ
  f : Fin n → ℕ
  degree : ∑ i, e i * f i = 3
  v : Fin n → E → ℤ
  diff : Fin n → ℤ
  mul : ∀ i a b, a ≠ 0 → b ≠ 0 → v i (a*b) = v i a + v i b
  scalar : ∀ i (t : ℚ), t ≠ 0 → v i (t : E) = (e i : ℤ) * padicValRat ℓ t

structure Ordinary (E : Type u) (C : Type w) [Field E] [CharZero E] where
  δ : E
  dn : δ ≠ 0
  real : E →+* ℝ
  rep : C → E
  pos : ∀ i, 0 < real (rep i)
  faithful : ∀ i j (r : E), r ≠ 0 → rep i = rep j * r^2 → i = j
  primes : ∀ ℓ : ℕ, ℓ.Prime → Fibre E ℓ

def Point (A : Ordinary E C) (p : E) (i : C) : Prop :=
  (∃ w : E, w ≠ 0 ∧ p = A.δ * A.rep i * w^2) ∧
  ∀ (ℓ : ℕ) (h : ℓ.Prime) (j : Fin (A.primes ℓ h).n),
    Even ((A.primes ℓ h).v j p + (A.primes ℓ h).diff j)

def Labels (A : Ordinary E C) (P : Base m) (a : C × C) : Prop :=
  Point A P.p a.1 ∧ Point A P.q a.2

def SquareLines (p q r s : E) : Prop :=
  ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧
    ((r = (a : E)^2 * p ∧ s = (b : E)^2 * q) ∨
     (r = (a : E)^2 * q ∧ s = (b : E)^2 * p))

def Converse : Prop :=
  ∀ {E : Type u} {K : Type v} [Field E] [CharZero E] [Field K] [CharZero K]
    {m : Mark E K} {P : Base m} (T : Tensor P) (x : K), x ≠ 0 →
    Algebra.trace ℚ K (m.B P.c * x^2) = 0 → ∃ s t : V, Realizes T x s t

def Separation : Prop :=
  ∀ {E : Type u} {K : Type v} {C : Type w} [Field E] [CharZero E] [Field K] [CharZero K]
    {m : Mark E K} {P Q : Base m} (T : Tensor P) (A : Ordinary E C)
    (i j : C × C), Labels A P i → Labels A Q j →
    ∀ (b : ℚ) (x : K), b ≠ 0 → x ≠ 0 → m.B Q.c = (b : K) * (m.B P.c * x^2) →
    Same i j ∧ ∃ s t : V, Realizes T x s t ∧
      Q.c = (b : E) * (P.c * (T.l.Y s * T.r.Y t)) ∧
      (0 < b ↔ 0 < Algebra.norm ℚ (T.l.Y s * T.r.Y t)) ∧
      SquareLines (P.p * T.l.Y s ^ 2) (P.q * T.r.Y t ^ 2) Q.p Q.q

def Target : Prop := Converse.{u,v} ∧ Separation.{u,v,w}

/-- Collision of independently rescaled representatives modulo a sign and a square. -/
def FinalSpec {D : Type v} [CommRing D] [Algebra ℚ D] (pairs : I → C × C) (θ : I → D) : Prop :=
  ∀ (i j : I) (r s ε : ℚ) (x : D), r ≠ 0 → s ≠ 0 → (ε = 1 ∨ ε = -1) → x ≠ 0 →
    s • θ j = (ε • (r • θ i)) * x^2 → Same (pairs i) (pairs j) ∧ i = j

def Application : Prop :=
  ∀ {E : Type u} {K : Type v} {C : Type w} {I : Type z}
    [Field E] [CharZero E] [Field K] [CharZero K]
    {m : Mark E K} (A : Ordinary E C) (F : I → Base m) (pairs : I → C × C),
    (∀ i, Tensor (F i)) → (∀ i, Labels A (F i) (pairs i)) →
    (∀ i j, Same (pairs i) (pairs j) → i = j) →
    FinalSpec pairs (fun i => m.B (F i).c)

theorem consumer (proof : Target.{u,v,w}) : Application.{u,v,w,z} := by
  intro E K C I _ _ _ _ m A F pairs T pts uniq i j r s ε x hr hs he hx eqn
  have hn : ε ≠ 0 := by rcases he with h|h <;> simp [h]
  simp only [Rat.smul_def] at eqn
  have sk : (s : K) ≠ 0 := by exact_mod_cast hs
  have h : m.B (F j).c = ((ε*r/s : ℚ) : K) * (m.B (F i).c * x^2) := by
    apply mul_left_cancel₀ sk
    rw [eqn]
    push_cast
    field_simp
  have pair := (proof.2 (T i) A (pairs i) (pairs j) (pts i) (pts j)
    (ε*r/s) x (div_ne_zero (mul_ne_zero hn hr) hs) hx h).1
  exact ⟨pair, uniq i j pair⟩


/- Closed component tests. Form is a test quadratic with the full determinant law. -/
def col : M := !![0, 2; 0, -3]
def cross : M := !![0, 1; 1, 0]

theorem legal : col ≠ 0 ∧ (∀ i, col i 0 = 0) ∧ col.det = 0 ∧ RankOne col := by
  refine ⟨fun h => ?_, ?_, ?_, ![2,-3], ![0,1], fun h => ?_, fun h => ?_, ?_⟩
  · have := congrArg (fun X : M => X 0 1) h
    norm_num [col] at this
  · intro i
    fin_cases i <;> rfl
  · norm_num [col, Matrix.det_fin_two]
  · have := congrFun h 0
    norm_num at this
  · have := congrFun h 1
    norm_num at this
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [col, outer]

theorem formLaw (X : M) : Form X = 2 * X.det := by
  rw [Form, Matrix.det_fin_two]
  ring

theorem near : cross.det = -1 ∧ Form cross = -2 ∧ ¬RankOne cross ∧
    (0 : ℚ) * cross.det = 0 := by
  have hd : cross.det = -1 := by norm_num [cross, Matrix.det_fin_two]
  refine ⟨hd, by rw [formLaw, hd]; norm_num, ?_, zero_mul _⟩
  rintro ⟨s,t,_,_,h⟩
  have hz : (outer s t).det = 0 := by
    simp only [Matrix.det_fin_two, outer, Matrix.of_apply]
    ring
  rw [← h, hd] at hz
  norm_num at hz

theorem boundary : (0 : M).det = 0 ∧ Form 0 = 0 ∧ ¬RankOne 0 := by
  refine ⟨by simp, by simp [formLaw], ?_⟩
  rintro ⟨s,t,hs,ht,h⟩
  apply hs
  funext i
  by_contra hi
  apply ht
  funext j
  have hij := congrArg (fun X : M => X i j) h
  change 0 = s i * t j at hij
  exact (mul_eq_zero.mp hij.symm).resolve_left hi

theorem axes : binary 0 0 1 1 0 = 0 ∧ binary 0 0 1 0 1 = 0 ∧
    binary 0 0 1 1 1 ≠ 0 := by norm_num [binary]

theorem transpose : Same ((0,1) : ℕ × ℕ) (1,0) ∧ ¬Same ((0,1) : ℕ × ℕ) (0,2) := by
  simp [Same]

theorem minusOne : (∀ p : ℕ, Even (padicValRat p (-1))) ∧
    ¬∃ x : ℚ, (-1 : ℚ) = x^2 := by
  constructor
  · intro p
    simp [padicValRat, padicValInt]
  · rintro ⟨x,h⟩
    nlinarith [sq_nonneg x]

theorem split21 :
    (∑ i : Fin 2, (![2,1] i : ℕ) * (![1,1] i : ℕ)) = 3 ∧
    Even ((![2,1] 0 : ℕ) * 1) ∧ Odd ((![2,1] 1 : ℕ) * 1) := by
  norm_num [Fin.sum_univ_two]

theorem evenDegree :
    (∑ i : Fin 2, (![2,2] i : ℕ) * (![1,1] i : ℕ)) = 4 ∧
    (∀ i : Fin 2, Even ((![2,2] i : ℕ) * 1)) ∧ ¬Even (1 : ℕ) := by
  refine ⟨by norm_num [Fin.sum_univ_two], ?_, by decide⟩
  intro i
  fin_cases i <;> norm_num

/-- A split algebra tests the final adapter with two different unordered
pairs and arbitrary nonzero rescalings. It is not a quartic field model. -/
def demoPair : Bool → Fin 4 × Fin 4
  | false => (0,1)
  | true => (3,2)

def demoValue : Bool → ℚ × ℚ
  | false => (1,1)
  | true => (1,-1)

theorem finiteModel : FinalSpec demoPair demoValue := by
  intro i j r s ε x hr hs he hx h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  have hn : ε*r ≠ 0 := mul_ne_zero (by rcases he with e|e <;> simp [e]) hr
  cases i <;> cases j
  · exact ⟨Or.inl ⟨rfl,rfl⟩,rfl⟩
  · exfalso
    simp [demoValue] at a b
    have eq : x.1^2 + x.2^2 = 0 := by
      apply mul_left_cancel₀ hn
      linear_combination -a - b
    have hz : x.1^2 = 0 := by nlinarith [sq_nonneg x.2]
    exact hs (by rw [a, hz, mul_zero])
  · exfalso
    simp [demoValue] at a b
    have eq : x.1^2 + x.2^2 = 0 := by
      apply mul_left_cancel₀ hn
      linear_combination -a + b
    have hz : x.1^2 = 0 := by nlinarith [sq_nonneg x.2]
    exact hs (by rw [a, hz, mul_zero])
  · exact ⟨Or.inl ⟨rfl,rfl⟩,rfl⟩

theorem finiteTests :
    (3 : ℚ) • demoValue true = ((-1 : ℚ) • ((-12 : ℚ) • demoValue true)) *
      ((1/2,1/2) : ℚ × ℚ)^2 ∧
    ¬ Same (demoPair false) (demoPair true) ∧
    (1 : ℚ) * (demoValue false).1 = (1 : ℚ) * (demoValue true).1 * 1^2 := by
  norm_num [demoPair, demoValue, Same, Prod.ext_iff]

end R09
