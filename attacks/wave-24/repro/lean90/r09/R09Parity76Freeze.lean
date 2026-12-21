import Mathlib

/-! A labelled geometric row over a base M and an actual factor L.
Only the algebraic comparisons use Ω. All valuations below are on M and L. -/
namespace R09Parity76
noncomputable section

structure Row (M L Ω : Type) [Field M] [Field L] [Field Ω] where
  i : M →+* L
  s : L →+* Ω
  p : L
  pj : Ω
  pk : Ω
  t : L
  tj : Ω
  tk : Ω
  c₀ : M
  c₁ : M
  c₂ : M
  tr : M
  pair : M
  det : M
  T : M
  N : M

namespace Row
variable {M L Ω : Type} [Field M] [Field L] [Field Ω] (r : Row M L Ω)
def b : M →+* Ω := r.s.comp r.i
def yi : L := r.i r.c₀ + r.i r.c₁ * r.t + r.i r.c₂ * r.t ^ 2
def y (x : Ω) : Ω := r.b r.c₀ + r.b r.c₁ * x + r.b r.c₂ * x ^ 2
def U : L := 2 * (r.p * r.yi) - r.i r.T
/-- Derivative at t of X³ - tr X² + pair X - det. -/
def df : L := 3 * r.t ^ 2 - 2 * r.i r.tr * r.t + r.i r.pair
def disc : M :=
  r.tr ^ 2 * r.pair ^ 2 - 4 * r.pair ^ 3 - 4 * r.tr ^ 3 * r.det -
    27 * r.det ^ 2 + 18 * r.tr * r.pair * r.det
def w : L := r.i r.c₁ + r.i r.c₂ * (r.i r.tr - r.t)
def z : L := r.w / r.df

structure Good : Prop where
  sepij : r.s r.t ≠ r.tj
  sepik : r.s r.t ≠ r.tk
  sepjk : r.tj ≠ r.tk
  sum : r.b r.tr = r.s r.t + r.tj + r.tk
  sym : r.b r.pair = r.s r.t * r.tj + r.s r.t * r.tk + r.tj * r.tk
  prod : r.b r.det = r.s r.t * r.tj * r.tk
  norm : r.b r.N = r.s r.p * r.pj * r.pk
  nonzero : r.N ≠ 0
  traceP : r.s r.p + r.pj + r.pk = 0
  traceQ : r.s r.p * r.s r.yi ^ 2 + r.pj * r.y r.tj ^ 2 + r.pk * r.y r.tk ^ 2 = 0
  marked : r.b r.T = r.s r.p * r.s r.yi + r.pj * r.y r.tj + r.pk * r.y r.tk
  distinct : r.y r.tj ≠ r.y r.tk

structure Descent : Prop where
  traceIdentity : r.b r.T * r.s r.U = r.pj * r.pk * (r.y r.tj - r.y r.tk) ^ 2
  quotient : r.s r.w = (r.y r.tj - r.y r.tk) / (r.tj - r.tk)
  swap : r.s r.w = (r.y r.tk - r.y r.tj) / (r.tk - r.tj)
  derivative : r.s r.df = (r.s r.t - r.tj) * (r.s r.t - r.tk)
  discriminant : (r.tj - r.tk) ^ 2 * r.s r.df ^ 2 = r.b r.disc
  regular : r.T ≠ 0 ∧ r.U ≠ 0 ∧ r.p ≠ 0 ∧ r.df ≠ 0 ∧ r.z ≠ 0 ∧ r.N * r.disc ≠ 0
  cleared : r.i r.T * r.U * r.p * r.df ^ 2 = r.i (r.N * r.disc) * r.w ^ 2
  inside : r.i r.T * r.U = r.i (r.N * r.disc) / r.p * r.z ^ 2

structure SignedIndex (d : ℤ) (n idx : ℕ) : Prop where
  level : 0 < n
  index : 0 < idx
  signedNorm : (d : M) * r.N = (n : M) ^ 2 ∨ (d : M) * r.N = -((n : M) ^ 2)
  indexSquare : r.disc = (d : M) * (idx : M) ^ 2
end Row

def Normalized {F : Type} [Field F] (v : F → ℤ) : Prop :=
  (∀ x y, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y) ∧ ∃ u, u ≠ 0 ∧ v u = 1

structure Transport {M L Ω : Type} [Field M] [Field L] [Field Ω] (r : Row M L Ω)
    (v : M → ℤ) (u : L → ℤ) (e : ℕ) (δ : ℤ) : Prop where
  base : Normalized v
  factor : Normalized u
  positive : 0 < e
  restriction : ∀ x, x ≠ 0 → u (r.i x) = (e : ℤ) * v x
  different : (u r.p + δ) % 2 = 0

def Algebra : Prop := ∀ {M L Ω : Type} [Field M] [Field L] [Field Ω]
  (r : Row M L Ω), r.Good → r.Descent

def LocalParity : Prop := ∀ {M L Ω : Type} [Field M] [Field L] [Field Ω]
  (r : Row M L Ω) (d : ℤ) (n idx : ℕ) (v : M → ℤ) (u : L → ℤ) (e : ℕ) (δ : ℤ),
  r.Good → r.SignedIndex d n idx → Transport r v u e δ →
  r.Descent ∧ v (r.N * r.disc) % 2 = 0 ∧
    (u r.U + δ) % 2 = ((e : ℤ) * v r.T) % 2

/-- A presentation of the original labels J by unramified base change.
Each non-base comparison supplies *equal* normalized data, with a common M,T,v.
Only one row over each original label is needed. -/
def Presented (ℓ : ℕ) {J : Type} (a δ : J → ℤ) (e : J → ℕ) : Prop :=
  ∃ (M : Type) (_ : Field M) (T : M) (v : M → ℤ),
    Normalized v ∧ v (ℓ : M) = 1 ∧ T ≠ 0 ∧
    (∃ j, a j = v T ∧ δ j = 0 ∧ e j = 1) ∧
    ∀ j, (a j = v T ∧ δ j = 0 ∧ e j = 1) ∨
      ∃ (L Ω : Type) (_ : Field L) (_ : Field Ω) (r : Row M L Ω)
        (d : ℤ) (n idx : ℕ) (u : L → ℤ) (e' : ℕ) (δ' : ℤ),
        r.T = T ∧ r.Good ∧ r.SignedIndex d n idx ∧ Transport r v u e' δ' ∧
        a j = u r.U ∧ δ j = δ' ∧ e j = e'

def Bit {J : Type} (a δ : J → ℤ) (e : J → ℕ) (b : ℤ) : Prop :=
  (b = 0 ∨ b = 1) ∧ ∀ j, (a j + δ j) % 2 = ((e j : ℤ) * b) % 2

def UniqueParity : Prop := ∀ (ℓ : ℕ) {J : Type} (a δ : J → ℤ) (e : J → ℕ),
  Presented ℓ a δ e → ∃! b, Bit a δ e b

structure Data where
  J : ℕ → Type
  a : (ℓ : ℕ) → J ℓ → ℤ
  δ : (ℓ : ℕ) → J ℓ → ℤ
  e : (ℓ : ℕ) → J ℓ → ℕ

def IntegralOn (S : Finset ℕ) (D : Data) : Prop :=
  ∀ ℓ ∈ S, Nat.Prime ℓ ∧ ∀ j, 0 ≤ D.a ℓ j + D.δ ℓ j

def Halves (D : Data) (m ℓ : ℕ) : Prop :=
  ∀ j, ∃ k : ℕ, D.a ℓ j + D.δ ℓ j + (D.e ℓ j : ℤ) * (m.factorization ℓ : ℤ) = 2 * (k : ℤ)

def Solution (S : Finset ℕ) (D : Data) (m : ℕ) : Prop :=
  0 < m ∧ Squarefree m ∧ (∀ ℓ ∉ S, m.factorization ℓ = 0) ∧
    (∀ ℓ ∈ S, Bit (D.a ℓ) (D.δ ℓ) (D.e ℓ) (m.factorization ℓ) ∧ Halves D m ℓ) ∧
    ((∀ ℓ ∉ S, ∀ j, D.a ℓ j + D.δ ℓ j = 0) → ∀ ℓ, Halves D m ℓ)

def Correction : Prop := ∀ (S : Finset ℕ) (D : Data), IntegralOn S D →
  (∀ ℓ ∈ S, ∃! b, Bit (D.a ℓ) (D.δ ℓ) (D.e ℓ) b) → ∃! m, Solution S D m

def Target : Prop := Algebra ∧ LocalParity ∧ UniqueParity ∧ Correction

def Application : Prop := ∀ (S : Finset ℕ) (D : Data), IntegralOn S D →
  (∀ ℓ ∈ S, Presented ℓ (D.a ℓ) (D.δ ℓ) (D.e ℓ)) → ∃! m, Solution S D m

theorem consumer (h : Target) : Application := by
  intro S D hS hp
  exact h.2.2.2 S D hS (fun ℓ hl => h.2.2.1 ℓ _ _ _ (hp ℓ hl))

namespace Controls
def split : Row ℚ ℚ ℚ :=
  ⟨RingHom.id _, RingHom.id _, 1, 1, -2, 1, 7, 5, 0, 1, 0, 13, 47, 35, -2, -2⟩

theorem traces : split.Good ∧
    (1 : ℚ) + 1 + (-2) = 0 ∧
    (1 : ℚ) * 1 ^ 2 = 1 ∧ (1 : ℚ) * 7 ^ 2 = 49 ∧ (-2 : ℚ) * 5 ^ 2 = -50 ∧
    (1 : ℚ) + 49 + (-50) = 0 ∧
    split.T = -2 ∧ split.T ≠ 0 ∧ split.U = 4 ∧ split.U ≠ 0 ∧
    2 * (split.pj * split.y split.tj) - split.T = 16 ∧
    2 * (split.pk * split.y split.tk) - split.T = -18 ∧
    (16 : ℚ) ≠ 0 ∧ (-18 : ℚ) ≠ 0 := by
  constructor
  · constructor <;> norm_num [split, Row.b, Row.yi, Row.y]
  · norm_num [split, Row.U, Row.yi, Row.y]

theorem swapped :
    split.w = 1 ∧
    (split.y split.tj - split.y split.tk) / (split.tj - split.tk) = split.w ∧
    (split.y split.tk - split.y split.tj) / (split.tk - split.tj) = split.w ∧
    (split.y split.tk - split.y split.tj) / (split.tj - split.tk) ≠ split.w := by
  norm_num [split, Row.w, Row.y, Row.b]

/-- A second split row has signed norm -60², discriminant 84² and odd v₃(T).
The derivative at the third root also has positive 3-adic valuation. -/
def indexed : Row ℚ ℚ ℚ :=
  ⟨RingHom.id _, RingHom.id _, -25, 9, 16, 12, 16, 9, 0, 1, 0, 37, 444, 1728, -12, -3600⟩

theorem indexedGood : indexed.Good ∧ indexed.SignedIndex 1 60 84 ∧
    3 ∣ (84 : ℕ) ∧ indexed.df = -12 ∧ indexed.disc = 7056 ∧ indexed.U = -588 ∧
    indexed.T * indexed.U = indexed.N * indexed.disc / indexed.p * indexed.z ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> norm_num [indexed, Row.b, Row.y, Row.yi]
  · constructor <;> norm_num [indexed, Row.disc]
  · norm_num [indexed, Row.disc, Row.df, Row.U, Row.yi, Row.z, Row.w]

theorem normalizedRat (p : ℕ) [Fact p.Prime] : Normalized (padicValRat p) := by
  exact ⟨fun _ _ hx hy => padicValRat.mul hx hy,
    (p : ℚ), by exact_mod_cast (Fact.out : p.Prime).ne_zero, padicValRat.self (Fact.out : p.Prime).one_lt⟩

theorem value3 : padicValRat 3 split.T = 0 ∧ padicValRat 3 split.U = 0 ∧
    padicValRat 3 (16 : ℚ) = 0 ∧ padicValRat 3 (-18 : ℚ) = 2 ∧
    padicValRat 3 indexed.p = 0 ∧ padicValRat 3 indexed.T = 1 ∧
    padicValRat 3 indexed.U = 1 ∧ padicValRat 3 indexed.df = 1 ∧
    padicValRat 3 indexed.disc = 2 := by
  decide +kernel

theorem legal : indexed.Good ∧ indexed.SignedIndex 1 60 84 ∧
    Transport indexed (padicValRat 3) (padicValRat 3) 1 0 ∧
    (padicValRat 3 indexed.U + 0) % 2 = 1 ∧ padicValRat 3 indexed.T % 2 = 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨_, _, _, _, hp, ht, hu, _, _⟩ := value3
  refine ⟨indexedGood.1, indexedGood.2.1, ?_, ?_⟩
  · exact ⟨normalizedRat 3, normalizedRat 3, by decide,
      fun x _ => by simp [indexed], by rw [hp]; decide⟩
  · rw [ht, hu]; decide

def table (S : Finset ℕ) : Data :=
  ⟨fun _ => Bool, fun ℓ _ => if ℓ ∈ S then 1 else 0, fun _ _ => 0, fun _ _ => 1⟩

theorem unramified :
    Presented 3 ((table {3}).a 3) ((table {3}).δ 3) ((table {3}).e 3) ∧
    IntegralOn {3} (table {3}) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨_, _, _, _, _, ht, hu, _, _⟩ := value3
  constructor
  · refine ⟨ℚ, inferInstance, indexed.T, padicValRat 3, normalizedRat 3,
      padicValRat.self (by decide : 1 < 3), by norm_num [indexed], ⟨false, ht.symm, rfl, rfl⟩, ?_⟩
    intro j
    cases j
    · exact Or.inl ⟨ht.symm, rfl, rfl⟩
    · exact Or.inr ⟨ℚ, ℚ, inferInstance, inferInstance, indexed, 1, 60, 84, padicValRat 3, 1, 0,
        rfl, legal.1, legal.2.1, legal.2.2.1, hu.symm, rfl, rfl⟩
  · simp [IntegralOn, table, show Nat.Prime 3 by decide]

theorem near :
    ¬ Bit (fun j : Bool => if j then 1 else 0) (fun _ => 0) (fun _ => 1) 0 ∧
    ¬ (∃ b, Bit (fun j : Bool => if j then 1 else 0) (fun _ => 0) (fun _ => 1) b) ∧
    Bit (fun j : Bool => if j then 2 else 0) (fun _ => 0) (fun _ => 2) 0 ∧
    Bit (fun j : Bool => if j then 2 else 0) (fun _ => 0) (fun _ => 2) 1 ∧
    (1 : ℤ) % 2 ≠ 0 ∧ (2 * (1 : ℤ)) % 2 = 0 := by
  have bad : ¬ ∃ b, Bit (fun j : Bool => if j then 1 else 0) (fun _ => 0) (fun _ => 1) b := by
    rintro ⟨b, _, h⟩
    have t := h true
    have f := h false
    simp at t f
    omega
  exact ⟨fun h => bad ⟨0, h⟩, bad, ⟨Or.inl rfl, by decide⟩, ⟨Or.inr rfl, by decide⟩,
    by decide, by decide⟩

theorem pin {J : Type} {a δ : J → ℤ} {e : J → ℕ} {b c : ℤ}
    (j : J) (hj : e j = 1) (h : Bit a δ e b) (g : Bit a δ e c) : b = c := by
  have hb := h.2 j
  have hc := g.2 j
  simp [hj] at hb hc
  have h₁ := h.1
  have h₂ := g.1
  omega

theorem empty : IntegralOn ∅ (table ∅) ∧ Solution ∅ (table ∅) 1 := by
  simp [IntegralOn, Solution, table, Halves]


theorem singleton (p : ℕ) (prime : Nat.Prime p) :
    Solution {p} (table {p}) p ∧ ¬ Solution {p} (table {p}) 1 := by
  have exp : p.factorization p = 1 := by simp [prime.factorization]
  have away : ∀ ℓ ∉ ({p} : Finset ℕ), p.factorization ℓ = 0 := by
    intro ℓ h
    have h' : p ≠ ℓ := Ne.symm (by simpa using h)
    simp [prime.factorization, h']
  have hit : Halves (table {p}) p p := by
    intro j
    refine ⟨1, ?_⟩
    rw [exp]
    simp [table]
  constructor
  · refine ⟨prime.pos, prime.squarefree, away, ?_, ?_⟩
    · intro ℓ h
      have : ℓ = p := by simpa using h
      subst ℓ
      refine ⟨⟨Or.inr (by rw [exp]; rfl), ?_⟩, hit⟩
      intro j
      rw [exp]
      simp [table]
    · intro h ℓ
      by_cases hl : ℓ ∈ ({p} : Finset ℕ)
      · have : ℓ = p := by simpa using hl
        subst ℓ
        exact hit
      · intro j
        exact ⟨0, by rw [h ℓ hl j, away ℓ hl]; norm_num⟩
  · intro h
    have he := (h.2.2.2.1 p (by simp)).1.2 false
    dsimp [table] at he
    norm_num at he

theorem endToEnd3 :
    Solution {3} (table {3}) 3 ∧ ¬ Solution {3} (table {3}) 1 :=
  singleton 3 (by decide)

theorem dyadic :
    IntegralOn {2} (table {2}) ∧
    Presented 2 ((table {2}).a 2) ((table {2}).δ 2) ((table {2}).e 2) ∧
    Solution {2} (table {2}) 2 ∧ ¬ Solution {2} (table {2}) 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have prime : Nat.Prime 2 := by decide
  have v : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (by decide : 1 < 2)
  refine ⟨by simp [IntegralOn, table, prime], ?_, singleton 2 prime⟩
  refine ⟨ℚ, inferInstance, 2, padicValRat 2, normalizedRat 2,
    padicValRat.self (by decide : 1 < 2), by norm_num, ⟨true, v.symm, rfl, rfl⟩, ?_⟩
  exact fun _ => Or.inl ⟨v.symm, rfl, rfl⟩

theorem wildBoundary :
    Bit (fun _ : Unit => -2) (fun _ => 5) (fun _ => 3) 1 ∧
    (-2 : ℤ) + 5 + 3 * 1 = 2 * 3 ∧
    ¬ Bit (fun _ : Unit => -2) (fun _ => 5) (fun _ => 3) 0 := by
  refine ⟨⟨Or.inr rfl, fun _ => by norm_num⟩, by decide, ?_⟩
  intro h
  have := h.2 ()
  norm_num at this

end Controls
end
end R09Parity76
