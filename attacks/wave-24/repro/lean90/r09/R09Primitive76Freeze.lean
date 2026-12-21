import Mathlib

set_option autoImplicit false
namespace Primitive76

/-- Trace-dual coordinates in a basis starting with 1. The last three fields
    are the remaining entries of the symmetric integral Gram matrix. -/
structure Row where
  a : ℤ
  b : ℤ
  x : ℤ
  y : ℤ
  z : ℤ

abbrev V := ℤ × ℤ × ℤ

def gram (g : Row) (v : V) : V :=
  (g.a*v.2.1 + g.b*v.2.2,
   g.a*v.1 + g.x*v.2.1 + g.y*v.2.2,
   g.b*v.1 + g.y*v.2.1 + g.z*v.2.2)

def Guard (g : Row) (l : ℕ) : Prop := ¬ ((l : ℤ) ∣ g.a ∧ (l : ℤ) ∣ g.b)
def Primitive (g : Row) : Prop := ∀ l : ℕ, l.Prime → Guard g l
def Cyclic (g : Row) : Prop := ∃ h : V, ∀ v : V, ∃ k : ℤ, ∃ u : V, v = k • h + gram g u

/-- Reduction of the local trace-dual lattice, trivialized modulo the square
    of the ramified uniformizer. CharP is the input l O ⊆ (π²).
    The image condition expresses containment in the n-th power, not its size. -/
def Reduction (g : Row) (l n : ℕ) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : CharP R l) (π : R) (ρ : V →ₗ[ℤ] R),
    π ≠ 0 ∧ π^2 = 0 ∧ Function.Surjective ρ ∧ ∀ v, π^n ∣ ρ (gram g v)

/-- The integer n is the exponent of (p) times the different. -/
def SquareAt (g : Row) (l : ℕ) (n : ℤ) : Prop :=
  ∃ j : ℕ, n = 2 * (j : ℤ) ∧ Reduction g l (2*j)

/-- Normalized additive order on nonzero elements. No value is used for zero. -/
structure OrderFn (F : Type) [Field F] where
  v : F → ℤ
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y
  neg : ∀ x, v (-x) = v x
  lower : ∀ {x y}, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (v x) (v y) ≤ v (x+y)
  exactMin : ∀ {x y}, x+y ≠ 0 → x ≠ 0 → y ≠ 0 → v x < v y → v (x+y) = v x

def UnitAt {F : Type} [Field F] (o : OrderFn F) (x : F) : Prop := x ≠ 0 ∧ o.v x = 0

/-- A comparison table of triples (ramification index, different exponent,
    normalized order of θ). Membership is the unramified transport input. -/
abbrev Table := ℤ → ℤ → ℤ → Prop

def LawA (K : Table) (b : ℤ) : Prop :=
  (b = 0 ∨ b = 1) ∧ ∀ e d v, K e d v → (v + d - e*b) % 2 = 0

def Integral (K : Table) : Prop := ∀ e d v, K e d v → 0 ≤ v + d

def SplitPoint {F : Type} [Field F] (o : OrderFn F) (g : Row) (l : ℕ)
    (p : Fin 3 → F) : Prop :=
  p 0 + p 1 + p 2 = 0 ∧ (∀ i, p i ≠ 0 ∧ 0 ≤ o.v (p i)) ∧
    (Guard g l → ∃ i, o.v (p i) = 0)

/-- Split after unramified extension. Only integrality and unit detection
    from the square ideal and trace lattice are needed in this branch. -/
def Good (g h : Row) (l : ℕ) (K : Table) : Prop :=
  ∃ (F : Type) (_ : Field F) (o : OrderFn F) (p q A : Fin 3 → F) (T : F),
    UnitAt o 2 ∧ SplitPoint o g l p ∧ SplitPoint o h l q ∧
    (∀ i, A i ^ 2 = p i * q i) ∧ T = A 0 + A 1 + A 2 ∧
    T ≠ 0 ∧ K 1 0 (o.v T) ∧ ∀ i, 2*A i-T ≠ 0 ∧ K 1 0 (o.v (2*A i-T))

/-- T is the image of the distinguished trace. Its order in this field
    is three times its order in the unramified base. -/
def Total (g h : Row) (l : ℕ) (K : Table) : Prop :=
  ∃ (F : Type) (_ : Field F) (o : OrderFn F) (p q A T : F) (d t : ℤ),
    UnitAt o 2 ∧ 0 < d ∧ p ≠ 0 ∧ q ≠ 0 ∧
    SquareAt g l (o.v p + d) ∧ SquareAt h l (o.v q + d) ∧ A^2 = p*q ∧
    T ≠ 0 ∧ o.v T = 3*t ∧ K 1 0 t ∧ 2*A-T ≠ 0 ∧ K 3 d (o.v (2*A-T))

/-- In M[π], π² = D. The norm of 2πp is 4u²-Da².
    Its M-order equals the ramified order of πp, since f = 1.
    Likewise for q and the compatible root. All denominators are cleared. -/
def Mixed (g h : Row) (l : ℕ) (K : Table) : Prop :=
  ∃ (F : Type) (_ : Field F) (o : OrderFn F) (D a b c u v w z : F) (s t : ℕ),
    UnitAt o 2 ∧ D ≠ 0 ∧ o.v D = 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧
    o.v a = 2*(s : ℤ) ∧ o.v b = 2*(t : ℤ) ∧
    (2*u)^2-D*a^2 ≠ 0 ∧ (2*v)^2-D*b^2 ≠ 0 ∧ w^2-D*z^2 ≠ 0 ∧
    SquareAt g l (o.v ((2*u)^2-D*a^2)) ∧ SquareAt h l (o.v ((2*v)^2-D*b^2)) ∧
    2*o.v (w^2-D*z^2) = o.v ((2*u)^2-D*a^2) + o.v ((2*v)^2-D*b^2) ∧
    c^2 = a*b ∧ 4*w*z = -(u*b+v*a) ∧
    c+2*z ≠ 0 ∧ c-2*z ≠ 0 ∧ K 1 0 (o.v (c+2*z)) ∧ K 1 0 (o.v (c-2*z))

def CasesAt (g h : Row) (l : ℕ) (K : Table) : Prop :=
  Good g h l K ∨ Total g h l K ∨ Mixed g h l K

/-- Local primitivity of both points at just the selected prime suffices. -/
def Target : Prop :=
  ∀ (g h : Row) (l : ℕ), l.Prime → l ≠ 2 → Guard g l → Guard h l →
    ∀ (K : Table) (b : ℤ), CasesAt g h l K → Integral K → LawA K b → b = 0

def Family (g h : Row) (K : ℕ → Table) (b : ℕ → ℤ) : Prop :=
  Primitive g ∧ Primitive h ∧ ∀ l : ℕ, l.Prime →
    (l ≠ 2 → CasesAt g h l (K l)) ∧ Integral (K l) ∧ LawA (K l) (b l)

/-- One common prime support and one multiplier for this pair. -/
def Output (b : ℕ → ℤ) : Prop :=
  (∀ l : ℕ, l.Prime → l ≠ 2 → b l = 0) ∧
  ∃ (S : Finset ℕ) (m : ℕ), (∀ l, l ∈ S ↔ l.Prime ∧ b l = 1) ∧
    m = ∏ l ∈ S, l ∧ Squarefree m ∧ (m = 1 ∨ m = 2)

theorem consumer (vanish : Target) (g h : Row) (K : ℕ → Table) (b : ℕ → ℤ)
    (H : Family g h K b) : Output b := by
  have oddZero : ∀ l : ℕ, l.Prime → l ≠ 2 → b l = 0 := by
    intro l hl hn
    obtain ⟨cases, intg, law⟩ := H.2.2 l hl
    exact vanish g h l hl hn (H.1 l hl) (H.2.1 l hl) (K l) (b l) (cases hn) intg law
  refine ⟨oddZero, ?_⟩
  by_cases h2 : b 2 = 1
  · refine ⟨{2}, 2, ?_, by simp, Nat.squarefree_two, Or.inr rfl⟩
    intro l
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Nat.prime_two, h2⟩
    · rintro ⟨hl, hb⟩
      by_contra hn
      have := oddZero l hl hn
      omega
  · refine ⟨∅, 1, ?_, by simp, squarefree_one, Or.inl rfl⟩
    intro l
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨hl, hb⟩
    by_cases he : l = 2
    · exact h2 (he ▸ hb)
    · have := oddZero l hl he
      omega

/- Closed controls. The examples below are local or abstract interface models,
   not assertions of realization by a common cubic or quartic field. -/
def legalRow : Row := ⟨2,3,1,0,0⟩
def badRow : Row := ⟨6,9,1,0,0⟩

theorem legalRowProof : Primitive legalRow ∧ ¬ IsUnit legalRow.a ∧ ¬ IsUnit legalRow.b := by
  refine ⟨?_, by norm_num [legalRow, Int.isUnit_iff], by norm_num [legalRow, Int.isUnit_iff]⟩
  intro l hl h
  have d : (l : ℤ) ∣ (1 : ℤ) := by simpa [legalRow] using dvd_sub h.2 h.1
  exact hl.not_dvd_one (Int.ofNat_dvd.mp d)

/-- Exact rank one after reduction: the image is precisely the middle axis. -/
def modThree (v : V) : ZMod 3 × ZMod 3 × ZMod 3 := (v.1,v.2.1,v.2.2)

theorem excludedRow : badRow.a ≠ legalRow.a ∧ ¬ Guard badRow 3 ∧ ¬ Primitive badRow ∧
    (∀ v, modThree (gram badRow v) = (0, (v.2.1 : ZMod 3), 0)) ∧
    modThree (gram badRow (0,1,0)) ≠ 0 ∧ modThree (gram legalRow (0,1,0)) ≠ 0 ∧
    (modThree (gram legalRow (0,1,0))).1 ≠ 0 := by
  have no : ¬ Guard badRow 3 := by unfold Guard; decide
  refine ⟨by decide, no, fun H => no (H 3 Nat.prime_three), ?_, by decide, by decide, by decide⟩
  intro v
  have h6 : (6 : ZMod 3) = 0 := by decide
  have h9 : (9 : ZMod 3) = 0 := by decide
  simp [modThree, gram, badRow, h6, h9]

def ratOrder (l : ℕ) (hl : l.Prime) : OrderFn ℚ :=
  letI : Fact l.Prime := ⟨hl⟩
  { v := padicValRat l
    mul := fun h k => padicValRat.mul h k
    neg := padicValRat.neg
    lower := fun _ _ h => padicValRat.min_le_padicValRat_add h
    exactMin := fun h i j k => padicValRat.add_eq_of_lt h i j k }

def sampleTable (l : ℕ) : Table := fun e d v =>
  e = 1 ∧ d = 0 ∧ (if l = 2 then v = 1 else v = 0 ∨ v = 2 * padicValRat l 3)
def sampleBit (l : ℕ) : ℤ := if l = 2 then 1 else 0
def otherRow : Row := ⟨3,2,1,2,3⟩

theorem otherPrimitive : Primitive otherRow := by
  intro l hl h
  have d : (l : ℤ) ∣ (1 : ℤ) := by simpa [otherRow] using dvd_sub h.1 h.2
  exact hl.not_dvd_one (Int.ofNat_dvd.mp d)

theorem sampleGood (l : ℕ) (hl : l.Prime) (hn : l ≠ 2) :
    Good legalRow otherRow l (sampleTable l) := by
  let _ : Fact l.Prime := ⟨hl⟩
  have two : padicValRat l 2 = 0 := by
    have h : ¬ l ∣ 2 := fun d => hn ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp d)
    simpa using (show padicValRat l (↑(2 : ℕ)) = 0 by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h, Int.natCast_zero])
  have nn (n : ℕ) : 0 ≤ padicValRat l n := by rw [padicValRat.of_nat]; positivity
  have n49 : 0 ≤ padicValRat l 49 := by simpa using nn 49
  have n50 : 0 ≤ padicValRat l 50 := by simpa using nn 50
  have m18 : padicValRat l 18 = 2 * padicValRat l 3 := by
    rw [show (18 : ℚ) = 2*(3*3) by norm_num, padicValRat.mul (by norm_num) (by norm_num),
      padicValRat.mul (by norm_num) (by norm_num), two]
    ring
  have m4 : padicValRat l 4 = 0 := by
    rw [show (4 : ℚ) = 2*2 by norm_num, padicValRat.mul (by norm_num) (by norm_num), two, zero_add]
  have m16 : padicValRat l 16 = 0 := by
    rw [show (16 : ℚ) = 4*4 by norm_num, padicValRat.mul (by norm_num) (by norm_num), m4, zero_add]
  refine ⟨ℚ, inferInstance, ratOrder l hl, ![1,1,-2], ![1,49,-50], ![1,7,10], 18,
    ⟨by norm_num, two⟩, ?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨by norm_num, ?_, fun _ => ⟨0, padicValRat.one⟩⟩
    intro i
    fin_cases i <;> norm_num [ratOrder, padicValRat.neg, padicValRat.one, two]
  · refine ⟨by norm_num, ?_, fun _ => ⟨0, padicValRat.one⟩⟩
    intro i
    fin_cases i <;> norm_num [ratOrder, padicValRat.neg, padicValRat.one] <;> assumption
  · intro i
    fin_cases i <;> norm_num
  · exact ⟨rfl, rfl, by simp only [hn, ↓reduceIte]; exact Or.inr m18⟩
  · intro i
    fin_cases i <;> norm_num [sampleTable, hn, ratOrder, padicValRat.neg, m16, m4, two]

/-- Full satisfier of the frozen interface, including a surviving dyadic bit. -/
theorem legal : Family legalRow otherRow sampleTable sampleBit := by
  refine ⟨legalRowProof.1, otherPrimitive, ?_⟩
  intro l hl
  have hn : 0 ≤ padicValRat l 3 := by
    simpa using (show 0 ≤ padicValRat l (↑(3 : ℕ)) by rw [padicValRat.of_nat]; positivity)
  refine ⟨fun hn => Or.inl (sampleGood l hl hn), ?_, ?_⟩
  · rintro e d v ⟨rfl, rfl, hv⟩
    split at hv <;> omega
  · constructor
    · unfold sampleBit
      split <;> simp
    · rintro e d v ⟨rfl, rfl, hv⟩
      unfold sampleBit
      split at hv <;> split <;> omega

theorem dyadic : LawA (sampleTable 2) 1 ∧ ¬ LawA (sampleTable 2) 0 ∧
    (∀ l, l ∈ ({2} : Finset ℕ) ↔ l.Prime ∧ sampleBit l = 1) ∧
    (∏ l ∈ ({2} : Finset ℕ), l) = 2 := by
  refine ⟨(legal.2.2 2 Nat.prime_two).2.2, ?_, ?_, by simp⟩
  · intro h
    have := h.2 1 0 1 (by simp [sampleTable])
    omega
  · intro l
    simp only [Finset.mem_singleton, sampleBit]
    split <;> simp_all [Nat.prime_two]

/-- Scaling p by l² and θ by l shifts every order by e. -/
def shifted (K : Table) : Table := fun e d v => K e d (v-e)

theorem scaleBit (K : Table) (b : ℤ) (H : LawA K b) : LawA (shifted K) (1-b) := by
  obtain ⟨hb, h⟩ := H
  constructor
  · omega
  intro e d v hv
  have hi := h e d (v-e) hv
  rcases hb with rfl | rfl <;> simp only [mul_zero, mul_one, sub_zero, sub_self] at * <;> omega

def scaledRow : Row := ⟨18,27,9,0,0⟩
theorem near : (∀ x, gram scaledRow x = (9 : ℤ) • gram legalRow x) ∧
    ¬ Guard scaledRow 3 ∧ Guard otherRow 3 ∧
    Good scaledRow otherRow 3 (shifted (sampleTable 3)) ∧
    Integral (shifted (sampleTable 3)) ∧ LawA (shifted (sampleTable 3)) 1 ∧
    ¬ LawA (shifted (sampleTable 3)) 0 := by
  have ng : ¬ Guard scaledRow 3 := by unfold Guard; decide +kernel
  refine ⟨?_, ng, otherPrimitive 3 Nat.prime_three, ?_, ?_, ?_, ?_⟩
  · intro x
    ext <;> simp [gram, scaledRow, legalRow] <;> ring
  · refine ⟨ℚ, inferInstance, ratOrder 3 Nat.prime_three, ![9,9,-18], ![1,49,-50],
      ![3,21,30], 54, ?_, ?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
    · exact ⟨by norm_num, by decide +kernel⟩
    · refine ⟨by norm_num, ?_, fun h => (ng h).elim⟩
      intro i
      fin_cases i <;> decide +kernel
    · refine ⟨by norm_num, ?_, fun _ => ⟨0, by decide +kernel⟩⟩
      intro i
      fin_cases i <;> decide +kernel
    · intro i
      fin_cases i <;> norm_num
    · unfold shifted sampleTable
      decide +kernel
    · intro i
      fin_cases i <;> unfold shifted sampleTable <;> decide +kernel
  · rintro e d v ⟨rfl,rfl,hv⟩
    have h : padicValRat 3 3 = 1 := by decide +kernel
    simp only [show (3 : ℕ) ≠ 2 by decide +kernel, ↓reduceIte, h] at hv
    omega
  · exact scaleBit (sampleTable 3) 0 (legal.2.2 3 Nat.prime_three).2.2
  · intro h
    have := h.2 1 0 1 (by simp [shifted, sampleTable])
    omega

/-- Isolated coefficient controls at 3. Both coefficients of the squared
    ramified root are checked, including the constant coefficient. -/
def CoeffTest (D a b c u v w z : ℚ) (s t i j : ℤ) : Prop :=
  padicValRat 3 D = 1 ∧ padicValRat 3 a = 2*s ∧ padicValRat 3 b = 2*t ∧
  padicValRat 3 u = 0 ∧ padicValRat 3 v = 0 ∧ padicValRat 3 w = 0 ∧
  a*b*c*u*v*w*(c+2*z)*(c-2*z) ≠ 0 ∧
  c^2 = a*b ∧ 4*w*z = -(u*b+v*a) ∧ 4*w^2+4*z^2*D = 4*u*v+a*b*D ∧
  padicValRat 3 (c+2*z) = i ∧ padicValRat 3 (c-2*z) = j

set_option maxRecDepth 4096 in
theorem equalBoundary : CoeffTest (12/5) 1 1 1 7 31 1 (-19/2) 0 0 2 0 ∧
    (1 + 2*(-19/2) : ℚ) = -18 ∧ (1 - 2*(-19/2) : ℚ) = 20 ∧ (2 : ℤ) ≠ 0 := by
  unfold CoeffTest
  decide +kernel

theorem lessBoundary : CoeffTest 12 1 9 3 1 1 5 (-1/2) 0 1 0 0 ∧ (0 : ℤ) < 1 := by
  unfold CoeffTest
  decide +kernel

theorem greaterBoundary : CoeffTest 12 9 1 3 1 1 5 (-1/2) 1 0 0 0 ∧ (1 : ℤ) > 0 := by
  unfold CoeffTest
  decide +kernel

/-- Isolated normalized-order calculation at d = 3. The rational values
    model the comparison only, not a totally ramified number field. -/
theorem totalBoundary :
    padicValRat 3 (1/27) = -3 ∧ padicValRat 3 (2*(1/27)-1) = -3 ∧
    LawA (fun e d v => e = 3 ∧ d = 3 ∧ v = -3) 0 ∧
    ¬ LawA (fun e d v => e = 3 ∧ d = 3 ∧ v = -3) 1 ∧
    LawA (fun e d v => e = 2 ∧ d = 3 ∧ v = -3) 1 := by
  refine ⟨by decide +kernel, by decide +kernel, ⟨Or.inl rfl, ?_⟩, ?_, ⟨Or.inr rfl, ?_⟩⟩
  · rintro _ _ _ ⟨rfl,rfl,rfl⟩
    decide +kernel
  · intro h
    have := h.2 3 3 (-3) ⟨rfl,rfl,rfl⟩
    omega
  · rintro _ _ _ ⟨rfl,rfl,rfl⟩
    decide +kernel

theorem boundary : sampleBit 2 = 1 ∧ sampleBit 3 = 0 ∧
    ¬ (∀ (g h : Row) (l : ℕ), l.Prime → l ≠ 2 → Guard h l →
      ∀ (K : Table) (b : ℤ), CasesAt g h l K → Integral K → LawA K b → b = 0) := by
  refine ⟨rfl, rfl, ?_⟩
  intro H
  obtain ⟨_, _, hp, hg, hi, ha, _⟩ := near
  have := H scaledRow otherRow 3 Nat.prime_three (by decide +kernel) hp _ 1 (Or.inl hg) hi ha
  omega


/-- Dual numbers give a concrete residue quotient of length two. -/
abbrev Dual3 := TrivSqZeroExt (ZMod 3) (ZMod 3)

theorem charDual : CharP Dual3 3 := by
  constructor
  intro n
  have eq : (n : Dual3) = TrivSqZeroExt.inl (n : ZMod 3) :=
    (map_natCast (TrivSqZeroExt.inlHom (ZMod 3) (ZMod 3)) n).symm
  rw [eq]
  constructor
  · intro h
    exact (CharP.cast_eq_zero_iff (ZMod 3) 3 n).mp (congrArg TrivSqZeroExt.fst h)
  · intro h
    rw [(CharP.cast_eq_zero_iff (ZMod 3) 3 n).mpr h]
    rfl

def projection3 : V →+ Dual3 where
  toFun x := ((x.1 : ZMod 3), (x.2.2 : ZMod 3))
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp <;> rfl

theorem reductionControl (g : Row) (n : ℕ) (h : n = 0 ∨ g = badRow) :
    Reduction g 3 n := by
  refine ⟨Dual3, inferInstance, charDual, TrivSqZeroExt.inr (1 : ZMod 3),
    projection3.toIntLinearMap, ?_, ?_, ?_, ?_⟩
  · intro eq
    exact one_ne_zero (congrArg TrivSqZeroExt.snd eq)
  · rw [pow_two, TrivSqZeroExt.inr_mul_inr]
  · intro x
    refine ⟨(x.fst.val, 0, x.snd.val), ?_⟩
    change ((↑(↑x.fst.val : ℤ) : ZMod 3), (↑(↑x.snd.val : ℤ) : ZMod 3)) = x
    apply TrivSqZeroExt.ext <;> simp
  · intro v
    rcases h with rfl | rfl
    · simp
    · have eq := excludedRow.2.2.2.1 v
      have hz : projection3.toIntLinearMap (gram badRow v) = 0 := by
        apply TrivSqZeroExt.ext
        · have t := congrArg Prod.fst eq
          exact t
        · exact congrArg (fun x => x.2.2) eq
      rw [hz]
      exact dvd_zero _

theorem excludedSquare : SquareAt badRow 3 2 :=
  ⟨1, rfl, reductionControl _ _ (Or.inr rfl)⟩

theorem unitSquare (g : Row) : SquareAt g 3 0 :=
  ⟨0, rfl, reductionControl _ _ (Or.inl rfl)⟩

/-- These are full models of the local adapters, not global fields. -/
theorem totalModel : Total legalRow otherRow 3
    (fun e d v => (e = 1 ∧ d = 0 ∧ v = 0) ∨ (e = 3 ∧ d = 3 ∧ v = -3)) := by
  refine ⟨ℚ, inferInstance, ratOrder 3 Nat.prime_three, 1/27, 1/27, 1/27, 1, 3, 0,
    ⟨by norm_num, by decide +kernel⟩, by decide, by norm_num, by norm_num, ?_, ?_,
    by norm_num, by norm_num, by decide +kernel, Or.inl ⟨rfl,rfl,rfl⟩,
    by norm_num, Or.inr ⟨rfl,rfl,totalBoundary.2.1⟩⟩
  all_goals
    rw [show (ratOrder 3 Nat.prime_three).v (1/27) + 3 = 0 by decide +kernel]
    exact unitSquare _

set_option maxRecDepth 4096 in
theorem mixedModel : Mixed legalRow otherRow 3 (sampleTable 3) := by
  refine ⟨ℚ, inferInstance, ratOrder 3 Nat.prime_three, 12/5, 1, 1, 1, 7, 31, 1, -19/2, 0, 0,
    ⟨by norm_num, by decide +kernel⟩, by norm_num, by decide +kernel,
    by norm_num, by norm_num, by decide +kernel, by decide +kernel,
    by norm_num, by norm_num, by norm_num, ?_, ?_, by decide +kernel, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [show (ratOrder 3 Nat.prime_three).v ((2*7)^2-12/5*1^2) = 0 by decide +kernel]
    exact unitSquare _
  · rw [show (ratOrder 3 Nat.prime_three).v ((2*31)^2-12/5*1^2) = 0 by decide +kernel]
    exact unitSquare _
  all_goals unfold sampleTable; decide +kernel

end Primitive76
