import R27Height77Apply

/-! Least exceptional locus on the bottom-field grid. The scalar test spaces below
are abstract controls only. No arithmetic realization is asserted. -/
noncomputable section
namespace R27Locus81Freeze
open Set TopologicalSpace
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta R27Height77Freeze
open scoped Classical nonZeroDivisors TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] R27Height77Freeze.baseNumber
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8500

abbrev Cut := {k : ℕ // 0 < k}

section Abstract
variable {X P T : Type*} [TopologicalSpace X]

def high (S : Set X) (s : P → X) (e : P → ℝ) (k : Cut) : Set X :=
  {x | ∃ y, s y = x ∧ s y ∉ S ∧ (k.val : ℝ) < e y}

def level (S : Set X) (s : P → X) (e : P → ℝ) (k : Cut) : Set X :=
  closure (high S s e k)

def row (S : Set X) (s : P → X) (e : P → ℝ) : Set X :=
  ⋂ k : Cut, level S s e k

def locus (S : Set X) (s : P → X) (e : T → P → ℝ) : Set X :=
  closure (S ∪ ⋃ t, row S s (e t))

def BoundedOff (s : P → X) (e : P → ℝ) (Z : Set X) : Prop :=
  ∃ C : ℝ, ∀ y, s y ∉ Z → e y ≤ C

/-- Even the additional exception in each row may depend on the row. -/
def Separate (S : Set X) (s : P → X) (e : T → P → ℝ) : Prop :=
  ∀ t, ∃ Z : Set X, IsClosed Z ∧ Z ≠ univ ∧ BoundedOff s (e t) (S ∪ Z)

def Compared (s : P → X) (e : T → P → ℝ) : Prop :=
  ∃ B : Set X, IsClosed B ∧ B ≠ univ ∧ ∃ R : Set T, R.Finite ∧
    ∀ t, ∃ r ∈ R, ∃ c : ℝ, ∀ y, s y ∉ B → e t y ≤ e r y + c

/-- Ambient images of the actual irreducible components of the subspace. -/
def pieces (L : Set X) : Set (Set X) :=
  (fun C : Set L => (Subtype.val '' C : Set X)) '' irreducibleComponents L

def cleanPart (L U : Set X) : Set X := U \ ⋃₀ (pieces L \ {U})

def allPieces (S : Set X) (s : P → X) (e : T → P → ℝ) : Set (Set X) :=
  ⋃ t, pieces (row S s (e t))

def Accumulation (S : Set X) (s : P → X) (e : T → P → ℝ) : Prop :=
  let W := allPieces S s e
  (∀ U ∈ W, IsClosed U ∧ IsIrreducible U ∧ U ≠ univ ∧ 0 < topologicalKrullDim U) ∧
  closure (⋃₀ W) = univ ∧ ∀ V ⊆ W, V.Finite → closure (⋃₀ V) ≠ univ

def RowResults (S : Set X) (s : P → X) (e : P → ℝ) : Prop :=
  let L := row S s e
  Antitone (level S s e) ∧ (∀ k, IsClosed (level S s e k)) ∧
  (∃ k : Cut, (∀ j ≥ k, level S s e j = L) ∧ ∀ y, s y ∉ S ∪ L → e y ≤ (k.val : ℝ)) ∧
  (∀ U ∈ pieces L, 0 < topologicalKrullDim U ∧
    ∀ k, closure (high S s e k ∩ cleanPart L U) = U) ∧
  (L = univ ↔ ∀ k, level S s e k = univ) ∧
  (topologicalKrullDim X ≤ 1 → (¬ BoundedOff s e S ↔ L = univ))

def Geometry (S : Set X) (s : P → X) (e : T → P → ℝ) : Prop :=
  NoetherianSpace X ∧ Function.Injective s ∧
  (∀ t, RowResults S s (e t)) ∧
  (topologicalKrullDim X ≤ 1 → ∀ Z : Set X, IsClosed Z → Z ≠ univ → Z.Finite) ∧
  (topologicalKrullDim X ≤ 1 → Separate S s e → ∀ t, BoundedOff s (e t) S) ∧
  (S ≠ univ → locus S s e = univ →
    (∃ t, row S s (e t) = univ) ∨ Accumulation S s e) ∧
  (S ≠ univ → Compared s e → (∀ t, row S s (e t) ≠ univ) → locus S s e ≠ univ)
end Abstract

section Literal
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  (π : X ⟶ sp K) (D : X.IdealSheafData) (A : X.Modules) (M : CountingModel π)

structure Metrics where
  m : Model π (logCanonicalBundle π D)
  b : StalkCoordinates (logCanonicalBundle π D)
  H : Hermitian π b
  n : Model π A
  c : StalkCoordinates A
  J : Hermitian π c

abbrev point (y : Pt π (baseField K)) : X := supp y.val

def excess (ε : ℝ) (t : Metrics π D A) (y : Pt π (baseField K)) : ℝ :=
  formula t.m t.b t.H y 1 - normalizedLogDiscriminant K - count M D.support y -
    ε * formula t.n t.c t.J y 1

abbrev Z₀ (ε : ℝ) : Set X := locus D.support (point π) (excess π D A M ε)

def Split (ε : ℝ) : Prop :=
  (topologicalKrullDim X ≤ 1 →
    (D.support : Set X) ≠ univ ∧ Separate D.support (point π) (excess π D A M ε)) ∧
  (¬ topologicalKrullDim X ≤ 1 → Z₀ π D A M ε ≠ univ)

def Result (ε : ℝ) : Prop :=
  Geometry D.support (point π) (excess π D A M ε) ∧
  IsClosed (Z₀ π D A M ε) ∧ (D.support : Set X) ⊆ Z₀ π D A M ε ∧
  (∀ Z : Set X, IsClosed Z → (D.support : Set X) ⊆ Z →
    ((∀ t, BoundedOff (point π) (excess π D A M ε t) Z) ↔ Z₀ π D A M ε ⊆ Z)) ∧
  (FormulaTest π D A M ε ↔ Z₀ π D A M ε ≠ univ) ∧
  (FormulaTest π D A M ε ↔ Split π D A M ε)
end Literal

def Target : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    (Y : Scheme.{0}) (p : Y ⟶ sp k) [Smooth p] [IsProper p] [IsIntegral Y]
    (d : Y.IdealSheafData) (_ : HasNormalCrossings d)
    (L : Y.Modules) (_ : IsLine L) (_ : Big p L)
    (N : CountingModel p) (ε : ℝ), Result p d L N ε

def Guard (split : Bool) {k : Type} [Field k] [NumberField k]
    {Y : Scheme.{0}} (p : Y ⟶ sp k) (d : Y.IdealSheafData)
    (L : Y.Modules) (N : CountingModel p) (ε : ℝ) : Prop :=
  if split then Split p d L N ε else Z₀ p d L N ε ≠ univ

def TestGrid (split : Bool) : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    (Y : Scheme.{0}) (p : Y ⟶ sp k) [Smooth p] [IsProper p] [IsIntegral Y]
    (d : Y.IdealSheafData) (_ : HasNormalCrossings d)
    (L : Y.Modules) (_ : IsLine L) (_ : Big p L)
    (N : CountingModel p) (j : ℕ) (_ : 0 < j),
    Guard split p d L N (1 / (j : ℝ)) ∧ Guard split p d L N j

/-- Comparison on the identical input with the two literal formula tests of T77. -/
theorem rival (w : Target) (split : Bool) : TestGrid split ↔ Grid := by
  have aux : ∀ {k : Type} [Field k] [NumberField k] (Y : Scheme.{0})
      (p : Y ⟶ sp k) [Smooth p] [IsProper p] [IsIntegral Y]
      (d : Y.IdealSheafData) (_ : HasNormalCrossings d)
      (L : Y.Modules) (_ : IsLine L) (_ : Big p L)
      (N : CountingModel p) (ε : ℝ), Guard split p d L N ε ↔ FormulaTest p d L N ε := by
    intro k fk nk Y p sm pr intY d hd L hl hb N ε
    have h := (w Y p d hd L hl hb N ε).2.2.2.2
    cases split
    · exact h.1.symm
    · exact h.2.symm
  constructor
  · intro g k fk nk Y p sm pr intY d hd L hl hb N j hj
    exact ((aux Y p d hd L hl hb N _).and (aux Y p d hd L hl hb N _)).mp
      (g Y p d hd L hl hb N j hj)
  · intro g k fk nk Y p sm pr intY d hd L hl hb N j hj
    exact ((aux Y p d hd L hl hb N _).and (aux Y p d hd L hl hb N _)).mpr
      (g Y p d hd L hl hb N j hj)

theorem consumer (w : Target) (split : Bool) (g : TestGrid split) :
    PolynomialValues.Statement :=
  R27Height77Apply.direct (R27Height77.gridIff.mp ((rival w split).mp g))

/-! Private controls in the same definitions as the target. -/
namespace Controls
abbrev C := CofiniteTopology ℕ
abbrev s : ℕ → C := CofiniteTopology.of
def S : Set C := {s 0}

theorem inhabited : IsClosed S ∧ S ≠ univ ∧ s 1 ∉ S ∧ s 0 ∈ S := by
  have h : s 1 ∉ S := fun he => Nat.one_ne_zero (CofiniteTopology.of.injective he)
  exact ⟨isClosed_singleton, fun e => h (e.symm ▸ mem_univ _), h, rfl⟩

def flat (t : ℕ) (_ : ℕ) : ℝ := t

theorem emptyRow (t : ℕ) : row S s (flat t) = ∅ := by
  let k : Cut := ⟨t+1, Nat.succ_pos _⟩
  have h : high S s (flat t) k = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨y, _, _, hy⟩
    exact (not_lt_of_ge (Nat.cast_le.mpr (Nat.le_succ t) : (t : ℝ) ≤ ↑(t+1 : ℕ))) hy
  exact eq_empty_of_subset_empty ((iInter_subset _ k).trans (by
    change closure (high S s (flat t) k) ⊆ ∅
    rw [h, closure_empty]))

theorem satisfier :
    locus S s (fun _ : Unit => flat 1) = S ∧
    BoundedOff s (flat 1) S ∧ (∃ y, s y ∉ S ∧ flat 1 y = 1) := by
  refine ⟨?_, ⟨1, fun y _ => by simp [flat]⟩, 1, inhabited.2.2.1, by simp [flat]⟩
  simp [locus, emptyRow, inhabited.1.closure_eq]

theorem strictCut (k : Cut) :
    s k.val ∉ S ∧ (k.val : ℝ) = (fun n : ℕ => (n : ℝ)) k.val ∧
    s k.val ∉ high S s (fun n => (n : ℝ)) k ∧
    s (k.val + 1) ∈ high S s (fun n => (n : ℝ)) k := by
  refine ⟨fun h => (Nat.ne_of_gt k.property) (CofiniteTopology.of.injective h), rfl, ?_,
    k.val+1, rfl, fun h => Nat.succ_ne_zero _ (CofiniteTopology.of.injective h), ?_⟩
  · rintro ⟨y, hy, _, h⟩
    exact (ne_of_lt h) (congrArg (fun n : ℕ => (n : ℝ)) (CofiniteTopology.of.injective hy).symm)
  · exact Nat.cast_lt.mpr (Nat.lt_succ_self _)

theorem large (k : Cut) : level S s (fun n => (n : ℝ)) k = univ := by
  apply (CofiniteTopology.isClosed_iff.mp isClosed_closure).resolve_right
  intro fin
  let f : ℕ → C := fun n => s (k.val + n + 1)
  have inj : Function.Injective f := by
    intro i j h
    have e : k.val + i + 1 = k.val + j + 1 := CofiniteTopology.of.injective h
    omega
  apply infinite_range_of_injective inj
  apply fin.subset
  rintro _ ⟨n, rfl⟩
  exact subset_closure ⟨k.val+n+1, rfl,
    fun h => Nat.succ_ne_zero _ (CofiniteTopology.of.injective h), Nat.cast_lt.mpr (by omega)⟩

theorem exclusion :
    locus S s (fun (_ : Unit) (n : ℕ) => (n : ℝ)) = univ ∧
    ¬ ∃ Z : Set C, IsClosed Z ∧ Z ≠ univ ∧ S ⊆ Z ∧ BoundedOff s (fun n => (n : ℝ)) Z := by
  constructor
  · apply eq_univ_of_univ_subset
    intro x _
    apply subset_closure
    right
    exact mem_iUnion.mpr ⟨(), mem_iInter.mpr (fun k => (large k).symm ▸ mem_univ x)⟩
  · rintro ⟨Z, hz, hp, _, B, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt B
    let k : Cut := ⟨n+1, Nat.succ_pos _⟩
    apply hp
    apply eq_univ_of_univ_subset
    rw [← large k]
    apply closure_minimal _ hz
    rintro _ ⟨y, rfl, _, h⟩
    by_contra hy
    have hk : (n : ℝ) ≤ k.val := Nat.cast_le.mpr (Nat.le_succ n)
    exact (not_lt_of_ge (hb y hy)) ((hn.trans_le hk).trans h)

theorem diagonal :
    locus S s flat = S ∧ (∀ t, BoundedOff s (flat t) S) ∧
    (∀ k : Cut, s 1 ∈ high S s (flat (k.val + 1)) k) ∧
    (¬ ∃ B : ℝ, ∀ t y, s y ∉ S → flat t y ≤ B) ∧
    (¬ ∃ k : Cut, ∀ t, level S s (flat t) k = row S s (flat t)) := by
  have atOne : ∀ k : Cut, s 1 ∈ high S s (flat (k.val + 1)) k :=
    fun k => ⟨1, rfl, inhabited.2.2.1, Nat.cast_lt.mpr (Nat.lt_succ_self _)⟩
  refine ⟨by simp [locus, emptyRow, inhabited.1.closure_eq],
    fun t => ⟨t, fun _ _ => le_rfl⟩, atOne, ?_, ?_⟩
  · rintro ⟨B, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt B
    exact (not_le_of_gt hn) (h n 1 inhabited.2.2.1)
  · rintro ⟨k, h⟩
    have hh : s 1 ∈ level S s (flat (k.val + 1)) k := subset_closure (atOne k)
    rw [h, emptyRow] at hh
    exact hh

theorem noMetrics :
    locus S s (fun t : Empty => nomatch t : Empty → ℕ → ℝ) = S ∧
    locus univ s (fun t : Empty => nomatch t : Empty → ℕ → ℝ) = univ ∧
    Separate univ s (fun t : Empty => nomatch t : Empty → ℕ → ℝ) := by
  refine ⟨by simp [locus, inhabited.1.closure_eq], by simp [locus], ?_⟩
  exact fun t => nomatch t

/-- Abstract closed exceptions supported on finitely many vertical fibres. -/
def thin (Z : Set (ℕ × ℕ)) : Prop := ∃ F : Set ℕ, F.Finite ∧ ∀ x ∈ Z, x.1 ∈ F
def vertical (t : ℕ) (x : ℕ × ℕ) : ℝ := if x.1 = t then x.2 else 0

theorem fibres :
    (∀ t, ∃ Z : Set (ℕ × ℕ), thin Z ∧ Z ≠ univ ∧ BoundedOff id (vertical t) Z) ∧
    (¬ ∃ Z : Set (ℕ × ℕ), thin Z ∧ ∀ t, BoundedOff id (vertical t) Z) := by
  constructor
  · intro t
    refine ⟨{x | x.1 = t}, ⟨{t}, finite_singleton _, fun _ h => h⟩, ?_, 0, ?_⟩
    · intro h
      have hh : (t+1,0) ∈ ({x : ℕ × ℕ | x.1 = t}) := h.symm ▸ mem_univ _
      exact Nat.succ_ne_self _ hh
    · intro x hx
      have h : x.1 ≠ t := hx
      simp [vertical, h]
  · rintro ⟨Z, ⟨F, hf, hz⟩, h⟩
    obtain ⟨t, ht⟩ := hf.exists_notMem
    obtain ⟨B, hb⟩ := h t
    obtain ⟨j, hj⟩ := exists_nat_gt B
    have hh := hb (t,j) (fun hmem => ht (hz _ hmem))
    exact (not_le_of_gt hj) (by simpa [vertical] using hh)

/-- Residual first height and second height both negative, or both positive. -/
def slope (a d : ℝ) (n : ℕ) : ℝ := a * n - d * (a * n)

theorem signs :
    (∀ j : ℕ, 0 < j → BoundedOff id (slope (-1) (1 / (j : ℝ))) ∅) ∧
    (¬ BoundedOff id (slope (-1) 2) ∅) ∧
    (∀ j : ℕ, 0 < j → BoundedOff id (slope 1 j) ∅) ∧
    (¬ BoundedOff id (slope 1 (1 / 2)) ∅) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hd : (1 : ℝ) / j ≤ 1 := (div_le_self zero_le_one h)
    refine ⟨0, fun n _ => ?_⟩
    unfold slope
    nlinarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n)]
  · rintro ⟨B, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt B
    have h := hb n (notMem_empty _)
    unfold slope at h
    linarith
  · intro j hj
    have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
    refine ⟨0, fun n _ => ?_⟩
    unfold slope
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]
  · rintro ⟨B, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (2*B)
    have h := hb n (notMem_empty _)
    unfold slope at h
    linarith
end Controls
end R27Locus81Freeze
end
