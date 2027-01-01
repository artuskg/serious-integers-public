import Mathlib
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.LiftDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Geometry
import OAI.LinearAlgebra.SpectralBooks.PowerSpan
import OAI.Hierarchy.OrthogonalCutLoad
import OAI.Hierarchy.CircuitSlotBorder
import OAI.Hierarchy.GridCircuitTransfer

namespace Frozen

open OAI OAI.Hierarchy OAI.Computability.VPVNP OAI.LinearAlgebra.SpectralBooks
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open scoped Classical

universe u

def RationalFlats : Prop :=
  ∀ N : ℕ, HasFlat (EuclideanSpace ℝ (Fin N)) ℚ

def Statement : Prop :=
  RationalFlats → ∀ (F : Type) [Field F] [CharZero F] (G : IncidenceGraph) [Nonempty G.E]
    (C : Finset (Finset G.V)) (b k : ℕ),
    (∀ U ∈ C, b ≤ (G.boundaryEdges U).card) → (k : ℝ) + 1 < Real.sqrt b →
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℕ,
      (equalityWireRaw G.E F n).coeff ∈ affineZariskiClosure
        (ABPFirstCut.rankSumsOn (fun U : C => ABPFirstCut.legsOfCut G.portOwner U.val) t) →
      n ^ k < t

def Consumer : Prop :=
  RationalFlats → ∀ (K : Type) [Field K] [CharZero K],
    FixedGridCircuitHardness K ∧
    IsVNP (contractionFamily K SquareGrid.graph) ∧
    ¬ IsVP (contractionFamily K SquareGrid.graph) ∧
    ¬ GraphFamily.PolynomialBorderCircuit SquareGrid.graph K

open OAI.Hierarchy.ABPFirstCut

-- The two closed propositions have no universe parameters. The adapter below
-- takes the cut bound at ℚ to the full field universe of the grid consumer.
-- Specializing scalar labels of a fixed matrix factorization preserves its rank cap.
theorem factorLabels (F : Type u) [Field F] [CharZero F]
    {I : Type} [Fintype I] [DecidableEq I] (n t : ℕ) (U : Finset I)
    (T : (I → Fin n) → F) (ht : (flatten (τ := fun _ => Fin n) U T).rank ≤ t) :
    ∃ P : (I → Fin n) → MvPolynomial F ℚ,
      (∀ a : F → ℚ, (flatten (τ := fun _ => Fin n) U
        (fun x => MvPolynomial.eval a (P x))).rank ≤ t) ∧
      ∀ x, MvPolynomial.aeval (id : F → F) (P x) = T x := by
  let M := flatten (τ := fun _ => Fin n) U T
  let W := Submodule.span F (Set.range M.col)
  let B := Module.finBasisOfFinrankEq F W M.rank_eq_finrank_span_cols.symm
  let col (y : Outside (fun _ => Fin n) U) : W := ⟨M.col y, Submodule.subset_span ⟨y, rfl⟩⟩
  let L (x : Inside (fun _ => Fin n) U) (k : Fin M.rank) := (B k).val x
  let R (y : Outside (fun _ => Fin n) U) (k : Fin M.rank) := B.repr (col y) k
  let P (x : I → Fin n) : MvPolynomial F ℚ :=
    ∑ k, MvPolynomial.X (L (restrictIn U x) k) * MvPolynomial.X (R (restrictOut U x) k)
  refine ⟨P, ?_, ?_⟩
  · intro a
    let A : Matrix (Inside (fun _ => Fin n) U) (Fin M.rank) ℚ := fun x k => a (L x k)
    let D : Matrix (Fin M.rank) (Outside (fun _ => Fin n) U) ℚ := fun k y => a (R y k)
    have eq : flatten (τ := fun _ => Fin n) U (fun x => MvPolynomial.eval a (P x)) = A * D := by
      ext x y
      rw [Matrix.mul_apply]
      simp [flatten, P, A, D]
    rw [eq]
    exact (Matrix.rank_mul_le_left A D).trans
      (A.rank_le_card_width.trans ((Fintype.card_fin _).le.trans ht))
  · intro x
    have joinEq : ABPFirstCut.join U (restrictIn U x) (restrictOut U x) = x := by
      funext i
      simp [ABPFirstCut.join, restrictIn, restrictOut]
    have columns := congrArg (fun v : W => v.val (restrictIn U x))
      (B.sum_repr (col (restrictOut U x)))
    simp only [P, map_sum, map_mul, MvPolynomial.aeval_X, id_eq]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at columns
    calc
      _ = ∑ k, R (restrictOut U x) k * L (restrictIn U x) k :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = M (restrictIn U x) (restrictOut U x) := columns
      _ = T x := congrArg T joinEq

theorem extendEquation (F : Type u) [Field F] [CharZero F]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (n t : ℕ) (cuts : J → Finset I)
    (q : MvPolynomial (I → Fin n) ℚ)
    (hq : ∀ Y ∈ rankSumsOn (τ := fun _ => Fin n) cuts t, MvPolynomial.eval Y q = 0) :
    ∀ Y ∈ rankSumsOn (τ := fun _ => Fin n) cuts t,
      MvPolynomial.eval Y (MvPolynomial.map (algebraMap ℚ F) q) = 0 := by
  rintro Y ⟨T, hT, ht⟩
  choose P small orig using fun j => factorLabels F n t (cuts j) (T j) (ht j)
  let Q (x : I → Fin n) := ∑ j, P j x
  have hv : MvPolynomial.bind₁ Q q = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_zero]
    change MvPolynomial.aeval a (MvPolynomial.bind₁ Q q) = (0 : ℚ)
    rw [MvPolynomial.aeval_bind₁]
    apply hq
    exact ⟨fun j x => MvPolynomial.eval a (P j x), fun x => map_sum (MvPolynomial.eval a) _ _,
      fun j => small j a⟩
  have same : (fun x => MvPolynomial.aeval (id : F → F) (Q x)) = Y := by
    funext x
    simp only [Q, map_sum, orig, hT]
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, ← same, ← MvPolynomial.aeval_bind₁,
    hv, map_zero]

theorem cutForField (h : Statement) (supply : RationalFlats) (F : Type u) [Field F]
    [CharZero F] (G : IncidenceGraph) [Nonempty G.E] (C : Finset (Finset G.V)) (b k : ℕ)
    (crosses : ∀ U ∈ C, b ≤ (G.boundaryEdges U).card) (slope : (k : ℝ) + 1 < Real.sqrt b) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℕ,
      (equalityWireRaw G.E F n).coeff ∈ affineZariskiClosure
        (rankSumsOn (fun U : C => legsOfCut G.portOwner U.val) t) →
      n ^ k < t := by
  obtain ⟨N, bound⟩ := h supply ℚ G C b k crosses slope
  refine ⟨N, fun n hn t border => bound n hn t ?_⟩
  intro q hq
  apply (algebraMap ℚ F).injective
  rw [map_zero, MvPolynomial.map_eval]
  have wire : algebraMap ℚ F ∘ (equalityWireRaw G.E ℚ n).coeff =
      (equalityWireRaw G.E F n).coeff := by
    funext x
    simp [Function.comp_def, equalityWireRaw, apply_ite]
    refine Finset.prod_congr rfl fun e _ => ?_
    split <;> simp_all only
  rw [wire]
  exact border _ (extendEquation F n t (fun U : C => legsOfCut G.portOwner U.val) q hq)

-- Specialize the grid reduction to characteristic zero.
theorem gridHard (h : Statement) (supply : RationalFlats) (F : Type u)
    [Field F] [CharZero F] : FixedGridCircuitHardness F := by
  intro k
  let b := (k + 3) ^ 2
  let m := 3 * b
  let G := SquareGrid.graph m
  let d := Fintype.card G.V
  have bpos : 0 < b := by dsimp [b]; positivity
  have side : 2 ≤ m := by dsimp [m]; omega
  have : Nonempty G.E :=
    ⟨Sum.inl ((⟨0, by omega⟩ : Fin m), (⟨0, by omega⟩ : Fin (m - 1)))⟩
  have dsize : d = m ^ 2 := SquareGrid.card_vertices m
  have hd : 2 ≤ d := by rw [dsize, pow_two]; nlinarith
  have wide (U : Finset G.V) (hU : U ∈ CircuitSlot.balancedFamily G.V) :
      b ≤ (G.boundaryEdges U).card := by
    obtain ⟨lo, hi⟩ := (CircuitSlot.mem_balancedFamily U).mp hU
    have hc := Finset.card_add_card_compl U
    change U.card + Uᶜ.card = d at hc
    change d < 3 * U.card at lo
    change 3 * U.card ≤ 2 * d at hi
    have cut := SquareGrid.balanced_cut U (by omega) (by omega)
    change 3 * b ≤ 3 * (G.boundaryEdges U).card at cut
    omega
  have slope : ((k + 1 : ℕ) : ℝ) + 1 < Real.sqrt b := by
    dsimp [b]
    push_cast
    rw [Real.sqrt_sq (by positivity)]
    linarith
  obtain ⟨N, hard⟩ := cutForField h supply (AlgebraicClosure F) G (CircuitSlot.balancedFamily G.V)
    b (k + 1) wide slope
  refine ⟨m, max N (4 * (d + 1)), ?_⟩
  intro n hn host
  have pay : 4 * (d + 1) ≤ n := (le_max_right ..).trans hn
  have hn1 : 0 < n := by omega
  have lower := hard n ((le_max_left ..).trans hn) (balancedCircuitTerms d (n ^ k))
    (G.border_circuit_wire_cut_sums F hd host)
  have upper : balancedCircuitTerms d (n ^ k) ≤ n ^ (k + 1) := by
    calc
      _ ≤ (4 * n ^ k) * (d + 1) := Nat.mul_le_mul_right _ (by
        have := Nat.pow_pos hn1 (n := k)
        omega)
      _ = n ^ k * (4 * (d + 1)) := by ring
      _ ≤ n ^ k * n := Nat.mul_le_mul_left _ pay
      _ = _ := (pow_succ n k).symm
  exact (Nat.not_lt_of_ge upper) lower

theorem gridForField (h : Statement) (supply : RationalFlats) (K : Type u)
    [Field K] [CharZero K] :
    FixedGridCircuitHardness K ∧
    IsVNP (contractionFamily K SquareGrid.graph) ∧
    ¬ IsVP (contractionFamily K SquareGrid.graph) ∧
    ¬ GraphFamily.PolynomialBorderCircuit SquareGrid.graph K :=
  ⟨gridHard h supply K, grid_witness_of_fixed K (gridHard h supply (⊥ : Subfield K))⟩

theorem adapter : Statement → Consumer := fun h supply K _ _ => gridForField h supply K

-- One vertex cut, with the same indexing and closure as the general assertion.
def oneCut (F : Type u) [Field F] (G : IncidenceGraph) (U : Finset G.V) (n t : ℕ) : Prop :=
  (equalityWireRaw G.E F n).coeff ∈ affineZariskiClosure
    (rankSumsOn (F := F) (τ := fun _ : G.E × Bool => Fin n)
      (fun S : ↥({U} : Finset (Finset G.V)) => legsOfCut G.portOwner S.val) t)

theorem oneMenu (F : Type u) [Field F] (G : IncidenceGraph) (U : Finset G.V) (n t : ℕ) :
    rankSumsOn (F := F) (τ := fun _ : G.E × Bool => Fin n)
      (fun S : ↥({U} : Finset (Finset G.V)) => legsOfCut G.portOwner S.val) t =
    {T | (flatten (τ := fun _ => Fin n) (legsOfCut G.portOwner U) T).rank ≤ t} := by
  let J := ↥({U} : Finset (Finset G.V))
  let j : J := ⟨U, Finset.mem_singleton_self U⟩
  have unique (i : J) : i = j := Subtype.ext (Finset.mem_singleton.mp i.property)
  have onlyTerm (a : J → F) : (∑ i, a i) = a j :=
    Fintype.sum_eq_single j (fun i hi => (hi (unique i)).elim)
  ext T
  constructor
  · rintro ⟨Y, hY, hr⟩
    have eq : T = Y j := funext fun x => (hY x).trans (onlyTerm _)
    rw [eq]
    exact hr j
  · intro ht
    refine ⟨fun _ => T, fun x => (onlyTerm (fun _ => T x)).symm, fun i => ?_⟩
    rw [unique i]
    exact ht

-- The determinant of any square coordinate submatrix is a polynomial test.
theorem fullMinor (F : Type u) [Field F] {I A : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (n t : ℕ) (U : Finset I)
    (r : A → Inside (fun _ => Fin n) U) (c : A → Outside (fun _ => Fin n) U)
    (T : (I → Fin n) → F)
    (mem : T ∈ affineZariskiClosure
      {Y | (flatten (τ := fun _ => Fin n) U Y).rank ≤ t})
    (unit : (flatten (τ := fun _ => Fin n) U T).submatrix r c = 1) :
    Fintype.card A ≤ t := by
  let D : Matrix A A (MvPolynomial (I → Fin n) F) :=
    Matrix.of fun a b => MvPolynomial.X (ABPFirstCut.join U (r a) (c b))
  have evaluate (Y : (I → Fin n) → F) : MvPolynomial.eval Y D.det =
      ((flatten (τ := fun _ => Fin n) U Y).submatrix r c).det := by
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext a b
    exact MvPolynomial.eval_X _
  by_contra! small
  have hz := mem D.det (fun Y hY => by
    rw [evaluate]
    by_contra hne
    exact (not_le_of_gt small) ((Matrix.rank_of_det_ne_zero hne).symm.le.trans
      ((Matrix.rank_submatrix_le _ r c).trans hY)))
  rw [evaluate, unit, Matrix.det_one] at hz
  exact one_ne_zero hz

abbrev parallel (E : Type) [Fintype E] : IncidenceGraph where
  V := Bool
  E := E
  left := fun _ => false
  right := fun _ => true
  loopless := fun _ => Bool.false_ne_true

def leftVertex (E : Type) [Fintype E] : Finset (parallel E).V := {false}

theorem atPort (G : IncidenceGraph) (U : Finset G.V) (p : G.E × Bool) :
    p ∈ legsOfCut G.portOwner U ↔ G.portOwner p ∈ U := mem_legsOfCut

theorem allCross (G : IncidenceGraph) (U : Finset G.V)
    (h : ∀ e, G.left e ∈ U ∧ G.right e ∉ U) : G.boundaryEdges U = Finset.univ := by
  ext e
  simp [IncidenceGraph.boundaryEdges, (h e).1, (h e).2]

-- Every label word appears once on each side of an aligned cut.
theorem alignedRank (F : Type u) [Field F] (E : Type) [Fintype E] (n t : ℕ)
    (U : Finset (E × Bool)) (ports : ∀ e z, (e, z) ∈ U ↔ z = false) :
    (equalityWireRaw E F n).coeff ∈ affineZariskiClosure
      {T | (flatten (τ := fun _ => Fin n) U T).rank ≤ t} ↔ n ^ Fintype.card E ≤ t := by
  let r (a : E → Fin n) : Inside (fun _ => Fin n) U := fun i => a i.val.1
  let c (a : E → Fin n) : Outside (fun _ => Fin n) U := fun i => a i.val.1
  constructor
  · intro mem
    rw [← Fintype.card_fin n, ← Fintype.card_fun]
    apply fullMinor F n t U r c (equalityWireRaw E F n).coeff mem
    ext a b
    change (∏ e, if ABPFirstCut.join U (r a) (c b) (e, false) =
        ABPFirstCut.join U (r a) (c b) (e, true) then (1 : F) else 0) = _
    have left (e : E) : ABPFirstCut.join U (r a) (c b) (e, false) = a e := by
      rw [ABPFirstCut.join, dite_eq_left ((ports e false).mpr rfl)]
    have right (e : E) : ABPFirstCut.join U (r a) (c b) (e, true) = b e := by
      rw [ABPFirstCut.join, dite_eq_right (mt (ports e true).mp Bool.false_ne_true.symm)]
    simp_rw [left, right, Matrix.one_apply]
    by_cases eq : a = b
    · subst b
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp eq
      rw [ite_eq_right eq]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  · intro ht
    let read (y : Outside (fun _ => Fin n) U) (e : E) : Fin n :=
      y ⟨(e, true), mt (ports e true).mp Bool.false_ne_true.symm⟩
    have injective : Function.Injective read := by
      intro a b hab
      funext ⟨⟨e, z⟩, hz⟩
      cases z
      · exact (hz ((ports e false).mpr rfl)).elim
      · exact congrFun hab e
    apply subset_affineZariskiClosure _
    apply (Matrix.rank_le_card_width _).trans
    apply (Fintype.card_le_of_injective read injective).trans
    simpa only [Fintype.card_fun, Fintype.card_fin] using ht

theorem boundary (F : Type u) [Field F] (E : Type) [Fintype E] (n t : ℕ) :
    oneCut F (parallel E) (leftVertex E) n t ↔ n ^ Fintype.card E ≤ t := by
  rw [oneCut, oneMenu F (parallel E) (leftVertex E) n t]
  apply alignedRank F E n t
  intro e z
  rw [atPort (parallel E) (leftVertex E) (e, z)]
  change (parallel E).portOwner (e, z) ∈ ({false} : Finset Bool) ↔ z = false
  rw [Finset.mem_singleton]
  cases z <;> rfl

example : oneCut ℚ (parallel (Fin 9)) (leftVertex (Fin 9)) 2 512 ∧
    ¬ oneCut ℚ (parallel (Fin 9)) (leftVertex (Fin 9)) 2 511 := by
  norm_num [boundary]

abbrev good := ℚ
abbrev bad := ZMod 2

def NontrivialCase (F : Type u) [Field F] : Prop :=
  (equalityWireRaw (Fin 9) F 2).coeff (fun _ => (0 : Fin 2)) = 1 ∧
  (equalityWireRaw (Fin 9) F 2).coeff (fun p => if p.2 then (1 : Fin 2) else (0 : Fin 2)) = 0

def CutData (F : Type u) [Field F] : Prop :=
  Nonempty (parallel (Fin 9)).E ∧
  (∀ U ∈ ({leftVertex (Fin 9)} : Finset (Finset (parallel (Fin 9)).V)),
    9 ≤ ((parallel (Fin 9)).boundaryEdges U).card) ∧
  (1 : ℝ) + 1 < Real.sqrt 9 ∧
  ∀ n : ℕ, 2 ≤ n → oneCut F (parallel (Fin 9)) (leftVertex (Fin 9)) n (n ^ 9)

def Hyp (F : Type u) [Field F] : Prop := CharZero F ∧ CutData F

theorem testData (F : Type u) [Field F] : NontrivialCase F ∧ CutData F := by
  refine ⟨⟨?_, ?_⟩, ⟨(0 : Fin 9)⟩, ?_, ?_, ?_⟩
  · simp [equalityWireRaw]
  · simp [equalityWireRaw]
  · intro U hU
    rw [Finset.mem_singleton.mp hU]
    have he : (parallel (Fin 9)).boundaryEdges (leftVertex (Fin 9)) = Finset.univ := by
      apply allCross
      intro e
      change false ∈ ({false} : Finset Bool) ∧ true ∉ ({false} : Finset Bool)
      simp
    rw [he, Finset.card_univ]
    exact (Fintype.card_fin 9).symm.le
  · rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · intro n _
    rw [boundary, Fintype.card_fin]

theorem satisfier : NontrivialCase good ∧ Hyp good :=
  ⟨(testData good).1, inferInstance, (testData good).2⟩

example : NontrivialCase good ∧ Hyp good := satisfier

theorem positiveExcluded (F : Type u) [Field F] (p : ℕ) [CharP F p] (hp : 0 < p) :
    ¬ Hyp F := by
  intro h
  exact hp.ne' (CharP.eq F ‹CharP F p› ((CharP.charP_zero_iff_charZero F).mpr h.1))

theorem excluded : ¬ Hyp bad := positiveExcluded bad 2 (by decide)

example : ¬ Hyp bad := excluded
example : NontrivialCase bad ∧ CutData bad := testData bad

-- A rational image point need not have a rational parameter.
theorem squareTest :
    (fun _ : Unit => (-1 : ℂ)) ∈ affineZariskiClosure
      (Set.range (fun z : ℂ => fun _ : Unit => z ^ 2)) ∧
    (¬ ∃ q : ℚ, q ^ 2 = -1) ∧
    ∀ m : ℕ, coordinatePower m (fun _ : Unit => (-1 : ℚ)) =
      (-1 : ℚ) ^ m • coordinatePower m (fun _ : Unit => (1 : ℚ) ^ 2) := by
  refine ⟨subset_affineZariskiClosure _ ⟨Complex.I, ?_⟩, ?_, ?_⟩
  · funext i
    exact Complex.I_sq
  · rintro ⟨q, hq⟩
    linarith [sq_nonneg q]
  · intro m
    funext i
    simp [coordinatePower]

example : ¬ ∃ q : ℚ, q ^ 2 = -1 := squareTest.2.1

end Frozen
