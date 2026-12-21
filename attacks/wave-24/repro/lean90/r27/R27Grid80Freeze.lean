import Pencil

namespace R27Grid80.Freeze
open CategoryTheory AlgebraicGeometry NumberField
open OAI.NumberTheory.Vojta
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
set_option maxHeartbeats 1800000
noncomputable section

/-- The exact inherited predicate, expanded to fix binder order and normalization. -/
def Signed : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (h_KD h_A : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h_KD → Weil A h_A →
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
          supp x.val ∉ Z → Module.finrank K P.F ≤ 1 →
          h_KD x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * h_A x + C

theorem identical : Signed = Row27.TVOne := rfl

/-- The strongest metric-first competitor considered here keeps all presentation guards. -/
def Rival : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (ε : ℝ) (_ : 0 < ε),
    ∀ (h B : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h → Weil A B →
      ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
          supp x.val ∉ Z → Module.finrank K P.F ≤ 1 →
          h x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * B x + C

theorem consumer (v : Row27.TVOne) : Signed ∧ Rival := by
  refine ⟨v, ?_⟩
  intro K _ _ X π _ _ _ D hd A ha hb M ε he h B hh hB
  obtain ⟨Z,c,p,s,t⟩ := v X π D hd A ha hb M ε he
  exact ⟨Z,c,p,s,t h B hh hB⟩

/-- Acceptance criterion for the partial obstruction, including the full-support branch. -/
def NoFailure : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (ε : ℝ) (_ : 0 < ε),
    (D.support : Set X) ≠ Set.univ ∧
    ¬ ∃ Z : ℕ → Set X, Monotone Z ∧
      (∀ n, IsClosed (Z n) ∧ Z n ≠ Set.univ ∧ (D.support : Set X) ⊆ Z n) ∧
      (∀ T : Set X, IsClosed T → T ≠ Set.univ → ∃ n, T ⊆ Z n) ∧
      ∀ n, ∃ h B : AlgPt π → ℝ, Weil (logCanonicalBundle π D) h ∧ Weil A B ∧
        ∀ k : ℕ, 0 < k → ∃ (x : AlgPt π) (P : FieldOfDefinition x),
          supp x.val ∉ Z n ∧ Module.finrank K P.F ≤ 1 ∧
          (k : ℝ) < h x - normalizedLogDiscriminant P.F - count M D.support P.desc - ε * B x

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K}

/-- Only the two boundedness fields are required. -/
def Change (π : X ⟶ sp K) (L : X.Modules) : Prop :=
  ∀ f g : AlgPt π → ℝ, Weil L f → Weil L g → ∃ C : ℝ, ∀ x, |f x - g x| ≤ C

theorem projection {L : X.Modules} (w : WeilFacts π L) : Change π L := w.bounded

theorem compareConsumer (D : X.IdealSheafData) (A : X.Modules) (ε : ℝ) (he : 0 < ε)
    (ch : Change π (logCanonicalBundle π D)) (cb : Change π A)
    (h g B E : AlgPt π → ℝ) (hh : Weil (logCanonicalBundle π D) h)
    (hg : Weil (logCanonicalBundle π D) g) (hb : Weil A B) (hE : Weil A E) :
    ∃ C : ℝ, ∀ x, h x - ε * B x ≤ g x - ε * E x + C := by
  obtain ⟨a,ha⟩ := ch h g hh hg
  obtain ⟨b,hb'⟩ := cb E B hE hb
  refine ⟨a + ε * b, fun x => ?_⟩
  linarith only [(abs_le.mp (ha x)).2, mul_le_mul_of_nonneg_left (abs_le.mp (hb' x)).2 he.le]

/- Component models below test quantifier order only. They assert no Weil realization. -/
def fibres (s : Finset ℕ) : Set (ℕ × ℕ) := {x | x.1 ∈ s}
def spike (n : ℕ) (x : ℕ × ℕ) : ℝ := if x.1 = n then x.2 else 0
def flat (n : ℕ) (_ : ℕ × ℕ) : ℝ := n

theorem unionClosed (s t : Finset ℕ) : fibres (s ∪ t) = fibres s ∪ fibres t := by
  ext x
  exact Finset.mem_union

theorem proper (s : Finset ℕ) : fibres s ≠ Set.univ := by
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset s
  intro h
  exact hn (show (n,0) ∈ fibres s by rw [h]; trivial)

theorem individual : ∀ n, ∃ s : Finset ℕ, ∃ C : ℝ, ∀ x ∉ fibres s, spike n x ≤ C := by
  intro n
  refine ⟨{n}, 0, fun x hx => ?_⟩
  have hn : x.1 ≠ n := by simpa [fibres] using hx
  simp [spike,hn]

theorem noCommon : ¬ ∃ s : Finset ℕ, ∀ n, ∃ C : ℝ, ∀ x ∉ fibres s, spike n x ≤ C := by
  rintro ⟨s,hs⟩
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset s
  obtain ⟨C,hC⟩ := hs n
  obtain ⟨k,hk⟩ := exists_nat_gt C
  exact hk.not_ge (by simpa [spike] using hC (n,k) hn)

theorem noChange : ¬ ∃ C : ℝ, ∀ x, |spike 0 x - spike 1 x| ≤ C := by
  rintro ⟨C,hC⟩
  obtain ⟨k,hk⟩ := exists_nat_gt C
  exact hk.not_ge (by simpa [spike] using hC (0,k))

theorem legal : ∃ s : Finset ℕ, (fibres s).Nonempty ∧ (fibres s)ᶜ.Nonempty ∧
    ∀ n, ∃ C : ℝ, ∀ x ∉ fibres s, flat n x ≤ C := by
  refine ⟨{0}, ⟨(0,0), by simp [fibres]⟩, ⟨(1,0), by simp [fibres]⟩, ?_⟩
  exact fun n => ⟨n, fun _ _ => le_rfl⟩

theorem diagonal : ∀ C : ℝ, ∃ n, C < flat n (n,n) := fun C => exists_nat_gt C

theorem noRow : ¬ ∃ n, ∀ k : ℕ, 0 < k → ∃ x, (k : ℝ) < flat n x := by
  rintro ⟨n,h⟩
  obtain ⟨x,hx⟩ := h (n+1) (Nat.succ_pos n)
  exact (Nat.not_succ_lt_self (n := n)) (by exact_mod_cast (show ((n+1 : ℕ) : ℝ) < n from hx))

theorem boundary (ε : ℝ) (lo : 1 / (1 : ℝ) ≤ ε) (hi : ε ≤ 1) (B : ℝ) :
    (1 / (1 : ℝ)) * B = ε * B ∧ ε * B = 1 * B := by
  have h : ε = 1 := le_antisymm hi (by simpa using lo)
  simp [h]

theorem negativeSlope :
    (∀ n : ℕ, -(n : ℝ) / 2 ≤ (1 / (2 : ℝ)) * (-(n : ℝ)) + 0) ∧
    ¬ ∃ C : ℝ, ∀ n : ℕ, -(n : ℝ) / 2 ≤ 2 * (-(n : ℝ)) + C := by
  refine ⟨fun n => by linarith, ?_⟩
  rintro ⟨C,h⟩
  obtain ⟨n,hn⟩ := exists_nat_gt C
  linarith [h n, Nat.cast_nonneg (α := ℝ) n]

theorem rankBoundary :
    Module.finrank ℚ ℚ ≤ 1 ∧ Module.finrank ℚ (Fin 2 → ℚ) = 2 ∧
    ¬ Module.finrank ℚ (Fin 2 → ℚ) ≤ 1 := by simp

theorem excludesTwo {x : AlgPt π} (P : FieldOfDefinition x) (r : Module.finrank K P.F = 2) :
    ¬ Module.finrank K P.F ≤ 1 := by rw [r]; decide

end
end R27Grid80.Freeze

#check R27Grid80.Freeze.Signed
#print R27Grid80.Freeze.Signed
#print axioms R27Grid80.Freeze.Signed

#check R27Grid80.Freeze.identical
#print R27Grid80.Freeze.identical
#print axioms R27Grid80.Freeze.identical

#check R27Grid80.Freeze.Rival
#print R27Grid80.Freeze.Rival
#print axioms R27Grid80.Freeze.Rival

#check R27Grid80.Freeze.consumer
#print R27Grid80.Freeze.consumer
#print axioms R27Grid80.Freeze.consumer

#check R27Grid80.Freeze.NoFailure
#print R27Grid80.Freeze.NoFailure
#print axioms R27Grid80.Freeze.NoFailure

#check R27Grid80.Freeze.Change
#print R27Grid80.Freeze.Change
#print axioms R27Grid80.Freeze.Change

#check R27Grid80.Freeze.projection
#print R27Grid80.Freeze.projection
#print axioms R27Grid80.Freeze.projection

#check R27Grid80.Freeze.compareConsumer
#print R27Grid80.Freeze.compareConsumer
#print axioms R27Grid80.Freeze.compareConsumer

#check R27Grid80.Freeze.fibres
#print R27Grid80.Freeze.fibres
#print axioms R27Grid80.Freeze.fibres

#check R27Grid80.Freeze.spike
#print R27Grid80.Freeze.spike
#print axioms R27Grid80.Freeze.spike

#check R27Grid80.Freeze.flat
#print R27Grid80.Freeze.flat
#print axioms R27Grid80.Freeze.flat

#check R27Grid80.Freeze.unionClosed
#print R27Grid80.Freeze.unionClosed
#print axioms R27Grid80.Freeze.unionClosed

#check R27Grid80.Freeze.proper
#print R27Grid80.Freeze.proper
#print axioms R27Grid80.Freeze.proper

#check R27Grid80.Freeze.individual
#print R27Grid80.Freeze.individual
#print axioms R27Grid80.Freeze.individual

#check R27Grid80.Freeze.noCommon
#print R27Grid80.Freeze.noCommon
#print axioms R27Grid80.Freeze.noCommon

#check R27Grid80.Freeze.noChange
#print R27Grid80.Freeze.noChange
#print axioms R27Grid80.Freeze.noChange

#check R27Grid80.Freeze.legal
#print R27Grid80.Freeze.legal
#print axioms R27Grid80.Freeze.legal

#check R27Grid80.Freeze.diagonal
#print R27Grid80.Freeze.diagonal
#print axioms R27Grid80.Freeze.diagonal

#check R27Grid80.Freeze.noRow
#print R27Grid80.Freeze.noRow
#print axioms R27Grid80.Freeze.noRow

#check R27Grid80.Freeze.boundary
#print R27Grid80.Freeze.boundary
#print axioms R27Grid80.Freeze.boundary

#check R27Grid80.Freeze.negativeSlope
#print R27Grid80.Freeze.negativeSlope
#print axioms R27Grid80.Freeze.negativeSlope

#check R27Grid80.Freeze.rankBoundary
#print R27Grid80.Freeze.rankBoundary
#print axioms R27Grid80.Freeze.rankBoundary

#check R27Grid80.Freeze.excludesTwo
#print R27Grid80.Freeze.excludesTwo
#print axioms R27Grid80.Freeze.excludesTwo

#check Row27.TVOne
#print Row27.TVOne
#print axioms Row27.TVOne
