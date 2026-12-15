import row31_charts.Live
import row31_charts.Affine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
open NumberField IsDedekindDomain
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

open Phase

/-- Invalid order, mismatched length, bad constant, zero progression,
and residue equal to the period. No evaluator at astronomical input is run. -/
theorem excluded_controls :
    ∀ d ∈ ([(([],[]),0), (([1],[]),0), (([0],[1]),0), (([1],[0]),0),
      (([1],[1]),24)] : List Datum),
    (seed d).2 = [] ∧ ∀ z, test d z = false := by
  intro d hd
  have h : Phase.valid d = false := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide
  have hn := mt (valid_iff d).mpr (Bool.eq_false_iff.mp h)
  exact ⟨excluded hn,excluded_test hn⟩

theorem endpoints :
    test (Affine.datum 0) (0,0) = true ∧ test (Affine.datum 1) (0,1) = true ∧
    test (Affine.datum 1) (0,0) = false ∧ 1 ≤ price (Affine.datum 1) :=
  ⟨(Affine.exact_test _ _ _).mpr rfl,(Affine.exact_test _ _ _).mpr rfl,
    Bool.eq_false_iff.mpr (mt (Affine.exact_test _ _ _).mp (by decide)),(Affine.endpoint _).2⟩

/-- The point page really has a reachable root and hits on this input.
A hit below the local price requires no false height inequality. -/
theorem inhabited_root :
    let A := boundedAtlas price price_computable
    ∃ j ∈ (A.start Example.datum).2, A.valid j ∧ A.hit j 1 := by
  let A := boundedAtlas price price_computable
  have hl := Example.nonempty.2.1
  refine ⟨Encodable.encode (A.budget.root Example.datum),
    by simp [Atlas.start,seedWith,hl,Budget.roots,A],
    ⟨_,Atlas.Reach.root _ hl,rfl⟩,?_⟩
  rw [Atlas.hit,read_encode]
  exact bounded_covers (price_pos Example.datum) _

def branchBudget : Budget where
  depth := fun _ => 1
  quoteAt t _ := (0,price t.2.1,1)
  depth_comp := Computable.const _
  quote_comp := ((Computable.const 0).pair
    ((price_computable.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))).pair
      (Computable.const 1))).to₂

/-- Every raw reply has a genuinely nonempty first transition and
stops at rank zero, even when its code has aliases or its C is wrong. -/
theorem branch_control (d : Datum) (r s : Reply) :
    ∃ w ∈ respond branchBudget (Encodable.encode (branchBudget.root d)) r,
      ∃ j ∈ w.2, rank j = 0 ∧ ∃ v ∈ respond branchBudget j s, v.2 = [] := by
  let t : Ticket := (1,d,[])
  let j := Encodable.encode (0,next (d,[]) r 0)
  refine ⟨work branchBudget t r,?_,j,?_,?_,work branchBudget (0,next (d,[]) r 0) s,?_,rfl⟩
  · rw [respond,read_encode]; exact Part.mem_some _
  · exact mem_children.mpr ⟨Nat.one_pos,0,Nat.one_pos,rfl⟩
  · rw [rank,show j = _ from rfl,read_encode]
  · unfold j
    rw [respond,read_encode]
    exact Part.mem_some _

theorem alias_control (z : ℤ) (C : ℤ) (s : Reply) :
    let r : Reply := ([( [],[(1,1)] ),( [],[(z,0)] )],C)
    let t := branchBudget.root Example.datum
    ∃ w ∈ respond branchBudget (Encodable.encode t) r,
      ∃ j ∈ w.2, rank j = 0 ∧ ∃ v ∈ respond branchBudget j s, v.2 = [] :=
  branch_control _ _ _

end Row31.Ladder
end
