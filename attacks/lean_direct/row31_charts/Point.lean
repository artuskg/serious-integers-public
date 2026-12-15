import row31_charts.Projective
import row31_charts.Contact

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


/-- A fixed nonempty example with no positive-dimensional geometry.
The whole patch is affine. The empty divisor has equation 1. -/
def pointPatch : Patch (𝟙 (sp ℚ)) :=
  (Patch.exists_patch (𝟙 (sp ℚ)) (isAffineOpen_top _)).choose

lemma point_full : pointPatch.U = ⊤ :=
  (Patch.exists_patch (𝟙 (sp ℚ)) (isAffineOpen_top _)).choose_spec

lemma point_mem : (pointPatch.U : Set (sp ℚ)).Nonempty := by
  rw [point_full]
  exact ⟨Classical.ofNonempty,trivial⟩

def pointDivisor : (sp ℚ).IdealSheafData := vanishing ∅

lemma point_crossings : HasNormalCrossings pointDivisor :=
  (FixedRank.logFacts (𝟙 (sp ℚ))).snc _ (FixedRank.logFacts (𝟙 (sp ℚ))).empty

def pointLine := Geometry.Bridge.sheaf (1 : (sp ℚ).Line)
lemma point_line : IsLine pointLine := (Comparison.represents_sheaf _).line
lemma point_big : Big (𝟙 (sp ℚ)) pointLine :=
  ((Comparison.represents_sheaf _).big_iff _).mpr (Geometry.big_of_subsingleton _)

lemma point_projective : OAI.NumberTheory.Vojta.Projective (𝟙 (sp ℚ)) :=
  (Comparison.projective_iff _).mpr inferInstance

def pointEmbedding := (ProjectiveEmbedding.projective_iff.mp point_projective).some

def pointContact : Solvers.Homogeneous (𝟙 (sp ℚ)) pointDivisor.support where
  S := ∅
  embedding := pointEmbedding
  equations := [1]
  cuts := by
    constructor
    · intro p hp
      rw [List.mem_singleton.mp hp]
      exact ⟨0,MvPolynomial.isHomogeneous_one _ _⟩
    · intro F _ x u _
      simp [pointDivisor,vanishing,Scheme.IdealSheafData.coe_support_vanishingIdeal]

def pointProblem : Solvers.Problem :=
  let kd := (Presentation.nonempty point_projective
    (FixedRank.represents_logCanonicalBundle (𝟙 (sp ℚ)) point_crossings).line).some
  let ha := (Presentation.nonempty point_projective point_line).some
  projectiveProblem pointPatch point_mem pointDivisor point_crossings pointLine point_line
    point_big kd ha pointContact 1 zero_lt_one

theorem point_realized : ∃ (q : Request) (α : ℚ), Realization q pointProblem α pointPatch := by
  obtain ⟨α,u,hu⟩ := Solvers.coverage pointProblem
  obtain ⟨q,_,hq⟩ := request_of_encoded (P := pointProblem) (p := pointPatch) hu rfl rfl
  exact ⟨q,α,hq⟩

/-- Existence of a finite hard-coded request is sufficient for this single
fixed problem. It does not select codes for varying geometry. -/
def pointRequest : Request := point_realized.choose
def pointPrimitive : ℚ := point_realized.choose_spec.choose

theorem point_spec : Realization pointRequest pointProblem pointPrimitive pointPatch :=
  point_realized.choose_spec.choose_spec

def pointAsk : ℕ →. Request := fun _ => Part.some pointRequest

theorem pointAsk_partrec : Partrec pointAsk := (Computable.const pointRequest).partrec

end Row31.Ladder
end
