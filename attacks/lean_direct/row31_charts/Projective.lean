import row31_charts.Requests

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


variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

/-- Translate the standard ratio condition into the atlas coordinates
used by the homogeneous equations theorem. -/
theorem coordinates_to_rep {F : Type} [Field F] (e : ProjectiveEmbedding π)
    (x : X.pt F) (u : Fin e.n → F) (h : e.HasCoordinates x u) : e.Rep x u := by
  have he (i j : e.ι) : PSpace.coordinateRatio i j = ⟨PSpace.chart i,PSpace.ratio i j⟩ :=
    (eq_of_heq (Sigma.mk.inj (PSpace.chart_ratio_eq_proj i j)).2).symm
  refine ⟨h.1,?_⟩
  intro T _ _ f i hi j
  rw [PSpace.normVec,dite_eq_left hi]
  have hc := h.2 f i j
  rw [he] at hc
  exact hc hi

theorem homogeneous_exists (e : ProjectiveEmbedding π) {D : Set X} (hD : IsClosed D) :
    ∃ B, e.CutsOut D B := by
  obtain ⟨B,hb⟩ := e.exists_cuts hD
  exact ⟨B,hb.1,fun x u hu => hb.2 x u (coordinates_to_rep e x u hu)⟩

variable [NumberField K] [AlgebraicGeometry.IsIntegral X] [Smooth π] [IsProjective π]

/-- Identity modification with a specified homogeneous count and heights.
Neither the input nor the exceptional set needs an affine cover. -/
def projectiveProblem (p : Patch π) (hp : (p.U : Set X).Nonempty)
    (D : X.IdealSheafData) (hn : HasNormalCrossings D) (A : X.Modules)
    (hl : IsLine A) (hb : Big π A)
    (kd : Presentation (FixedRank.logCanonicalBundle π D)) (ha : Presentation A)
    (t : Solvers.Homogeneous π D.support) (ε : ℚ) (he : 0 < ε) : Solvers.Problem where
  K := K
  X := X
  π := π
  proper := IsProjective.isProper π
  smooth := inferInstance
  integral := inferInstance
  D := D
  nc := hn
  err := A
  line := hl
  big := hb
  Y := X
  f := 𝟙 X
  integralY := inferInstance
  projective := by rw [Category.id_comp,Comparison.projective_iff]; infer_instance
  patches := [p]
  iso_over _ _ := by infer_instance
  nonempty := ⟨p,List.mem_singleton_self _,hp⟩
  hKD := kd.identity
  hA := ha.identity
  contact := .inr t
  b := 1
  ε := ε
  degree_pos := le_rfl
  eps_pos := he

/-- The patch, divisor, exclusions and big line are arbitrary. Coverage
is used once at this fixed input. Only tolerance varies in the program. -/
theorem projective_requests (p : Patch π) (hp : (p.U : Set X).Nonempty)
    (D : X.IdealSheafData) (hn : HasNormalCrossings D) (A : X.Modules)
    (hl : IsLine A) (hb : Big π A) (S : Finset (FinPlace K))
    (e : ℕ → RatCode) (hc : Computable e) (he : ∀ n, 0 < (e n).val) :
    ∃ (kd : Presentation (FixedRank.logCanonicalBundle π D)) (ha : Presentation A)
      (t : Solvers.Homogeneous π D.support) (α : K) (ask : ℕ →. Request), t.S = S ∧
      Partrec ask ∧ ∀ n, ∃ q ∈ ask n, Realization q
        (projectiveProblem p hp D hn A hl hb kd ha t (e n).val (he n)) α p := by
  have hj := (Comparison.projective_iff π).mpr (inferInstance : IsProjective π)
  have := IsProjective.isProper π
  obtain ⟨kd⟩ := Presentation.nonempty hj
    (FixedRank.represents_logCanonicalBundle π hn).line
  obtain ⟨ha⟩ := Presentation.nonempty hj hl
  obtain ⟨j⟩ := ProjectiveEmbedding.projective_iff.mp hj
  obtain ⟨B,hB⟩ := homogeneous_exists j D.support.isClosed
  let t : Solvers.Homogeneous π D.support := ⟨S,j,B,hB⟩
  let P := projectiveProblem p hp D hn A hl hb kd ha t 1 zero_lt_one
  obtain ⟨α,u,hu⟩ := Solvers.coverage P
  obtain ⟨q,_,hq⟩ := request_of_encoded (P := P) (p := p) hu rfl rfl
  exact ⟨kd,ha,t,α,fun i => Part.some (retune q (e i)),rfl,
    (retune_comp.comp (Computable.const q) hc).partrec,
    fun i => ⟨_,Part.mem_some _,retune_realized hq (he i)⟩⟩

end Row31.Ladder
end
