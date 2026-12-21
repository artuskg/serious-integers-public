import R27Trace70Freeze
import R27Trace70
import R27Rank70
import R27Intersection68Driver
import R27Balance69Apply

noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67 R27Intersection68
open R27Balance69 IsLocalRing
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
attribute [local instance] R27Intersection68.rat
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 240000

namespace Trace70Apply
open R27Trace70

theorem recovered : Trace70Lock.Recovered :=
  R27Intersection68Driver.useSelected

theorem legal : Trace70Lock.Legal := by
  refine ⟨R27Intersection68Driver.legal,⟨2,by norm_num,by norm_num⟩,?_⟩
  intro f Y
  obtain ⟨C,D,ne,pos⟩ := Balance69Apply.meeting Y
  refine ⟨C,D,ne,pos,?_,sub_self _,sub_self _⟩
  refine ⟨1,one_ne_zero,fun E => ?_⟩
  obtain ⟨a,_,e⟩ := lineGenerator (unitCurve D) E.val
  rw [lineAt] at e
  exact ⟨a,a,e.symm,e.symm,by rw [one_mul]⟩

theorem near : Trace70Lock.Near :=
  ⟨R27Intersection68Driver.near,R27Intersection68Controls.tangent,by decide⟩

namespace Node
open Polynomial
local instance irrFact : Fact (Irreducible Blowup60.quadratic) := ⟨Blowup60.irreducible⟩
abbrev K := Blowup60.QI
abbrev N := Polynomial K

/-- The affine integral nodal curve obtained by identifying 0 and 1. -/
def B : Subring N where
  carrier := {p | p.eval 0 = p.eval 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change eval 0 x = eval 1 x at hx
    change eval 0 y = eval 1 y at hy
    change eval 0 (x+y) = eval 1 (x+y)
    rw [eval_add,eval_add,hx,hy]
  mul_mem' := by
    intro x y hx hy
    change eval 0 x = eval 1 x at hx
    change eval 0 y = eval 1 y at hy
    change eval 0 (x*y) = eval 1 (x*y)
    rw [eval_mul,eval_mul,hx,hy]
  neg_mem' := by
    intro x hx
    change eval 0 (-x) = eval 1 (-x)
    rw [eval_neg,eval_neg,show eval 0 x = eval 1 x from hx]

def point : B →+* K := (evalRingHom 0).comp B.subtype
local instance ptAlg : Algebra B K := point.toAlgebra
local instance (priority := high) incModule : Module B N := Module.compHom N B.subtype

def t : B := ⟨X*(X-1),show eval 0 (X*(X-1) : N) = eval 1 (X*(X-1) : N) by simp⟩

def incN : B →ₗ[B] N where
  toFun a := a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def atZero : N →ₗ[B] K where
  toFun := eval 0
  map_add' _ _ := eval_add
  map_smul' a b := by
    change eval 0 (a.val*b) = eval 0 a.val * eval 0 b
    rw [eval_mul]

def atOne : N →ₗ[B] K where
  toFun := eval 1
  map_add' _ _ := eval_add
  map_smul' a b := by
    change eval 1 (a.val*b) = eval 0 a.val * eval 1 b
    rw [eval_mul,show eval 0 a.val = eval 1 a.val from a.property]

theorem branches : Function.Exact (times t N) (atZero.prod atOne) ∧
    Function.Surjective (atZero.prod atOne) := by
  constructor
  · intro p
    change (eval 0 p,eval 1 p) = ((0,0) : K × K) ↔ ∃ q : N, X*(X-1)*q = p
    constructor
    · intro h
      have a : p.eval 0 = 0 := congrArg Prod.fst h
      have b : p.eval 1 = 0 := congrArg Prod.snd h
      obtain ⟨q,rfl⟩ := X_dvd_iff.mpr (show p.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero,a])
      simp only [eval_mul,eval_X,one_mul] at b
      obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr (show IsRoot q 1 from b)
      exact ⟨r,by rw [hr,map_one,mul_assoc]⟩
    rintro ⟨q,rfl⟩
    simp
  rintro ⟨a,b⟩
  refine ⟨C a + X * C (b-a),?_⟩
  change (eval 0 _,eval 1 _) = (a,b)
  simp

theorem singular :
    (X : N) ∉ B ∧ ((X : N)^2 - X = t.val) ∧ ((X : N)*t.val ∈ B) ∧
    Module.length B K = 1 ∧
    Module.length B (B ⧸ Ideal.span {t}) = 2 ∧
    (Module.length B (B ⧸ Ideal.span {t})).toNat * Module.finrank ℚ K = 4 := by
  have onto : Function.Surjective point := fun a =>
    ⟨⟨C a,show eval 0 (C a) = eval 1 (C a) by simp⟩,by change eval 0 (C a) = a; simp⟩
  have len : Module.length B K = 1 := by
    rw [Module.length_eq_of_surjective (S := B) (R := K) onto]
    exact Module.length_eq_one K K
  have ex : Function.Exact incN (atZero-atOne) := by
    intro p
    change p.eval 0 - p.eval 1 = 0 ↔ ∃ a : B, a.val = p
    rw [sub_eq_zero]
    exact ⟨fun h => ⟨⟨p,h⟩,rfl⟩,by rintro ⟨a,rfl⟩; exact a.property⟩
  have sur : Function.Surjective (atZero-atOne) := by
    intro a
    refine ⟨C a * (1-X),?_⟩
    change eval 0 (C a * (1-X)) - eval 1 (C a * (1-X)) = a
    simp
  have inj : Function.Injective (times t N) :=
    fun _ _ h => mul_left_cancel₀ (show (X*(X-1) : N) ≠ 0 by
      exact mul_ne_zero X_ne_zero (sub_ne_zero.mpr (fun e => by simpa using congrArg (eval (0 : K)) e))) h
  have cmp := compareLength (⊥ : Ideal B) t incN (atZero-atOne)
    (fun a => show a.val = 0 ↔ a = 0 from ⟨fun e => Subtype.ext e,by rintro rfl; rfl⟩)
    ex sur inj (atZero.prod atOne) branches.1 branches.2 (by rw [len]; simp)
  rw [bot_sup_eq,Module.length_prod,len] at cmp
  norm_num at cmp
  refine ⟨?_,?_,?_,len,cmp,?_⟩
  · change ¬ eval 0 (X : N) = eval 1 (X : N)
    simp
  · change X^2 - X = (X*(X-1) : N)
    ring
  · change eval 0 (X*(X*(X-1)) : N) = eval 1 (X*(X*(X-1)) : N)
    simp
  rw [cmp,Blowup60.degreeTwo]
  norm_num
end Node

theorem weightedTest : Trace70Lock.Weighted := @R27Trace70.weighted
theorem curveTest : Trace70Lock.CurveLaw := @R27Trace70.curveLaw

theorem target (tails : Tails) (l : LineWork tails) (r : RankWork tails) :
    Trace70Lock.Target tails := ⟨fromLine tails l,cohomology tails l r⟩

theorem uniformTest (tails : Tails) (l : LineWork tails) (r : RankWork tails) :
    Trace70Lock.Uniform tails := R27Trace70.uniform tails l r

theorem finalConsumer : Trace70Lock.Final :=
  fun h g => recovered (R27Balance69.numbers _ h.2) (R27Balance69.connected _ g)

theorem selected (l : LineWork R27Transverse67.tails67)
    (r : RankWork R27Transverse67.tails67) (g : R27Balance69.Geometry R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  recovered (R27Trace70.numbers _ l r) (R27Balance69.connected _ g) payment tv planes

theorem fibreTarget (t : Tails) (s : FibreWork t) (r : RankWork t) :
    Trace70Lock.Target t :=
  target t (lineWork t (normalWork t s)) r

theorem fibreUniform (t : Tails) (s : FibreWork t) (j : JetWork t) :
    Trace70Lock.Uniform t :=
  uniformTest t (lineWork t (normalWork t s)) (rankWork t j)

theorem fibreSelected (s : FibreWork R27Transverse67.tails67)
    (r : RankWork R27Transverse67.tails67) (g : R27Balance69.Geometry R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  recovered (R27Trace70.numbers _ (lineWork _ (normalWork _ s)) r)
    (R27Balance69.connected _ g) payment tv planes

theorem allCurves (t : Tails) : Trace70Lock.Trace t := R27Trace70.trace t

theorem rankTarget (t : Tails) (r : RankWork t) : Trace70Lock.Target t :=
  ⟨allCurves t,(rankIff t).mpr r⟩

theorem rankUniform (t : Tails) (r : RankWork t) : Trace70Lock.Uniform t :=
  uniformTest t (lineWork t (normalWork t (mapFibres t (actualWork t)))) r

theorem rankSelected (r : RankWork R27Transverse67.tails67)
    (g : R27Balance69.Geometry R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  recovered (R27Trace70.numbers _ (lineWork _ (normalWork _ (mapFibres _ (actualWork _)))) r)
    (R27Balance69.connected _ g) payment tv planes

theorem projectionTarget (t : Tails) (p : R27Rank70.ProjectionWork t) : Trace70Lock.Target t :=
  rankTarget t (R27Rank70.fromProjection t p)

theorem projectionUniform (t : Tails) (p : R27Rank70.ProjectionWork t) : Trace70Lock.Uniform t :=
  rankUniform t (R27Rank70.fromProjection t p)

theorem projectionSelected (p : R27Rank70.ProjectionWork R27Transverse67.tails67)
    (g : R27Balance69.Geometry R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  finalConsumer (projectionTarget _ p) g payment tv planes

end Trace70Apply
end
