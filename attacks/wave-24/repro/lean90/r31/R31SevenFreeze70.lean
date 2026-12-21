import R31SevenData70
import R31PlaneDriver69
import R31ModelTests69
import R31ModelApply69
import Tail69Use

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Seven70.Freeze
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Plane68 R31Rows69
open R31Repair67 (Sq)
open R31Image68 (rel Laurent sectionAt Restricts ReducedChart trim)
open R31Model69 (Strict scalar column poly)
def Literal : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → dimQ (ask a) = 3 → ¬ Sq req → ¬ SmallBox req →
    let o := observed req
    letI := o.fld
    Actual o.α (ask a) → readP o.α (ask a).2.2.2.1.1 ≠ 0 →
    (∀ c, readP o.α (graphP (ask a)) = cuspPoly o.K c → Prepared o.α (ask a) c →
      FinishWith o.α (ask a) (pointRows o.K (ask a) c)) ∧
    ((∀ c, readP o.α (graphP (ask a)) ≠ cuspPoly o.K c) →
      ∃ W : Rows o.K (ask a), PowerRow (ask a) W ∧ OrderedCharts o.α (ask a) W)

def Legal : Prop :=
  ∃ d : Datum, live d = true ∧ 0 < period56 d ∧
    let a := seedState d 0
    Away a ∧ (¬ ∃ j, j ∈ execute silent (serve service) discriminant a) ∧
    ∃ req : Required silent a, Bad req ∧ dimQ (ask a) = 3 ∧ ¬ Sq req ∧ ¬ SmallBox req ∧
      let o := observed req
      letI := o.fld
      Actual o.α (ask a) ∧ readP o.α (ask a).2.2.2.1.1 ≠ 0

def Near : Prop :=
  R31Plane68.LegalCase ∧ R31Plane69Private.Arcs ∧ R31Model69.Near ∧ R31Plane69Private.NoChart

def StressCases : Prop :=
  (∃ (L : Type) (_ : Field L) (β : L) (u : Bool → Request),
    ∀ c, Actual β (u c) ∧ dimQ (u c) = 3 ∧ readP β (graphP (u c)) = cuspPoly L c ∧
      Prepared β (u c) c ∧ (pointRows L (u c) c).length = 4) ∧
  R31Plane69Private.SplitCentre ∧
  (∀ x y t : ℂ, pointIdeal true 1 x y t =
    Ideal.span ({t,x-Complex.I,y-1} : Set ℂ) * Ideal.span ({t,x+Complex.I,y-1} : Set ℂ)) ∧
  (∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E) (_ : FiniteDimensional ℚ E) (x : E),
      x^2+1 = 0 ∧ (2*x)*(-x/2) = 1 ∧ Module.finrank ℚ E = 2 ∧
      Fintype.card (E →ₐ[ℚ] AlgebraicClosure ℚ) = 2 ∧
      Move (before true) (after true) ∧ R31Centres67.cost (before true) - R31Centres67.cost (after true) = 4)

/-- Field points alone miss the cusp normalization. -/
def CuspTest : Prop :=
  (∀ (k : Type) [Field k] (x y : k), x^2 = y^2 → x^3 = y^3 → x = y) ∧
  (let x : Small ℚ 1 := X 0
   let e : Small ℚ 2 →ₐ[ℚ] Small ℚ 1 := aeval ![x^2,x^3]
   e.toRingHom.Finite ∧ ¬ Function.Surjective e)

def LineTest : Prop :=
  let J : Ideal (Small ℚ 1) := RingHom.ker (MvPolynomial.eval (fun _ : Fin 1 => (1:ℚ)))
  Five J ∧ ∃ U : List (Fin 1 → ℚ), U.length = 6 ∧ Avoid J U ∧
    ∃ (r : ℕ) (R D : ℕ → Small ℚ 1), D 0 = 1 ∧
      finiteProjection J U (Small ℚ 1) r 1 R D ∧ generated ℚ (Small ℚ 1) r 1 R D

def Kernel : Prop :=
  ∀ {K T : Type} [Field K] [CommRing T] {m : ℕ} (c : K →+* T) (z : ℕ → T)
    (w : T) (I : Ideal (Small K m)), Restricts c z w I ↔ I = RingHom.ker (normalized m c z w)
def Clearing : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {α : K} {σ : K →+* ℂ} {q : Request},
    InputData σ α q → dimQ q = 3 → ∀ (β : Laurent α q) (L : List (Laurent α q)),
    IsUnit β → ∃ G : Rows K q, G.length = L.length + 1 ∧ PowerRow q G ∧ Cleared α q β L G
def AllRows : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {α : K} {σ : K →+* ℂ} {q : Request},
    InputData σ α q → dimQ q = 3 → ∀ H : Rows K q,
    ∀ (β : Laurent α q) (L : List (Laurent α q)), IsUnit β →
    Charts α q (blocks α q H (β :: L)) (generated K) →
    ∃ G : Rows K q, G.length = L.length + 1 ∧ Cleared α q β L G ∧ Output α q H G
def Six : Prop :=
  ∀ {K : Type} [Field K] [Infinite K] {n : ℕ} (J : Ideal (Small K n)),
    Five J → ∃ U : List (Fin n → K), U.length = 6 ∧ Avoid J U
def Immersion : Prop :=
  ∀ {K : Type} [Field K] {n : ℕ} {J : Ideal (Small K n)} {U : List (Fin n → K)},
    Avoid J U → ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra K A] (r l : ℕ) (R D : ℕ → A),
    finiteProjection J U A r l R D → generated K A r l R D
def Seven : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {α : K} {σ : K →+* ℂ} {q : Request},
    InputData σ α q → dimQ q = 3 → ∀ H : Rows K q, Incidence α q H →
    ∃ G : Rows K q, G.length = 7 ∧ Output α q H G

def Transfer : Prop := Guarded @Embedded → Need
def Compression : Prop := Guarded @Incidence → Bounded ∧ Need
def Terminal : Prop := SplitFallback → HighRoots → HighChildren → solveSpec →
  R31ShiftFreeze66.Full ∧ SkolemPositivity.Statement
def Complete : Prop :=
  SurfaceInput ∧ Outside ∧ Terminal ∧
  (R31Image68.OnRoots @R31Model69.AtModification →
   R31Image68.OnChildren @R31Model69.AtModification → R31Tail69.Supply → solveSpec →
   SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full)
def Target : Prop := Kernel ∧ Clearing ∧ AllRows ∧ Six ∧ Immersion ∧ Seven ∧ Transfer ∧ Compression
def Final : Prop := Guarded @Incidence → Bounded ∧ Need ∧ Complete
def Direct : Prop := Guarded @Embedded → Need ∧ Complete

theorem useNeed (h : Need) : Complete :=
  let out := R31Rows69.assemble h
  ⟨out.1,out.2,R31Rows69.applyRows h,
    fun roots children tail => R31Model69.Apply.combined roots children out.2
      (R31Tail69.remaining tail)⟩
theorem useTarget (h : Target) : Final :=
  fun geom =>
    let both := h.2.2.2.2.2.2.2 geom
    ⟨both.1,both.2,useNeed both.2⟩

#check (fun h : Literal => (h : Need))
#check (fun h : Need => (h : Literal))
#check (useNeed : Literal → Complete)
#check (useTarget : Target → Final)
#check (R31Rows69.assemble : Literal → SurfaceInput ∧ Outside)
#check (R31Rows69.applyRows : Literal → Terminal)
#check R31PlaneDriver69.controls
#check R31PlaneDriver69.examples
#check R31Plane68.quadraticOrbit
#check R31Rows69.noChart
#check R31Model69.Tests.near
#check R31Model69.Apply.combined
#check R31Tail69.remaining
#check (R31NewtonJoin68.newton : R31Faces66.NewtonStep)
#check (R31Shift66.otherMoving : R31Join65.OtherMoving)
#check (R31Shift66.atOne : R31Join65.NineInput)
set_option pp.universes true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
#print Literal
#print Need
#print Missing
#print OrderedCharts
#print FinishWith
#print Prepared
#print Guarded
#print Embedded
#print Incidence
#print Five
#print Charts
#print finiteProjection
#print Secants
#print Tangents
#print Strict
#print ExactCharts
#print Output
#print Widths
#print Bounded
#print Legal
#print Near
#print StressCases
#print LineTest
#print CuspTest
#print Kernel
#print Clearing
#print AllRows
#print Six
#print Immersion
#print Seven
#print Transfer
#print Compression
#print Target
#print Terminal
#print Complete
#print Final
#print Direct
#print useNeed
#print axioms useNeed
#print useTarget
#print axioms useTarget
#print R31Centres67.SplitFallback
#print R31Centres67.HighRoots
#print R31Centres67.HighChildren
#print R31Tail69.Supply
#print R31Model69.Modification
#print R31Image68.OnRoots
#print R31Image68.OnChildren
#print solveSpec
#print R31ShiftFreeze66.Full
end R31Seven70.Freeze
end

/- Isolated interface lookup for the finite algebra and dimension arguments.
   No item in this output supplies a proof of the target. -/
open Lean in
#eval show MetaM Unit from do
  let names := ["Ideal.finite_minimalPrimes_of_isNoetherianRing",
    "Ideal.exists_minimalPrimes_le","Ideal.exists_minimalPrimes_le_of_le",
    "Ideal.mem_minimalPrimes","Ideal.Quotient.mk_ker","Ideal.Quotient.mk_surjective",
    "Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain",
    "Ideal.Quotient.mk_eq_mk_iff_sub_mem","Submodule.exists_le_coatom",
    "eq_top_or_exists_le_coatom","Submodule.mem_sup","Submodule.mem_span_singleton",
    "Submodule.smul_mem_pointwise_smul","Module.Finite.of_surjective",
    "Module.Finite.of_restrictScalars_finite","Module.Finite.tensorProduct",
    "Module.Finite.of_injective","isNoetherian_of_tower","isNoetherian_of_fg_of_noetherian",
    "isNoetherianRing_of_finite","isNoetherianRing_of_finite_type",
    "isNoetherianRing_of_finiteModule","Module.Finite.of_basis","IsNoetherian.noetherian",
    "Algebra.TensorProduct.includeLeft","Algebra.TensorProduct.includeRight",
    "Algebra.TensorProduct.includeLeft_apply","Algebra.TensorProduct.includeRight_apply",
    "TensorProduct.lift","TensorProduct.lift.tmul","TensorProduct.smul_tmul",
    "TensorProduct.tmul_smul","TensorProduct.smul_tmul'","Algebra.TensorProduct.tmul_mul_tmul",
    "Algebra.TensorProduct.isNoetherianRing","Algebra.TensorProduct.finite",
    "RingHom.Finite","RingHom.Finite.toModuleFinite","RingHom.finite_algebraMap",
    "RingHom.toAlgebra","RingHom.algebraMap_toAlgebra","RingHom.smul_toAlgebra",
    "RingHom.kerLift_injective","IsLocalization.Away.mul_invSelf","IsLocalization.surj",
    "IsLocalization.map_units","IsUnit.mul_right_cancel","IsUnit.mul_left_cancel",
    "Submodule.span_induction","Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup",
    "Ideal.Quotient.field","Ideal.IsMaximal.isPrime","Ideal.Quotient.eq",
    "List.map_congr_left","List.map_congr","List.getElem?_map","List.length_flatMap",
    "Set.Finite.exists_notMem","Set.Finite.exists_notMem_of_infinite","Set.Subsingleton.finite",
    "Set.Finite.biUnion","Finset.exists_notMem","Finset.exists_notMem_of_infinite",
    "Finset.sum_sub_distrib","map_sum","IsLocalization.Away.surj",
    "IsNoetherianRing.isNoetherian","RingHom.ker_isPrime","RingHom.ker_algebraMap",
    "Ideal.under_def","Ideal.mem_comap","MvPolynomial.eval₂Hom_X'",
    "IsLocalization.Away.isUnit_of_injective","List.map_inj_left","List.map_prod",
    "Algebra.lsmul","Algebra.linearMap","LinearMap.mul'","LinearMap.mul",
    "LinearMap.mulLeft","LinearMap.toSpanSingleton","LinearMap.mk₂","LinearMap.mk₂_apply",
    "Algebra.TensorProduct.tmul_eq_tmul_of_algebraMap_eq","TensorProduct.tmul_smul",
    "isNoetherian_of_tower","RingHom.Finite.of_surjective","Module.Finite.trans",
    "RingHom.finite_def","IsNoetherianRing","IsNoetherianRing.of_finite",
    "Module.Finite.of_restrictScalars_finite","Module.Finite.of_surjective",
    "Module.Finite.of_basis","Module.Finite.of_span_eq_top","Module.Finite.of_isNoetherian",
    "Ideal.ker_quotient_mk","Ideal.Quotient.mk_ker","RingHom.ker_kerLift",
    "IsLocalization.Away.algebraMap_isUnit","IsLocalization.Away.surj",
    "Finite.exists_infinite_fiber","Set.Subsingleton.finite","Set.exists_notMem_of_finite",
    "Submodule.span_singleton_le_iff_mem","Set.Finite.toFinset","Ideal.mem_minimalPrimes",
    "Algebra.TensorProduct.includeLeftRingHom","Algebra.TensorProduct.includeRightRingHom",
    "Module.Finite.of_injective","Algebra.TensorProduct.mk","Algebra.TensorProduct.lift",
    "RingHom.ker_isMaximal_of_surjective","Ideal.Quotient.mk_surjective",
    "IsNoetherianRing.of_finite","Module.Finite.iff_addMonoidHom_finite",
    "Module.Finite.of_restrictScalars_finite","Module.Finite.of_surjective",
    "isNoetherian_of_tower","isNoetherianRing_of_finite","isNoetherian_of_fg_of_noetherian","Module.Finite.iff_fg",
    "Ideal.Quotient.mkₐ","Ideal.Quotient.mk_eq_mk_iff_sub_mem","Ideal.Quotient.mk_eq_mk",
    "Ideal.Quotient.eq_zero_iff_mem","RingHom.ext","IsScalarTower.toAlgHom"]
  let env ← getEnv
  for s in names do
    if let some ci := env.find? s.toName then
      IO.println s!"API {s} {← Meta.ppExpr ci.type}"
    else IO.println s!"ABSENT {s}"
