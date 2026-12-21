import R27Exclude73Apply
import R27LogBound73Apply

/-! Loss on the original exceptional fibre. All comparisons are over the same rational plane.
The finite controls test the loss and local guards independently of sector reachability. -/
noncomputable section
namespace R27Loss77Freeze
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68 R27Marks69
open R27Degree70 R27Marked71 R27Exclude73Freeze R27Terminal63.Components
open R27Real66 (Meeting Intrinsic)
open Module (finrank)
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 10000

def localCut (v : Seat59.Place) (a : R27Pencil59.K) (j : ℕ) : Submodule ℚ R :=
  if a^j = 0 then ⊤ else v.above (-v.v (a^j) - 1)

/-- A zero old weight is harmless at positive powers. A zero new weight gives no test. -/
def Allows (v : Seat59.Place) (a b : R27Pencil59.K) : Prop :=
  a = 0 ∨ (b ≠ 0 ∧ a / b ∈ v.R)

def charge {ι W : Type} [AddCommGroup W] [Module ℚ W] (U : ι → Submodule ℚ W) :=
  finrank ℚ (LinearMap.range (R27Marked71.restrictAll U))

def gap {ι W : Type} [AddCommGroup W] [Module ℚ W] (U : ι → Submodule ℚ W) :=
  charge U + 1 < finrank ℚ W

section Levels
variable {f : R} {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y)
  (M : Meeting z τ) (B : R27Marks69.Atlas z)
local notation "A₁" => Meeting.A z τ M
local notation "S₀" => orders z τ B
local notation "g₀" => inc (f-(z.fixed.r:R))

abbrev window (j : ℕ) := (A₁).adj.W j

def cuts (j : ℕ) (i : z.fixed.D.I) : Submodule ℚ (window z τ M j) :=
  (localCut (z.fixed.D.v i) (z.fixed.C.a i) j).comap (window z τ M j).subtype

def fixedCuts (j : ℕ) (i : z.fixed.D.I) : Submodule ℚ (window z τ M j) :=
  if FixedOrder z.fixed i then cuts z τ M j i else ⊤

def fee (j : ℕ) (i : z.fixed.D.I) : ℕ :=
  finrank ℚ ((window z τ M j) ⧸ cuts z τ M j i)

/-- Relax just the positive part of the old fibre, on the actual history. -/
def relief (j : ℕ) (p : R) : Prop :=
  p = 0 ∨ ∀ i : (S₀).I,
    0 ≤ ((S₀).v i).v (inc p * (S₀).a i ^ j) + (j:ℤ) * max 0 (((S₀).v i).v g₀)

/-- No assembly, stability or composition assumption. -/
def Comparison : Prop :=
  ∀ {f : R} {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y)
    (M : Meeting z τ) (B : R27Marks69.Atlas z), Squarefree (f-(z.fixed.r:R)) →
    ∀ j : ℕ, (∀ p : R, p ∈ window z τ M j ↔ relief z τ B j p) ∧
      z.fixed.adj.W j ≤ window z τ M j ∧
      charge (cuts z τ M j) + finrank ℚ (z.fixed.adj.W j) = finrank ℚ (window z τ M j)

/-- One degree, a first-power comparison only on terminal fixed places,
or a growth bound with a separate constant for each fixed place. -/
def Escape : Prop :=
  (∃ j : ℕ, 0 < j ∧ gap (fixedCuts z τ M j)) ∨
  (∀ i, FixedOrder z.fixed i → cuts z τ M 1 i = ⊤) ∨
  (Intrinsic z ∧ ∀ i, FixedOrder z.fixed i → ∃ c : ℕ, ∀ j : ℕ, 0 < j → fee z τ M j i ≤ c*j)

/-- The same nonzero polynomial fails on an actual positive branch and on
a terminal place for every positive power and every later meeting. -/
def Collision (γ : ℕ) : Prop :=
  (0 < γ → Intrinsic z) ∧
  ∃ (p : R) (k : z.fixed.D.I) (u v : (S₀).I),
    p ≠ 0 ∧ FixedOrder z.fixed k ∧ z.fixed.C.a k ≠ 0 ∧
    fixedAt (S₀) u ∧ fixedAt (S₀) v ∧ ((S₀).v u).v g₀ < 0 ∧ 0 < ((S₀).v v).v g₀ ∧
    (0 < γ → 1 < ((S₀).v v).v g₀) ∧
    locus z.y v ⊆ fibre z.y z.free z.fixed.r ∧
    (∀ i, ((S₀).v v).R ≠ (z.fixed.D.v i).R) ∧
    (∀ N : Meeting z τ, ∀ q ∈ window z τ N 1,
      (∀ i, inc q / inc p ∈ (z.fixed.D.v i).R) ∧
      (∀ i, inc q / inc p ∈ ((S₀).v i).R)) ∧
    (∀ N : Meeting z τ, (Meeting.A z τ N).C.a k = 0 ∨
      (z.fixed.D.v k).v (z.fixed.C.a k) < (z.fixed.D.v k).v ((Meeting.A z τ N).C.a k)) ∧
    ∀ j : ℕ, 0 < j →
      inc (p^j) * (S₀).a v ^ j ∉ ((S₀).v v).R ∧
      inc (p^j) * z.fixed.C.a k ^ j ∉ (z.fixed.D.v k).R ∧
      ∀ N : Meeting z τ, p^j ∈ window z τ N j ∧ 0 < fee z τ N j k

end Levels

def Forced : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal R27Composed67.tails67) s t f hst hd hi hu ns arc)
    let P := pencil target z
    let tr := nonconstant (domainRegular f _ ns).1
    letI := (P.finite tr).fintype
    ¬ Multiplicative f → Composed z.fixed →
    ∀ (τ : Trace z.y) (B : R27Marks69.Atlas z) (γ : ℕ),
      R27Degree70.Stable z τ B P tr γ → Collision z τ B γ

def Provider : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal R27Composed67.tails67) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
    RigidPole z.fixed → ¬ Multiplicative f →
    PositiveFibre z → ∃ (τ : Trace z.y) (M : Meeting z τ), Escape z τ M

def Target : Prop := Comparison ∧ Forced ∧ (Provider → Exceptional)

theorem consumer (work : R27Loss77Freeze.Target) (supply : Provider) :
    Exceptional ∧ R27Marked71Apply.Exclusion ∧ Degree70Apply.Tests ∧
    GeometricInput R27Composed67.tails67 ∧
    (TVSpec → R27Real66.Residual R27Composed67.tails67 → PolynomialValues.Statement) := by
  have h := work.2.2 supply
  have tests := R27Exclude73Apply.restored h
  have pay := R27Marks69.geometric (Degree70Apply.equivalence.mp tests)
  exact ⟨h,R27Exclude73Apply.exactRemainder.mp h,tests,pay,R27LogBound73Apply.application pay⟩

section Controls
abbrev Three := ℚ × ℚ × ℚ
def x : Three →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ (ℚ × ℚ)
def y : Three →ₗ[ℚ] ℚ := (LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))
def repeatX : Bool → Submodule ℚ Three := fun _ => LinearMap.ker x
def apart : Bool → Submodule ℚ Three := fun b => if b then LinearMap.ker y else LinearMap.ker x

theorem dimThree : finrank ℚ Three = 3 := by
  change finrank ℚ (ℚ × ℚ × ℚ) = 3
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self]

theorem size {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (L : Three →ₗ[ℚ] V) (h : Function.Surjective L) :
    finrank ℚ (LinearMap.ker L) + finrank ℚ V = 3 := by
  have e := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top,dimThree,add_comm] at e
  exact e

theorem sides : ∀ b, finrank ℚ (Three ⧸ repeatX b) = 1 ∧ finrank ℚ (Three ⧸ apart b) = 1 := by
  have a := size x (fun r => ⟨(r,0,0),rfl⟩)
  have b := size y (fun r => ⟨(0,r,0),rfl⟩)
  rw [Module.finrank_self] at a b
  have u := (LinearMap.ker x).finrank_quotient_add_finrank
  have v := (LinearMap.ker y).finrank_quotient_add_finrank
  rw [dimThree] at u v
  intro i
  cases i
  · change finrank ℚ (Three ⧸ LinearMap.ker x) = 1 ∧ finrank ℚ (Three ⧸ LinearMap.ker x) = 1
    omega
  change finrank ℚ (Three ⧸ LinearMap.ker x) = 1 ∧ finrank ℚ (Three ⧸ LinearMap.ker y) = 1
  omega

theorem both (L : Bool → Submodule ℚ Three) :
    LinearMap.ker (R27Marked71.restrictAll L) = L false ⊓ L true := by
  ext w
  rw [LinearMap.mem_ker,Submodule.mem_inf]
  constructor
  · intro h
    have each (b : Bool) : (L b).mkQ w = 0 := congrFun h b
    simp only [← LinearMap.mem_ker,Submodule.ker_mkQ] at each
    exact ⟨each false,each true⟩
  rintro ⟨a,b⟩
  funext i
  change (L i).mkQ w = 0
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  cases i
  · exact a
  exact b

theorem legal : gap repeatX ∧ charge repeatX = 1 ∧
    finrank ℚ (repeatX false ⊓ repeatX true : Submodule ℚ Three) = 2 ∧
    ∃ u v : Three, LinearIndependent ℚ ![u,v] ∧ ∀ i, u ∈ repeatX i ∧ v ∈ repeatX i := by
  have a := size x (fun r => ⟨(r,0,0),rfl⟩)
  rw [Module.finrank_self] at a
  have h := ranks repeatX
  rw [both,dimThree] at h
  have k : (repeatX false ⊓ repeatX true : Submodule ℚ Three) = LinearMap.ker x := inf_idem _
  rw [k] at h ⊢
  unfold gap charge
  rw [dimThree]
  refine ⟨by omega,by omega,by omega,(0,1,0),(0,0,1),?_,fun _ => ⟨rfl,rfl⟩⟩
  apply linearIndependent_fin2.mpr
  refine ⟨fun e => (one_ne_zero : (1:ℚ) ≠ 0) (congrArg (fun p : Three => p.2.2) e),fun c e => ?_⟩
  have eq : c * (0:ℚ) = 1 := congrArg (fun p : Three => p.2.1) e
  simp at eq

theorem near : ¬gap apart ∧ charge apart + 1 = finrank ℚ Three ∧
    finrank ℚ (apart false ⊓ apart true : Submodule ℚ Three) = 1 ∧
    ¬∃ u v : Three, LinearIndependent ℚ ![u,v] ∧ ∀ i, u ∈ apart i ∧ v ∈ apart i := by
  have a := size (x.prod y) (fun r => ⟨(r.1,r.2,0),rfl⟩)
  simp only [Module.finrank_prod,Module.finrank_self] at a
  have k : (apart false ⊓ apart true : Submodule ℚ Three) = LinearMap.ker (x.prod y) := by
    rw [LinearMap.ker_prod]
    rfl
  have h := ranks apart
  rw [both,k,dimThree] at h
  rw [k]
  unfold gap charge
  rw [dimThree]
  refine ⟨by omega,by omega,by omega,?_⟩
  rintro ⟨u,v,li,mem⟩
  let W := LinearMap.ker (x.prod y)
  have m : u ∈ W ∧ v ∈ W := by
    rw [show W = _ from k.symm]
    exact ⟨⟨(mem false).1,(mem true).1⟩,⟨(mem false).2,(mem true).2⟩⟩
  have l : LinearIndependent ℚ ![(⟨u,m.1⟩ : W),⟨v,m.2⟩] :=
    LinearIndependent.of_comp W.subtype (by
      have e : W.subtype ∘ ![(⟨u,m.1⟩ : W),⟨v,m.2⟩] = ![u,v] := by
        funext i
        fin_cases i <;> rfl
      rw [e]
      exact li)
  have b := l.fintype_card_le_finrank
  rw [Fintype.card_fin] at b
  unfold W at b
  omega

theorem boundary :
    (∀ b, finrank ℚ (Three ⧸ repeatX b) = 1 ∧ finrank ℚ (Three ⧸ apart b) = 1) ∧
    charge apart + 1 ≤ finrank ℚ Three ∧ ¬gap apart ∧
    1 + 1 + 1 = finrank ℚ Three ∧ gap repeatX :=
  ⟨sides,near.2.1.le,near.1,dimThree.symm,legal.1⟩

open Seat59.Old in
theorem zeroFactor :
    let v := line
    let u := inc (MvPolynomial.X 0)
    Allows v u u ∧ Allows v 0 u ∧ Allows v 0 0 ∧ ¬ Allows v u 0 ∧
    u / 0 ∈ v.R ∧ inc (1:R) * (0:R27Pencil59.K)^1 ∈ v.R ∧ inc (1:R) * u^1 ∉ v.R ∧
    inc (MvPolynomial.X 0) * (0:R27Pencil59.K)^0 ∉ v.R := by
  intro v u
  have n : u ≠ 0 := Seat59.inc_ne (MvPolynomial.X_ne_zero _)
  have bad : u ∉ v.R := (Seat59.Old.control 0).1
  refine ⟨.inr ⟨n,by rw [div_self n]; exact one_mem _⟩,.inl rfl,.inl rfl,
    fun h => (h.resolve_left n).1 rfl,by simp,by simp,?_,?_⟩
  · rw [map_one,one_mul,pow_one]; exact bad
  rw [pow_zero,mul_one]; exact bad

end Controls
end R27Loss77Freeze
end
