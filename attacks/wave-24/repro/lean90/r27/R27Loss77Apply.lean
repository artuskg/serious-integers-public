import R27Loss77

/-! Applications at the chosen level. The two sides of the actual fibre
have different tests. A positive cut uses the old weight. A pole cut
uses that weight multiplied by the actual equation. -/
noncomputable section
namespace R27Loss77Apply
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68 R27Marks69
open R27Degree70 R27Marked71 R27Exclude73Freeze
open R27Real66 (Meeting Intrinsic)
open R27Loss77Freeze (window cuts fixedCuts charge fee localCut Collision Provider)
open Module (finrank)
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 10000

section Dual
variable {f : R} {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y)
    (M : Meeting z τ) (B : R27Marks69.Atlas z)
local notation "S₀" => orders z τ B
local notation "g₀" => inc (f-(z.fixed.r:R))

def positiveCuts (j : ℕ) (i : (S₀).I) : Submodule ℚ (window z τ M j) :=
  if fixedAt (S₀) i ∧ 0 < ((S₀).v i).v g₀ then
    (localCut ((S₀).v i) ((S₀).a i) j).comap (window z τ M j).subtype
  else ⊤

def poleCuts (j : ℕ) (i : (S₀).I) : Submodule ℚ (window z τ M j) :=
  if fixedAt (S₀) i ∧ ((S₀).v i).v g₀ < 0 then
    (localCut ((S₀).v i) (g₀ * (S₀).a i) j).comap (window z τ M j).subtype
  else ⊤

theorem positiveKernel (sf : Squarefree (f-(z.fixed.r:R))) {j : ℕ} (hj : 0 < j) :
    LinearMap.ker (R27Marked71.restrictAll (positiveCuts z τ M B j)) =
    LinearMap.ker (R27Marked71.restrictAll (fixedCuts z τ M j)) := by
  ext w
  rw [R27Loss77.jointTest,R27Loss77.fixedReduction z τ M B sf hj]
  constructor
  · intro h i fi hi
    have e := h i
    unfold positiveCuts at e
    rw [ite_eq_left (And.intro fi hi)] at e
    exact (R27Loss77.memCut _ _ _ w.val).mp e
  intro h i
  rw [positiveCuts]
  split
  · next hi => exact (R27Loss77.memCut _ _ _ w.val).mpr (h i hi.1 hi.2)
  exact Submodule.mem_top

/-- At the opposite end a successful test would give a genuine section
divisible by f-r after multiplication by a single saturation factor. -/
theorem missingPole (pos : 0 < f.totalDegree) (rigid : RigidPole z.fixed)
    {j : ℕ} (hj : 0 < j) {q : R} (nq : q ≠ 0) (later : R27Loss77Freeze.relief z τ B j q) :
    ∃ i, fixedAt (S₀) i ∧ ((S₀).v i).v g₀ < 0 ∧
      inc q * (g₀ * (S₀).a i)^j ∉ ((S₀).v i).R := by
  by_contra! ok
  have ng := Seat59.inc_ne z.fixed.genuine
  have test : ∀ i, fixedAt (S₀) i →
      inc ((g0 z.fixed)^j*q) * (S₀).a i^j ∈ ((S₀).v i).R := by
    intro i fi
    rw [map_mul,map_pow,mul_comm _ (inc q),mul_assoc,← mul_pow]
    by_cases e : ((S₀).v i).v g₀ < 0
    · exact ok i fi e
    let v := (S₀).v i
    let a := (S₀).a i
    have ha : a ≠ 0 := EndCharts64.all_ne z.y B.C B.plane τ i
    have h := later.resolve_left nq i
    rw [max_eq_right (le_of_not_gt e)] at h
    change inc q * (g₀ * a)^j ∈ v.R
    rw [mul_pow,mul_comm ((g₀)^j),← mul_assoc]
    apply (v.regular _).mpr
    right
    rw [v.product (mul_ne_zero (Seat59.inc_ne nq) (pow_ne_zero _ ha)) (pow_ne_zero _ ng),
      v.power ng]
    exact h
  obtain ⟨m,r,nr,_,H⟩ := saturate (S₀) test
  apply (rigidIff z.fixed).mp rigid
  apply (poleCriterion z.fixed pos).mp
  refine ⟨j+m,(g0 z.fixed)^(j-1)*q*r,by omega,
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ z.fixed.genuine) nq) nr,?_⟩
  rw [← mul_assoc,← mul_assoc,← pow_succ',Nat.sub_add_cancel hj]
  exact H

theorem poleKernel (sf : Squarefree (f-(z.fixed.r:R))) (pos : 0 < f.totalDegree)
    (rigid : RigidPole z.fixed) {j : ℕ} (hj : 0 < j) :
    LinearMap.ker (R27Marked71.restrictAll (poleCuts z τ M B j)) = ⊥ := by
  apply eq_bot_iff.mpr
  intro w hw
  change w = 0
  apply Subtype.ext
  by_contra nz
  obtain ⟨i,fi,down,bad⟩ := missingPole z τ B pos rigid hj (q := w.val) nz
    ((R27Loss77.reliefIff z τ M B sf j w.val).mp w.property)
  have h := (R27Loss77.jointTest _ w).mp hw i
  unfold poleCuts at h
  rw [ite_eq_left (And.intro fi down)] at h
  exact bad ((R27Loss77.memCut _ _ _ w.val).mp h)

/-- The maps have the same domain. Their ranks differ by exactly the
old rank. No identification of the quotient targets is made. -/
theorem twoRanks (sf : Squarefree (f-(z.fixed.r:R))) (pos : 0 < f.totalDegree)
    (comp : Composed z.fixed) (rigid : RigidPole z.fixed) {j : ℕ} (hj : 0 < j) :
    charge (positiveCuts z τ M B j) = charge (cuts z τ M j) ∧
    charge (poleCuts z τ M B j) = finrank ℚ (window z τ M j) ∧
    charge (positiveCuts z τ M B j) + finrank ℚ (z.fixed.adj.W j) =
      charge (poleCuts z τ M B j) := by
  let _ := R27Loss77.finiteW (Meeting.A z τ M) j
  have a := ranks (positiveCuts z τ M B j)
  have b := ranks (poleCuts z τ M B j)
  rw [positiveKernel z τ M B sf hj,R27Loss77.fixedKernel z τ M pos comp rigid hj] at a
  rw [poleKernel z τ M B sf pos rigid hj,finrank_bot,add_zero] at b
  have eq : charge (positiveCuts z τ M B j) = charge (cuts z τ M j) :=
    Nat.add_right_cancel (a.trans (ranks (cuts z τ M j)).symm)
  refine ⟨eq,b,?_⟩
  rw [eq,show charge (poleCuts z τ M B j) = _ from b]
  exact (R27Loss77.comparison z τ M B sf j).2.2

theorem doublePole (pos : 0 < f.totalDegree) (rigid : RigidPole z.fixed)
    {q : R} (nq : q ≠ 0) (paid : R27Exclude73.Paid z τ B 0 q) :
    ∃ i, fixedAt (S₀) i ∧ ((S₀).v i).v g₀ < -1 := by
  obtain ⟨i,fi,down,bad⟩ := missingPole z τ B pos rigid (by decide : 0 < 1) nq
    (R27Loss77.paidRelief z τ B (by decide) paid)
  refine ⟨i,fi,?_⟩
  by_contra! lo
  have h := paid i nq
  rw [max_eq_left down.le] at h
  have na : (S₀).a i ≠ 0 := EndCharts64.all_ne z.y B.C B.plane τ i
  apply bad
  rw [pow_one,mul_left_comm]
  apply (((S₀).v i).regular _).mpr
  right
  rw [((S₀).v i).product (Seat59.inc_ne z.fixed.genuine)
    (mul_ne_zero (Seat59.inc_ne nq) na)]
  change 0 ≤ ((S₀).v i).v g₀ + ((S₀).v i).v (inc q * (S₀).a i)
  omega

end Dual

/-- In particular the positive-index branch requires a multiple pole as
well as a multiple positive component. The pole needs no composition input
once rigidity and a positive stable index are given. -/
theorem simultaneous :
    ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal R27Composed67.tails67) s t f hst hd hi hu ns arc)
    let P := pencil target z
    let tr := nonconstant (domainRegular f _ ns).1
    letI := (P.finite tr).fintype
    ¬ Multiplicative f → Composed z.fixed →
    ∀ (τ : Trace z.y) (B : R27Marks69.Atlas z) (γ : ℕ),
      R27Degree70.Stable z τ B P tr γ →
      Collision z τ B γ ∧ (0 < γ →
        (∃ i, fixedAt (orders z τ B) i ∧
          ((orders z τ B).v i).v (inc (f-(z.fixed.r:R))) < -1) ∧
        ∃ k, FixedOrder z.fixed k ∧ ∀ c : ℕ, ∃ j : ℕ, 0 < j ∧
          ∀ N : Meeting z τ, c*j < fee z τ N j k) := by
  intro s t f hs hd hi hu ns arc z P tr neg comp τ B γ st
  let _ := (P.finite tr).fintype
  have hit := R27Loss77.forced s t f hs hd hi hu ns arc neg comp τ B γ st
  refine ⟨hit,fun hg => ?_⟩
  have pos : 0 < f.totalDegree := by omega
  have reg := domainRegular f _ ns
  have sf : Squarefree (f-(z.fixed.r:R)) := (show Prime (f-(z.fixed.r:R)) from
    by simpa using primeLevel hs arc z.fixed.r).squarefree
  obtain ⟨j,l,path⟩ := R27Adjoint69.paths pos z.y z.valid
  have rigid := (R27Exclude73.exceptionalAt z τ B tr hs hd reg arc neg comp st path).1
  have ord := (R27Reached71.deficits z τ B tr pos reg st path).1
  obtain ⟨q,nq,paid⟩ := R27Exclude73.ordinarySection z τ B hd
    (R27Exclude73.families z τ B sf hd path).1 (by omega)
  exact ⟨doublePole z τ B pos rigid nq paid,R27Loss77.uniformExpense z τ sf pos comp rigid (hit.1 hg)⟩

theorem restored (supply : Provider) :
    Exceptional ∧ R27Marked71Apply.Exclusion ∧ Degree70Apply.Tests ∧
    GeometricInput R27Composed67.tails67 ∧
    (TVSpec → R27Real66.Residual R27Composed67.tails67 → PolynomialValues.Statement) :=
  R27Loss77Freeze.consumer R27Loss77.work supply

theorem payment (supply : Provider) : GeometricInput R27Composed67.tails67 :=
  (restored supply).2.2.2.1

theorem strongest (supply : Provider) (tv : TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  (restored supply).2.2.2.2 tv planes

end R27Loss77Apply
end
