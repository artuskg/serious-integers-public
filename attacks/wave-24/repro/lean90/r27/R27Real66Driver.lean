import R27Real66Freeze
import R27Real66

noncomputable section
namespace R27Real66.Controls
open R27Real66.Frozen Area58 Filter Row27 R27Plane65
open scoped Topology Classical
set_option maxHeartbeats 2400000

def axis : Axes := ⟨true,false⟩
def centre (x : ℝ) : XY := (x,0)
def affine (r : ℝ) (q : XY) : XY := (q.1-r,q.1+q.2)
def g (r : ℝ) := affine r ∘ (turn ∘ id)
def J (p : XY) := 1 * (turnJ p.1 * 1)
def sample (r : ℝ) (z : Plane) : XY := ((diagPt z).1-r,(diagPt z).2)
def point (z : Plane) := centre (diagPt z).1⁻¹

theorem word (r x : ℝ) : Word axis (centre x) (g r) J := by
  have first : AxisUnit axis (centre x) (fun p : XY => (id p).1) :=
    ⟨fun _ => 1,1,0,continuousAt_const,one_ne_zero,
      Eventually.of_forall fun p _ => by simp [axis,Axes.a,ax]⟩
  have h : elementary (affine r) 1 := by
    refine ⟨one_ne_zero,fun q => (q.1+r,q.2-(q.1+r)),fun _ => mat 1 0 1 1,
      fun q => ⟨by simp [affine],?_,by norm_num [matDet]⟩⟩
    have e : affine r = (fun p => mat 1 0 1 1 p - (r,0)) := by
      ext <;> simp [affine,mat]
    rw [e]
    exact (mat _ _ _ _).hasFDerivAt.sub_const _
  exact .post (.inv .base first) h

theorem Xpos (z : Plane) : 0 < (diagPt z).1 := by
  change 0 < (z.1:ℝ)^2+1
  positivity

theorem atlasFor (r : ℝ) (T : Tests)
    (read : ∀ x : ℝ, ∀ i, Cleared axis (centre x) (T i ∘ g r)) :
    Atlas (sample r) (fun z => (diagPt z).1) T := by
  let C := ↥(Set.Icc (0:ℝ) 1)
  let l : Plane → C := fun z => ⟨(diagPt z).1⁻¹,(inv_pos.mpr (Xpos z)).le,
    inv_le_one_of_one_le₀ (show 1 ≤ (diagPt z).1 by simp [diagPt]; positivity)⟩
  let u : C → XY := fun x => centre x.val
  refine ⟨C,inferInstance,inferInstance,l,fun x => ?_⟩
  obtain ⟨B,e,d,h⟩ := window (p := sample r) (W := fun z => (diagPt z).1)
    (word r x.val) (ρ := fun _ => 1) continuousAt_const (read x.val) point
  refine ⟨B,u,?_,e.symm,Eventually.of_forall fun y k eq => ⟨?_,?_⟩⟩
  · unfold u centre; fun_prop
  · apply h k
    · exact ⟨inv_ne_zero (Xpos k).ne',one_ne_zero⟩
    · simp [g,point,turn,affine,sample,diagPt,centre]
    have n := (Xpos k).ne'
    simp [volume,J,point,centre,turnJ,axis,Axes.a,ax,n,abs_of_pos (Xpos k)]
  rw [d,← eq]
  rfl

theorem poleY (r x : ℝ) : Cleared axis (centre x) (Prod.snd ∘ g r) := by
  refine Or.inr ⟨1,0,fun t => 1+t.1*t.2,by fun_prop,by simp [centre],?_⟩
  refine Eventually.of_forall fun t ok => ?_
  have nz : t.1 ≠ 0 := ok.1
  simp [axis,Axes.a,ax,g,affine,turn,mul_comm]
  rw [mul_add,mul_inv_cancel₀ nz]

theorem axisRead (x : ℝ) (i : Fin 3) :
    Cleared axis (centre x) (axesTests cancel i ∘ g 0) := by
  fin_cases i
  · change Cleared _ _ (Prod.fst ∘ g 0)
    refine Or.inr ⟨1,0,fun _ => 1,continuousAt_const,one_ne_zero,?_⟩
    refine Eventually.of_forall fun t ok => ?_
    have nz : t.1 ≠ 0 := ok.1
    simp [axis,Axes.a,ax,g,affine,turn,nz]
  · exact poleY _ _
  change Cleared _ _ (cancel ∘ g 0)
  exact Or.inl ⟨fun q => q.2^2,by fun_prop,Eventually.of_forall fun t _ => by
    simp [cancel,g,affine,turn]⟩

theorem productRead (r x : ℝ) (i : Fin 3) :
    Cleared axis (centre x) (productTests (fun u => (u.2-(u.1+r))^2) i ∘ g r) := by
  fin_cases i
  · change Cleared _ _ ((fun u : XY => u.1*u.2) ∘ g r)
    by_cases e : x = 0
    · subst x
      refine Or.inr ⟨2,0,fun t => (1-r*t.1)*(1+t.1*t.2),by fun_prop,by simp [centre],?_⟩
      refine Eventually.of_forall fun t ok => ?_
      have nz : t.1 ≠ 0 := ok.1
      simp only [Function.comp_apply,axis,Axes.a,ax,g,affine,turn,id_eq,ite_true,pow_zero,mul_one]
      field_simp
    refine Or.inl ⟨_,?_,Eventually.of_forall fun _ _ => rfl⟩
    change ContinuousAt (fun q : XY => (q.1⁻¹-r)*(q.1⁻¹+q.2)) (centre x)
    have c : ContinuousAt (fun q : XY => q.1⁻¹) (centre x) :=
      continuousAt_fst.inv₀ e
    exact (c.sub continuousAt_const).mul (c.add continuousAt_snd)
  · exact poleY _ _
  change Cleared _ _ ((fun u : XY => (u.2-(u.1+r))^2) ∘ g r)
  exact Or.inl ⟨fun q => q.2^2,by fun_prop,Eventually.of_forall fun t _ => by
    simp [g,affine,turn]⟩

theorem legal : Legal := by
  constructor
  · have e : sample 0 = diagPt := by ext <;> simp [sample]
    have h := atlasFor 0 _ axisRead
    rw [e] at h
    exact h
  exact fun r => atlasFor r _ (productRead r)

theorem nearMiss : Near := by
  constructor
  · intro x
    let l := ContinuousLinearMap.fst ℝ ℝ ℝ
    let r := ContinuousLinearMap.snd ℝ ℝ ℝ
    have h := (hasDerivAt_pow 2 (x-x)).comp_hasFDerivAt (x,x)
      ((r.hasFDerivAt (x := (x,x))).sub l.hasFDerivAt)
    simp only [sub_self, Nat.reduceSub, pow_one, mul_zero, zero_smul] at h
    exact h
  intro ε M pos
  let t := ε/2
  have ht : 0 < t := half_pos pos
  obtain ⟨n,hn⟩ := exists_nat_gt ((|M|+1)/t)
  let z : Plane := (n,0)
  refine ⟨z,t,ht,half_lt_self pos,?_⟩
  have eq : (diagPt z).2 = (diagPt z).1 := rfl
  unfold cancel
  rw [eq,show (diagPt z).1 - (diagPt z).1*(1+t) = -((diagPt z).1*t) by ring,neg_sq]
  have le : (n:ℝ) ≤ (diagPt z).1 := by
    simp only [z,diagPt,Int.cast_natCast]
    nlinarith [sq_nonneg ((n:ℝ)-1)]
  have a := (div_lt_iff₀ ht).mp (hn.trans_le le)
  nlinarith [abs_nonneg M,le_abs_self M,sq_nonneg ((diagPt z).1*t-1)]

end R27Real66.Controls
end

noncomputable section
namespace R27Real66.Controls
open R27Real66.Frozen
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Terminal63 R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000

theorem original : Goal = (∀ tails : Tails, R27Plane65.Remaining tails) := rfl
theorem splitProof : SplitTest := @R27Real66.splitTest
theorem commonProof : Common := @R27Real66.common
theorem byWork (w : ∀ tails, Work tails) : Goal := fun tails => R27Real66.remaining tails (w tails)
theorem byResidual (w : ∀ tails, Residual tails) : Goal := fun tails => discharge tails (w tails)
theorem staticCase (w : ∀ tails, Residual tails) : StaticGoal := by
  intro tails cap f hf ns ng np nb nm z Y P cl gi cmp sm
  exact (exactCharts tails (w tails) cap f hf ns ng np nb nm cl gi cmp sm).1

theorem consumer : Frozen.Consumer := by
  intro tv tails sectors goal
  exact R27Canonical64.application tv tails sectors (planes tails (goal tails))

theorem strongest (tv : TVSpec) (tails : Tails)
    (sectors : R27Smooth62.SectorWork target (sectorT further (endGoal tails)))
    (w : Residual tails) : PolynomialValues.Statement :=
  R27Real66.finalApplication tv tails sectors w

end R27Real66.Controls
end
