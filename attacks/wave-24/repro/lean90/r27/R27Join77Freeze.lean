import R27Rigid73Apply
import R27Exclude73Apply
import R27LogBound73Apply

/-! The two unconditional inputs, then the exact sector problem on one tail.
All guards in these propositions are those of the imported declarations. -/
noncomputable section
namespace R27Join77Freeze
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68
open R27Real66 R27Plane65 R27Sector65 R27Sector66
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500

def Target : Prop :=
  R27Real66.Residual tails67 ∧ TransverseInput tails67 ∧
  (R27Exclude73Freeze.Exceptional ↔ R27Marked71Apply.Exclusion) ∧
  (R27Marked71Apply.Exclusion ↔ Degree70Apply.Tests) ∧
  (Degree70Apply.Tests ↔ GeometricInput tails67) ∧
  (GeometricInput tails67 ↔ Frontier tails67) ∧
  (Frontier tails67 ↔ R27Sector65.Remaining tails67) ∧
  (R27Sector65.Remaining tails67 ↔
    R27Smooth62.SectorWork target (sectorT further (endGoal tails67)))

/-- Zeta reduction checks that the history and meeting can be fixed
before the four later guards without depending on their proofs. -/
theorem planeOrder : R27Real66.Residual tails67 =
    (∀ cap f hf ns ng np nb nm,
      let z := select (planeT further (endGoal tails67) cap f hf ns ng np nb nm)
      let Y := z.fixed
      let P := pencil target z
      let hd := Origin62.positive f ns
      let t := Classical.choice (Trace.history hd z.valid)
      let m := meet z t hd
      Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
      Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
      R27Real66.AtOne z t m ∧ (¬Y.big → Low Y → ¬LinearGrowth z)) := rfl

theorem consumer (h : Target) (ex : R27Exclude73Freeze.Exceptional) (tv : Row27.TVSpec) :
    PolynomialValues.Statement :=
  R27Exclude73Apply.strongest ex h.2.1 tv h.1

theorem geometricConsumer (h : Target) (pay : GeometricInput tails67) (tv : Row27.TVSpec) :
    PolynomialValues.Statement :=
  R27Real66.finalApplication tv tails67
    (sectorFromFrontier tails67 (h.2.2.2.2.2.1.mp pay)) h.1

/- The selected line gives a real trace and actual squarefree meetings.
No assertion of the full plane exclusions is made for a coordinate. -/
theorem legal :
    let f : R := MvPolynomial.X 0
    let z := select (assemble further (endGoal tails67) f Origin62.legal)
    let t := Classical.choice (Trace.history Origin62.legal z.valid)
    let a := meet z t Origin62.legal
    ∃ m : Meeting z t,
      (m.r ≤ a.r ∧ General z t m.r) ∧
      (a.r ≤ m.r ∧ Squarefree (f - (m.r : R))) ∧
      z.fixed.r < m.r ∧ m.r = a.r := by
  intro f z t a
  exact ⟨a,⟨le_rfl,a.regular⟩,⟨le_rfl,a.reduced⟩,a.later,rfl⟩

/-- Retain the same trace and both geometric guards, but move the lower
cut past the chosen upper cut. Separate witnesses still exist. -/
theorem near :
    let f : R := MvPolynomial.X 0
    let z := select (assemble further (endGoal tails67) f Origin62.legal)
    let t := Classical.choice (Trace.history Origin62.legal z.valid)
    let a := meet z t Origin62.legal
    let L := fun m : Meeting z t => m.r ≤ a.r ∧ General z t m.r
    let U := fun m : Meeting z t => a.r + 1 ≤ m.r ∧ Squarefree (f - (m.r : R))
    (∃ u v, L u ∧ U v ∧ u.r < v.r) ∧
    (∃ m, L m) ∧ (∃ m, U m) ∧ ¬ ∃ m, L m ∧ U m := by
  intro f z t a L U
  obtain ⟨b,hb⟩ := meetings z t Origin62.legal a.r
  have l : L a := ⟨le_rfl,a.regular⟩
  have u : U b := ⟨hb,b.reduced⟩
  exact ⟨⟨a,b,l,u,hb⟩,⟨a,l⟩,⟨b,u⟩,fun ⟨_,v,w⟩ => (Nat.not_succ_le_self _) (w.1.trans v.1)⟩

/-- The flag test below is the projection of the actual residue guard. -/
theorem flags {f : R} (Y : Seat59.Fixed f) (r : ResidueCase Y) :
    RigidPole Y ∨ Composed Y :=
  r.imp And.left And.left

/- Propositional branch controls only. C = composed, R = rigid.
The two other inputs are the conclusions available on their respective
branches after all common guards. -/
def split (C R along across : Prop) : Prop :=
  (R ∨ C) → (C → along) ∧ (¬C → across)

theorem neither : ¬ (False ∨ False) ∧ split False False False False :=
  ⟨fun h => h.elim id id,fun h => (h.elim id id).elim⟩

theorem rigidOnly : split False True False True ∧ ¬ split False True True False :=
  ⟨fun _ => ⟨id,fun _ => True.intro⟩,fun h => (h (.inl trivial)).2 id⟩

theorem composedOnly : split True False True False ∧ ¬ split True False False True :=
  ⟨fun _ => ⟨id,fun h => h trivial⟩,fun h => (h (.inr trivial)).1 trivial⟩

theorem both : split True True True False ∧ ¬ split True True False True :=
  ⟨fun _ => ⟨id,fun h => h trivial⟩,fun h => (h (.inl trivial)).1 trivial⟩

/-- Rigid and uncomposed. The composed implication holds vacuously,
yet the common guarded conclusion fails without transverse work. -/
theorem dropTransverse :
    ¬ (∀ C R ruled : Prop, ((R ∨ C) → C → ruled) → (R ∨ C) → ruled) :=
  fun h => h False True False (fun _ => id) (.inl trivial)

open Marks69Apply.Shear in
/-- Two labelled slots in both tests. The entries use actual closed
marks from separate pencils. This tests the strict numerical guard
at defect zero, without claiming they coexist on a single pencil. -/
theorem boundary :
    let P := Marks69Apply.Shear.family 3 (by decide)
    let Q := Marks69Apply.Shear.family 4 (by decide)
    let D := R27Marked71Freeze.Conic.P
    ∃ (a : Mark P) (b : Mark Q) (c : Mark D),
      weight P a = 1 ∧ weight Q b = 1 ∧ weight D c = 2 ∧
      let w : Fin 2 → ℕ := ![weight P a,weight Q b]
      let v : Fin 2 → ℕ := ![weight P a,weight D c]
      Fintype.card (Fin 2) = 2 ∧ (∑ i, w i) = 2 ∧ (∑ i, v i) = 3 ∧
      (¬ 2 < 2*(0:ℕ) + ∑ i, w i) ∧ 2 < 2*(0:ℕ) + ∑ i, v i := by
  intro P Q D
  obtain ⟨x,hx⟩ := P.punctured (tr 3 (by decide))
  obtain ⟨y,hy⟩ := Q.punctured (tr 4 (by decide))
  let a : Mark P := ⟨x,hx⟩
  let b : Mark Q := ⟨y,hy⟩
  obtain ⟨c,_,hc,_⟩ := R27Marked71Freeze.Conic.boundary.2.2.2.2
  have ha : weight P a = 1 := (atMark 3 (by decide) a).2.2.2
  have hb : weight Q b = 1 := (atMark 4 (by decide) b).2.2.2
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  intro w v
  have sw : (∑ i, w i) = 2 := by
    rw [Fin.sum_univ_two]
    change weight P a + weight Q b = 2
    exact (congrArg₂ Nat.add ha hb).trans (by decide)
  have sv : (∑ i, v i) = 3 := by
    rw [Fin.sum_univ_two]
    change weight P a + weight D c = 3
    exact (congrArg₂ Nat.add ha (show weight D c = 2 from hc)).trans (by decide)
  exact ⟨Fintype.card_fin 2,sw,sv,by rw [sw]; decide,by rw [sv]; decide⟩

end R27Join77Freeze
end
