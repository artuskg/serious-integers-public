import R27Fibre77Freeze
import R27Exclude73Apply
import R27Rigid73Apply

/-! A simultaneous specialization. We retain the state and both paths
and change the exclusions before choosing the second fixed object. -/
noncomputable section
namespace R27Fibre77
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open R27Smooth62 R27Terminal63 R27Canonical64 R27Sector65 R27Sector66
open R27Real66 (Meeting General)
open R27Growth68 (onMeeting)
open R27Intersection68 (realized)
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 9500

variable {f : R} {s t : ℝ}

abbrev tower (pos : 0 < f.totalDegree) :=
  R27Terminal63.assemble further (endGoal R27Tails67.tails67) f pos

section Selection
variable (pos : 0 < f.totalDegree) (w : Reached (tower pos))

def history : Trace w.y := Classical.choice (Trace.history pos w.valid)

def initialTerminal : Blowup60.Terminal w.y where
  D := Components.boundary w.y (history pos w)
  bad := Critical.exceptions w.y w.free (history pos w)
  finite := (Critical.family w.y w.free (history pos w)).1
  charts r good nz :=
    (R27Canonical64.remaining w.y (history pos w) w.free r good).mp
      (R27Tails67.tails67 f pos w.y w.free w.path r good nz)

def first : Reached (tower pos) :=
  ⟨w.y,w.valid,w.free,w.path,initialTerminal pos w⟩

def lateTerminal : Blowup60.Terminal w.y where
  D := (first pos w).t.D
  bad i := (first pos w).t.bad i ∪ Set.Iic (first pos w).fixed.r
  finite i := ((first pos w).t.finite i).union (Set.finite_Iic _)
  charts r good nz := (first pos w).t.charts r (fun i h => good i (.inl h)) nz

def second : Reached (tower pos) :=
  ⟨w.y,w.valid,w.free,w.path,lateTerminal pos w⟩

theorem late :
    (first pos w).fixed.r < (second pos w).fixed.r ∧
    (∀ i, (second pos w).fixed.r ∉ (first pos w).t.bad i) ∧
    General (first pos w) (history pos w) (second pos w).fixed.r := by
  have skip : ∀ i, (second pos w).fixed.r ∉ (lateTerminal pos w).bad i :=
    (lateTerminal pos w).resolved.choose.choose_spec.1
  have good : ∀ i, (second pos w).fixed.r ∉ (first pos w).t.bad i :=
    fun i h => skip i (.inl h)
  exact ⟨lt_of_not_ge (fun h => skip 0 (.inr (Set.mem_Iic.mpr h))),good,good⟩

def commonMeeting (hs : s < t) (arc : ArcPair s t (liftRat f)) :
    Meeting (first pos w) (history pos w) where
  r := (second pos w).fixed.r
  later := (late pos w).1
  good := (late pos w).2.1
  regular := (late pos w).2.2
  reduced := by
    have pr : Prime (f - ((second pos w).fixed.r : R)) := by
      simpa using primeLevel hs arc (second pos w).fixed.r
    exact pr.squarefree
  h := (second pos w).fixed.genuine
  u := (second pos w).fixed.inv
  C := (second pos w).fixed.C

/-- Equality includes the selected charts, not just the natural number. -/
theorem sameFixed (hs : s < t) (arc : ArcPair s t (liftRat f)) :
    Meeting.A (first pos w) (history pos w) (commonMeeting pos w hs arc) =
      (second pos w).fixed := rfl

end Selection

theorem noMultiple (hs : s < t) (arc : ArcPair s t (liftRat f))
    (reg : R27Classification58.Regular f) : ¬ Multiplicative f :=
  fun h => sectorExchange arc (exchanged reg (multiplicativeSector hs arc h).2)

/-- The inverse test must hold at the actual trace places. No test
about a different list of rings is used. -/
theorem noComposition {U : Blowup60.Tower f} (z : Reached U) (τ : Trace z.y)
    (pos : 0 < f.totalDegree) (past : Origin62.Successor.valid f pos z.y)
    (hs : s < t) (hd : 2 < f.totalDegree) (reg : R27Classification58.Regular f)
    (arc : ArcPair s t (liftRat f))
    (inv : ∀ i, (inc (f - (z.fixed.r : R)))⁻¹ ∈ ((Components.boundary z.y τ).v i).R) :
    ¬ Composed z.fixed := by
  intro comp
  let B := Classical.choice (R27Marks69.anchored z)
  let P := pencil target z
  let tr := nonconstant reg.1
  let _ := (P.finite tr).fintype
  obtain ⟨γ,st,_⟩ := R27Degree70.stable z τ B P tr pos reg
  obtain ⟨j,l,path⟩ := R27Adjoint69.paths pos z.y past
  obtain ⟨_,i,_,up,_⟩ := R27Exclude73.exceptionalAt z τ B tr hs hd reg arc
    (noMultiple hs arc reg) comp st path
  let S := R27Marks69.orders z τ B
  have hit : (inc (f - (z.fixed.r : R)))⁻¹ ∈ (S.v i).R := inv i
  have ne : inc (f - (z.fixed.r : R)) ≠ 0 := Seat59.inc_ne z.fixed.genuine
  rw [← one_div,(S.v i).quotient one_ne_zero ne,(S.v i).one] at hit
  exact up.not_ge hit

/-- Produce the actual coordinate at this meeting from the inhabited
pair, the presentation on the plane, and the comparison square. -/
theorem rigidCoordinate {U : Blowup60.Tower f} (z : Reached U) (τ : Trace z.y)
    (m : Meeting z τ) (pos : 0 < f.totalDegree)
    (past : Origin62.Successor.valid f pos z.y) (reg : R27Classification58.Regular f)
    (gp : GenericPair (Meeting.A z τ m)) (rigid : RigidPole (Meeting.A z τ m)) :
    ∃ v, Coordinate v f := by
  let A := Meeting.A z τ m
  let P := onMeeting z τ m (pencil target z)
  have order : ∃ i, FixedOrder A i := by
    obtain ⟨i,_,hi⟩ := rigid
    exact ⟨i,hi⟩
  obtain ⟨⟨p⟩,factor⟩ := R27Rigid73.witnessed z τ m pos reg
    (R27Refine69.Paths.oldTrace past) order gp rigid
  have link := R27Maps70.allPresentations reg m.reduced factor
  have small : Small A := fun j _ => R27Plane65.ceiling A ((fixedIffSmall A pos).mp order) j
  obtain ⟨h,go⟩ := link p
  let I := realized p h
  have free := I.free small
  obtain ⟨g,gl⟩ := R27Intersection68.Ratio.glue p I.frame target free
  have hg : R27Intersection68.Ratio.Presents p P g := ⟨R27Smooth62.ratUnique _ _,
    fun _ _ a nz => R27Intersection68.Ratio.onPlane p I.frame target free gl a nz⟩
  obtain ⟨S,sq,chart⟩ := go free g hg
  have cmp := R27Intersection68.Marks.comparison S g hg sq
  obtain ⟨v,coord,_⟩ := S.fromHit pos reg small rigid cmp chart
  exact ⟨v,coord⟩

theorem bigAt (pos : 0 < f.totalDegree) (w : Reached (tower pos))
    (hs : s < t) (hd : 2 < f.totalDegree) (reg : R27Classification58.Regular f)
    (arc : ArcPair s t (liftRat f)) : (second pos w).fixed.big := by
  let z := second pos w
  have nc := noComposition z (history pos w) pos z.valid hs hd reg arc z.fixed.inv
  have pair : GenericPair z.fixed := by
    by_contra miss
    exact nc (composedOfRankOne z.fixed pos miss)
  refine (R27Real66.splitTest z.fixed reg pos).mpr ⟨?_,pair⟩
  by_contra noSupply
  have rigid := (rigidIff z.fixed).mpr noSupply
  have eq := sameFixed pos w hs arc
  have coord := rigidCoordinate (first pos w) (history pos w) (commonMeeting pos w hs arc)
    pos (first pos w).valid reg (eq.symm ▸ pair) (eq.symm ▸ rigid)
  exact (R27Composed67.noCoordinate hs hd arc).2 (.inr coord)

theorem build : R27Fibre77Freeze.Target := by
  intro s t f hs hd hi hu ns arc
  have pos : 0 < f.totalDegree := lt_trans (by decide : 0 < 2) hd
  obtain ⟨w⟩ := reach (sectorT further (endGoal R27Tails67.tails67) s t f hs hd hi hu ns arc)
  have big := bigAt pos w hs hd (domainRegular f _ ns) arc
  let Y := (second pos w).fixed
  exact ⟨Y.G.base,Y.r,⟨Y.fibre big⟩⟩

theorem construction : Seat58.Construction := R27Fibre77Freeze.construction build

end R27Fibre77
end
