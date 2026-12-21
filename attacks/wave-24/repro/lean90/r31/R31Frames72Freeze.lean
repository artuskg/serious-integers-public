import R31Bridge71Apply
import R31Resolve71Apply
import R31Incidence71Apply
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Frames72.Freeze
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad Star gap peak dropPeak)
open R31Centres67 R31Arrangement68 R31Tail69
open R31Repair67 (SmallInc)
open R31Image68 (trim)
open R31Centres67 (entry)
open R31Refine70
open R31Bridge71
open scoped Classical

def Target : Prop :=
  ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
    ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
      let r := observed req
      letI := r.fld
      ∀ l S, splitList r.α (ask a) l → Schedule (dimQ (ask a)-1) l S →
        let q := ask a
        ∃ (L : Ray → Label r.K q) (F : Type) (_ : Field F) (t : RingP r.K →+* F),
          Seed q l L ∧ RingHom.ker t = ideal r.α [torusEq q] ∧
          ∀ E B, Atlas (arrangement q l) L (initial q l) E B →
            (∀ i ∈ jobs r.K l, Comparable E i) → CoveredImages r.α q l S B →
            GenericFrames r.α q (grow q (grow q (startRows q l) (S.map (packet q)))
              (strips q l ++ B)) l.prod t

theorem locked : Target ↔ R31Bridge71.Frames := Iff.rfl

theorem supply (h : Target) : R31Tail69.Supply :=
  R31Refine70.supplyOfBridge (R31Bridge71.toBridge h)

def Consumer : Prop :=
  Target → R31Image68.OnRoots @R31Resolve71.Elsewhere →
    R31Image68.OnChildren @R31Resolve71.Elsewhere →
    R31Seven70.Guarded @R31Incidence71.Supply → solveSpec →
      R31Tail69.Supply ∧ R31Seven70.Bounded ∧ R31Rows69.Need ∧
      R31Plane68.SurfaceInput ∧ R31Plane68.Outside ∧
      SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full

theorem consume (h : Target) (r : R31Image68.OnRoots @R31Resolve71.Elsewhere)
    (c : R31Image68.OnChildren @R31Resolve71.Elsewhere)
    (g : R31Seven70.Guarded @R31Incidence71.Supply) (s : solveSpec) :
    R31Tail69.Supply ∧ R31Seven70.Bounded ∧ R31Rows69.Need ∧
    R31Plane68.SurfaceInput ∧ R31Plane68.Outside ∧
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  ⟨supply h, R31Resolve71.Apply.strongest r c (R31Incidence71.Apply.original g)
    (R31Bridge71.toBridge h) s⟩

/- Component witnesses. The two passing coordinate primes have distinct jets
   even though their multiplicities are three and two. -/
def atCross : Ideal (Four ℚ) :=
  RingHom.ker (MvPolynomial.eval (![0,0,1,0] : Fin 4 → ℚ))

theorem closedPoint : atCross.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨C a,by simp⟩)

attribute [local instance] closedPoint

theorem legal :
    FrameAt (⊥ : Ideal (Four ℚ)) 4 (ram ℚ) (polar ℚ 0 1) ∧
    localAxes atCross = [X 0,X 1] ∧
    R31Image68.SupportAt ⊥ atCross (ram ℚ) [X 0,X 1] ∧
    Module.finrank (Four ℚ ⧸ atCross)
      (R31Image68.rowsAt atCross {p | p ∈ ([X 0,X 1] : List (Four ℚ))}) = 2 := by
  have a : X 0 ∈ atCross := by simp [atCross,RingHom.mem_ker]
  have b : X 1 ∈ atCross := by simp [atCross,RingHom.mem_ker]
  have c : X 2 ∉ atCross := by simp [atCross,RingHom.mem_ker]
  have eq : localAxes atCross = [X 0,X 1] := by
    simp [localAxes,passingList,a,b,c]
  refine ⟨coordinateFrame ℚ 0 1,eq,?_,?_⟩
  · rw [← eq]
    simpa only [one_mul] using reducedAxes (M := atCross) 1
      (Ideal.ne_top_iff_one atCross |>.mp closedPoint.ne_top)
  exact axesRank atCross [0,1] (by decide)

/- The two smooth equations are different, yet their first jets agree.
   The doubled equation also fails FrameAt for every possible support list. -/
theorem near :
    (X 0 + X 1 ^ 2 : Four ℚ) ∈ atCross ∧
    (X 0 + X 1 ^ 2 : Four ℚ) ≠ X 0 ∧
    R31Image68.jet atCross (X 0 + X 1 ^ 2) = R31Image68.jet atCross (X 0) ∧
    R31Image68.jet atCross (X 0) ≠ 0 ∧
    ¬ FrameAt (⊥ : Ideal (Four ℚ)) 4 (ram ℚ) (X 0 ^ 2 - 1) := by
  have z (i : Fin 4) (h : i = 0 ∨ i = 1) : Ideal.Quotient.mk atCross (X i) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rcases h with rfl|rfl <;> simp [atCross,RingHom.mem_ker]
  have sq (i : Fin 4) (h : i = 0 ∨ i = 1) : R31Image68.jet atCross (X i ^ 2) = 0 := by
    rw [pow_two,R31Model69.jetMul,z i h]
    ext j
    simp [Pi.smul_apply]
  refine ⟨by simp [atCross,RingHom.mem_ker],?_,?_,?_,?_⟩
  · intro e
    have t := congrArg (MvPolynomial.eval (fun _ => (1:ℚ))) e
    norm_num at t
  · have eq : R31Image68.jet atCross (X 0 + X 1 ^ 2) =
        R31Image68.jet atCross (X 0) + R31Image68.jet atCross (X 1 ^ 2) := by
      ext j
      simp [R31Image68.jet]
    rw [eq,sq 1 (Or.inr rfl),add_zero]
  · intro e
    have t := congrFun e 0
    rw [R31Image68.jetX,ite_eq_left rfl,Pi.zero_apply] at t
    exact one_ne_zero t
  intro f
  obtain ⟨_,L,_,_,_,miss⟩ := f.2 atCross bot_le
  have h : (1 + (X 0 ^ 2 - 1) : Four ℚ) ∈ atCross := by
    simp [atCross,RingHom.mem_ker]
  apply miss h
  have eq : R31Image68.jet atCross (X 0 ^ 2 - 1) = R31Image68.jet atCross (X 0 ^ 2) := by
    ext j
    simp [R31Image68.jet]
  rw [eq,sq 0 (Or.inl rfl)]
  exact Submodule.zero_mem _

/- ZZ=0, YY=1, WW=-1, VV=0.  YY/ZZ cannot be a chart value.
   ZZ/YY=0 works and the opposite pencil attains -1 there. -/
theorem boundary :
    let u := MvPolynomial.eval (![0,-1,1,0,0,0] : Fin 6 → ℚ)
    let v := MvPolynomial.eval (![1,0,-1,0] : Fin 4 → ℚ)
    u (X 0) = 0 ∧ u (X 2) = 1 ∧
    (∀ a : ℚ, ¬ strictEqs ℚ 0 ≤ RingHom.ker
      (MvPolynomial.eval (![0,-1,1,0,0,a] : Fin 6 → ℚ))) ∧
    strictEqs ℚ 1 ≤ RingHom.ker u ∧ v (denOpen ℚ) = 1 ∧
    v (ram ℚ) = 0 ∧ v (polar ℚ 0 1) = -1 ∧
    Test ℚ 0 1 ∧ FrameAt (⊥ : Ideal (Four ℚ)) 4 (ram ℚ) (polar ℚ 0 1) := by
  intro u v
  refine ⟨by simp [u],by simp [u],?_,?_,by norm_num [v,denOpen,locusUnit],
    by norm_num [v,ram],by norm_num [v,polar,opp],transversal _ _ _,legal.1⟩
  · intro a le
    have h : X 2 - X 0 * X 5 ∈ strictEqs ℚ 0 :=
      Ideal.subset_span (by simp)
    have e := RingHom.mem_ker.mp (le h)
    norm_num at e
  rw [strictEqs,ite_eq_right (by decide : (1:ℕ) ≠ 0)]
  apply Ideal.span_le.mpr
  intro b hb
  rcases Set.mem_insert_iff.mp hb with rfl|hb
  · simp [u,RingHom.mem_ker]
  obtain rfl := Set.mem_singleton_iff.mp hb
  simp [u,RingHom.mem_ker]

/- On the principal open YY ≠ 0 the opposite substitution has a unique
   inverse. The edge adds no generator to this localization. -/
theorem unaffected :
    (∀ (A : Type) [CommRing A] (z w y v : A), IsUnit y → z*w = y*v →
      ∃! a, z = y*a ∧ v = a*w) ∧
    (let j := algebraMap (Four ℚ) (Localization.Away (X 2 : Four ℚ))
     IsUnit (j (X 2)) ∧ ∃! a, j (X 0) = j (X 2)*a ∧
       j (X 0*X 1) * (j (X 2)) = j (X 2)*(a*j (X 1))*j (X 2)) := by
  have general (A : Type) [CommRing A] (z w y v : A) (u : IsUnit y) (h : z*w = y*v) :
      ∃! a, z = y*a ∧ v = a*w := by
    obtain ⟨a,rfl⟩ := (u.dvd : y ∣ z)
    refine ⟨a,⟨rfl,u.mul_left_cancel ?_⟩,?_⟩
    · rw [← h,mul_assoc]
    exact fun _ e => u.mul_left_cancel e.1.symm
  refine ⟨general,?_⟩
  intro j
  have u : IsUnit (j (X 2)) := IsLocalization.Away.algebraMap_isUnit (X 2 : Four ℚ)
  obtain ⟨a,h⟩ := (u.dvd : j (X 2) ∣ j (X 0))
  exact ⟨u,a,⟨h,by rw [map_mul,h,mul_assoc (j (X 2)) a]⟩,fun _ e =>
    u.mul_left_cancel (e.1.symm.trans h)⟩

/- An unaffected cell in a genuine corner family. Work over the very
   subring obtained by inverting X 2 in the polynomial range. -/
theorem unchangedOpen (q : R31Query57.Request) :
    let F := FractionRing (Four ℚ)
    let j := algebraMap (Four ℚ) F
    let A := j.range ⊔ Subring.closure {(j (X 2))⁻¹}
    let t := eval₂Hom (j.comp C) (fun _ : ℕ => (1 : F))
    let L := fun _ : Ray => unitPair ℚ q
    let z := fun _ : Ray => (1 : A)
    ∃ D e, e ∈ corners D 0 ∧ (∅ : Cell) ∈ D ∧
      (∅ : Cell) ∈ subdivide D e ∧ Coordinates t (R31Bridge71.next D e L) ∅ z ∧
      Preserves ∅ z ∅ z := by
  intro F j A t L z
  obtain ⟨D,e,h,_,_,_⟩ := bothNonempty
  obtain ⟨U,hu,m,p,n⟩ := cornersIff.mp h.1
  have mem : e ∈ corners (insert ∅ D) 0 :=
    cornersIff.mpr ⟨U,Finset.mem_insert_of_mem hu,m,p,n⟩
  have cz : Coordinates t L ∅ z :=
    ⟨fun _ => unitShows t A q,fun _ _ => rfl⟩
  exact ⟨_,_,mem,Finset.mem_insert_self _ _,
    unchanged cz mem (Finset.mem_insert_self _ _) (by simp)⟩

#check (consume : Consumer)
end R31Frames72.Freeze
end
