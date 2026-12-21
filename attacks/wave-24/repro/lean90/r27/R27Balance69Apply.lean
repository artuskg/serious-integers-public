import R27Balance69
import R27Balance69Freeze

/-! Private controls and applications to the frozen telescope. -/
noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67 R27Intersection68
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000

open R27Balance69 IsLocalRing
namespace Balance69Apply
variable {f : R} {Y : Seat59.Fixed f}

theorem legal : Balance69Lock.Legal := by
  refine ⟨3,by norm_num,by norm_num,by norm_num,?_⟩
  intro n
  linarith

theorem near : Balance69Lock.Near := by
  exact ⟨by decide,by decide,3/2,by norm_num⟩

theorem closedStalk (Y : Seat59.Fixed f) : ∃ x : Y.G.X, ringKrullDim (O x) = 2 := by
  by_contra! no
  have dim := Y.C.dim
  rw [Origin62.dimStalk] at dim
  have small : (⨆ x : Y.G.X, ringKrullDim (O x)) ≤ 1 := by
    apply iSup_le
    intro x
    rw [ringKrullDim_stalk_eq_coheight]
    have lt : Order.coheight x < 2 := lt_of_le_of_ne (upper (Y := Y) x)
      (fun h => no x ((ringKrullDim_stalk_eq_coheight x).trans (congrArg
        (fun n : ℕ∞ => (n : WithBot ℕ∞)) h)))
    exact WithBot.coe_le_coe.mpr (show Order.coheight x ≤ 1 from Order.le_of_lt_add_one lt)
  rw [dim] at small
  norm_num at small

/-- The two local parameters give different prime curves on the actual X. -/
theorem through (x : Y.G.X) (dim : ringKrullDim (O x) = 2) {u v : O x}
    (gen : maximalIdeal (O x) = Ideal.span {u,v}) :
    ∃ C : Divisor Y, x < C.val ∧ branch C x = Ideal.span {u} := by
  have := Extension.regularSurface Y x
  let z : PrimeSpectrum (O x) := ⟨_,Successor63.branch_prime dim gen⟩
  let y := Y.G.X.fromSpecStalk x z
  have np : ¬ z.asIdeal.IsMaximal := by
    intro mx
    have m : v ∈ z.asIdeal := by rw [eq_maximalIdeal mx,gen]; exact Ideal.subset_span (by simp)
    exact Successor63.not_power dim gen 1 (by rw [pow_one]; exact Ideal.mem_span_singleton.mp m)
  have lt : x < y := strictAbove x z np
  have hi : Order.coheight y ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
      ((Order.coheight_add_one_le lt).trans (upper (Y := Y) x))
  have lo : Order.coheight y ≠ 0 := by
    intro zero
    let z₀ := (⊥ : PrimeSpectrum (O x))
    let y₀ := Y.G.X.fromSpecStalk x z₀
    have sp : y₀ ⤳ y := ((PrimeSpectrum.le_iff_specializes z₀ z).mp bot_le).map
      (Y.G.X.fromSpecStalk x).continuous
    have rev := (Order.coheight_eq_zero.mp zero) (Scheme.le_iff_specializes.mpr sp)
    have eq : z₀ = z := (Y.G.X.fromSpecStalk x).isEmbedding.injective
      (sp.antisymm (Scheme.le_iff_specializes.mp rev)).eq
    have bot : Ideal.span {u} = ⊥ := congrArg PrimeSpectrum.asIdeal eq.symm
    exact (Successor63.regular_pair dim gen).1 (Ideal.span_singleton_eq_bot.mp bot)
  let C : Divisor Y := ⟨y,(ringKrullDim_stalk_eq_coheight y).trans
    (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) (hi.antisymm (Order.one_le_iff_ne_zero.mpr lo)))⟩
  refine ⟨C,lt,?_⟩
  rw [branch,dite_eq_left lt.le]
  have eq : (lifts C x lt.le).choose = z :=
    (Y.G.X.fromSpecStalk x).isEmbedding.injective (lifts C x lt.le).choose_spec
  exact congrArg PrimeSpectrum.asIdeal eq

theorem meeting (Y : Seat59.Fixed f) : ∃ C D : Divisor Y, C ≠ D ∧ 0 < meet D C := by
  obtain ⟨x,dim⟩ := closedStalk Y
  obtain ⟨u,v,gen⟩ := parameters (Y := Y) x dim
  have := Extension.regularSurface Y x
  obtain ⟨C,hC,gC⟩ := through (Y := Y) x dim gen
  obtain ⟨D,hD,gD⟩ := through (Y := Y) x dim (gen.trans Ideal.span_pair_comm)
  have ne : C ≠ D := by
    rintro rfl
    exact Successor63.not_power dim gen 1 (by
      rw [pow_one]
      exact Ideal.span_singleton_le_span_singleton.mp (gD.symm.trans gC).le)
  exact ⟨C,D,ne,meetPos D C x (Ne.symm ne) hD.le hC.le⟩

/-- Both rejection tests use the inherited effective divisors and lengths.
The legal relation uses an actual uniformizer with nonzero difference. -/
theorem actual (Y : Seat59.Fixed f) :
    ∃ (C D : Divisor Y) (A B : Effective Y), C ≠ D ∧ Shift A B ∧ diff A B C = 1 ∧
      diff 0 (unitCurve D) C = 0 ∧ gap 0 (unitCurve D) C ≠ 0 ∧
      ¬ diff (Finsupp.single C (meet D C + 1)) (unitCurve D) C ∣
        gap (Finsupp.single C (meet D C + 1)) (unitCurve D) C := by
  obtain ⟨C,D,ne,pos⟩ := meeting Y
  obtain ⟨M,N,hm,hn,h⟩ := move C
  have en : D ≠ C := Ne.symm ne
  have w : away (unitCurve D) C = (meet D C : ℤ) := by
    simpa [away] using awayStep C 0 D ne
  have z (n : ℕ) : away (Finsupp.single C n) C = 0 := by
    simp [away]
  refine ⟨C,D,unitCurve C + M,N,ne,h,by simp [diff,unitCurve,hm,hn],
    by simp [diff,unitCurve,en],?_,?_⟩
  · rw [gap,w]
    simp [away,pos.ne']
  rw [gap,w,z,sub_zero]
  have e : diff (Finsupp.single C (meet D C + 1)) (unitCurve D) C =
      ((meet D C + 1 : ℕ) : ℤ) := by simp [diff,unitCurve,en]
  rw [e]
  intro dv
  have a : meet D C + 1 ∣ meet D C := by exact_mod_cast dv
  exact (Nat.not_succ_le_self _) (Nat.le_of_dvd pos a)

theorem branchTest : Balance69Lock.BranchTest := by
  intro f Y C D ne x hc
  obtain ⟨t,ht,i,_,e,s⟩ := restrictExact C D ne x hc
  exact ⟨t,ht,i,e,s⟩

theorem sectionsTest : Balance69Lock.Sections := @sectionTest

theorem planeTest : Balance69Lock.PlaneSquare := by
  intro f Y p P I S v eq
  exact Plane.planeSquare S v eq

theorem integratedTest (tails : Tails) (h : Cohomology tails) : Balance69Lock.Integrated tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb p
  obtain ⟨H,⟨F⟩⟩ := h s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb
  exact ⟨selfDegree H,integrated F p⟩

theorem target (tails : Tails) (h : Cohomology tails) (w : R27Balance69.Geometry tails) :
    Balance69Lock.Target tails := ⟨R27Balance69.numbers tails h,R27Balance69.connected tails w⟩

theorem assemble : Balance69Lock.Assemble :=
  fun tails h => R27Intersection68.incidenceWork tails h.1 h.2

theorem finalConsumer : Balance69Lock.Final :=
  fun h => R27Intersection68.strongestSelected h.1 h.2

theorem selected (h : Cohomology R27Transverse67.tails67)
    (w : R27Balance69.Geometry R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  finalConsumer (target R27Transverse67.tails67 h w) payment tv planes

end Balance69Apply
end
