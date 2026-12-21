import R27Loss77Freeze

/-! The two spaces live in the same polynomial ring. The terminal indices
and the components of the history are separate presentations.
The construction of the later presentation adapts the anchored reading
of R27Marks69 and the determinant calculation of R27Exclude73. -/
noncomputable section
namespace R27Loss77
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68 R27Marks69
open R27Degree70 R27Marked71 R27Exclude73Freeze
open R27Refine69 R27Germs70.Normalize EndCharts64 R27Terminal63.Components
open R27Refine69.Differential (before)
open R27Adjoint69 (CostPath ordSize logSize Tracks propagate seed seedNe seedAt plain)
open R27Step66 (Data vol volPair vol_ne dataExists)
open Module (finrank)
open R27Plane65 (Bideg)
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 10500
local notation "K₀" => R27Pencil59.K

open R27Real66 (Meeting Intrinsic growthTest rankAt)
open R27Loss77Freeze (window cuts fixedCuts charge gap fee relief localCut Allows Escape Collision)
open R27Exclude73 (Paid unitVal numerator)
variable {f : R} {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y) (M : Meeting z τ)
local notation "Y₁" => Meeting.A z τ M
local notation "g₀" => inc (f-(z.fixed.r:R))

section Later
open R27Line65 (gcut gsmul cutM)
open R27Intersection68.Ratio (region genSection)
structure LaterAtlas where
  C : Net z.y.G.X
  s : ∀ i : C.I, Γ((Y₁).bundle,C.U i)
  coords : ∀ i x hx, (Y₁).C.frames.basis x (germ _ (s i) x hx) = C.f i x
  plane : planeU z.y ≤ C.U C.o
  anchor : ∀ x (h : x ∈ C.U C.o) (h' : x ∈ region (Y₁)),
    germ _ (s C.o) x h = germ _ (genSection (Y₁)) x h'

theorem laterAnchored : Nonempty (LaterAtlas z τ M) := by
  let M := (Y₁).bundle
  let F := (Y₁).C.frames
  let a := F.basis
  let S := (Y₁).G.X
  let U : Option S → S.Opens := fun i => i.elim (region (Y₁)) F.U
  let s : ∀ i, Γ(M,U i) := fun i => match i with
    | none => genSection (Y₁)
    | some x => F.t x
  have gen (i : Option S) (x : S) (h : x ∈ U i) :
      OAI.NumberTheory.Vojta.Generates M (s i) x h := by
    cases i with
    | none => exact (Y₁).C.whole.baseChange x h
    | some y => exact F.gen y x h
  let w (i : Option S) (x : S) := if hx : x ∈ U i then a x (germ M (s i) x hx) else 1
  have eq (i : Option S) (x : S) (h : x ∈ U i) : a x (germ M (s i) x h) = w i x := by
    simp only [w,dite_eq_left h]
  have unit (i : Option S) (x : S) (h : x ∈ U i) : IsUnit (w i x) := by
    rw [← eq i x h]; exact (coordUnit a _ _ _).mp (gen i x h)
  have change (i j : Option S) : ∃ r : Γ(S,U i ⊓ U j), ∀ x (h : x ∈ U i ⊓ U j),
      w i x = atO _ x h r * w j x := by
    let V := U i ⊓ U j
    let v (x : ↥V) := w i x.val * Ring.inverse (w j x.val)
    suffices sol : ∃ r : Γ(S,V), ∀ x (h : x ∈ V), atO V x h r = v ⟨x,h⟩ by
      obtain ⟨r,hr⟩ := sol
      refine ⟨r,fun x h => ?_⟩
      rw [hr]; dsimp only [v]
      rw [mul_assoc,Ring.inverse_mul_cancel _ (unit j x h.2),mul_one]
    apply realizeFunctions v
    rintro ⟨x,hx⟩
    obtain ⟨W,k,l,hw,r,hr⟩ := spreadScalar M (s j) (s i) x hx.2 hx.1 (gen j x hx.2)
    refine ⟨W,le_inf l k,hw,r,fun y h => ?_⟩
    have H : w i y = atO W y h r * w j y := by
      rw [← eq i y (l h),← eq j y (k h),← gcut M l y h,← gcut M k y h]
      change cutM M l (s i) = r • cutM M k (s j) at hr
      erw [hr,gsmul,map_smul,smul_eq_mul]
    dsimp only [v]
    rw [H,mul_assoc,Ring.mul_inverse_cancel _ (unit j y (k h)),mul_one]
  let D : Net S := ⟨Option S,U,none,fun x => ⟨some x,F.mem x⟩,w,unit,change⟩
  refine ⟨D,s,eq,?_,fun _ _ _ => rfl⟩
  rintro _ ⟨x,_,rfl⟩
  exact R27Intersection68.Ratio.inside (Y₁) x

variable (A : LaterAtlas z τ M)

def laterPowers := fromFrames z.y A.C (Y₁).bundle (Y₁).C.frames.basis A.s A.coords
  (Y₁).C.equations.tensor

/-- Compare the two readings by the very same germ at every rational
pair. Neither a choice of terminal labels nor a coordinate change survives. -/
theorem laterRead (m : ℕ) (u : Sec (Y₁) m) :
    readLog z.y A.C A.plane (laterPowers z τ M A) m u = read (Y₁) m u := by
  let Y := (Y₁)
  let C : Net (Y₁).G.X := A.C
  let V : (Y₁).G.X.Opens := planeU z.y
  let s : (C.pow m).M V := Seat59.cut _ V (((laterPowers z τ M A) m).hom.app ⊤ u)
  let a := EndCharts64.coord z.y C A.plane m s
  have eq : (C.pow m).times C.o A.plane a = s :=
    (EndCharts64.coord z.y C A.plane m).symm_apply_apply _
  apply MvPolynomial.funext
  intro w
  let q := (algebraMap ℚ Seat56.ground).comp (MvPolynomial.eval w)
  let p : Pt Y.G.π Seat56.ground := ⟨spMap q ≫ Y.G.base.ι,ratUnique _ _⟩
  let x : (Y₁).G.X := supp p.val
  have hx : x ∈ V := ⟨_,trivial,rfl⟩
  obtain ⟨c,hc,ev⟩ := Y.C.equations.affine m u p q rfl
  let B := Classical.choice (Y.C.equations.tensor.powers Y.C.frames.basis m)
  have h := Y.C.whole.inside p q rfl
  have he : C.f C.o x = Y.C.frames.basis x (germ _ (genSection Y) x h) :=
    (A.coords _ _ (A.plane hx)).symm.trans (congrArg (Y.C.frames.basis x) (A.anchor x _ h))
  have val : atO V x hx a * (C.f C.o x)^m = B.β x (germ _ u x trivial) :=
    congrArg (fun v : (C.pow m).M V => v.val ⟨x,hx⟩) eq
  have cEq : atO V x hx a = c := by
    apply ((C.unit C.o x (A.plane hx)).pow m).mul_left_inj.mp
    exact val.trans ((congrArg (B.β x) hc).trans (by
      erw [map_smul,smul_eq_mul,B.pure,he]))
  apply (algebraMap ℚ Seat56.ground).injective
  exact (planeEval Y.G.base.ι p.val q rfl hx a).symm.trans
    ((congrArg (Scheme.stalkClosedPointTo p.val).hom cEq).trans ev)
def laterOrders : SectionOrders (Y₁) where
  I := Branch z.y
  fin := branchFinite z.y
  v := (boundary z.y τ).v
  a := readings z.y A.C τ
  regular := by
    intro m Q
    let W := chartSystem z.y A.C A.plane τ (tests z.y τ A.C A.plane (alignment z.y τ)) (laterPowers z τ M A)
    refine Iff.trans ?_ (W.image m Q)
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨s,laterRead z τ M A m s⟩
    rintro ⟨s,rfl⟩
    exact ⟨s,(laterRead z τ M A m s).symm⟩


variable (B : LaterAtlas z τ M)
local notation "Z" => initial (Y₁)
local notation "X₀" => before Z
local notation "D" => laterOrders z τ M B
local notation "g₁" => inc (f-(M.r:R))
open IsLocalRing
theorem laterPen (C : Data z.y) (i : Branch z.y) :
    let y := eta z.y i
    let v := (boundary z.y τ).v i
    v.v g₁ + v.v (atField z.y y (C.pen y)) = max 0 (v.v g₁) := by
  intro y v
  let e := atField z.y y
  let a := C.l y (val z.y y false)
  let b := C.pen y
  have nb : e b ≠ 0 := left_ne_zero_of_mul ((seedAt C y).symm ▸ seedNe C :
    atField z.y y (C.pen y) * vol z.y C.l y ≠ 0)
  have ng : g₁ ≠ 0 := Seat59.inc_ne (Y₁).genuine
  have eq : e (a - (Y₁).r*b) = g₁ * e b := by
    rw [map_sub,map_mul,map_natCast,show e a = inc f * e b from numerator z C y,
      map_sub,map_natCast,sub_mul]
  have ne : e (a-(Y₁).r*b) ≠ 0 := eq.symm ▸ mul_ne_zero ng nb
  have ran : v.R = e.range := (alignment z.y τ i).1
  have nn := ((v.regular _).mp (ran.ge ⟨_,rfl⟩ : e (a-(Y₁).r*b) ∈ v.R)).resolve_left ne
  rw [eq,v.product ng nb] at nn
  change v.v g₁ + v.v (e b) = _
  by_cases u : IsUnit b
  · rw [unitVal v e (atField_inj _ _) ran u] at nn ⊢
    omega
  have hu : IsUnit a := by
    obtain ⟨c,h⟩ := unitPair z.y z.free y
    obtain ⟨w,hw,H⟩ := Origin62.Division.frames c (C.l y)
    unfold a
    rw [H]
    exact hw.mul (h.resolve_right fun r => u (by unfold b Data.pen; rw [H]; exact hw.mul r))
  have u' : IsUnit (a - (Y₁).r*b) := by
    by_contra bad
    have r := (maximalIdeal (O y)).add_mem
      (show a - (Y₁).r*b ∈ maximalIdeal (O y) from bad)
      ((maximalIdeal (O y)).mul_mem_left ((Y₁).r : O y) (show b ∈ maximalIdeal (O y) from u))
    rw [sub_add_cancel] at r
    exact r hu
  have zero := unitVal v e (atField_inj _ _) ran u'
  rw [eq,v.product ng nb] at zero
  have pos := (posIff v e (atField_inj _ _) ran b nb).mpr u
  omega

theorem laterMass (sf : Squarefree (f-((Y₁).r:R)))
    (A : Differential.Data X₀ (Closed.levelD Z)) (i : Branch z.y) :
    let y := eta z.y i
    ∃ (q : R) (w : O y), IsUnit q ∧ IsUnit w ∧
      inc (f-(M.r:R)) * (D).a i * atField z.y y w * Differential.vol X₀ A.c y =
        inc q * xy X₀ A.c * atField z.y y (A.cut y) := by
  intro y
  obtain ⟨e⟩ := Differential.chosen X₀ (Closed.levelD Z) (Y₁).C.crossing
  let n := pointIso (Y₁).bundle B.C (Y₁).C.frames.basis B.s B.coords
  let h := e.symm ≪≫ n
  let s := fun j => n.inv.app _ (B.C.base j)
  obtain ⟨u,hu⟩ := scaleMass B.C h A.total (ξ z.y)
  have value (j : B.C.I) (ne : Nonempty (B.C.U j)) :
      mass Z A e (s j) ne = rho z.y u * wt z.y B.C j := by
    exact (congrArg (rho z.y) (hu j (inside z.y ne))).trans (map_mul _ _ _)
  obtain ⟨q,uq,H⟩ := normalize Z A e sf (s B.C.o) B.plane (splitGen B.C n B.C.o)
  let j := indexAt z.y B.C y
  have hj : y ∈ B.C.U j := index_mem z.y B.C y
  obtain ⟨w,uw,L⟩ := localMass Z A e (s j) y hj (splitGen B.C n j y hj)
  rw [value _ ⟨⟨_,B.plane (inside z.y (plane_ne z.y))⟩⟩] at H
  rw [value j ⟨⟨_,hj⟩⟩] at L
  have link : (D).a i * (rho z.y u * wt z.y B.C j) = rho z.y u * wt z.y B.C B.C.o := by
    change wt z.y B.C B.C.o / wt z.y B.C j * _ = _
    rw [mul_left_comm,div_mul_cancel₀ _ (weight_ne z.y B.C j (inside z.y ⟨⟨_,hj⟩⟩))]
  rw [L] at link
  rw [← link,← A.sectionAt y] at H
  have nz : Differential.vol X₀ A.d y ≠ 0 := by
    intro zero
    apply A.base_ne
    rw [← A.sectionAt y,zero,mul_zero]
  refine ⟨q,w,uq,uw,mul_right_cancel₀ nz ?_⟩
  change Seat58.inc (f-(M.r:R)) * (D).a i * Differential.atField X₀ y w *
    Differential.vol X₀ A.c y * _ = Seat58.inc q * xy X₀ A.c *
    Differential.atField X₀ y (A.cut y) * _
  simp only [mul_assoc] at H ⊢
  exact H


theorem laterCut (A : Differential.Data X₀ (Closed.levelD Z)) (j : Branch z.y) :
    let y := eta z.y j
    let i := atField z.y y
    let v := (boundary z.y τ).v j
    i (A.cut y) ≠ 0 ∧ v.v (i (A.cut y)) = 1 := by
  intro y i v
  let I := Closed.levelD Z
  have inf : y ∈ infinitySet z.y := by
    exact (branchCover z.y _).mpr ⟨j,(R27Terminal63.Components.generic z.y j).mem⟩
  have supp : y ∈ I.support := by
    change y ∈ ((Closed.levelD Z).support : Set (Y₁).G.X)
    erw [Closed.levelD,Seat59.support]
    exact fun ⟨q,_,h⟩ => inf ⟨q,h⟩
  have le : idealAt I y ≤ maximalIdeal (O y) := by
    refine iSup_le fun U => iSup_le fun hU => Ideal.map_le_iff_le_comap.mpr ?_
    intro r hr
    have q := (Scheme.IdealSheafData.mem_support_iff.mp supp) U
    have u := ((Y₁).G.X.mem_zeroLocus_iff _ _).mp q r hr
    exact fun hu => u (((Y₁).G.X.mem_basicOpen r _ hU).mpr hu)
  have rad : (idealAt I y).radical = idealAt I y := by
    erw [← Successor63.radical_stalk]
    exact congrArg (fun H : (Y₁).G.X.IdealSheafData => idealAt H y) (Seat59.reduced _ _ _)
  rw [(A.spec y).1] at rad le
  exact simpleCut (A := O y) v i (atField_inj z.y y) (alignment z.y τ j).1
    (alignment z.y τ j).2 (A.cut y) (A.spec y).2 rad le


end Later

section Volumes
variable (B : R27Marks69.Atlas z)
local notation "S₀" => orders z τ B
local notation "Z₀" => initial z.fixed
local notation "Z₁" => initial (Meeting.A z τ M)
local notation "X₀" => before Z₀
local notation "g₁" => inc (f-(M.r:R))

theorem readMass (v : Seat59.Place) {g a w V q x c : K₀}
    (ng : g ≠ 0) (na : a ≠ 0) (nw : w ≠ 0) (nv : V ≠ 0) (nq : q ≠ 0)
    (nx : x ≠ 0) (nc : c ≠ 0) (ow : v.v w = 0) (oq : v.v q = 0) (oc : v.v c = 1)
    (e : g * a * w * V = q * x * c) : v.v g + v.v a + v.v V = v.v x + 1 := by
  have h := congrArg v.v e
  rw [v.product (mul_ne_zero (mul_ne_zero ng na) nw) nv,v.product (mul_ne_zero ng na) nw,
    v.product ng na,v.product (mul_ne_zero nq nx) nc,v.product nq nx,ow,oq,oc] at h
  omega

theorem constantOrder (v : Seat59.Place) (p : R) (hp : IsUnit p) : v.v (inc p) = 0 := by
  obtain ⟨c,hc,ec⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hp
  rw [ec]
  exact v.constant c hc.ne_zero

/-- The determinant frame is shared, so its contribution cancels before
any rank calculation. The positive part is taken at the original level. -/
theorem orderChange (C : LaterAtlas z τ M) (sf : Squarefree (f-(z.fixed.r:R)))
    (i : Branch z.y) :
    let v := (boundary z.y τ).v i
    v.v ((laterOrders z τ M C).a i) = v.v ((S₀).a i) + max 0 (v.v g₀) := by
  intro v
  obtain ⟨A⟩ := Differential.data X₀ (Closed.levelD Z₀) z.fixed.C.crossing
  obtain ⟨L⟩ := Differential.data X₀ (Closed.levelD Z₁) M.C.crossing
  let N : Differential.Data X₀ (Closed.levelD Z₁) := {L with c := A.c}
  let y := eta z.y i
  let e := atField z.y y
  have ran : v.R = e.range := (alignment z.y τ i).1
  have nv := vol_ne z.y A.c (canonical z.y).1 y
  have nx : xy X₀ A.c ≠ 0 := by
    obtain ⟨w,uw,E⟩ := oriented X₀ A.c _ (inside z.y (plane_ne z.y))
    rw [E]
    exact mul_ne_zero (uw.map _).ne_zero (vol_ne z.y A.c (canonical z.y).1 _)
  obtain ⟨p,w,hp,hw,H⟩ := R27Exclude73.branchMass z τ B sf A i
  obtain ⟨q,u,hq,hu,G⟩ := laterMass z τ M C M.reduced N i
  have nc := R27Exclude73.branchCut z τ A i
  have nd := laterCut z τ M N i
  have a := readMass v (Seat59.inc_ne z.fixed.genuine) (all_ne z.y B.C B.plane τ i)
    (hw.map e).ne_zero nv (hp.map inc).ne_zero nx nc.1
    (unitVal v e (atField_inj _ _) ran hw) (constantOrder v p hp) nc.2 H
  have b := readMass v (Seat59.inc_ne M.h) (all_ne z.y C.C C.plane τ i)
    (hu.map e).ne_zero nv (hq.map inc).ne_zero nx nd.1
    (unitVal v e (atField_inj _ _) ran hu) (constantOrder v q hq) nd.2 G
  obtain ⟨U⟩ := dataExists z.y
  have old : v.v g₀ + v.v (e (U.pen y)) = max 0 (v.v g₀) := R27Exclude73.penOrder z τ U i
  have later : v.v g₁ + v.v (e (U.pen y)) = max 0 (v.v g₁) := laterPen z τ M U i
  have inv : (g₁)⁻¹ ∈ v.R := (Critical.family z.y z.free τ).2 M.r M.regular |>.2.1 i
  rw [← one_div,v.quotient one_ne_zero (Seat59.inc_ne M.h),v.one] at inv
  rw [max_eq_left inv] at later
  change v.v (readings z.y C.C τ i) = v.v (readings z.y B.C τ i) + _
  linear_combination b - a + old - later

theorem reliefIff (sf : Squarefree (f-(z.fixed.r:R))) (j : ℕ) (p : R) :
    p ∈ window z τ M j ↔ relief z τ B j p := by
  obtain ⟨C⟩ := laterAnchored z τ M
  by_cases h : p = 0
  · exact iff_of_true (h.symm ▸ zero_mem _) (.inl h)
  rw [relief,or_iff_right h]
  refine ((laterOrders z τ M C).regular j p).trans (forall_congr' fun i => ?_)
  let v := (boundary z.y τ).v i
  let a := (S₀).a i
  let b := (laterOrders z τ M C).a i
  have ha : a ≠ 0 := all_ne z.y B.C B.plane τ i
  have hb : b ≠ 0 := all_ne z.y C.C C.plane τ i
  have ch : v.v b = v.v a + max 0 (v.v g₀) := orderChange z τ M B C sf i
  change inc p * b^j ∈ v.R ↔ 0 ≤ v.v (inc p * a^j) + (j:ℤ) * max 0 (v.v g₀)
  rw [v.regular,or_iff_right (mul_ne_zero (Seat59.inc_ne h) (pow_ne_zero j hb)),
    v.product (Seat59.inc_ne h) (pow_ne_zero j hb),v.product (Seat59.inc_ne h) (pow_ne_zero j ha),
    v.power hb,v.power ha,ch,mul_add,← add_assoc]

theorem includesOld (sf : Squarefree (f-(z.fixed.r:R))) (j : ℕ) :
    z.fixed.adj.W j ≤ window z τ M j := by
  obtain ⟨B'⟩ := R27Marks69.anchored z
  intro p hp
  apply (reliefIff z τ M B' sf j p).mpr
  refine or_iff_not_imp_left.mpr fun np i => add_nonneg ?_ (mul_nonneg (Int.natCast_nonneg _) (le_max_left _ _))
  exact ((((orders z τ B').v i).regular _).mp (((orders z τ B').regular j p).mp hp i)).resolve_left
    (mul_ne_zero (Seat59.inc_ne np) (pow_ne_zero j (all_ne z.y B'.C B'.plane τ i)))

theorem sameWindow (sf : Squarefree (f-(z.fixed.r:R))) (N : Meeting z τ) (j : ℕ) :
    window z τ M j = window z τ N j := by
  obtain ⟨B'⟩ := R27Marks69.anchored z
  ext p
  exact (reliefIff z τ M B' sf j p).trans (reliefIff z τ N B' sf j p).symm

end Volumes

section Ranks
theorem memCut (v : Seat59.Place) (a : K₀) (j : ℕ) (p : R) :
    p ∈ localCut v a j ↔ inc p * a^j ∈ v.R := by
  by_cases n : a^j = 0
  · rw [localCut,ite_eq_left n,n,mul_zero]
    exact iff_of_true trivial (zero_mem _)
  by_cases np : p = 0
  · rw [np,map_zero,zero_mul]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [localCut,ite_eq_right n,v.regular,or_iff_right (mul_ne_zero (Seat59.inc_ne np) n),
    v.product (Seat59.inc_ne np) n]
  change (p = 0 ∨ -v.v (a^j) - 1 < v.v (inc p)) ↔ _
  rw [or_iff_right np]
  change -v.v (a^j) - 1 < v.v (inc p) ↔ 0 ≤ v.v (inc p) + v.v (a^j)
  omega

theorem fitsCut (j : ℕ) (i : z.fixed.D.I) (w : window z τ M j) :
    w ∈ cuts z τ M j i ↔ inc w.val * z.fixed.C.a i ^ j ∈ (z.fixed.D.v i).R :=
  memCut (z.fixed.D.v i) (z.fixed.C.a i) j w.val

theorem jointTest {ι W : Type} [AddCommGroup W] [Module ℚ W]
    (U : ι → Submodule ℚ W) (w : W) :
    w ∈ LinearMap.ker (R27Marked71.restrictAll U) ↔ ∀ i, w ∈ U i := by
  rw [LinearMap.mem_ker]
  constructor
  · intro e i
    have h : (U i).mkQ w = 0 := congrFun e i
    rwa [← LinearMap.mem_ker,Submodule.ker_mkQ] at h
  intro h
  funext i
  change (U i).mkQ w = 0
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact h i

theorem jointImage (j : ℕ) :
    (LinearMap.ker (R27Marked71.restrictAll (cuts z τ M j))).map (window z τ M j).subtype =
      window z τ M j ⊓ z.fixed.adj.W j := by
  ext p
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w.property,(z.fixed.adj.regular j w.val).mpr fun i =>
      (fitsCut z τ M j i w).mp ((jointTest _ w).mp hw i)⟩
  rintro ⟨hp,hg⟩
  exact ⟨⟨p,hp⟩,(jointTest _ _).mpr fun i => (fitsCut z τ M j i _).mpr
    ((z.fixed.adj.regular j p).mp hg i),rfl⟩

theorem finiteW (Y : Seat59.Fixed f) (j : ℕ) : Module.Finite ℚ (Y.adj.W j) :=
  Submodule.finiteDimensional_of_le (R27Plane65.oldBound Y j)

theorem jointSize (j : ℕ) :
    charge (cuts z τ M j) + finrank ℚ (window z τ M j ⊓ z.fixed.adj.W j : Submodule ℚ R) =
      finrank ℚ (window z τ M j) := by
  let _ := finiteW (Y₁) j
  let V := window z τ M j
  rw [← jointImage z τ M j,← (LinearMap.ker (R27Marked71.restrictAll (cuts z τ M j))).equivMapOfInjective
    V.subtype V.subtype_injective |>.finrank_eq]
  exact ranks _

theorem comparison : R27Loss77Freeze.Comparison := by
  intro f' T' u t N A sf j
  have incW := includesOld u t N sf j
  have eq := jointSize u t N j
  rw [inf_eq_right.mpr incW] at eq
  exact ⟨reliefIff u t N A sf j,incW,eq⟩

theorem exactGap (j : ℕ) :
    gap (cuts z τ M j) ↔ 1 < finrank ℚ (window z τ M j ⊓ z.fixed.adj.W j : Submodule ℚ R) := by
  have := jointSize z τ M j
  unfold gap
  omega

theorem splitCost (j : ℕ) [Fintype z.fixed.D.I] :
    (∑ i, fee z τ M j i) = R27Marked71.missing (cuts z τ M j) + charge (cuts z τ M j) := by
  let _ := finiteW (Y₁) j
  exact splitRank _

theorem sumTest (j : ℕ) [Fintype z.fixed.D.I]
    (h : (∑ i, fee z τ M j i) + 1 < finrank ℚ (window z τ M j)) :
    gap (cuts z τ M j) := by
  rw [splitCost] at h
  unfold gap
  omega

theorem surviving (j : ℕ) (h : gap (cuts z τ M j)) :
    ∃ u v : R, LinearIndependent ℚ ![u,v] ∧ u ∈ window z τ M j ∧ v ∈ window z τ M j ∧
      u ∈ z.fixed.adj.W j ∧ v ∈ z.fixed.adj.W j := by
  let U := (window z τ M j ⊓ z.fixed.adj.W j : Submodule ℚ R)
  have dim : 1 < finrank ℚ U := (exactGap z τ M j).mp h
  have nt : Nontrivial U := Module.nontrivial_of_finrank_pos (R := ℚ) (by omega)
  obtain ⟨⟨q,hq⟩,nq⟩ := exists_ne (0 : U)
  have nz : q ≠ 0 := fun e => nq (Subtype.ext e)
  have out : ¬ U ≤ Submodule.span ℚ {q} := by
    intro le
    have r := Submodule.finrank_mono le
    rw [finrank_span_singleton nz] at r
    omega
  obtain ⟨p,hp,no⟩ := Set.not_subset.mp out
  refine ⟨p,q,linearIndependent_fin2.mpr ⟨nz,?_⟩,hp.1,hq.1,hp.2,hq.2⟩
  exact fun c e => no (Submodule.mem_span_singleton.mpr ⟨c,e⟩)

theorem complementary (hd : 0 < f.totalDegree) (comp : Composed z.fixed)
    (rigid : RigidPole z.fixed) (j : ℕ) (hj : 0 < j) :
    finrank ℚ (window z τ M j) ≤ charge (cuts z τ M j) + 1 := by
  have := finiteW z.fixed j
  have b := (Submodule.finrank_mono (inf_le_right : window z τ M j ⊓ z.fixed.adj.W j ≤
    z.fixed.adj.W j)).trans ((commonLimit z.fixed hd comp j).2 rigid hj)
  rw [← jointSize z τ M j]
  exact Nat.add_le_add_left b _

theorem transfer (v : Seat59.Place) (a b : K₀) {j : ℕ} (hj : 0 < j) (h : Allows v a b)
    {p : R} (mem : inc p * b^j ∈ v.R) : inc p * a^j ∈ v.R := by
  rcases h with rfl|⟨nb,ok⟩
  · rw [zero_pow hj.ne',mul_zero]; exact zero_mem _
  have h := v.R.mul_mem mem (v.R.pow_mem ok j)
  rwa [mul_assoc,← mul_pow,mul_div_cancel₀ _ nb] at h

theorem ofAllows (j : ℕ) (hj : 0 < j) (i : z.fixed.D.I)
    (h : Allows (z.fixed.D.v i) (z.fixed.C.a i) ((Y₁).C.a i)) :
    cuts z τ M j i = ⊤ := by
  apply top_unique
  intro p _
  exact (fitsCut z τ M j i p).mpr (transfer _ _ _ hj h (((Y₁).adj.regular _ _).mp p.property i))

theorem chargeAt (j : ℕ) (p : R) (hp : p ∈ window z τ M j) (i : z.fixed.D.I)
    (no : inc p * z.fixed.C.a i^j ∉ (z.fixed.D.v i).R) : 0 < fee z τ M j i := by
  let _ := finiteW (Y₁) j
  have lt : cuts z τ M j i < ⊤ := lt_top_iff_ne_top.mpr fun h =>
    no ((fitsCut z τ M j i ⟨p,hp⟩).mp (by rw [h]; trivial))
  have e := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_top] at e
  have := (cuts z τ M j i).finrank_quotient_add_finrank
  unfold fee
  omega

end Ranks

section Fixed

/-- Saturation followed by cancellation at a fixed place works across
presentations. In degree zero use the old line to identify the scalar. -/
theorem fixedTransfer {Y : Seat59.Fixed f} (U V : SectionOrders Y)
    (j : ℕ) (hj : 0 < j) (p : R) (np : p ≠ 0)
    (test : ∀ i, fixedAt U i → inc p * U.a i ^ j ∈ (U.v i).R)
    (i : V.I) (fi : fixedAt V i) :
    inc p * V.a i ^ j ≠ 0 ∧ (V.v i).v (inc p * V.a i ^ j) = 0 := by
  obtain ⟨m,h,nh,H,ph⟩ := saturate U test
  have W := Y.adj.multiply H ph
  have P : p*(h*(p*h)) ∈ Y.adj.W (j+(m+(j+m))) := by
    rw [← mul_assoc,← add_assoc]
    exact Y.adj.multiply ph ph
  have nz := mul_ne_zero nh (mul_ne_zero np nh)
  obtain ⟨n,e⟩ := fi _ (by omega : 0 < m+(j+m)) _ W nz
  obtain ⟨b,a⟩ := fi _ (by omega : 0 < j+(m+(j+m))) _ P (mul_ne_zero np nz)
  rw [map_mul,pow_add,mul_mul_mul_comm] at b a
  rw [(V.v i).product (left_ne_zero_of_mul b) n,e,add_zero] at a
  exact ⟨left_ne_zero_of_mul b,a⟩

theorem proportional {Y : Seat59.Fixed f} (pos : 0 < f.totalDegree) (comp : Composed Y)
    (rigid : RigidPole Y) {m : ℕ} (hm : 0 < m) {p q : R}
    (hp : p ∈ Y.adj.W m) (hq : q ∈ Y.adj.W m) (nq : q ≠ 0) :
    ∃ c : ℚ, p = MvPolynomial.C c * q := by
  rcases R27Exclude73.oneString Y pos comp rigid hm with zero|⟨u,_,basis⟩
  · rw [zero] at hq
    exact (nq hq).elim
  obtain ⟨a,A⟩ := basis p hp
  obtain ⟨b,B⟩ := basis q hq
  have nb : b ≠ 0 := fun k => nq (by rw [B,k,map_zero,zero_mul])
  exact ⟨a/b,by rw [A,B,← mul_assoc,← map_mul,div_mul_cancel₀ _ nb]⟩

/-- In the rigid composed case clearing is reversible at the original
power. Multiplying the clearer once more avoids a zero exponent. -/
theorem fixedExact {Y : Seat59.Fixed f} (U : SectionOrders Y)
    (pos : 0 < f.totalDegree) (comp : Composed Y) (rigid : RigidPole Y)
    {j : ℕ} (hj : 0 < j) (p : R) :
    (∀ i, fixedAt U i → inc p * U.a i ^ j ∈ (U.v i).R) ↔ p ∈ Y.adj.W j := by
  refine ⟨fun test => ?_,fun h i _ => (U.regular j p).mp h i⟩
  by_cases np : p = 0
  · rw [np]; exact zero_mem _
  obtain ⟨m,h,nh,H,ph⟩ := saturate U test
  let n := m+(j+m)
  let q := h*(p*h)
  have hn : 0 < n := by unfold n; omega
  have nq : q ≠ 0 := mul_ne_zero nh (mul_ne_zero np nh)
  have W : q ∈ Y.adj.W n := Y.adj.multiply H ph
  have P : p*q ∈ Y.adj.W (j+n) := by
    unfold q n
    rw [← mul_assoc,← add_assoc]
    exact Y.adj.multiply ph ph
  have hq := Y.adj.raise W (j+n)
  rw [mul_comm n] at hq
  obtain ⟨c,e⟩ := proportional pos comp rigid (Nat.mul_pos (by omega) hn)
    (Y.adj.raise P n) hq (pow_ne_zero _ nq)
  rw [mul_pow,pow_add q j n,← mul_assoc] at e
  have eq := mul_right_cancel₀ (pow_ne_zero n nq) e
  have Q : p^n ∈ Y.adj.W (j*n) := by
    rw [eq,← MvPolynomial.smul_eq_C_mul,mul_comm j]
    exact Submodule.smul_mem _ c (Y.adj.raise W j)
  apply (U.regular j p).mpr
  intro i
  apply recoverOrder (U.v i) hn
  rw [mul_pow,← map_pow,← pow_mul]
  exact (U.regular _ _).mp Q i

theorem fixedKernel (pos : 0 < f.totalDegree) (comp : Composed z.fixed)
    (rigid : RigidPole z.fixed) {j : ℕ} (hj : 0 < j) :
    LinearMap.ker (R27Marked71.restrictAll (fixedCuts z τ M j)) =
    LinearMap.ker (R27Marked71.restrictAll (cuts z τ M j)) := by
  ext w
  rw [jointTest,jointTest]
  constructor
  · intro ok
    have h := (fixedExact (chartOrders z.fixed) pos comp rigid hj w.val).mp (by
      intro i fi
      have e : w ∈ fixedCuts z τ M j i := ok i
      unfold fixedCuts at e
      rw [ite_eq_left (show FixedOrder z.fixed i from fi)] at e
      exact (fitsCut z τ M j i w).mp e)
    exact fun i => (fitsCut z τ M j i w).mpr ((z.fixed.adj.regular _ _).mp h i)
  intro h i
  rw [fixedCuts]
  split
  · exact h i
  exact Submodule.mem_top

theorem fixedCharge (pos : 0 < f.totalDegree) (comp : Composed z.fixed)
    (rigid : RigidPole z.fixed) {j : ℕ} (hj : 0 < j) :
    charge (fixedCuts z τ M j) = charge (cuts z τ M j) := by
  let _ := finiteW (Y₁) j
  have a := ranks (fixedCuts z τ M j)
  rw [fixedKernel z τ M pos comp rigid hj] at a
  exact Nat.add_right_cancel (a.trans (ranks (cuts z τ M j)).symm)

theorem fixedReduction (B : R27Marks69.Atlas z) (sf : Squarefree (f-(z.fixed.r:R)))
    {j : ℕ} (hj : 0 < j) (w : window z τ M j) :
    w ∈ LinearMap.ker (R27Marked71.restrictAll (fixedCuts z τ M j)) ↔
    ∀ i, fixedAt (orders z τ B) i → 0 < ((orders z τ B).v i).v g₀ →
      inc w.val * (orders z τ B).a i^j ∈ ((orders z τ B).v i).R := by
  let D := orders z τ B
  let U := chartOrders z.fixed
  rw [jointTest]
  by_cases np : w.val = 0
  · constructor
    · intro _ i _ _
      rw [np,map_zero,zero_mul]; exact zero_mem _
    intro _ i
    rw [show w = 0 from Subtype.ext np]
    exact zero_mem _
  constructor
  · intro h i fi _
    have a := fixedTransfer U D j hj w.val np (by
      intro k hk
      have e : w ∈ fixedCuts z τ M j k := h k
      unfold fixedCuts at e
      rw [ite_eq_left (show FixedOrder z.fixed k from hk)] at e
      exact (fitsCut z τ M j k w).mp e) i fi
    exact ((D.v i).regular _).mpr (.inr a.2.ge)
  intro tests k
  by_cases fk : FixedOrder z.fixed k
  · rw [fixedCuts,ite_eq_left fk,fitsCut]
    have r := ((reliefIff z τ M B sf j w.val).mp w.property).resolve_left np
    have a := fixedTransfer D U j hj w.val np (by
      intro i fi
      by_cases hit : 0 < (D.v i).v g₀
      · exact tests i fi hit
      have b := r i
      rw [max_eq_left (le_of_not_gt hit),mul_zero,add_zero] at b
      exact ((D.v i).regular _).mpr (.inr b)) k fk
    exact ((U.v k).regular _).mpr (.inr a.2.ge)
  rw [fixedCuts,ite_eq_right fk]
  exact Submodule.mem_top

/-- No nonzero adjoints is a genuine alternative. In the other case
the one surviving dimension persists through all multiples. -/
theorem primitiveLoss {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (pos : 0 < f.totalDegree) (comp : Composed z.fixed) (rigid : RigidPole z.fixed)
    {j : ℕ} (hj : 0 < j) :
    (z.fixed.adj.W j = ⊥ ∧ charge (cuts z τ M j) = finrank ℚ (window z τ M j)) ∨
    ∃ q : R, StringAt z.fixed j q 0 ∧ ∀ k : ℕ, 0 < k →
      q^k ∈ z.fixed.adj.W (j*k) ∧ closedMap z.fixed (q^k) ≠ 0 ∧
      charge (cuts z τ M (j*k)) + 1 = finrank ℚ (window z τ M (j*k)) := by
  obtain ⟨B⟩ := R27Marks69.anchored z
  have sf : Squarefree (f-(z.fixed.r:R)) := (show Prime (f-(z.fixed.r:R)) from
    by simpa using primeLevel hs arc z.fixed.r).squarefree
  rcases R27Exclude73.primitiveAt z.fixed hs arc pos comp rigid hj with h|⟨q,str,H⟩
  · have e := (comparison z τ M B sf j).2.2
    rw [h,finrank_bot,add_zero] at e
    exact .inl ⟨h,e⟩
  refine .inr ⟨q,str,fun k hk => ?_⟩
  obtain ⟨mem,ne,_⟩ := H k hk
  have nq : q^k ≠ 0 := fun e => ne (by rw [e,map_zero])
  have nz : (⊥ : Submodule ℚ R) < z.fixed.adj.W (j*k) := bot_lt_iff_ne_bot.mpr
    (fun h => nq (by rwa [h] at mem))
  have := finiteW z.fixed (j*k)
  have lo := Submodule.finrank_lt_finrank_of_lt nz
  rw [finrank_bot] at lo
  have hi := (commonLimit z.fixed pos comp (j*k)).2 rigid (Nat.mul_pos hj hk)
  have e := (comparison z τ M B sf (j*k)).2.2
  rw [show finrank ℚ (z.fixed.adj.W (j*k)) = 1 from le_antisymm hi lo] at e
  exact ⟨mem,ne,e⟩
end Fixed

section Growth

theorem faster (pos : 0 < f.totalDegree) (comp : Composed z.fixed)
    (rigid : RigidPole z.fixed) (big : Intrinsic z) (d : ℕ) :
    ∃ j : ℕ, 0 < j ∧ d*j < charge (cuts z τ M j) := by
  by_contra! small
  apply (growthTest z τ pos).mp big
  refine ⟨d,fun j => ?_⟩
  rw [← rankAt z τ pos M j]
  by_cases hj : 0 < j
  · exact (complementary z τ M pos comp rigid j hj).trans (Nat.add_le_add_right (small j hj) _)
  have h := Submodule.finrank_mono (R27Plane65.oldBound (Y₁) j)
  rw [show j = 0 by omega,mul_zero,R27Plane65.rankZero] at h
  rw [show j = 0 by omega,mul_zero]
  exact h

theorem oneExpensive (pos : 0 < f.totalDegree) (comp : Composed z.fixed)
    (rigid : RigidPole z.fixed) (big : Intrinsic z) :
    ∃ i, FixedOrder z.fixed i ∧ ∀ d : ℕ, ∃ j : ℕ, 0 < j ∧ d*j < fee z τ M j i := by
  by_contra! small
  have each (i : z.fixed.D.I) : ∃ d : ℕ, ∀ j : ℕ, 0 < j →
      finrank ℚ ((window z τ M j) ⧸ fixedCuts z τ M j i) ≤ d*j := by
    by_cases h : FixedOrder z.fixed i
    · obtain ⟨d,b⟩ := small i h
      exact ⟨d,fun j hj => by rw [fixedCuts,ite_eq_left h]; exact b j hj⟩
    refine ⟨0,fun j _ => ?_⟩
    let _ := finiteW (Y₁) j
    have r := (fixedCuts z τ M j i).finrank_quotient_add_finrank
    rw [fixedCuts,ite_eq_right h,finrank_top] at r
    rw [fixedCuts,ite_eq_right h]
    omega
  choose d hd using each
  let _ := z.fixed.D.fin
  let _ := Fintype.ofFinite z.fixed.D.I
  obtain ⟨j,hj,gt⟩ := faster z τ M pos comp rigid big (∑ i, d i)
  let _ := finiteW (Y₁) j
  have s := Finset.sum_le_sum (s := Finset.univ) fun i _ => hd i j hj
  rw [splitRank,← Finset.sum_mul] at s
  rw [← fixedCharge z τ M pos comp rigid hj] at gt
  exact gt.not_ge ((Nat.le_add_left _ _).trans s)

theorem uniformExpense (sf : Squarefree (f-(z.fixed.r:R))) (pos : 0 < f.totalDegree)
    (comp : Composed z.fixed) (rigid : RigidPole z.fixed) (big : Intrinsic z) :
    ∃ i, FixedOrder z.fixed i ∧ ∀ d : ℕ, ∃ j : ℕ, 0 < j ∧
      ∀ N : Meeting z τ, d*j < fee z τ N j i := by
  let L := R27Real66.meet z τ pos
  obtain ⟨i,hi,all⟩ := oneExpensive z τ L pos comp rigid big
  refine ⟨i,hi,fun d => ?_⟩
  obtain ⟨j,hj,h⟩ := all d
  refine ⟨j,hj,fun N => ?_⟩
  let cost (V : Submodule ℚ R) := finrank ℚ (V ⧸
    (localCut (z.fixed.D.v i) (z.fixed.C.a i) j).comap V.subtype)
  change d*j < cost (window z τ N j)
  rw [← sameWindow z τ L sf N j]
  exact h
end Growth

section Extremal
/-- A single rational element realizes the minimum on a basis at all
specified places. No order of a zero basis element is used. -/
theorem extremal {ι : Type} [Finite ι] [Nonempty ι] (V : Submodule ℚ R)
    (fin : Module.Finite ℚ V) (live : ∃ q ∈ V, q ≠ 0) (v : ι → Seat59.Place) :
    ∃ p ∈ V, p ≠ 0 ∧ ∀ q ∈ V, ∀ i, inc q / inc p ∈ (v i).R := by
  obtain ⟨q,hq,nq⟩ := live
  let _ : Nontrivial V := ⟨⟨⟨q,hq⟩,0,fun h => nq (congrArg Subtype.val h)⟩⟩
  let _ : Nonempty (Fin (finrank ℚ V)) := ⟨⟨0,Module.finrank_pos⟩⟩
  let b := Module.finBasis ℚ V
  let m (i : ι) := Finset.univ.inf' Finset.univ_nonempty
    (fun a => (v i).v (inc (b a).val))
  let U (i : ι) := ((v i).above (m i)).comap V.subtype
  have proper (i : ι) : U i ≠ ⊤ := by
    obtain ⟨a,_,eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a => (v i).v (inc (b a).val))
    intro e
    have h : b a ∈ U i := by rw [e]; trivial
    exact (show m i = _ from eq).not_lt (Or.resolve_left
      (show (b a).val ∈ (v i).above (m i) from h) (fun z => b.ne_zero a (Subtype.ext z)))
  obtain ⟨p,hp⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U proper
  have np : p.val ≠ 0 := fun h => hp (Classical.arbitrary ι) (Or.inl h)
  refine ⟨p.val,p.property,np,fun r hr i => ?_⟩
  by_cases nr : r = 0
  · rw [nr,map_zero,zero_div]; exact zero_mem _
  have all : ⊤ ≤ ((v i).above (m i - 1)).comap V.subtype := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have le : m i ≤ (v i).v (inc (b a).val) := Finset.inf'_le _ (Finset.mem_univ a)
    exact Or.inr (show m i - 1 < (v i).v (inc (b a).val) by omega)
  have low : m i - 1 < (v i).v (inc r) :=
    Or.resolve_left (show r ∈ (v i).above (m i - 1) from all (show (⟨r,hr⟩ : V) ∈ ⊤ from trivial)) nr
  have le : (v i).v (inc p.val) ≤ m i := le_of_not_gt fun gt => hp i (Or.inr gt)
  exact ((v i).quotient (Seat59.inc_ne nr) (Seat59.inc_ne np)).mpr (le.trans (show m i ≤ (v i).v (inc r) by omega))

/-- The sharp local comparison, even if a later raw weight is zero. -/
theorem worstTest (v : Seat59.Place) (V : Submodule ℚ R) (a : K₀) (j : ℕ)
    {p : R} (hp : p ∈ V) (np : p ≠ 0) (all : ∀ q ∈ V, inc q / inc p ∈ v.R) :
    (∀ q ∈ V, inc q * a^j ∈ v.R) ↔ inc p * a^j ∈ v.R := by
  refine ⟨fun h => h p hp,fun h q hq => ?_⟩
  have b := v.R.mul_mem (all q hq) h
  rwa [← mul_assoc,div_mul_cancel₀ _ (Seat59.inc_ne np)] at b
end Extremal

section Witness
variable (B : R27Marks69.Atlas z)
local notation "S₀" => orders z τ B
local notation "P₀" => pencil target z

theorem paidRelief {a : ℕ} (ha : a ≤ 1) {q : R} (h : Paid z τ B a q) :
    relief z τ B 1 q := by
  refine or_iff_not_imp_left.mpr fun nq i => ?_
  have e := h i nq
  rw [pow_one,Nat.cast_one,one_mul]
  omega

/-- For positive ordinary surplus use a section with a unit of slack on
the negative fixed component. At equality use both log sections. This
forces a specific failed cut, rather than only existence of a positive order. -/
theorem failedCut (hd : 2 < f.totalDegree) (sf : Squarefree (f-(z.fixed.r:R)))
    (comp : Composed z.fixed) (rigid : RigidPole z.fixed) {γ : ℕ}
    {pos : 0 < f.totalDegree} {j l : ℕ} (path : CostPath pos z.y j l)
    (ordinary : j+2*γ ≤ ordSize f.totalDegree)
    (logarithmic : j < ordSize f.totalDegree ∨ l+2 < logSize f.totalDegree) :
    ∃ (q : R) (i : (S₀).I), relief z τ B 1 q ∧ fixedAt (S₀) i ∧
      inc q * (S₀).a i ∉ ((S₀).v i).R ∧ 0 < ((S₀).v i).v g₀ ∧
      (0 < γ → 1 < ((S₀).v i).v g₀) := by
  obtain ⟨o,b⟩ := R27Exclude73.families z τ B sf hd path
  by_cases cheap : j < ordSize f.totalDegree
  · obtain ⟨q,nq,w⟩ := R27Exclude73.ordinarySection z τ B hd o cheap
    obtain ⟨u,fu,down⟩ := R27Exclude73.actualPole z τ B pos rigid
    have fail : ∃ i, fixedAt (S₀) i ∧ inc q * (S₀).a i ∉ ((S₀).v i).R := by
      by_contra! all
      have e := (fixedTransfer (S₀) (S₀) 1 (by decide) q nq
        (fun i hi => by rw [pow_one]; exact all i hi) u fu).2
      have h := w u nq
      rw [pow_one] at e
      rw [max_eq_left down.le,e] at h
      omega
    obtain ⟨v,fv,miss⟩ := fail
    have bad := fun a => miss ((((S₀).v v).regular _).mpr (.inr a))
    have bound := w v nq
    have dbl : 1 < ((S₀).v v).v g₀ := by
      by_contra! le
      have l' := max_le (by decide : (0:ℤ) ≤ 1) le
      exact bad (by omega)
    exact ⟨q,v,paidRelief z τ B (by decide) w,fv,miss,by omega,fun _ => dbl⟩
  have zero : γ = 0 := by omega
  obtain ⟨p,q,nq,hp,hq,out⟩ := R27Exclude73.logPair z τ B hd b (logarithmic.resolve_left cheap)
  have fail : ∃ r, Paid z τ B 1 r ∧ ∃ i, fixedAt (S₀) i ∧ inc r * (S₀).a i ∉ ((S₀).v i).R := by
    by_contra! all
    exact out (R27Exclude73.saturatedRatio (S₀) comp p q nq (all p hp) (all q hq))
  obtain ⟨r,hr,i,fi,miss⟩ := fail
  have nr : r ≠ 0 := by rintro rfl; simp at miss
  refine ⟨r,i,paidRelief z τ B le_rfl hr,fi,miss,?_,fun h => (h.ne' zero).elim⟩
  by_contra! le
  have h := hr i nr
  rw [max_eq_left le] at h
  exact miss ((((S₀).v i).regular _).mpr (.inr (by omega)))

theorem strictAt (v : Seat59.Place) {p : R} {a b : K₀} (ok : inc p * b ∈ v.R)
    (bad : inc p * a ∉ v.R) :
    a ≠ 0 ∧ (b = 0 ∨ v.v a < v.v b) := by
  have na : a ≠ 0 := by rintro rfl; simp at bad
  refine ⟨na,or_iff_not_imp_left.mpr fun nb => lt_of_not_ge fun le => ?_⟩
  have ratio := (v.quotient na nb).mpr le
  have h := v.R.mul_mem ok ratio
  rw [mul_assoc,mul_div_cancel₀ _ nb] at h
  exact bad h

theorem persists (v : Seat59.Place) {p : R} {a : K₀} (fail : inc p * a ∉ v.R)
    {j : ℕ} (hj : 0 < j) : inc (p^j) * a^j ∉ v.R := by
  rw [map_pow,← mul_pow]
  exact fun h => fail (recoverOrder v hj h)

theorem combine (sf : Squarefree (f-(z.fixed.r:R))) (pos : 0 < f.totalDegree)
    (rigid : RigidPole z.fixed) {γ : ℕ} (big : 0 < γ → Intrinsic z)
    (q : R) (v : (S₀).I) (hq : relief z τ B 1 q) (fv : fixedAt (S₀) v)
    (fail : inc q * (S₀).a v ∉ ((S₀).v v).R) (up : 0 < ((S₀).v v).v g₀)
    (dbl : 0 < γ → 1 < ((S₀).v v).v g₀) : Collision z τ B γ := by
  let L := R27Real66.meet z τ pos
  let V := window z τ L 1
  have nq : q ≠ 0 := by rintro rfl; simp at fail
  have qV := (reliefIff z τ L B sf 1 q).mpr hq
  let _ := z.fixed.D.fin
  let _ := (S₀).fin
  let _ : Nonempty z.fixed.D.I := ⟨z.fixed.D.old⟩
  let places : z.fixed.D.I ⊕ (S₀).I → Seat59.Place := Sum.elim z.fixed.D.v (S₀).v
  obtain ⟨p,hp,np,all⟩ := extremal V (finiteW (Meeting.A z τ L) 1) ⟨q,qV,nq⟩ places
  have bad : inc p * (S₀).a v ∉ ((S₀).v v).R := by
    intro ok
    have e := ((S₀).v v).R.mul_mem (show inc q / inc p ∈ ((S₀).v v).R from all q qV (.inr v)) ok
    rw [← mul_assoc,div_mul_cancel₀ _ (Seat59.inc_ne np)] at e
    exact fail e
  have blocked : ∃ k, FixedOrder z.fixed k ∧ inc p * z.fixed.C.a k ∉ (z.fixed.D.v k).R := by
    by_contra! no
    have a := (fixedTransfer (chartOrders z.fixed) (S₀) 1 (by decide) p np
      (fun i hi => by rw [pow_one]; exact no i hi) v fv).2
    rw [pow_one] at a
    exact bad ((((S₀).v v).regular _).mpr (.inr a.ge))
  obtain ⟨k,fk,lose⟩ := blocked
  have every (N : Meeting z τ) : p ∈ window z τ N 1 := by
    rw [← sameWindow z τ L sf N 1]
    exact hp
  have localOk (N : Meeting z τ) : inc p * (Meeting.A z τ N).C.a k ∈ (z.fixed.D.v k).R := by
    have a := ((Meeting.A z τ N).adj.regular 1 p).mp (every N) k
    rwa [pow_one] at a
  obtain ⟨u,fu,down⟩ := R27Exclude73.actualPole z τ B pos rigid
  refine ⟨big,p,k,u,v,np,fk,(strictAt _ (localOk L) lose).1,fu,fv,down,up,dbl,
    R27Exclude73.verticalAt z τ v up,?_,?_,fun N => (strictAt _ (localOk N) lose).2,?_⟩
  · intro i e
    have inv : (g₀)⁻¹ ∈ ((S₀).v v).R := e.symm ▸ z.fixed.inv i
    rw [← one_div,((S₀).v v).quotient one_ne_zero (Seat59.inc_ne z.fixed.genuine),((S₀).v v).one] at inv
    exact up.not_ge inv
  · intro N r hr
    rw [← sameWindow z τ L sf N 1] at hr
    exact ⟨fun i => all r hr (.inl i),fun i => all r hr (.inr i)⟩
  intro j hj
  have rejected := persists _ lose hj
  refine ⟨persists _ bad hj,rejected,fun N => ?_⟩
  have h := (Meeting.A z τ N).adj.raise (every N) j
  rw [one_mul] at h
  exact ⟨h,chargeAt z τ N j _ h k rejected⟩

theorem forced : R27Loss77Freeze.Forced := by
  intro s t f' hs hd hi hu ns arc w P tr neg comp τ' C γ st
  let _ := (P.finite tr).fintype
  have pos : 0 < f'.totalDegree := by omega
  have reg := domainRegular f' _ ns
  have sf : Squarefree (f'-(w.fixed.r:R)) := (show Prime (f'-(w.fixed.r:R)) from
    by simpa using primeLevel hs arc w.fixed.r).squarefree
  obtain ⟨j,l,path⟩ := R27Adjoint69.paths pos w.y w.valid
  have rig := (R27Exclude73.exceptionalAt w τ' C tr hs hd reg arc neg comp st path).1
  obtain ⟨o,b⟩ := R27Reached71.deficits w τ' C tr pos reg st path
  have excess := (selectedSplit w τ' C P tr hs hd reg arc neg comp st).2.1
  change 2 < 2*γ + ∑ x, weight (pencil target w) x at excess
  have big (h : 0 < γ) : Intrinsic w := by
    let N := R27Real66.meet w τ' pos
    apply (R27Real66.generalBig w τ' pos N.regular).mp
    by_contra small
    exact R27Adjoint69.exclude w τ' pos w.valid N j l path (by omega)
      ((fixedIffSmall (Meeting.A w τ' N) pos).mpr small)
  obtain ⟨q,v,hq,fv,fail,up,dbl⟩ := failedCut w τ' C hd sf comp rig (γ := γ) path o (by omega)
  exact combine w τ' C sf pos rig big q v hq fv fail up dbl

end Witness

section Discharge
/-- When rigid, one successful joint test is also necessary for
noncomposition. The power is positive even though GenericPair allows zero. -/
theorem sharp (sf : Squarefree (f-(z.fixed.r:R))) (pos : 0 < f.totalDegree)
    (rigid : RigidPole z.fixed) :
    ¬Composed z.fixed ↔ ∃ j : ℕ, 0 < j ∧ gap (cuts z τ M j) := by
  constructor
  · intro notComp
    have pair : GenericPair z.fixed := by
      by_contra no
      exact notComp (composedOfRankOne z.fixed pos no)
    obtain ⟨j,p,q,hp,hq,nd,ind⟩ := specialize z.fixed pos pair
    have nq : q ≠ 0 := fun e => nd (e.symm ▸ dvd_zero _)
    have li : LinearIndependent ℚ ![(⟨p,hp⟩ : z.fixed.adj.W j),⟨q,hq⟩] := by
      apply linearIndependent_fin2.mpr
      refine ⟨fun e => nq (congrArg Subtype.val e),fun c e => ind c ?_⟩
      have eq : c • q = p := congrArg Subtype.val e
      rw [MvPolynomial.smul_eq_C_mul] at eq
      rw [eq,sub_self]
      exact dvd_zero _
    have := finiteW z.fixed j
    have dim := li.fintype_card_le_finrank
    rw [Fintype.card_fin] at dim
    have hj : 0 < j := by
      by_contra! h
      have le := Submodule.finrank_mono (R27Plane65.oldBound z.fixed j)
      rw [show j = 0 by omega,mul_zero,R27Plane65.rankZero] at le
      rw [show j = 0 by omega] at dim
      exact (by decide : ¬2 ≤ 1) (dim.trans le)
    refine ⟨j,hj,(exactGap z τ M j).mpr ?_⟩
    rw [inf_eq_right.mpr (includesOld z τ M sf j)]
    exact dim
  rintro ⟨j,hj,g⟩ comp
  exact g.not_ge (complementary z τ M pos comp rigid j hj)

theorem notEscape (pos : 0 < f.totalDegree) (comp : Composed z.fixed)
    (rigid : RigidPole z.fixed) (B : R27Marks69.Atlas z) {γ : ℕ} (hit : Collision z τ B γ) :
    ¬ Escape z τ M := by
  rintro (⟨j,hj,g⟩|all|⟨big,linear⟩)
  · unfold gap at g
    rw [fixedCharge z τ M pos comp rigid hj] at g
    exact g.not_ge (complementary z τ M pos comp rigid j hj)
  · obtain ⟨_,p,k,u,v,_,fk,_,_,_,_,_,_,_,_,_,_,every⟩ := hit
    obtain ⟨_,bad,a⟩ := every 1 (by decide)
    exact bad ((fitsCut z τ M 1 k ⟨p^1,(a M).1⟩).mp (by rw [all k fk]; trivial))
  obtain ⟨i,fi,h⟩ := oneExpensive z τ M pos comp rigid big
  obtain ⟨c,b⟩ := linear i fi
  obtain ⟨j,hj,gt⟩ := h c
  exact gt.not_ge (b j hj)

theorem guard (ratios : ∀ i, FixedOrder z.fixed i →
    Allows (z.fixed.D.v i) (z.fixed.C.a i) ((Y₁).C.a i)) : Escape z τ M :=
  .inr (.inl (fun i hi => ofAllows z τ M 1 (by decide) i (ratios i hi)))

theorem discharge : R27Loss77Freeze.Provider → Exceptional := by
  intro give s t f' hs hd hi hu ns arc w P cl gi cmp sm miss small res rigid neg pf comp
  obtain ⟨τ',N,esc⟩ := give s t f' hs hd hi hu ns arc cl gi cmp sm miss small res rigid neg pf
  obtain ⟨C⟩ := R27Marks69.anchored w
  have pos : 0 < f'.totalDegree := by omega
  have reg := domainRegular f' _ ns
  let tr := nonconstant reg.1
  let _ := (P.finite tr).fintype
  obtain ⟨γ,st,_⟩ := R27Degree70.stable w τ' C P tr pos reg
  exact notEscape w τ' N pos comp rigid C (forced s t f' hs hd hi hu ns arc neg comp τ' C γ st) esc

theorem work : R27Loss77Freeze.Target := ⟨comparison,forced,discharge⟩

end Discharge
end R27Loss77
end
