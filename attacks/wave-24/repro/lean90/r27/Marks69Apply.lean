import Marks69Freeze
import R27Marks69

noncomputable section
namespace Marks69Apply
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68 R27Marks69
open Polynomial
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500


section Determinant
open EndCharts64
variable {f : R} {T : Blowup60.Tower f} (z : Reached T) (A : R27Marks69.Atlas z)

theorem transport {S : Scheme.{0}} {N M : S.Modules} (C : Net S) (s : ∀ i, Γ(N,C.U i))
    (basis : StalkCoordinates N) (coords : ∀ i x hx, basis x (germ _ (s i) x hx) = C.f i x)
    (e : N ≅ M) :
    C.Compatible M (fun i => e.hom.app _ (s i)) ∧
      ∀ i x hx, OAI.NumberTheory.Vojta.Generates M (e.hom.app _ (s i)) x hx := by
  let a := pointIso N C basis s coords
  let l : M ≅ C.L := e.symm ≪≫ a
  have eq (i : C.I) : a.hom.app _ (s i) = C.base i := by
    apply Subtype.ext
    funext x
    change basis x.val (germ _ (s i) _ x.property) =
      atO _ x.val x.property 1 * C.f i x.val
    rw [coords,map_one,one_mul]
  have same : (fun i => e.hom.app _ (s i)) = fun i => l.inv.app _ (C.base i) := by
    funext i
    rw [← eq]
    change e.hom.app _ _ = e.hom.app _ (a.inv.app _ (a.hom.app _ (s i)))
    exact congrArg (e.hom.app _) (ConcreteCategory.congr_hom
      (((SheafOfModules.evaluation _ (Opposite.op (C.U i))).mapIso a).hom_inv_id) _).symm
  constructor
  · rw [same]
    exact C.images l.inv
  intro i x hx
  rw [congrFun same i]
  exact splitGen C l i x hx

/-- The chart transitions of the actual exterior square tensored with
the selected divisor, with the very same generator at the anchor. -/
theorem determinant :
    let M := tensor (R27Canonical64.K z.y) z.fixed.C.F
    ∃ e : z.fixed.bundle ≅ M,
      A.C.Compatible M (fun i => e.hom.app _ (A.s i)) ∧
      ∀ i x hx, OAI.NumberTheory.Vojta.Generates M (e.hom.app _ (A.s i)) x hx := by
  intro M
  obtain ⟨e⟩ := R27Line65.selectedIso (genericPoint z.fixed.G.X) z.fixed.chosen
    (R27Canonical64.canonical z.y) z.fixed.C.lineOf
  exact ⟨e,transport A.C A.s z.fixed.C.frames.basis A.coords e⟩

/-- A chart through the marked centre changes the unpowered reading by
the image of the actual transition unit in the stalk. -/
theorem unitChange (t : Trace z.y) (P : Extension z.fixed) (tr : Transcendental ℚ f)
    (x : Mark P) (j : A.C.I) (hx : P.q x.val ∈ A.C.U j) :
    let d := marks z t A P tr
    let c := P.q x.val
    let i := indexAt z.y A.C c
    let u := atO (A.C.U i ⊓ A.C.U j) c ⟨index_mem z.y A.C c,hx⟩ (A.C.tr i j)
    IsUnit u ∧ b z.y A.C j = d.a x * atField z.y c u ∧
      (d.v x).v (b z.y A.C j) = (d.v x).v (d.a x) := by
  intro d c i u
  let W := A.C.U i ⊓ A.C.U j
  have h : c ∈ W := ⟨index_mem z.y A.C c,hx⟩
  let ne : Nonempty W := ⟨⟨_,h⟩⟩
  let e := atField z.y c
  have hu : IsUnit u := (A.C.tr_unit i j).map _
  have nu := (hu.map e).ne_zero
  have eq : wt z.y A.C i = e u * wt z.y A.C j := by
    have r : e u = readRing z.y W ne (A.C.tr i j) := atRead z.y _ _ h _
    rw [r]
    exact (congrArg (rho z.y) (A.C.tr_spec i j _ (inside z.y ne))).trans (map_mul _ _ _)
  have prod : b z.y A.C j = d.a x * e u := by
    rw [(markedFrame z t A P tr x).2]
    change wt z.y A.C A.C.o / wt z.y A.C j = (wt z.y A.C A.C.o / wt z.y A.C i) * e u
    rw [eq,div_mul_eq_div_div_swap,div_mul_cancel₀ _ nu]
  have hR : (d.v x).R = e.range := (markedFrame z t A P tr x).1
  have ord : (d.v x).v (e u) = 0 := by
    have ge := (((d.v x).regular _).mp (hR.ge (show e u ∈ e.range from ⟨u,rfl⟩))).resolve_left nu
    have n := mt (posIff (d.v x) e (atField_inj z.y _) hR u nu).mp (not_not.mpr hu)
    exact le_antisymm (not_lt.mp n) ge
  refine ⟨hu,prod,?_⟩
  rw [prod,(d.v x).product (d.nonzero x) nu,ord,add_zero]
end Determinant

theorem geometry : Marks69Freeze.Geometry := by
  intro f T z t P tr hd
  obtain ⟨A⟩ := R27Marks69.anchored z
  refine ⟨A.C,A.plane,powers z A,marks z t A P tr,sameRead z A,markedFrame z t A P tr,
    regularAt z t A P tr,allOver z t A P tr,fun nr => ?_⟩
  exact ⟨testAt z t A P tr hd nr,patch z.fixed (motion z.fixed hd nr)⟩

theorem bound : Marks69Freeze.PoleBound := @Poles.bound
theorem positive : Marks69Freeze.Positive := @patchIff

theorem opens : Marks69Freeze.Opens := by
  intro f hd reg
  exact ⟨oneOpen hd reg,twoOpen⟩

open R27Log68.Lock (conjugate parameter)
theorem legal : Marks69Freeze.Legal := by
  unfold Marks69Freeze.Legal
  intro q w
  obtain ⟨ir,deg⟩ := R27Log68.Driver.quadratic
  have h : Irreducible q := ir
  have d : q.natDegree = 2 := deg
  have nz := RatFunc.algebraMap_ne_zero (pow_ne_zero 2 h.ne_zero)
  have order : w.intDegree = -4 := by
    unfold w
    rw [RatFunc.intDegree_div (one_ne_zero : (1:RatFunc Kt) ≠ 0) nz,
      RatFunc.intDegree_one,RatFunc.intDegree_polynomial,natDegree_pow,d]
    norm_num
  refine ⟨h,d,(denominatorCriterion h.ne_zero _).mpr ⟨1,2,by rw [map_one]⟩,?_,order,?_,?_⟩
  · intro ok
    obtain ⟨p,n,e⟩ := (denominatorCriterion one_ne_zero _).mp ok
    rw [e,one_pow,map_one,div_one,RatFunc.intDegree_polynomial] at order
    omega
  · intro p n e
    have np : p ≠ 0 := by
      intro z
      rw [z,map_zero,zero_div] at e
      exact div_ne_zero one_ne_zero nz e
    rw [e,RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero np)
      (RatFunc.algebraMap_ne_zero (pow_ne_zero n h.ne_zero)),RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial,natDegree_pow,d] at order
    omega
  rw [RatFunc.intDegree_polynomial,natDegree_X_pow]
  norm_num

theorem near : Marks69Freeze.Near := by
  unfold Marks69Freeze.Near
  intro q u v
  have ir : Irreducible q := R27Log68.Driver.quadratic.1
  have d : q.natDegree = 2 := R27Log68.Driver.quadratic.2
  have deg (n : ℕ) : (intoRat (X^n) / intoRat (q^2)).intDegree = (n:ℤ)-4 := by
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero (pow_ne_zero n X_ne_zero))
      (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 ir.ne_zero)),RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial,natDegree_X_pow,natDegree_pow,d]
    norm_num
  have dv : v.intDegree = 1 := by rw [show v.intDegree = _ from deg 5]; norm_num
  refine ⟨(denominatorCriterion ir.ne_zero _).mpr ⟨X^4,2,rfl⟩,?_,
    (denominatorCriterion ir.ne_zero _).mpr ⟨X^5,2,rfl⟩,dv,fun bad => ?_⟩
  · rw [show u.intDegree = _ from deg 4]; norm_num
  have h := ((quadraticCriterion ir.ne_zero d _).mpr bad).2
  omega

theorem weighted :
    Module.finrank Kt (AdjoinRoot conjugate) = 2 ∧
      (1 / intoRat (conjugate ^ 2)).intDegree +
        2 * (Module.finrank Kt (AdjoinRoot conjugate) : ℤ) = 0 := by
  have dim : Module.finrank Kt (AdjoinRoot conjugate) = 2 := by
    rw [(AdjoinRoot.powerBasis R27Log68.Driver.quadratic.1.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim,R27Log68.Driver.quadratic.2]
  refine ⟨dim,?_⟩
  rw [dim,legal.2.2.2.2.1]
  norm_num

namespace Shear
abbrev x : R := MvPolynomial.X 0
abbrev y : R := MvPolynomial.X 1
def f (n : ℕ) := x^n - y

theorem deg (n : ℕ) (h : 1 < n) : (f n).totalDegree = n := by
  have hn : (x^n).totalDegree = n := by
    rw [powDegree x (MvPolynomial.X_ne_zero _)]; simp [x]
  rw [f,sub_eq_add_neg,MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
    (by rw [MvPolynomial.totalDegree_neg,hn]; simpa [y] using h),hn]

theorem reg (n : ℕ) (h : 1 < n) : Regular (f n) := by
  let g := MvPolynomial.eval₂Hom (C : ℚ →+* ℚ[X]) ![0,-X]
  have gf : g (f n) = X := by
    simp [f,g,x,y,zero_pow (show n ≠ 0 by omega)]
  refine ⟨fun c eq => ?_,fun v p hp eq => ?_⟩
  · rw [eq] at gf
    have H := congrArg natDegree gf
    simp [g] at H
  have comp (q : ℚ[X]) : g (atBase v q) = q.comp (g v) := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add,map_add,ha,hb,add_comp]
    | monomial k c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,baseC,baseX,map_mul,map_pow,
        mul_comp,C_comp,pow_comp,X_comp]
      simp [g]
  rw [eq,comp] at gf
  have d := congrArg natDegree gf
  rw [natDegree_comp,natDegree_X] at d
  by_cases z : (g v).natDegree = 0
  · rw [z,mul_zero] at d; omega
  have l := Nat.le_mul_of_pos_right p.natDegree (Nat.pos_of_ne_zero z)
  omega

/-- The terminal and the pencil are produced by the actual tower algorithm.
No section, component or distinguished mark is supplied by a test model. -/
def tower (n : ℕ) (h : 1 < n) :=
  assemble further (endGoal R27Composed67.tails67) (f n) (by rw [deg n h]; omega)
def endAt (n : ℕ) (h : 1 < n) := select (tower n h)
def family (n : ℕ) (h : 1 < n) := pencil target (endAt n h)
theorem tr (n : ℕ) (h : 1 < n) : Transcendental ℚ (f n) := nonconstant (reg n h).1
def path (n : ℕ) (h : 1 < n) :=
  Classical.choice (Trace.history (f := f n) (by rw [deg n h]; omega) (endAt n h).valid)
def atlas (n : ℕ) (h : 1 < n) := Classical.choice (R27Marks69.anchored (endAt n h))
def data (n : ℕ) (h : 1 < n) := marks (endAt n h) (path n h) (atlas n h) (family n h) (tr n h)

theorem atMark (n : ℕ) (h : 1 < n) (a : Mark (family n h)) :
    let v := (data n h).v a
    v.v (inc x) = -1 ∧ v.v (inc y) = -(n:ℤ) ∧ poleSize v = n ∧
      weight (family n h) a = 1 := by
  intro v
  let P := family n h
  let _ := (P.finite (tr n h)).fintype
  have pos : 0 < (f n).totalDegree := by rw [deg n h]; omega
  have cap := Poles.bound (data n h) pos
    (separated (endAt n h) (path n h) (atlas n h) P (tr n h))
  rw [deg n h] at cap
  have single : poleSize v * weight P a ≤ n :=
    (Finset.single_le_sum (f := fun b => poleSize ((data n h).v b) * weight P b)
      (fun b _ => Nat.zero_le _) (Finset.mem_univ a)).trans cap
  have wt := (counted P (tr n h) a).2.1
  have le := (Nat.le_mul_of_pos_right _ wt).trans single
  have ne : inc (f n) ≠ 0 := Seat59.inc_ne (R27Composed67.nz pos)
  have ord : v.v (inc (f n)) = 0 :=
    (Poles.St (data n h) a).trivial ⟨inc (f n),IntermediateField.subset_adjoin ℚ _
      (Set.mem_singleton _)⟩ ne
  have nx : inc x ≠ 0 := Seat59.inc_ne (MvPolynomial.X_ne_zero _)
  have ny : inc y ≠ 0 := Seat59.inc_ne (MvPolynomial.X_ne_zero _)
  have plus : inc (f n) + inc y = inc x ^ n := by rw [f,map_sub,sub_add_cancel,map_pow]
  have lt : v.v (inc x) < 0 := by
    by_contra! l
    have ax := (v.regular _).mpr (.inr l)
    have by' : inc y ∈ v.R := by
      rw [eq_sub_of_add_eq' plus]
      exact sub_mem (pow_mem ax _) ((v.regular _).mpr (.inr ord.ge))
    obtain ⟨j,hj⟩ := (data n h).outside a
    fin_cases j
    · exact hj ax
    exact hj by'
  have su := v.sum ne ny (plus.symm ▸ pow_ne_zero n nx)
  rw [plus,v.power nx,ord] at su
  have b := (Poles.axes (data n h) a).1 1
  change -(poleSize v:ℤ) ≤ v.v (inc y) at b
  have m : (n:ℤ) * v.v (inc x) ≤ -(n:ℤ) := by nlinarith
  have dy : v.v (inc y) = -(n:ℤ) := by omega
  have dx : v.v (inc x) = -1 := by
    by_contra bad
    have g : v.v (inc x) ≤ -2 := by omega
    rw [dy] at su
    have bnd : (n:ℤ) * v.v (inc x) ≤ -(n:ℤ)*2 := by nlinarith
    omega
  have size : poleSize v = n := by omega
  rw [size] at single
  exact ⟨dx,dy,size,by change weight P a = 1; nlinarith⟩

theorem unique (n : ℕ) (h : 1 < n) :
    letI := ((family n h).finite (tr n h)).fintype
    (∑ a, weight (family n h) a) = 1 := by
  let P := family n h
  let _ := (P.finite (tr n h)).fintype
  have pos : 0 < (f n).totalDegree := by rw [deg n h]; omega
  have eq := poleDegree (endAt n h) (path n h) (atlas n h) P (tr n h) pos (reg n h)
  change (∑ a, poleSize ((data n h).v a) * weight P a) = (f n).totalDegree at eq
  rw [deg n h,Finset.sum_congr rfl (fun a _ =>
    congrArg (· * weight P a) (atMark n h a).2.2.1),← Finset.mul_sum] at eq
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (eq.trans (mul_one _).symm)

/-- In the actual pencil X₀²-X₁, the second coordinate has order minus
two at the only mark. This is the excluded endpoint of the degree guard. -/
theorem double :
    ∃ a : Mark (family 2 (by decide)), RationalPoint (family 2 (by decide)) a ∧
      (∀ b : Mark (family 2 (by decide)), b = a) ∧
      ((data 2 (by decide)).v a).v (inc y) = -2 := by
  let h : 1 < 2 := by decide
  let P := family 2 h
  let _ := (P.finite (tr 2 h)).fintype
  obtain ⟨w,hw⟩ := P.punctured (tr 2 h)
  let a : Mark P := ⟨w,hw⟩
  obtain ⟨r,e⟩ := singlePoint P (tr 2 h) (unique 2 h) a
  exact ⟨a,r,e,(atMark 2 h a).2.1⟩

theorem actual (n : ℕ) (h : 2 < n) :
    let hn : 1 < n := by omega
    RemainingAt (endAt n hn) (path n hn) (atlas n hn) (family n hn) (tr n hn) ∧
      LocalComparison (family n hn) (tr n hn) ∧
      RationalOpen (f n) ∧ ∀ s t : ℝ, s < t → ¬ArcPair s t (liftRat (f n)) := by
  intro hn
  let P := family n hn
  let _ := (P.finite (tr n hn)).fintype
  have one : (∑ x, weight P x) = 1 := unique n hn
  have left : RemainingAt (endAt n hn) (path n hn) (atlas n hn) P (tr n hn) := by
    refine ⟨0,fun pos => ?_,fun pos => ?_,fun _ a _ _ => ?_,fun _ two => ?_⟩
    · change 2 < 2*0 + ∑ a, weight P a at pos
      omega
    · change 2 < 2*0 + ∑ a, weight P a at pos
      omega
    · exact ⟨j (f n) x,by rw [toField_j]; exact Seat59.inc_ne (MvPolynomial.X_ne_zero _),
        by rw [toField_j]; exact (atMark n hn a).1⟩
    · exact False.elim ((by decide : (1:ℕ) ≠ 2) (one.symm.trans two))
  have hd : 2 < (f n).totalDegree := by rw [deg n hn]; exact h
  have result := realise _ _ _ _ _ hd (reg n hn) left
  obtain ⟨w,hw⟩ := P.punctured (tr n hn)
  let a : Mark P := ⟨w,hw⟩
  obtain ⟨r,e⟩ := singlePoint P (tr n hn) one a
  have line : OneMark (f n) := simple (endAt n hn) (path n hn) (atlas n hn) P (tr n hn)
    (reg n hn) a r e (j (f n) x)
    (by rw [toField_j]; exact Seat59.inc_ne (MvPolynomial.X_ne_zero _))
    (by rw [toField_j]; exact (atMark n hn a).1)
  exact ⟨left,result,(oneOpen hd (reg n hn)).mp line,fun _ _ hs arc =>
    (noCoordinate hs hd arc).2 (.inl (oneMarkLine hd (reg n hn) line))⟩
end Shear

theorem consumer : Marks69Freeze.Consumer := by
  intro localData
  have h : LocalInput R27Composed67.tails67 := localData
  have data := inputOfLocal R27Composed67.tails67 h
  exact ⟨payment _ data,fun trans tv planes => R27Log68.application data trans tv planes⟩

theorem typed (tails : Tails) (h : R27Marks69.Remaining tails) :
    Marks69Freeze.Target tails := R27Marks69.selected tails h

theorem original (h : R27Marks69.Remaining R27Composed67.tails67) :
    R27Log68.Input R27Composed67.tails67 :=
  inputOfLocal _ (typed _ h)

theorem paymentAt (h : R27Marks69.Remaining R27Composed67.tails67) :
    GeometricInput R27Composed67.tails67 := (consumer (typed _ h)).1

theorem strongest (h : R27Marks69.Remaining R27Composed67.tails67)
    (trans : TransverseInput R27Composed67.tails67) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  (consumer (typed _ h)).2 trans tv planes
end Marks69Apply
end
