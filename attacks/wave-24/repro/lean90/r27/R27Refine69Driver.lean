import R27Refine69Freeze
import R27Refine69Paths
noncomputable section
namespace R27Refine69.Driver
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter
open R27Lists67 R27Model68 EndCharts64
open scoped Topology Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 5500
local instance : NumberField ground := ⟨⟩

theorem legal : Lock.Legal := by
  refine ⟨Chart.axesFor _ Chart.third,fun D ht _ _ _ => Chart.shiftedFor _ Chart.third D ht,?_⟩
  intro c z₀
  obtain ⟨t,_,h⟩ := Chart.samples c
  apply t.frequently
  apply Eventually.frequently
  filter_upwards [h,eventually_gt_atTop z₀.1.natAbs] with n hn ne
  refine ⟨hn.1,⟨(n,c),?_,hn.2.1⟩,Chart.signed _ hn.1⟩
  rintro rfl
  simp at ne

theorem missing (c : ℝ) : ¬ Chart.C.Pencil (fun t => (t.2 + c) / t.1 - c * t.1⁻¹) := by
  rintro ⟨a,b,h,_,r⟩
  have eq (k : ℝ) : k * Chart.C.val b 0 = Chart.C.val a 0 := by
    let p := fun n : ℕ => (((n:ℝ)⁻¹,k*(n:ℝ)⁻¹) : XY)
    have t : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have lim : Tendsto p atTop (𝓝 0) := by
      change Tendsto p atTop (𝓝 ((0,0) : XY))
      simpa only [p,mul_zero] using t.prodMk_nhds (t.const_mul k)
    have e : (fun n => k * Chart.C.val b (p n)) =ᶠ[atTop] (Chart.C.val a ∘ p) := by
      filter_upwards [lim.eventually r,eventually_gt_atTop 0] with n hn pos
      have nz : (p n).1 ≠ 0 := by simp [p,pos.ne']
      have ok : Chart.edge.ok (p n) := ⟨nz,one_ne_zero⟩
      have q : ((p n).2+c)/(p n).1 - c * (p n).1⁻¹ = k := by
        change (k*(p n).1+c)/(p n).1 - c * (p n).1⁻¹ = k
        field_simp
        ring
      exact (congrArg (· * Chart.C.val b (p n)) q.symm).trans (hn ok)
    exact tendsto_nhds_unique (((Chart.C.cont b).tendsto.comp lim).const_mul k)
      (((Chart.C.cont a).tendsto.comp lim).congr' e.symm)
  have za := eq 0
  have zb := eq 1
  rw [zero_mul] at za
  rw [one_mul,← za] at zb
  exact h.elim (fun u => Chart.C.unitValue u za.symm) (fun u => Chart.C.unitValue u zb)

theorem near : Lock.Near := by
  constructor
  · intro R _ u nu
    rintro ⟨v,_,e⟩
    have eq : v*u = 1 := by simpa using e
    exact nu (isUnit_of_mul_isUnit_right (eq.symm ▸ isUnit_one))
  refine ⟨Real.sqrt 2,irrational_sqrt_two,Real.sq_sqrt (by norm_num),?_,missing _⟩
  have := Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

theorem point : Lock.Point := by
  intro f Y total p cl out
  obtain ⟨M,sm,nc,e,_⟩ := Closed.step (initial Y) total p cl out
  exact ⟨M,sm,nc,e⟩

theorem finite : Lock.Finite := @Degree.onJoint
theorem branches : Lock.Branches := by intro f Y work; exact work
theorem consumer : Lock.Consumer := R27Model68.Driver.viaGraph
theorem application : Lock.Application := R27Model68.Driver.composed

namespace Quadratic
open MvPolynomial
def path (c : ℝ) (t : XY) : XY := (t.1⁻¹,t.1⁻¹*(t.1*(t.1*t.2) - -c))

theorem route (c : ℝ) : Chart.C.Route (path c) := by
  have vert : Chart.C.Vertical (fun t => t.1) := by
    refine ⟨Chart.C.x,1,⟨1,0,by simp⟩,⟨0,0,one_dvd _⟩,?_⟩
    filter_upwards [Chart.C.left,Chart.C.one] with t h k _
    rw [h,k,mul_one]; rfl
  have inv : Chart.C.Vertical (fun t => t.1⁻¹) := by
    refine ⟨1,Chart.C.x,⟨0,0,one_dvd _⟩,⟨1,0,by simp⟩,?_⟩
    filter_upwards [Chart.C.left,Chart.C.one] with t h k ok
    rw [h,k]
    exact inv_mul_cancel₀ ok.1
  have p := R27Lists67.Parameters.Route.exceptional (.origin (C := Chart.C)) vert
  have q := R27Lists67.Parameters.Route.exceptional p vert
  have r := R27Lists67.Parameters.Route.swap (.shift (-c) (.swap q))
  exact .exceptional (.reciprocal r vert) inv

def pair (c : ℝ) (irr : Irrational c) (sq : c^2 = 2) : PairData :=
  ⟨c,-c,irr,irr.neg,by intro h; apply irr.ne_zero; linarith,0,0,1,one_pos,
    ⟨0,by simp⟩,⟨-2,by push_cast; nlinarith⟩,⟨1,by simp⟩⟩

theorem chart (c : ℝ) (irr : Irrational c) (sq : c^2 = 2) (a : ℝ) (ha : a = c ∨ a = -c) :
    ∀ i, Chart.C.Pencil (productList Chart.sumSq Chart.X₁ Chart.X₀ (pair a
      (by rcases ha with rfl|rfl; exact irr; exact irr.neg)
      (by rcases ha with rfl|rfl; exact sq; simpa using sq)) i ∘ path c) := by
  intro i
  have ne := irr.ne_zero
  fin_cases i
  · apply Chart.pencil _ (X 1 * (MvPolynomial.C (2*c) + X 0 ^ 2 * X 1)) 0 (.inr rfl)
    intro t h
    rcases ha with rfl|rfl <;>
      simp [path,productList,R27Plane65.pair,pair,Chart.ev,plain,Faces59.readAt,liftRat,Chart.X₀,Chart.X₁] <;>
      field_simp <;> ring
  · rcases ha with rfl|rfl
    · apply Chart.pencil _ (MvPolynomial.C (2*a) + X 0 ^ 2 * X 1) 1 (.inl (by simp [Chart.ev,ne]))
      intro t h
      simp [path,productList,R27Plane65.pair,pair,Chart.ev,plain,Faces59.readAt,liftRat,Chart.X₀,Chart.X₁]
      field_simp
      ring
    apply Chart.pencil _ (X 0 * X 1) 0 (.inr rfl)
    intro t h
    simp [path,productList,R27Plane65.pair,pair,Chart.ev,plain,Faces59.readAt,liftRat,Chart.X₀,Chart.X₁]
    field_simp
    ring
  apply Chart.pencil _ (1+(X 0^2*X 1+MvPolynomial.C c)^2) 2
    (.inl (by simp [Chart.ev,sq]; norm_num))
  intro t h
  simp [path,productList,Chart.ev,plain,Faces59.readAt,liftRat,Chart.sumSq,Chart.X₀,Chart.X₁]
  field_simp

theorem signed (c : ℝ) (t : XY) (h : Chart.edge.ok t) :
    volume Chart.edge (fun u => (fderiv ℝ (path c) u).det) t = -1 := by
  have hn : t.1 ≠ 0 := h.1
  let l := ContinuousLinearMap.fst ℝ ℝ ℝ
  let r := ContinuousLinearMap.snd ℝ ℝ ℝ
  have d := (hasDerivAt_inv hn).comp_hasFDerivAt t l.hasFDerivAt
  have a := l.hasFDerivAt (x := t)
  have b := r.hasFDerivAt (x := t)
  have k := d.prodMk (d.mul ((a.mul (a.mul b)).sub_const (-c)))
  have val : HasFDerivAt (path c)
      (mat (-(t.1^2)⁻¹) 0 (-(t.1^2)⁻¹*(t.1*(t.1*t.2) - -c) + t.1⁻¹*(t.1*t.2+t.1*t.2))
        (t.1⁻¹*(t.1*t.1))) t := by
    convert k using 1
    · rfl
    ext <;> simp [mat,l,r]
    ring
  change (fderiv ℝ (path c) t).det * (t.1 * 1) = -1
  rw [val.fderiv,matDet]
  field_simp
  ring
theorem concrete :
    ∃ c : ℝ, Irrational c ∧ c^2 = 2 ∧ Chart.C.Route (path c) ∧
      (∀ t, Chart.edge.ok t → volume Chart.edge (fun u => (fderiv ℝ (path c) u).det) t = -1) ∧
      ∀ a, a = c ∨ a = -c → ∃ D : PairData, D.c = a ∧ D.c' = -a ∧ D.t = 0 ∧
        IsAlgebraic ℚ D.r ∧ IsAlgebraic ℚ D.c ∧ IsAlgebraic ℚ D.c' ∧ Coefficients D ∧
        OrbitList (productList Chart.sumSq Chart.X₁ Chart.X₀ D) ∧
        ∀ i, Chart.C.Pencil (productList Chart.sumSq Chart.X₁ Chart.X₀ D i ∘ path c) := by
  obtain ⟨c,ic,sc,_⟩ := near.2
  refine ⟨c,ic,sc,route c,signed c,?_⟩
  intro a ha
  have irr : Irrational a := by rcases ha with rfl|rfl;exact ic;exact ic.neg
  have sq : a^2 = 2 := by rcases ha with rfl|rfl;exact sc;simpa using sc
  have alg : IsAlgebraic ℚ a := by
    refine ⟨Polynomial.X ^ 2 - 2,?_,?_⟩
    · intro h
      have e := congrArg (Polynomial.eval (0 : ℚ)) h
      norm_num at e
    norm_num [sq, map_ofNat]
  let D := pair a irr sq
  have zero : IsAlgebraic ℚ D.r := isAlgebraic_zero
  have co := normalField D zero alg alg.neg
  exact ⟨D,rfl,rfl,rfl,zero,alg,alg.neg,co,productOrbit _ _ _ _ rfl co,chart c ic sc a ha⟩
end Quadratic

theorem swap :
    Area58.reach Area58.start.swap ∧ |(-1 : ℝ)| = 1 ∧
    elementary (fun x => (plain Chart.X₁ x,plain Chart.X₀ x)) (-1) ∧
    (∀ z, (plain Chart.X₁ (Area58.start.p z),plain Chart.X₀ (Area58.start.p z)) = Area58.start.swap.p z) ∧
    OrbitList (axesList Chart.sumSq Chart.X₁ Chart.X₀) := by
  have eq : (fun x => (plain Chart.X₁ x,plain Chart.X₀ x)) = Prod.swap := by
    ext <;> simp [plain,Chart.X₀,Chart.X₁,Faces59.readAt,liftRat]
  refine ⟨fun _ _ sw _ => sw,by norm_num,eq.symm ▸ eswap,fun z => ?_,axesOrbit _ _ _⟩
  exact congrFun eq (Area58.start.p z)

theorem selected (tails : R27Canonical64.Tails) :
    OnChoice tails (@R27Refine69.Paths.Geometry) := R27Refine69.Paths.geometry tails

theorem conditional (w : ∀ tails : R27Canonical64.Tails, OnChoice tails (@R27Refine69.Paths.Charts)) :
    Lock.Target := fun tails => R27Refine69.Paths.via tails (w tails)

theorem direct (w : ∀ tails : R27Canonical64.Tails, OnChoice tails (@R27Refine69.Paths.Charts)) :
    Lock.Direct := fun tails => R27Refine69.Paths.direct tails (w tails)

theorem viaGraph (tails : R27Canonical64.Tails)
    (w : OnChoice tails (@R27Refine69.Paths.Charts)) : Scalar.Selected tails :=
  R27Model68.Driver.viaGraph tails (R27Refine69.Paths.via tails w)

theorem final (tv : TVSpec) (front : R27Sector66.Frontier R27Lists67.tails67)
    (low : R27Lists67.Escape R27Lists67.tails67)
    (w : OnChoice R27Lists67.tails67 (@R27Refine69.Paths.Charts)) :
    PolynomialValues.Statement :=
  R27Model68.Driver.consumer tv R27Lists67.tails67 front low (viaGraph R27Lists67.tails67 w)

theorem finalDirect (tv : TVSpec) (front : R27Sector66.Frontier R27Lists67.tails67)
    (low : R27Lists67.Escape R27Lists67.tails67)
    (w : OnChoice R27Lists67.tails67 (@R27Refine69.Paths.Charts)) :
    PolynomialValues.Statement :=
  R27Model68.Driver.actual tv front low (R27Refine69.Paths.direct R27Lists67.tails67 w)
end R27Refine69.Driver
end
