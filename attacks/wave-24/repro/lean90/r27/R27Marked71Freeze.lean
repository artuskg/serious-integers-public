import Degree70Apply
import R27Maps70
import R27Germs70Log

noncomputable section
namespace R27Marked71Freeze
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68 R27Marks69
open R27Degree70 Polynomial
open R27Log68.Lock (conjugate)
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500

/-- Keep the full sector prefix. In particular the two choices and the finite
instance are made before quantifying the single defect index. -/
def Target : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal R27Composed67.tails67) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
    RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
    Composed z.fixed →
    let τ := Classical.choice (Trace.history (lt_trans (by decide : 0 < 2) hd) z.valid)
    let B := Classical.choice (R27Marks69.anchored z)
    let tr := nonconstant (domainRegular f _ ns).1
    letI := (P.finite tr).fintype
    ∀ γ : ℕ, R27Degree70.Stable z τ B P tr γ →
      2 < 2*γ + ∑ x, weight P x →
      R27Degree70.Frame z τ B P tr ∧ Duality z τ B P tr (ordinary z τ B P tr) ∧
        Budget z τ B P tr γ

theorem exactTarget : Target = Degree70Apply.Tests := rfl

theorem consumer (proof : Target) (trans : TransverseInput R27Composed67.tails67)
    (tv : TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  ((Degree70Apply.consumer (Degree70Apply.equivalence.mp proof)).2.2 trans).2 tv planes

/-- The local component is requested also away from impossible sector guards. -/
def Local : Prop :=
  ∀ {f : R} {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y)
    (B : R27Marks69.Atlas z) (P : Extension z.fixed) (tr : Transcendental ℚ f),
    Squarefree (f - (z.fixed.r : R)) → R27Degree70.Frame z τ B P tr

theorem localConsumer (h : Local) {f : R} {T : Blowup60.Tower f} (z : Reached T)
    (τ : Trace z.y) (B : R27Marks69.Atlas z) (P : Extension z.fixed)
    (tr : Transcendental ℚ f) (sf : Squarefree (f - (z.fixed.r : R))) (x : Mark P) :
    partialAt z τ B P tr x ≠ 0 ∧
      ((marks z τ B P tr).v x).v ((marks z τ B P tr).a x) = ordinary z τ B P tr x + 1 :=
  compareOrder z τ B P tr (h z τ B P tr sf) x

/- An actual closed mark on the reached cubic shear, with the same stable
zero, chosen maximal axis, stalk unit and nonzero derivative. -/
open Marks69Apply.Shear in
theorem legal :
    let h : 1 < 3 := by decide
    let P := family 3 h
    let d := data 3 h
    letI := (P.finite (tr 3 h)).fintype
    R27Degree70.Stable (endAt 3 h) (path 3 h) (atlas 3 h) P (tr 3 h) 0 ∧
    ∃ x : Mark P, RationalPoint P x ∧ weight P x = 1 ∧ (∀ y : Mark P, y = x) ∧
      ∃ (p : Parameter d x) (a : O x.val), IsUnit a ∧
        embedAt d x a = Poles.axis (maxAxis (endAt 3 h) (path 3 h) (atlas 3 h) P (tr 3 h) x) *
          embedAt d x p.u ^ 3 ∧
        differential d x p a 3 ≠ 0 ∧ (d.v x).v (differential d x p a 3) = -4 := by
  intro h P d
  obtain ⟨x,r,o,p,a,u,e,n,v⟩ := Degree70Apply.cubicDerivative
  exact ⟨Degree70Apply.cubicIndex,x,r,(atMark 3 h x).2.2.2,o,p,a,u,e,n,v⟩

/- Increasing the pole exponent by one keeps regularity and the
cleared equation, but destroys the required unit in the very same stalk. -/
open Marks69Apply.Shear in
theorem near :
    let h : 1 < 3 := by decide
    let P := family 3 h
    let d := data 3 h
    ∃ (x : Mark P) (p : Parameter d x) (b : O x.val),
      let w := Poles.axis (maxAxis (endAt 3 h) (path 3 h) (atlas 3 h) P (tr 3 h) x)
      embedAt d x b = w * embedAt d x p.u ^ 4 ∧ embedAt d x b ≠ 0 ∧ ¬ IsUnit b := by
  intro h P d
  obtain ⟨x,_,_,_,p,a,u,e,_,_⟩ := legal.2
  refine ⟨x,p,a*p.u,?_⟩
  intro w
  have bad : ¬ IsUnit p.u :=
    (EndCharts64.posIff (d.v x) (embedAt d x) (embedAtInj d x) (embedAtRange d x)
      p.u p.nz).mp (by rw [p.ord]; decide)
  refine ⟨?_,by rw [map_mul]; exact mul_ne_zero (u.map _).ne_zero p.nz,fun unit => bad (isUnit_of_mul_isUnit_right unit)⟩
  · rw [map_mul,e,pow_succ _ 3,mul_assoc]

/-- One closed prime of degree two. The count is its residue dimension.
A missing infinity condition also admits the numerator X^5. -/
theorem closedPrime :
    let q := conjugate
    let w := 1 / intoRat (q^2)
    let v := intoRat (X^5) / intoRat (q^2)
    Irreducible q ∧ Module.finrank Kt (AdjoinRoot q) = 2 ∧
      FiniteOK q w ∧ (∀ (p : Kt[X]) (n : ℕ), w = intoRat p / intoRat (q^n) → 2 ≤ n) ∧
      w.intDegree + 2*(Module.finrank Kt (AdjoinRoot q) : ℤ) = 0 ∧
      w.intDegree + 2 ≠ 0 ∧ FiniteOK q v ∧ v.intDegree = 1 ∧ ¬ v.intDegree ≤ 0 := by
  intro q w v
  have a := Marks69Apply.legal
  have b := Marks69Apply.near
  have o : w.intDegree = -4 := a.2.2.2.2.1
  have t : v.intDegree = 1 := b.2.2.2.1
  exact ⟨a.1,Marks69Apply.weighted.1,a.2.2.1,a.2.2.2.2.2.1,Marks69Apply.weighted.2,
    by omega,b.2.2.1,t,by omega⟩

theorem boundary :
    let e := Module.finrank Kt (AdjoinRoot conjugate)
    2 = 2*(0:ℕ)+e ∧ 2 ≤ 2*(0:ℕ)+e ∧ ¬ 2 < 2*(0:ℕ)+e ∧
      2 < 2*(1:ℕ)+e ∧ ∀ m loss : ℕ, ¬ (loss:ℤ) + 0 < (m:ℤ)*(2*0-2+(e:ℤ)) := by
  intro e
  have h : e = 2 := Marks69Apply.weighted.1
  rw [h]
  refine ⟨rfl,le_rfl,by decide,by decide,?_⟩
  intro m loss
  norm_num

namespace Conic
open Module (finrank)
open MvPolynomial (mem_restrictTotalDegree totalDegree)
open scoped nonZeroDivisors

/-- Keep the entire triangular correction in the plane-window count.
The kernel calculation uses the inherited graph ideal. -/
theorem gap (k : Type) [Field k] (n d : ℕ) :
    2 * finrank k (window k n) + d*(2*n+d+3) ≤ 2 * finrank k (window k (n+d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := windowStep k (n+d)
    rw [← Nat.add_assoc n d 1]
    nlinarith

variable {f : R}
theorem planeLower (hd : 0 < f.totalDegree) (n : ℕ) :
    f.totalDegree*(2*n+f.totalDegree+3) ≤ 2 * finrank (E f) (genericWindow f (n+f.totalDegree)) := by
  let d := f.totalDegree
  let W := window (E f) (n+d)
  let V := window (E f) n
  let g := extend (E f) f - MvPolynomial.C (param f X)
  have eq : (extend (E f) f).totalDegree = d := by
    unfold extend totalDegree
    rw [MvPolynomial.support_map_of_injective f (algebraMap ℚ (E f)).injective]; rfl
  have dg : g.totalDegree = d := by
    unfold g
    rw [sub_eq_add_neg,MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
      (by rw [eq,MvPolynomial.totalDegree_neg,MvPolynomial.totalDegree_C]; exact hd),eq]
  have ng : g ≠ 0 := by intro z; rw [z,MvPolynomial.totalDegree_zero] at dg; exact hd.ne dg
  let b := (genericLinear f).comp W.subtype
  let a := (LinearMap.mulLeft (E f) g).comp V.subtype
  have hl : (LinearMap.ker b).map W.subtype ≤ LinearMap.range a := by
    rintro _ ⟨p,hp,rfl⟩
    have hx : toField f (R27Fibre60.evaluate f p.val) = 0 := LinearMap.mem_ker.mp hp
    have hy : p.val ∈ RingHom.ker (R27Fibre60.evaluate f) :=
      RingHom.mem_ker.mpr (toField_injective f (hx.trans (map_zero _).symm))
    rw [evaluationKernel,graph,Ideal.mem_span_singleton] at hy
    obtain ⟨z,hz⟩ := hy
    change p.val = g*z at hz
    refine ⟨⟨z,(mem_restrictTotalDegree _ _ _).mpr ?_⟩,hz.symm⟩
    by_cases ne : z = 0
    · simp [ne]
    have cap := (mem_restrictTotalDegree _ _ _).mp p.property
    rw [hz,MvPolynomial.totalDegree_mul_of_isDomain ng ne,dg] at cap
    omega
  have l := (Submodule.finrank_mono hl).trans (LinearMap.finrank_range_le a)
  rw [← ((LinearMap.ker b).equivMapOfInjective W.subtype W.subtype_injective).finrank_eq] at l
  have t := b.finrank_range_add_finrank_ker
  have r := gap (E f) n d
  change 2 * finrank (E f) V + d*(2*n+d+3) ≤ 2 * finrank (E f) W at r
  change d*(2*n+d+3) ≤ 2 * finrank (E f) (LinearMap.range b)
  omega

theorem genusBound {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y)
    (B : R27Marks69.Atlas z) (P : Extension z.fixed) (tr : Transcendental ℚ f)
    [Fintype (Mark P)] (hd : 0 < f.totalDegree) (reg : Regular f) {γ : ℕ}
    (h : R27Degree70.Stable z τ B P tr γ) :
    2*(γ:ℤ) ≤ ((f.totalDegree:ℤ)-1)*((f.totalDegree:ℤ)-2) := by
  obtain ⟨k,hk⟩ := h.2
  obtain ⟨m,hm⟩ := (Set.finite_range (fun x => (k x).toNat)).bddAbove
  let n := m + f.totalDegree
  let l := ceilingAt z τ B P tr n
  have up : k ≤ l := by
    intro x
    have h' : (k x).toNat ≤ m := hm (Set.mem_range_self x)
    have p := Nat.le_mul_of_pos_right n (polePos z τ B P tr x)
    change k x ≤ (n:ℤ)*_
    rw [← Nat.cast_mul]
    unfold n at *
    omega
  have dl : deg l = (n:ℤ)*f.totalDegree := by
    rw [← poleDegree z τ B P tr hd reg]
    simp only [deg,l,ceilingAt,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum,mul_assoc]
  have fin := finiteSpace z τ B P tr reg l
  let V := space (marks z τ B P tr) l
  have r : f.totalDegree*(2*m+f.totalDegree+3) ≤ 2 * finrank (E f) V :=
    (planeLower hd m).trans (Nat.mul_le_mul_left _ (Submodule.finrank_mono
      (planeWindow z τ B P tr n)))
  have c : (f.totalDegree:ℤ)*(2*m+f.totalDegree+3) ≤ 2 * (finrank (E f) V:ℤ) := by
    exact_mod_cast r
  have e : 1 + deg l - (finrank (E f) V : ℤ) = γ := hk l up
  rw [dl] at e
  unfold n at e
  push_cast at e
  linarith

abbrev U : R := MvPolynomial.X 0
abbrev V : R := MvPolynomial.X 1
def circle := U^2 + V^2

theorem degree : circle.totalDegree = 2 := by
  have up := MvPolynomial.totalDegree_add (U^2) (V^2)
  rw [powDegree U (MvPolynomial.X_ne_zero _),powDegree V (MvPolynomial.X_ne_zero _),
    MvPolynomial.totalDegree_X,MvPolynomial.totalDegree_X] at up
  have low := rayLe circle 0
  have eq : rayMap 0 circle = X^2 := by simp [circle,U,V,rayMap]
  rw [eq,natDegree_X_pow] at low
  exact le_antisymm up low

open MvPolynomial in
theorem reduced (r : ℕ) : Squarefree (circle-(r:R)) := by
  intro a ha
  obtain ⟨b,eq⟩ := ha
  have div (i : Fin 2) : a ∣ pderiv i circle := by
    refine ⟨(pderiv i a * b + pderiv i a * b) + a * pderiv i b,?_⟩
    have u := congrArg (pderiv i) eq
    rw [map_sub,Derivation.map_natCast,sub_zero,pderiv_mul,pderiv_mul] at u
    rw [u]; ring
  have both (i : Fin 2) : a ∣ MvPolynomial.X i := by
    have h : pderiv i circle = 2 * MvPolynomial.X i := by
      fin_cases i <;> simp [circle,U,V,pderiv_X]
    have u : IsUnit (2:R) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map
        (MvPolynomial.C (σ := Fin 2))
    obtain ⟨k,hk⟩ := u.exists_right_inv
    exact dvd_trans (show a ∣ 2 * MvPolynomial.X i by rw [← h]; exact div i)
      ⟨k,by rw [mul_comm (2 : R),mul_assoc,hk,mul_one]⟩
  by_contra bad
  obtain ⟨q,e⟩ := both 0
  have u := ((show Prime U from MvPolynomial.X_prime).irreducible.isUnit_or_isUnit e).resolve_left bad
  have ua : U ∣ a := by
    obtain ⟨k,hk⟩ := u.exists_right_inv
    exact ⟨k,by change a = MvPolynomial.X 0 * k; rw [e,mul_assoc,hk,mul_one]⟩
  obtain ⟨c,hc⟩ := ua.trans (both 1)
  have k := congrArg (MvPolynomial.eval ![(0:ℚ),1]) hc
  simp [U] at k

theorem regular : Regular circle := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:L) (by decide : 0 < (2:ℕ))
  let j := algebraMap ℚ L
  let g := MvPolynomial.eval₂Hom (C.comp j) ![X+1,C i*(X-1)]
  have gf : g circle = C 4 * X := by
    have sq : (C i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
    have u : g U = X+1 := by simp [g,U]
    have v : g V = C i*(X-1) := by simp [g,V]
    rw [circle,map_add,map_pow,map_pow,u,v,mul_pow,sq,map_ofNat]
    ring
  refine ⟨fun c eq => ?_,fun v p hp eq => ?_⟩
  · have d := degree
    rw [eq,MvPolynomial.totalDegree_C] at d
    contradiction
  have comp (q : ℚ[X]) : g (atBase v q) = (q.map j).comp (g v) := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add,map_add,ha,hb,Polynomial.map_add,add_comp]
    | monomial k c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,baseC,baseX,map_mul,map_pow,
        Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,mul_comp,C_comp,pow_comp,X_comp]
      simp [g]
  rw [eq,comp] at gf
  have d := congrArg natDegree gf
  rw [natDegree_comp,natDegree_map,natDegree_C_mul (by norm_num : (4:L) ≠ 0),natDegree_X] at d
  by_cases z : (g v).natDegree = 0
  · rw [z,mul_zero] at d; omega
  have := Nat.le_mul_of_pos_right p.natDegree (Nat.pos_of_ne_zero z)
  omega

theorem hd : 0 < circle.totalDegree := by rw [degree]; decide
theorem tr : Transcendental ℚ circle := nonconstant regular.1

def tower := assemble further (endGoal R27Composed67.tails67) circle hd
def z := select tower
def P := pencil target z
def τ := Classical.choice (Trace.history hd z.valid)
def B := Classical.choice (R27Marks69.anchored z)
def d := marks z τ B P tr

theorem nonsquare (a : R27Pencil59.K) : a^2 ≠ -1 := by
  intro eq
  have na : a ≠ 0 := by intro h; rw [h] at eq; norm_num at eq
  obtain ⟨p,q,_,nq,rfl⟩ := Seat59.Old.repr a na
  rw [div_pow,div_eq_iff (pow_ne_zero _ (Seat59.inc_ne nq)),neg_one_mul] at eq
  have e : p^2 = -(q^2) := inc_injective (by rw [map_pow,map_neg,map_pow]; exact eq)
  apply nq
  apply MvPolynomial.funext
  intro w
  have h := congrArg (MvPolynomial.eval w) e
  rw [map_pow,map_neg,map_pow] at h
  rw [map_zero]
  nlinarith [sq_nonneg (MvPolynomial.eval w p)]

theorem axes (x : Mark P) :
    let v := d.v x
    v.v (inc U) = -(poleSize v:ℤ) ∧ v.v (inc V) = -(poleSize v:ℤ) := by
  intro v
  have nu := Seat59.inc_ne (MvPolynomial.X_ne_zero (0 : Fin 2))
  have nv := Seat59.inc_ne (MvPolynomial.X_ne_zero (1 : Fin 2))
  have nf : inc circle ≠ 0 := Seat59.inc_ne (R27Composed67.nz hd)
  have of' : v.v (inc circle) = 0 :=
    (Poles.St d x).trivial ⟨inc circle,IntermediateField.subset_adjoin ℚ _
      (Set.mem_singleton _)⟩ nf
  have pos : 0 < poleSize v := polePos z τ B P tr x
  have e : inc circle = inc U ^ 2 + inc V ^ 2 := by rw [circle,map_add,map_pow,map_pow]
  have u : inc U ≠ 0 := nu
  have w : inc V ≠ 0 := nv
  have lo := (Poles.axes d x).1
  obtain ⟨i,hi⟩ := (Poles.axes d x).2
  have h₀ : -(poleSize v:ℤ) ≤ v.v (inc U) := lo 0
  have h₁ : -(poleSize v:ℤ) ≤ v.v (inc V) := lo 1
  have h : v.v (inc U) = -(poleSize v:ℤ) ∨ v.v (inc V) = -(poleSize v:ℤ) := by
    fin_cases i
    · exact .inl hi
    exact .inr hi
  have l := v.power u 2
  have r := v.power w 2
  rw [e] at of'
  by_contra bad
  rcases lt_or_gt_of_ne (show v.v (inc U^2) ≠ v.v (inc V^2) by omega) with lt|gt
  · have := (R27Maps70.smaller v (pow_ne_zero _ u) (pow_ne_zero _ w) lt).2
    omega
  rw [add_comm] at of'
  have := (R27Maps70.smaller v (pow_ne_zero _ w) (pow_ne_zero _ u) gt).2
  omega

theorem notRational (x : Mark P) : ¬ RationalPoint P x := by
  let i := embedAt d x
  let p := d.v x
  have ran : p.R = i.range := embedAtRange d x
  have u : inc U ≠ 0 := Seat59.inc_ne (MvPolynomial.X_ne_zero _)
  have w : inc V ≠ 0 := Seat59.inc_ne (MvPolynomial.X_ne_zero _)
  have ord : p.v (inc U) = p.v (inc V) := (axes x).1.trans (axes x).2.symm
  have neg : p.v (inc U) < 0 := by
    rw [show p.v (inc U) = -(poleSize p:ℤ) from (axes x).1]
    have h : 0 < poleSize p := polePos z τ B P tr x
    omega
  obtain ⟨a,ha⟩ := ran.le ((p.quotient w u).mpr ord.le)
  obtain ⟨b,hb⟩ := ran.le ((p.quotient one_ne_zero u).mpr (by rw [p.one]; exact neg.le))
  have nb : i b ≠ 0 := hb.symm ▸ div_ne_zero one_ne_zero u
  have o := p.product nb u
  rw [hb,div_mul_cancel₀ _ u,p.one] at o
  let ρ := IsLocalRing.residue (O x.val)
  have zero : ρ b = 0 := (IsLocalRing.residue_eq_zero_iff b).mpr
    ((EndCharts64.posIff p i (embedAtInj d x) ran b nb).mp (by rw [hb]; omega))
  have act : i (action P x.val (param circle X)) = inc circle := by
    rw [show i (action P x.val (param circle X)) = (param circle X).val from
      (Poles.St d x).base _]
    change inc (atBase circle X) = _
    rw [baseX]
  have e : a^2 + 1 = action P x.val (param circle X) * b^2 := by
    apply embedAtInj d x
    change i (a^2+1) = i (_ * b^2)
    rw [map_add,map_one,map_pow,map_mul,map_pow,act,ha,hb,circle,map_add,map_pow,map_pow]
    field_simp; ring
  have res : (ρ a)^2 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← map_pow,← map_one ρ,← map_add,e,map_mul,map_pow,zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
  intro rat
  obtain ⟨c,hc⟩ := rat.2 (ρ a)
  have cc : c^2 = -1 := rat.1 (by rw [map_pow,hc,map_neg,map_one]; exact res)
  exact nonsquare c.val (congrArg Subtype.val cc)

/-- A single closed point, two geometric embeddings, zero stable defect,
and exact equality at the strict threshold on this very pencil. -/
theorem boundary :
    letI := (P.finite tr).fintype
    R27Degree70.Stable z τ B P tr 0 ∧
    (∑ x, weight P x) = 2 ∧ 2 = 2*(0:ℕ) + ∑ x, weight P x ∧
    ¬ (2 < 2*(0:ℕ) + ∑ x, weight P x) ∧
    ∃ x : Mark P, (∀ y : Mark P, y = x) ∧ weight P x = 2 ∧ ¬ RationalPoint P x ∧
      poleSize (d.v x) = 1 ∧
      letI := (P.residueMap x.val).toAlgebra
      Nat.card ((P.curve.residueField x.val : Type) →ₐ[E circle] AlgebraicClosure (E circle)) = 2 := by
  let _ := (P.finite tr).fintype
  obtain ⟨γ,h,_⟩ := stable z τ B P tr hd regular
  have g := genusBound z τ B P tr hd regular h
  rw [degree] at g
  have gz : γ = 0 := by omega
  subst γ
  have cap : (∑ x, poleSize (d.v x)*weight P x) = 2 :=
    (poleDegree z τ B P tr hd regular).trans degree
  obtain ⟨a,ha⟩ := P.punctured tr
  let x : Mark P := ⟨a,ha⟩
  have low (w : Mark P) : 2 ≤ weight P w := by
    have pos := (counted P tr w).2.1
    have ne : weight P w ≠ 1 := fun e => notRational w (degreeOne w e tr)
    omega
  have small : (∑ w, weight P w) ≤ 2 := by
    rw [← cap]
    exact Finset.sum_le_sum fun w _ => Nat.le_mul_of_pos_left _ (polePos z τ B P tr w)
  have only (w : Mark P) : w = x := by
    by_contra ne
    have b := (Finset.sum_le_sum_of_subset (f := weight P)
      (Finset.subset_univ ({w,x} : Finset (Mark P)))).trans small
    rw [Finset.sum_pair ne] at b
    have := low w
    have := low x
    omega
  have un : (Finset.univ : Finset (Mark P)) = {x} := by ext w; simp [only w]
  rw [un,Finset.sum_singleton] at small cap
  have wx := small.antisymm (low x)
  rw [wx] at cap
  have size : poleSize (d.v x) = 1 := by omega
  have s : (∑ w, weight P w) = 2 := by rw [un,Finset.sum_singleton,wx]
  exact ⟨h,s,by rw [s],by rw [s]; decide,x,only,wx,notRational x,size,
    (counted P tr x).2.2.trans wx⟩

theorem localLegal :
    Squarefree (circle - (z.fixed.r : R)) ∧
    ∃ x : Mark P, weight P x = 2 ∧ ¬ RationalPoint P x ∧
      ∃ (p : Parameter d x) (a : O x.val), IsUnit a ∧
        embedAt d x a = Poles.axis (maxAxis z τ B P tr x) * embedAt d x p.u ^ 1 ∧
        differential d x p a 1 ≠ 0 ∧ (d.v x).v (differential d x p a 1) = -2 := by
  obtain ⟨x,_,wx,nr,hx,_⟩ := boundary.2.2.2.2
  obtain ⟨p⟩ := parameterAt d x
  obtain ⟨a,eq,u,n,e⟩ := actualDerivative z τ B P tr x p
  change poleSize ((marks z τ B P tr).v x) = 1 at hx
  rw [hx] at eq n e
  exact ⟨reduced _,x,wx,nr,p,a,u,eq,n,by norm_num at e; exact e⟩

end Conic
end R27Marked71Freeze
end
