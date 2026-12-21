import Adjoint69Freeze
import R27Adjoint69Marks
import Growth68Apply

noncomputable section
namespace Adjoint69Apply
open R27Adjoint69
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 R27Real66
open R27Sector65 R27Sector66 R27Tails67
open R27Growth68 (AdjSection onMeeting Surface Leaves)
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.op Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
attribute [local instance] Centre.field Centre.alg Centre.fin
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 5000


attribute [local instance] FiniteRing.ring FiniteRing.alg FiniteRing.fin

#check (@R27Adjoint69.counted : Adjoint69Freeze.Counted)
#check (@R27Adjoint69.adjoint : Adjoint69Freeze.Section)
#check (@R27Adjoint69.pairTest : Adjoint69Freeze.PairTest)
#check (@R27Adjoint69.exclude : Adjoint69Freeze.Exclusion)
#check (@R27Adjoint69.marks : Adjoint69Freeze.Marks)
#check (@R27Adjoint69.leaves : Adjoint69Freeze.Leaf)
#check (@R27Adjoint69.bridge : Adjoint69Freeze.Bridge)
#check (@R27Adjoint69.reduce : Adjoint69Freeze.Reduce)
#check (@R27Adjoint69.application : Adjoint69Freeze.Applied)

theorem consumer : Adjoint69Freeze.Final := R27Growth68.application

theorem supply (w : Adjoint69Freeze.Remainder69 R27Tails67.tails67) :
    Adjoint69Freeze.Target := R27Adjoint69.reduce R27Tails67.tails67 w

theorem strongest : Adjoint69Freeze.Applied :=
  fun w tv h l => consumer (supply w) tv h l

section Control
open Polynomial

/-- A map from a polynomial ring factors through the specified subring
provided the variable and the coefficient ring do. -/
theorem polyInside {A B : Type} [CommRing A] [CommRing B] (q : A[X] →+* B)
    (S : Subring B) (fixed : ∀ a, q (C a) ∈ S) (var : q X ∈ S) (p : A[X]) :
    q p ∈ S := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add]; exact S.add_mem hp hr
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    exact S.mul_mem (fixed a) (S.pow_mem var n)

/-- The reduction uses a unit of the smaller ring itself. -/
theorem solve {B : Type} [CommRing B] (S : Subring B) (u v c : B)
    (hv : v ∈ S) (hc : c ∈ S) (nil : u^3 = 0)
    (eq : v^3 + u * (1+c*v)^2 = 0) : u ∈ S := by
  have nv : v^9 = 0 := by
    rw [show 9 = 3*3 by decide,pow_mul,eq_neg_of_add_eq_zero_left eq,neg_pow,
      mul_pow,nil,zero_mul,mul_zero]
  let t : S := ⟨c*v,S.mul_mem hc hv⟩
  have nt : IsNilpotent t := ⟨9,Subtype.ext (show (c*v)^9 = (0:B) by
    rw [mul_pow,nv,mul_zero])⟩
  obtain ⟨b,hb⟩ := ((nt.isUnit_one_add).pow 2).exists_right_inv
  have hb' : (1+c*v)^2 * b.val = 1 := congrArg Subtype.val hb
  have he : u = -(v^3) * b.val := by
    rw [← eq_neg_of_add_eq_zero_right eq,mul_assoc,hb',mul_one]
  rw [he]
  exact S.mul_mem (S.neg_mem (S.pow_mem hv _)) b.property

def cubic : R := MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 2

theorem deg : cubic.totalDegree = 3 := by
  unfold cubic
  rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
    (by rw [MvPolynomial.totalDegree_X_pow,MvPolynomial.totalDegree_X_pow]; decide),
    MvPolynomial.totalDegree_X_pow]

/-- No projective singular point for any nonzero level in characteristic zero.
The three last equations are the partial derivatives in x,y,w. -/
theorem smoothTest {F : Type*} [Field F] [CharZero F] (t : F) (ht : t ≠ 0)
    (x y w : F) (ne : x ≠ 0 ∨ y ≠ 0 ∨ w ≠ 0) :
    ¬ (3*x^2 = 0 ∧ 2*y*w = 0 ∧ y^2-3*t*w^2 = 0) := by
  rintro ⟨p,q,r⟩
  have hx : x = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp p).resolve_left (by norm_num))
  rcases mul_eq_zero.mp q with a|a
  · have hy := (mul_eq_zero.mp a).resolve_left (by norm_num)
    rw [hy,zero_pow (by decide : 2 ≠ 0),zero_sub,neg_eq_zero] at r
    have hz := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp r).resolve_left (mul_ne_zero (by norm_num) ht))
    simp [hx,hy,hz] at ne
  rw [a,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at r
  have hy := eq_zero_of_pow_eq_zero r
  simp [hx,hy,a] at ne

theorem cubicChart {x : State cubic} (o : Origin x) :
    C (C o.scale) * o.p = X^3 + C X * (1+C (C o.c) * X)^2 := by
  apply Polynomial.ext
  intro n
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℚ))).mono
  intro u hu
  have nz : u ≠ 0 := hu.2
  have e : (C (C o.scale) * o.p).map (evalRingHom u) =
      (X^3 + C X * (1+C (C o.c) * X)^2 : ℚ[X][X]).map (evalRingHom u) := by
    apply Polynomial.funext
    intro v
    rw [Polynomial.eval_map,Polynomial.eval_map,eval₂_mul,eval₂_C,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,
      eval₂_C,eval₂_pow,eval₂_add,eval₂_one,eval₂_mul,eval₂_C,eval₂_X,
      coe_evalRingHom,eval_C,eval_X,eval_C,o.polynomial u v nz,deg]
    simp only [cubic,PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation,
      map_add,map_pow,MvPolynomial.eval_X,Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp
  rw [Set.mem_ofPred_eq]
  simpa only [coeff_map,coe_evalRingHom] using congrArg (fun P : ℚ[X] => P.coeff n) e

theorem cubicAlgebra {B : Type} [CommRing B] {x : State cubic} (o : Origin x)
    (q : ℚ[X][X] →+* B) (onto : Function.Surjective q) (hp : q o.p = 0)
    (hu : (q (C X))^3 = 0) : IsPrincipalIdealRing B := by
  let v := q X
  let u := q (C X)
  let k := (q.comp C).comp (C : ℚ →+* ℚ[X])
  let g := eval₂RingHom k v
  have hv : v ∈ g.range := ⟨X,eval₂_X _ _⟩
  have hk (r : ℚ) : k r ∈ g.range := ⟨C r,eval₂_C _ _⟩
  have he : v^3 + u * (1+k o.c*v)^2 = 0 := by
    have h := congrArg q (cubicChart o)
    simp only [map_mul,hp,map_add,map_pow,map_one] at h
    exact h.symm.trans (mul_zero _)
  have unit := solve g.range u v (k o.c) hv (hk _) hu he
  have sur : Function.Surjective g := by
    intro z
    obtain ⟨P,hP⟩ := onto z
    rw [← hP]
    change q P ∈ g.range
    have coef : ∀ p : ℚ[X], q (C p) ∈ g.range := fun p =>
      @polyInside ℚ B _ _ (q.comp C) g.range hk unit p
    exact polyInside q g.range coef hv P
  exact IsPrincipalIdealRing.of_surjective g sur

theorem cubicInitial {x : State cubic} (o : Origin x) : IsPrincipalIdealRing x.base.A := by
  let I := Ideal.span ({o.p,C (X^cubic.totalDegree)} : Set ℚ[X][X])
  let q := Ideal.Quotient.mk I
  have pr : IsPrincipalIdealRing (ℚ[X][X] ⧸ I) := by
    refine @cubicAlgebra (ℚ[X][X] ⧸ I) _ x o q (show Function.Surjective q from Ideal.Quotient.mk_surjective) ?_ ?_
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [← map_pow,← map_pow,← deg]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  exact IsPrincipalIdealRing.of_surjective o.common.symm.toRingHom o.common.symm.surjective

/-- Principal quotient forces first order at a regular two-dimensional point. -/
theorem firstOrder {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (dim : ringKrullDim B = 2) (I : Ideal B) [IsPrincipalIdealRing (B ⧸ I)] :
    ¬ I ≤ IsLocalRing.maximalIdeal B ^ 2 := by
  intro low
  let M := IsLocalRing.maximalIdeal B
  let π := Ideal.Quotient.mk I
  have sur : Function.Surjective π := Ideal.Quotient.mk_surjective
  obtain ⟨w,hw⟩ := (Submodule.isPrincipal_iff _).mp (IsPrincipalIdealRing.principal (M.map π))
  obtain ⟨v,hv,eq⟩ := (Ideal.mem_map_iff_of_surjective π sur).mp
    (show w ∈ M.map π by rw [hw]; exact Ideal.subset_span (Set.mem_singleton _))
  have e : M.map π = Ideal.map π (Ideal.span {v}) := by
    rw [Ideal.map_span,Set.image_singleton,eq]; exact hw
  have c := congrArg (Ideal.comap π) e
  rw [Ideal.comap_map_of_surjective π sur,Ideal.comap_map_of_surjective π sur] at c
  change M ⊔ RingHom.ker π = Ideal.span {v} ⊔ RingHom.ker π at c
  rw [Ideal.mk_ker] at c
  have back : M ≤ Ideal.span {v} := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := M)
      (IsNoetherian.noetherian M) (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    change M ≤ Ideal.span {v} ⊔ M*M
    rw [← pow_two]
    exact (show M ≤ M ⊔ I from le_sup_left).trans
      (c.le.trans (sup_le_sup_left low _))
  have gen : M = Ideal.span {v} := le_antisymm back ((Ideal.span_singleton_le_iff_mem _).mpr hv)
  exact Successor63.not_power dim (u := v) (v := v) (by simpa using gen) 1 (by simp)

variable {f : R} {x y : State f}

theorem simple (a : Centre x) [IsPrincipalIdealRing x.base.A] : a.k = 1 := by
  let e := Origin62.Successor.old a
  have sur : Function.Surjective ((RingHom.fst _ _).comp e.toRingHom) :=
    fun b => ⟨e.symm (b,0),by simp⟩
  have : IsPrincipalIdealRing (O a.pt ⧸ idealAt x.Z a.pt) :=
    IsPrincipalIdealRing.of_surjective _ sur
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  have pos := a.pos
  by_contra h
  exact firstOrder (Origin62.Point.dimension a) (idealAt x.Z a.pt)
    (a.order.trans (Ideal.pow_le_pow_right (by omega)))

theorem linearBlock {B : Type} [CommRing B] [IsDomain B] [IsPrincipalIdealRing B]
    {q : B[X]} (w : B[X]) (mon : q.Monic) (d : q.natDegree = 1) :
    IsPrincipalIdealRing (pairRing q w) := by
  let π := Ideal.Quotient.mk (Ideal.span ({q,w} : Set B[X]))
  let g := π.comp C
  have eq : π q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h := eq_X_add_C_of_degree_eq_one (show q.degree = 1 by
    rw [degree_eq_natDegree mon.ne_zero,d]; rfl)
  rw [mon,map_one,one_mul] at h
  have e := (congrArg π h).symm.trans eq
  rw [map_add] at e
  have var : π X ∈ g.range := by
    rw [eq_neg_of_add_eq_zero_left e]
    exact g.range.neg_mem ⟨q.coeff 0,rfl⟩
  apply IsPrincipalIdealRing.of_surjective g
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact polyInside π g.range (fun a => ⟨a,rfl⟩) var p

theorem forward {a : Centre x} {m : Modification a y} (p : Presentation a m)
    [IsPrincipalIdealRing x.base.A] : IsPrincipalIdealRing y.base.A := by
  obtain ⟨mon,d,_⟩ := Blowup60.strict (Blowup60.series a.K) p.monic p.degree p.first
  have : IsPrincipalIdealRing (pairRing p.q p.w) := linearBlock p.w mon (d.trans (simple a))
  have : IsPrincipalIdealRing p.W.A :=
    IsPrincipalIdealRing.of_surjective ((RingHom.snd _ _).comp p.before.toRingHom)
      (fun b => ⟨p.before.symm (0,b),by simp⟩)
  exact IsPrincipalIdealRing.of_surjective p.after.symm.toRingHom p.after.symm.surjective

theorem allSimple (hd : 0 < f.totalDegree)
    (initial : IsPrincipalIdealRing (Origin62.projective61 f hd).1.base.A)
    (path : Origin62.Successor.valid f hd y) :
    IsPrincipalIdealRing y.base.A ∧ ∃ l, CostPath hd y 0 l := by
  unfold Origin62.Successor.valid at path
  induction path with
  | refl => exact ⟨initial,0,.refl⟩
  | tail _ last ih =>
    obtain ⟨_,_,a,m,⟨p⟩,_⟩ := last
    obtain ⟨pr,l,prior⟩ := ih
    obtain ⟨b,hb⟩ := EndCharts64.incident a
    refine ⟨forward p,l + bill (Module.finrank ℚ a.K) (b+a.k-2),
      .tail prior ⟨a,m,⟨p⟩,b,hb,?_,rfl⟩⟩
    simp [bill,simple a]

theorem legal : Adjoint69Freeze.Legal := by
  let hd : 0 < cubic.totalDegree := deg.symm ▸ (by decide : 0 < (3:ℕ))
  refine ⟨deg,hd,?_⟩
  intro T z t
  obtain ⟨l,p⟩ := (allSimple hd (cubicInitial (Origin62.projective61 cubic hd).2) z.valid).2
  have room : 0 < ordSize cubic.totalDegree := by rw [deg]; decide
  exact ⟨⟨l,p⟩,adjoint hd z.y 0 l p room,fun m => exclude z t hd z.valid m 0 l p room⟩

theorem near : Adjoint69Freeze.Near := by
  unfold Adjoint69Freeze.Near
  intro f T
  obtain ⟨z,st,_,lin,van,_⟩ := R27Tails67.legal67 R27Tails67.tails67
  refine ⟨by simp [Adjoint69Freeze.ordSize,f],by simp [f],?_,z,?_,lin,?_⟩
  · intro h
    have bad := h (-1,0)
    norm_num [f,integerEvaluation,PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation] at bad
  · obtain ⟨a,m,p,_,k⟩ := st
    obtain ⟨b,hb⟩ := EndCharts64.incident a
    refine ⟨0 + bill (Module.finrank ℚ a.K) (b+a.k-2),
      .tail .refl ⟨a,m,p,b,hb,?_,rfl⟩⟩
    simp [Adjoint69Freeze.bill,← k]
  intro sec
  let t := Classical.choice (Trace.history Origin62.legal z.valid)
  let m := meet z t Origin62.legal
  obtain ⟨c,hc,box⟩ := R27Growth68.sectionBound z t Origin62.legal z.valid m sec
  have e := (box 1).2.1
  rw [van _ (Nat.mul_pos hc (by decide))] at e
  exact (by decide : ¬ (1+1:ℕ)^2 ≤ 0) e

end Control

section Additional
open Polynomial R27Adjoint69Marks

/-- Degree-two Laurent cover. Its image misses T, and the original generic
ring is exactly that of the inherited split cubic x²y. -/
theorem cover :
    let f := R27Sector66.Driver.cubic
    (∃ φ : R27Sector66.generic f →+* LP, Function.Injective φ ∧
      (∀ p : L[X], φ (R27Sector66.embed f (pol f p)) = lc (algebraMap L[X] Kt p)) ∧
      (∃ u, IsUnit u ∧ φ u = mon 2) ∧ mon 1 ∉ Set.range φ) ∧
    R27Composed67.SplitMarks f := by
  intro f
  obtain ⟨e,he⟩ := R27Sector66.Driver.cubicTest.2.1
  let q : Kt[X] := X^2
  let h := toLaurent.comp (compRingHom q)
  have hx : IsUnit (h X) := by
    change IsUnit (toLaurent (X.comp q))
    rw [X_comp,show q = X^2 from rfl,toLaurent_X_pow]
    exact LaurentPolynomial.isUnit_T _
  let g : LP →+* LP := IsLocalization.Away.lift X hx
  have agree (p : Kt[X]) : g (toLaurent p) = toLaurent (p.comp q) :=
    IsLocalization.Away.lift_eq X hx p
  have power (n : ℕ) : g (mon n) = toLaurent (X^(2*n)) := by
    rw [mon,← toLaurent_X_pow,agree,pow_comp,X_comp,show q = X^2 from rfl,pow_mul]
  have ig : Function.Injective g := by
    intro a b eq
    obtain ⟨n,p,hp⟩ := LaurentPolynomial.exists_T_pow (a-b)
    have z : p.comp q = 0 := toLaurent_injective (by
      rw [← agree,hp,map_mul,map_sub,eq,sub_self,zero_mul,map_zero])
    have d := congrArg natDegree z
    rw [natDegree_comp,show q = X^2 from rfl,natDegree_X_pow,natDegree_zero] at d
    have zp : p = 0 := by
      have k := eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
      rw [k,C_comp] at z
      exact k.trans z
    apply sub_eq_zero.mp
    apply (LaurentPolynomial.isUnit_T (R := Kt) (n:ℤ)).mul_right_cancel
    rw [← hp,zp,map_zero,zero_mul]
  let φ := g.comp e.toRingHom
  have base (p : L[X]) : φ (R27Sector66.embed f (pol f p)) = lc (algebraMap L[X] Kt p) := by
    change g (e _) = _
    rw [he,lc,← toLaurent_C,agree,C_comp]
  let u := e.symm (mon 1)
  have un : IsUnit u := (LaurentPolynomial.isUnit_T (R := Kt) 1).map e.symm
  have up : φ u = mon 2 := by
    change g (e (e.symm (mon 1))) = _
    rw [e.apply_symm_apply,show (1:ℤ) = ↑(1:ℕ) by decide,power,toLaurent_X_pow]
    rfl
  have miss : mon 1 ∉ Set.range φ := by
    rintro ⟨y,hy⟩
    change g (e y) = mon 1 at hy
    obtain ⟨n,p,hp⟩ := LaurentPolynomial.exists_T_pow (e y)
    have bad : p.comp q = X*X^(2*n) := by
      apply toLaurent_injective
      rw [← agree,hp,map_mul,hy,power,map_mul,toLaurent_X]
    have d := congrArg natDegree bad
    rw [natDegree_comp,show q = X^2 from rfl,natDegree_X_pow,natDegree_mul X_ne_zero (pow_ne_zero _ X_ne_zero),
      natDegree_X,natDegree_X_pow] at d
    omega
  refine ⟨⟨φ,ig.comp e.injective,base,⟨u,un,up⟩,miss⟩,
    twoParam ⟨φ,ig.comp e.injective,base,u,un,fun c eq => ?_⟩⟩
  have e2 : (X:Kt[X])^2 = C c := toLaurent_injective (by
    rw [toLaurent_X_pow,toLaurent_C,← eq,up]; rfl)
  have d := congrArg natDegree e2
  rw [natDegree_X_pow,natDegree_C] at d
  contradiction

theorem viaMaps (w : Maps R27Tails67.tails67) : Adjoint69Freeze.Target :=
  Adjoint69Apply.supply (lower R27Tails67.tails67 w)

theorem viaMapsFinal (w : Maps R27Tails67.tails67) (tv : TVSpec)
    (h : Frontier R27Tails67.tails67) (l : Lists R27Tails67.tails67) :
    Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement :=
  consumer (viaMaps w) tv h l

end Additional

#check (legal : Adjoint69Freeze.Legal)
#check (near : Adjoint69Freeze.Near)
#check (consumer : Adjoint69Freeze.Final)
#check (strongest : Adjoint69Freeze.Applied)
end Adjoint69Apply
end
