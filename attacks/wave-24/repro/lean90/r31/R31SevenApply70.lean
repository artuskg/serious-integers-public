import R31Seven70
import R31SevenFreeze70

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Seven70.Apply
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Plane68 R31Rows69
open R31Repair67 (Sq)
open R31Image68 (rel Laurent sectionAt Restricts ReducedChart trim)
open R31Model69 (Strict scalar column poly)
/-- A single live observation through the last guard, including the two
conditions after the let-bound field. -/
theorem legal : Freeze.Legal := by
  obtain ⟨d,live,period,away,stuck,req,bad,dim,ns,nb⟩ := R31PlaneDriver69.legal
  let o := observed req
  let := o.fld
  let := o.nf
  have act := R31Centres67.actual o.input
  exact ⟨d,live,period,away,stuck,req,bad,dim,ns,nb,act,zeroExcluded dim act bad⟩

theorem near : Freeze.Near :=
  ⟨R31Plane68.legalCase,R31PlaneDriver69.arcs,R31Model69.Tests.near,
   R31PlaneDriver69.emptyCheck⟩

theorem examples : Freeze.StressCases := by
  refine ⟨R31PlaneDriver69.examples,R31PlaneDriver69.splitCheck,?_,R31Plane68.quadraticOrbit⟩
  intro x y t
  apply splitCentre Complex.I x y t
  · rw [Complex.I_sq,neg_add_cancel]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) Complex.I_ne_zero)

abbrev A := Small ℚ 1
abbrev S := Small ℚ 2

/-- The affine cusp is finite and point-injective over every field. The
functional at the origin kills its image and detects the missed coordinate. -/
theorem cusp : Freeze.CuspTest := by
  constructor
  · intro k fld x y sqr cub
    by_cases h : y = 0
    · subst y
      simpa using sqr
    apply mul_left_cancel₀ (pow_ne_zero 2 h)
    calc
      y^2*x = x^3 := by rw [← sqr,pow_succ x 2]
      _ = y^2*y := by rw [cub,pow_succ y 2]
  intro x e
  have a : e (X 0) = x^2 := by simp [e]
  have b : e (X 1) = x^3 := by simp [e]
  constructor
  · let := e.toRingHom.toAlgebra
    change Module.Finite S A
    let V := Submodule.span S ({1,x} : Set A)
    have rep (z : A) : ∃ p q : S, z = e p + e q*x := by
      induction z using MvPolynomial.induction_on with
      | C c => exact ⟨C c,0,by simp [e]⟩
      | add z w iz iw =>
        obtain ⟨p,q,rfl⟩ := iz
        obtain ⟨r,s,rfl⟩ := iw
        exact ⟨p+r,q+s,by rw [map_add,map_add];ring⟩
      | mul_X z i iz =>
        obtain ⟨p,q,rfl⟩ := iz
        obtain rfl := Subsingleton.elim i (0 : Fin 1)
        refine ⟨q*X 0,p,?_⟩
        change (e p + e q*x)*x = _
        rw [map_mul,a]
        ring
    have top : V = ⊤ := by
      apply top_unique
      intro z _
      obtain ⟨p,q,rfl⟩ := rep z
      have one : (1 : A) ∈ V := Submodule.subset_span (by simp)
      have xx : x ∈ V := Submodule.subset_span (by simp)
      have ep := V.smul_mem p one
      rw [RingHom.smul_toAlgebra,mul_one] at ep
      exact V.add_mem ep (V.smul_mem q xx)
    exact ⟨⟨{1,x},by simpa using top⟩⟩
  let ρ : A →+* ℚ := MvPolynomial.eval (fun _ => 0)
  let d : A → ℚ := fun p => ρ (pderiv 0 p)
  have mul (p q : A) : d (p*q) = ρ p*d q + ρ q*d p := by simp [d]
  have killed (p : S) : d (e p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [d,e]
    | add p q ih jh =>
      rw [map_add]
      change ρ (pderiv 0 _) = 0
      rw [map_add,map_add]
      exact (congrArg₂ (· + ·) ih jh).trans (add_zero _)
    | mul_X p i ih =>
      rw [map_mul,mul,ih,mul_zero,add_zero]
      suffices h : d (e (X i)) = 0 by rw [h,mul_zero]
      fin_cases i
      · rw [show (⟨0,by decide⟩ : Fin 2) = 0 from rfl,a,pow_two,mul]
        simp [x,ρ]
      · change d (e (X 1)) = 0
        rw [b,show x^3=x*x*x by ring,mul]
        simp [x,ρ]
  intro onto
  obtain ⟨p,hp⟩ := onto x
  have eq := killed p
  rw [hp] at eq
  simp [d,ρ,x] at eq

/-- A nonempty normalized forbidden slice. Its six chosen forms cannot
all vanish. The line has nontrivial full tangent and secant directions. -/
theorem line : Freeze.LineTest := by
  unfold Freeze.LineTest
  intro J
  let ρ := MvPolynomial.eval (fun _ : Fin 1 => (1:ℚ))
  have maxJ : J.IsMaximal := RingHom.ker_isMaximal_of_surjective ρ (fun x => ⟨C x,by simp [ρ]⟩)
  have fixed (P : Ideal A) (hp : P.IsPrime) (sub : J ≤ P) : J = P :=
    maxJ.eq_of_le hp.ne_top sub
  have xout : X 0 ∉ J := fun h => by
    have e : ρ (X 0) = 0 := RingHom.mem_ker.mp h
    simp [ρ] at e
  have dim : Five J := by
    refine ⟨fun _ => 0,?_,?_⟩
    · intro P hp sub
      rw [← fixed P hp sub]
      exact ⟨⟨0,xout⟩,by decide⟩
    intro P Q hp hq sub lt
    exact (lt.ne ((fixed P hp sub).symm.trans (fixed Q hq (sub.trans lt.le)))).elim
  let u := fun _ : Fin 1 => (1 : ℚ)
  let U := List.replicate 6 u
  have av : Avoid J U := by
    intro P hp sub
    rw [← fixed P hp sub]
    refine ⟨u,by simp [U],?_⟩
    simpa [form,lin,u,Fin.sum_univ_one] using xout
  let Y := fun _ : Fin 1 => (X 0 : A)
  let R := fun i : ℕ => if i = 0 then (1:A) else X 0
  let D := fun _ : ℕ => (1 : A)
  let e := pairMap ℚ 2 1 R D
  have onto : Function.Surjective e := by
    intro z
    induction z using MvPolynomial.induction_on with
    | C c => exact ⟨C c,by simp [e,pairMap]⟩
    | add p q a b =>
      obtain ⟨v,rfl⟩ := a
      obtain ⟨w,rfl⟩ := b
      exact ⟨v+w,map_add _ _ _⟩
    | mul_X p i a =>
      obtain ⟨v,rfl⟩ := a
      obtain rfl := Subsingleton.elim i (0 : Fin 1)
      exact ⟨v * X (.inl 1),by simp [e,pairMap,R]⟩
  have hits {k : Type} [Field k] (c : ℚ →+* k) (v : Fin 1 → k) (nz : v 0 ≠ 0) :
      Hits J c v := by
    refine ⟨J,maxJ.isPrime,le_rfl,?_⟩
    intro a h
    have zero := (mul_eq_zero.mp (show c (a 0) * v 0 = 0 by
      simpa [lin,Fin.sum_univ_one] using h)).resolve_right nz
    have z := (map_eq_zero_iff c c.injective).mp zero
    simp [form,lin,z]
  have proj : finiteProjection J U A 2 1 R D := by
    refine ⟨RingHom.Finite.of_surjective e.toRingHom onto,Y,?_,?_,?_⟩
    · intro a h
      obtain rfl := (List.mem_replicate.mp h).2
      exact ⟨1,by decide,by simp [R,Y,u,lin]⟩
    · intro k fld s t ne co _
      apply hits
      apply sub_ne_zero.mpr
      intro eq
      apply ne
      apply MvPolynomial.ringHom_ext
      · exact co
      intro i
      obtain rfl := Subsingleton.elim i (0 : Fin 1)
      exact eq
    intro k fld s d witness add mul co _
    apply hits
    intro h
    obtain ⟨p,np⟩ := witness
    apply np
    clear np
    induction p using MvPolynomial.induction_on with
    | C c => exact co c
    | add p q ih jh => rw [add,ih,jh,add_zero]
    | mul_X p i ih =>
      obtain rfl := Subsingleton.elim i (0 : Fin 1)
      change d (X 0) = 0 at h
      rw [mul,h,ih,mul_zero,mul_zero,add_zero]
  exact ⟨dim,U,by simp [U],av,2,R,D,rfl,proj,immersion av _ _ _ _ proj⟩

theorem target : Freeze.Target :=
  ⟨fun c z w I => canonical c z w I,fun hi hd β L => clearing hi hd β L,
    fun hi hd H β L => allRows hi hd H β L,fun J => six J,
    by intro K fld n J U av A a dom alg r l R D; exact immersion av r l R D,
    fun hi hd H => seven hi hd H,transfer,compression⟩

theorem direct : Freeze.Direct := fun g => ⟨transfer g,Freeze.useNeed (transfer g)⟩
theorem finalApplication : Freeze.Final := Freeze.useTarget target

theorem fullUse (g : Guarded @Incidence)
    (roots : R31Image68.OnRoots @R31Model69.AtModification)
    (children : R31Image68.OnChildren @R31Model69.AtModification)
    (tail : R31Tail69.Supply) (hs : solveSpec) :
    Bounded ∧ Need ∧ SurfaceInput ∧ Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  let t := finalApplication g
  ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.2 roots children tail hs⟩

theorem original (h : Guarded @Incidence) : Freeze.Terminal :=
  R31Rows69.applyRows (compression h).2

#check (finalApplication : Freeze.Final)
#check (direct : Freeze.Direct)
#check (Freeze.useNeed : Freeze.Literal → Freeze.Complete)
#check (R31Rows69.applyRows : R31Plane69Private.Final)
end R31Seven70.Apply
end
