import R31Lift65

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Lift65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v : Pivot} {l : Site} {τ : RingP K →+* F} {i : Patch F}

theorem corner : Corner := by
  intro f
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  let q := movingQ 1
  have hi : InputData r.σ r.α q := r.input
  obtain ⟨F,k,t,_,_,_,_,⟨h,fit,_,e,cl,j,_⟩,_⟩ := R31Assembly64.assemble f
  let := k
  let s : Spec := ((h,e),[],0)
  obtain ⟨w,ok⟩ := j.2.2.2.2
  let b := w (.ar false .gamma)
  obtain ⟨J,hJ,sub,hn,h5,h6,h0,_,h49⟩ := ok.2.2.2.2
  have hv : (1,0) ∈ pivots q s := b.src.point.valid
  have hs : ideal r.α (baseI q s (1,0)) ≤ J := by
    intro z hz
    exact sub ((cons_ideal _ _ _ _).mpr ⟨0,z,hz,by simp⟩)
  exact ⟨s,b.site,J,cl,hv,hJ,sub,hn,h5,h6,h0,h49,
    same_site hi fit cl hv J hJ hs hn b.src.frame⟩

theorem two : Two := by
  intro f
  let r := observed (live_request f 2)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ 2) := r.input
  have ht := (R31General64.family f 2 (by decide)).1
  refine ⟨by simpa only [Nat.cast_ofNat] using ht,?_⟩
  intro h
  have e := (moving_graph hi).2.1.symm.trans h
  have hh := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:r.K))) e
  have hp : (Moving.P : r.K) ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
  simp only [map_add,map_mul,map_sub,eval_C,eval_X,map_one,Nat.cast_ofNat] at hh
  exact hp (by linear_combination -hh)

section Side
open R31Pivots63

/-- At a genuine moving site the regular full inverse and logarithmic
    coefficients coexist with a pole of the inverse scalar multiplier. -/
theorem side_pole [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α q s) (fit : ∀ p ∈ s.1.1, Fits (dimQ q+1) p)
    (hl : degreeP (graphP q) = 4) {p : K}
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2) :
    ∃ (L : Type) (_ : Field L) (t : RingP K →+* L) (b : Site) (Q : Ideal (RingP K))
      (u : Patch L) (a : Chart t α q s (9,3) b u),
      RingHom.ker t = ideal α [torusEq q] ∧ Q.IsPrime ∧
      ideal α (siteI q s (9,3) b) ≤ Q ∧ readP α b.1.1 ∉ Q ∧ X 15 ∈ Q ∧
      Inside u.R a.M⁻¹ ∧ Test α q s (9,3) b ∧
      u.δ⁻¹ ∈ away (reg t (dimQ q+1)) u.h ∧ u.δ⁻¹ ∉ u.R := by
  obtain ⟨b,cut⟩ := makeCut hi false .plain p
  obtain ⟨hw,hv,_⟩ := width hi.isolated hd ha false
  have fr := (cut.frame hi hd ha cl hl hg).1
  let r := MvPolynomial.eval (fun z : ℕ => if z = 48 then 1 else form false (0:K) 0 0 1 z)
  let Q := RingHom.ker r
  have hQ : Q.IsPrime := RingHom.ker_isPrime r
  obtain ⟨hx,hy,hz,_,hs⟩ := recover (e := false) (fun z => r (X z)) 0 0 0 1 rfl
    (by intro z h; simp [r,h.ne])
  have base := (R31Pivots63.equations hi hd ha cl false r).mpr hs
  have word : r (readP α b.1.1) = 1 := by
    rw [cut.site,map_site,siteP,hx,hy,hz]
    simp [R31Pivots63.D,R31Pivots63.G]
  have hn : readP α b.1.1 ∉ Q := by rw [show Q = _ from rfl,RingHom.mem_ker,word];exact one_ne_zero
  have sub : ideal α (siteI q s (R31Pivots63.V false) b) ≤ Q := by
    apply (below_ideal _ _ _).mpr
    intro z h
    rcases List.mem_cons.mp h with rfl|h
    · change r _ = 0
      rw [inverseEq,read_sub,read_mul hi.isolated,read_one,read_atom,map_sub,map_mul,map_one,
        word,hw]
      simp [r]
    exact base (gen _ h)
  obtain ⟨L,k,t,ht,av⟩ := pivot_fields hi
  obtain ⟨u,⟨c⟩⟩ := R31General64.lift_rows hi ht cl (av s fit cl _ hv) fr hQ base hn
  obtain ⟨j,_,_,_,_,_,a,_⟩ := complete_chart c hi ht cl
  have h15 : X 15 ∈ Q := RingHom.mem_ker.mpr hx
  refine ⟨L,k,t,b,Q,j,a,ht,hQ,sub,hn,h15,(regular_inverse a.toLocalRows hi.isolated cl).1,
    a.test hi,a.tor hi ht cl fit,?_⟩
  let x := fun z => a.ρ (X z)
  have sol : Sol false x := (R31Pivots63.equations hi hd ha cl false a.ρ).mp
    (saturated hi ht cl hv a.point.hu a.point.co a.point.norm).1
  have inv : a.ρ (X 48) * a.ρ (readP α b.1.1) = 1 := by
    have he := RingHom.mem_ker.mp (a.site (gen α List.mem_cons_self))
    rw [inverseEq,read_sub,read_mul hi.isolated,read_one,read_atom,map_sub,map_mul,map_one,
      sub_eq_zero,hw,mul_comm] at he
    exact he
  have den : a.ρ (readP α (denom q s (R31Pivots63.V false) b)) ≠ 0 := by
    have nz := a.numerator hi ht cl
    rw [a.jacobian] at nz
    exact left_ne_zero_of_mul nz
  have eq : j.δ = delta false (I false x) (J false x) (T false x) (x 48) :=
    mul_left_cancel₀ den (a.jacobian.symm.trans (cut.jac hi.isolated hd ha hl hg sol inv))
  have nx : x 15 ≠ 0 := (point_values hi.isolated hd ha ht a.point).1
  have no : (x 15)⁻¹ ∉ j.R :=
    a.no_inverse hi ht cl (t := 15) (by omega) nx hQ sub hn h15
  have mem (z : ℕ) (h : z < 49) : x z ∈ j.R := by
    rw [a.ringEq,hw];exact in_reg _ h
  intro h
  let y := -(x 27 * (x 47+x 38)) * x 48
  have hy' : y ∈ j.R := j.R.mul_mem (j.R.neg_mem (j.R.mul_mem (mem 27 (by decide))
    (j.R.add_mem (mem 47 (by decide)) (mem 38 (by decide))))) (mem 48 (by decide))
  have e : x 15 * y = j.δ := by
    rw [eq];simp [delta,eps,I,J,T,extK,y];ring
  apply no
  have hyz : y * j.δ⁻¹ = (x 15)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← mul_assoc,e,mul_inv_cancel₀ j.hδ]
  rw [← hyz]
  exact j.R.mul_mem hy' h
end Side

def PoleCase : Prop :=
  ∀ f : Solver, let r := observed (live_request f 1)
    letI := r.fld
    let q := movingQ 1
    ∃ (s : Spec) (L : Type) (_ : Field L) (t : RingP r.K →+* L) (b : Site)
      (Q : Ideal (RingP r.K)) (u : Patch L) (a : Chart t r.α q s (9,3) b u),
      Closure r.α q s ∧ widthQ q s = 48 ∧ RingHom.ker t = ideal r.α [torusEq q] ∧
      Q.IsPrime ∧ ideal r.α (siteI q s (9,3) b) ≤ Q ∧ readP r.α b.1.1 ∉ Q ∧ X 15 ∈ Q ∧
      Inside u.R a.M⁻¹ ∧ Test r.α q s (9,3) b ∧
      u.δ⁻¹ ∈ away (reg t (dimQ q+1)) u.h ∧ u.δ⁻¹ ∉ u.R

theorem pole_case : PoleCase := by
  intro f
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  let q := movingQ 1
  have hi : InputData r.σ r.α q := r.input
  have hd := (moving_rank hi).1
  obtain ⟨hl,hg,_⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hg
  obtain ⟨h,fit,enc,e,cl⟩ := one_encoding hi (movingH r.K q)
  let s : Spec := ((h,e),[],0)
  have ha : s.1.1.map (readP r.α) = aux12 (X 0) (X 1) (X 2) :=
    enc.trans (moving_span hi.isolated hd).2.1
  obtain ⟨L,k,t,b,Q,u,a,ok⟩ := side_pole hi hd ha cl fit hl hg
  exact ⟨s,L,k,t,b,Q,u,a,cl,(R31Pivots63.width hi.isolated hd ha false).1,ok⟩

theorem target : Target65 := ⟨same_site,equivalence,corner,two,consume,endpoint⟩

theorem full_application (h : R31General64.AllFrames) (hs : solveSpec) :
    Uniform ∧ R31Assembly64.ServiceResult ∧ Frozen.Statement ∧ SkolemPositivity.Statement ∧
    ∃ f : Solver, Partrec f ∧
      (∀ u (P : OAI.NumberTheory.EffectiveVojta.Solvers.Problem) (a : P.K), P.Encoded a u →
        ∃ e C, (e,C) ∈ f u ∧ 0 < C ∧ P.Solved a e C) ∧
      (∀ a, ∀ req : Required f a,
        let r := observed req
        letI := r.fld
        LocalProblem r.α (ask a) ∧ Relative r.α (ask a)) ∧
      (∀ a, Required f a → ∃ r ∈ service (ask a), Equations (ask a) r) := by
  obtain ⟨u,sr,fr,st⟩ := consume h hs
  obtain ⟨f,hf,hp,app⟩ := R31Resolve60.at_solver (R31Glue63.construct u) hs
  exact ⟨u,sr,fr,st,f,hf,hp,fun a req =>
    ⟨u f hf hp a req,reduce_one req (u f hf hp a req)⟩,app⟩

end R31Lift65
end
