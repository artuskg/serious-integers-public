import R31Image68
/-! Positive, negative and nonrational controls. No execution or reachability premise. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Image68
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31General64 (spanOne)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad Singular Criterion)
open R31Repair67 (AtImage Image Sq CrossingFibers entryAt ratio grad stack SmallInc)
open R31Centres67 (Split HighRoots HighChildren)
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {m d : ℕ} {v : Pivot} {f : Solver} {a : State}

namespace Control
open R31Faces66 (Power wt Dep)
def x : Power := Finsupp.single 0 1
def xx : Power := Finsupp.single 0 2
def y : Power := Finsupp.single 1 1
def z : Power := Finsupp.single 2 1
def t : Power := Finsupp.single 3 1

theorem multi : x + x = xx := by
  unfold x xx
  rw [← Finsupp.single_add]

theorem word :
    readP (0:ℚ) sampleWord = testBase := by
  have neg : monomial x (-2:ℚ) = -(X 0 + X 0 : RingP ℚ) := by
    rw [show (-2:ℚ) = -(1+1) by norm_num,map_neg,map_add]
    rfl
  have sq : monomial xx (1:ℚ) = (X 0 : RingP ℚ) ^ 2 := by
    rw [pow_two,X,monomial_mul_monomial,one_mul,← multi];rfl
  have form : readP (0:ℚ) sampleWord =
      monomial xx 1 + (monomial x (-2) + (1 + (X 1 + X 2))) := by
    simp [R31Atlas59.readP,sampleWord,Coeff.eval,expo,monomial_zero',X,← multi,x]
  rw [form,neg,sq,testBase]
  ring

theorem coeffTest (e : Power) :
    testBase.coeff e = (if xx = e then 1 else 0) - (if x = e then 1 else 0)
      - (if x = e then 1 else 0) + (if 0 = e then 1 else 0)
      + (if y = e then 1 else 0) + (if z = e then 1 else 0) := by
  have eq : testBase = X 0 * X 0 - X 0 - X 0 + 1 + X 1 + X 2 := by unfold testBase;ring
  rw [eq,show (1:RingP ℚ) = monomial 0 1 by rw [← C_apply,map_one]]
  simp only [R31Faces66.cadd,MvPolynomial.coeff_sub,X,monomial_mul_monomial,
    MvPolynomial.coeff_monomial,one_mul,← multi,x,y,z]
  rfl

theorem prime : Prime testBase := by
  let b : RingP ℚ := (X 0 - 1)^2 + X 2
  let f : RingP ℚ →ₐ[ℚ] RingP ℚ := aeval (fun i : ℕ => if i = 1 then b + X 1 else X i)
  let g : RingP ℚ →ₐ[ℚ] RingP ℚ := aeval (fun i : ℕ => if i = 1 then X 1 - b else X i)
  have fg : f.comp g = AlgHom.id ℚ (RingP ℚ) := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases h : i = 1
    · subst i; simp [f,g,b]
    simp [f,g,h]
  have gf : g.comp f = AlgHom.id ℚ (RingP ℚ) := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases h : i = 1
    · subst i; simp [f,g,b]
    simp [f,g,h]
  let e := AlgEquiv.ofAlgHom f g fg gf
  have eq : testBase = e (X 1) := by
    change testBase = f (X 1)
    simp [f,b,testBase,add_right_comm]
  rw [eq]
  exact (MulEquiv.prime_iff e).mpr X_prime

theorem separated :
    x ≠ 0 ∧ xx ≠ 0 ∧ x ≠ xx ∧ y ≠ 0 ∧ z ≠ 0 ∧ t ≠ 0 ∧
    y ≠ x ∧ y ≠ xx ∧ z ≠ x ∧ z ≠ xx ∧ t ≠ x ∧ t ≠ xx := by
  repeat' apply And.intro
  all_goals
    intro h
    first
    | solve | simpa [x,xx,y,z,t,Finsupp.single_apply] using congrArg (fun u : Power => u 0) h
    | solve | simpa [x,xx,y,z,t,Finsupp.single_apply] using congrArg (fun u : Power => u 1) h
    | solve | simpa [x,xx,y,z,t,Finsupp.single_apply] using congrArg (fun u : Power => u 2) h
    | solve | simpa [x,xx,y,z,t,Finsupp.single_apply] using congrArg (fun u : Power => u 3) h

theorem noLines : ¬ ∃ L : List (RingP ℚ), testBase = L.prod ∧ ∀ p ∈ L, p.totalDegree ≤ 1 := by
  obtain ⟨_,h1,h2,_,_,_,_,hy,_,hz,_,_⟩ := separated
  have c : testBase.coeff xx = 1 := by rw [coeffTest];simp [h1.symm,h2,hy,hz]
  have big : 2 ≤ testBase.totalDegree := by
    have e := MvPolynomial.le_totalDegree (mem_support_iff.mpr (show testBase.coeff xx ≠ 0 by rw [c];decide))
    simpa [xx] using e
  rintro ⟨L,hL,h⟩
  obtain ⟨p,hp,a,eq⟩ := prime.dvd_prod_iff.mp (show testBase ∣ L.prod by rw [← hL])
  have ha : a ≠ 0 := by
    intro he
    have e : p = 0 := by rw [eq,he,mul_zero]
    apply prime.ne_zero
    rw [hL]
    exact List.prod_eq_zero (e ▸ hp)
  have small := h p hp
  rw [eq,totalDegree_mul_of_isDomain prime.ne_zero ha] at small
  omega

theorem face : Singular (testBase + X 3) := by
  let g := testBase + X 3
  let S : Finset Power := {0,x,xx}
  let w : ℕ → ℤ := fun i => if i = 0 then 0 else 1
  obtain ⟨hx,hh,hxy,hy,hz,ht,hyx,hyh,hzx,hzh,htx,hth⟩ := separated
  have cf (e : Power) : g.coeff e = testBase.coeff e + (if t = e then 1 else 0) := by
    simp [g,t,X,MvPolynomial.coeff_monomial]
    rfl
  have c0 : g.coeff 0 = 1 := by rw [cf,coeffTest]; simp [hx,hh,hy,hz,ht]
  have c1 : g.coeff x = -2 := by
    rw [cf,coeffTest]; norm_num [hxy.symm,hx.symm,hyx,hzx,htx]
  have c2 : g.coeff xx = 1 := by rw [cf,coeffTest]; simp [hxy,hh.symm,hyh,hzh,hth]
  have sw (e) (he : e ∈ S) : wt w e = 0 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> simp [wt,w,x,xx]
  refine ⟨w,0,S,⟨0,by simp [S]⟩,?_,?_,sw,ℚ,inferInstance,RingHom.id ℚ,fun _ => 1,
    fun _ => one_ne_zero,?_⟩
  · intro e he
    apply mem_support_iff.mpr
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> norm_num [show testBase + X 3 = g from rfl,c0,c1,c2]
  · intro e he
    by_cases h : e ∈ S
    · exact ⟨(sw e h).ge,fun _ => h⟩
    have rest : e = y ∨ e = z ∨ e = t := by
      by_contra! hf
      simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at h
      have n : g.coeff e ≠ 0 := mem_support_iff.mp he
      apply n
      rw [cf,coeffTest]
      simp [Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2,hf.1.symm,hf.2.1.symm,hf.2.2.symm]
    rcases rest with rfl|rfl|rfl <;> simp [wt,w,y,z,t]
  let u := fun e : Power => (RingHom.id ℚ) (g.coeff e) * e.prod (fun _ n => (1:ℚ) ^ n)
  have sum (v : Power → ℚ) : ∑ e ∈ S, v e = v 0 + (v x + v xx) := by
    simp [S,hx.symm,hh.symm,hxy]
  have val (e : Power) : u e = g.coeff e := by simp [u]
  change Dep S u
  constructor
  · rw [sum,val,val,val,c0,c1,c2];norm_num
  intro i
  rw [sum,val,val,val,c0,c1,c2,← multi,Finsupp.add_apply,Finsupp.zero_apply,
    Nat.cast_zero,Nat.cast_add]
  ring

theorem escapes : Escapes := by
  have g : R31Query57.Good 2 sampleWord := by
    simp [R31Query57.Good,sampleWord]
  have a : R31Centres67.Actual (0:ℚ) sampleQ :=
    ⟨by change 3 ≤ 4; decide,by change 1 ≤ 2; decide,R31Resolve60.true_degree _ _,
      by rw [graphP,shiftP,read_append,read_atom],R31Atlas59.transverse _ _ g,g⟩
  have eq : readP (0:ℚ) (graphP sampleQ) = testBase + X 3 := by
    change readP _ (sampleWord ++ atom 3) = _
    rw [read_append,word,read_atom]
  refine ⟨rfl,a,eq,eq.symm ▸ face,?_,noLines⟩
  rintro ⟨L,hL,h⟩
  exact noLines ⟨L,word.symm.trans hL,fun p hp => (h p hp).1⟩

theorem zeroPivot : ZeroPivot := by
  intro L k τ H
  simp [H,entryAt,coordP,R31Repair67.ratio]

theorem closed : ∃ M : Ideal (Small ℚ 1), M.IsMaximal ∧ quad ∈ M ∧
    ∀ x : Fin 1 → ℚ, M ≠ RingHom.ker (MvPolynomial.eval x) := by
  let e : Small ℚ 1 →+* ℂ := eval₂Hom (algebraMap ℚ ℂ) (fun _ => Complex.I)
  have mem : quad ∈ RingHom.ker e := by
    rw [RingHom.mem_ker]
    simp [e,quad,Complex.I_sq]
  obtain ⟨M,hm,le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_isPrime e).ne_top
  refine ⟨M,hm,le mem,?_⟩
  intro x eq
  have bad := le mem
  rw [eq,RingHom.mem_ker] at bad
  simp [quad] at bad
  nlinarith [sq_nonneg (x 0)]

theorem doubleChart : StrictChart (⊥ : Ideal (Small ℚ 1)) 1 (quad ^ 2) := by
  refine ⟨Algebra.FormallySmooth.of_equiv (AlgEquiv.quotientBot ℚ (Small ℚ 1)).symm,?_⟩
  intro M hm _
  let := Ideal.Quotient.field M
  let π := Ideal.Quotient.mk M
  have zero : rowsAt M ((⊥ : Ideal (Small ℚ 1)) : Set (Small ℚ 1)) = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    have e : p = 0 := hp
    rw [e]
    exact show jet M 0 = 0 by ext i; simp [jet]
  dsimp only
  rw [zero]
  refine ⟨by simp,?_⟩
  by_cases h : quad ∈ M
  · have nz : jet M quad ≠ 0 := by
      have hn : π (X 0) ≠ 0 := by
        intro he
        have eq : π quad = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
        rw [quad,map_add,map_pow,map_one,he] at eq
        simp at eq
      have ht : (2 : Small ℚ 1 ⧸ M) ≠ 0 := by
        have v := (map_ne_zero_iff (π.comp C) (π.comp C).injective).mpr (show (2:ℚ) ≠ 0 by norm_num)
        simpa only [map_ofNat] using v
      intro e
      have eq : π (pderiv 0 quad) = 0 := congrFun e 0
      apply mul_ne_zero ht hn
      simpa [quad,pow_two,two_mul] using eq
    refine ⟨[(quad,1)],by simpa [axes] using h,?_,?_⟩
    · rw [bot_sup_eq,show rowsAt M {p | p ∈ axes [(quad,1)]} = Submodule.span (Small ℚ 1 ⧸ M) {jet M quad} by simp [axes,rowsAt],finrank_span_singleton nz]
      simp [axes]
    exact ⟨1,isUnit_one,by simp [divisorPowers]⟩
  refine ⟨[],by simp [axes],?_,?_⟩
  · rw [bot_sup_eq,show rowsAt M {p | p ∈ axes []} = ⊥ by simp [axes,rowsAt]]
    simp [axes]
  let q := Ideal.Quotient.mk (⊥ : Ideal (Small ℚ 1))
  let U := M.primeCompl.map q
  let j := algebraMap (Small ℚ 1 ⧸ (⊥ : Ideal (Small ℚ 1))) (Localization U)
  have unit : IsUnit (j (q quad)) := IsLocalization.map_units (Localization U)
    (⟨q quad,Submonoid.mem_map.mpr ⟨quad,h,rfl⟩⟩ : U)
  refine ⟨j (q (quad^2)),by rw [map_pow,map_pow]; exact unit.pow 2,?_⟩
  simp [divisorPowers,j,U,q]

theorem doublePoint : DoublePoint := ⟨closed,fibres doubleChart⟩

/-- Also force recovery from reduced support alone on a doubled prime. -/
def DoublePrime : Prop :=
  ∃ B : List (Small ℚ 1 × ℕ), axes B = [X 0] ∧
    ∃ e : Small ℚ 1, IsUnit e ∧ (X 0)^2 = e * (divisorPowers B).prod
theorem doublePrime : DoublePrime := by
  let a : Small ℚ 1 := X 0
  have hp : Prime a := X_prime
  have h : PrimeSupport (RingHom.id (Small ℚ 1)) (a^2) [a] := by
    refine ⟨inferInstance,by simpa using hp,?_⟩
    simp only [RingHom.id_apply,List.prod_cons,List.prod_nil,mul_one]
    apply le_antisymm
    · rintro w ⟨n,hn⟩
      have hw := Ideal.mem_span_singleton.mp hn
      exact Ideal.mem_span_singleton.mpr (hp.dvd_of_dvd_pow ((dvd_pow_self a (by decide : 2 ≠ 0)).trans hw))
    exact (Ideal.span_singleton_le_iff_mem _).mpr ⟨2,Ideal.subset_span rfl⟩
  exact recover (RingHom.id _) h

/-- This is the genuine guarded implication. It rules out using a stuck
request with an image as a positive control, without assuming termination. -/
def GuardCheck : Prop :=
  (∀ {g : Solver} {b : State}, Partrec g → Positive g → ∀ req : Required g b,
    AtImage req → ∃ j, j ∈ execute g (serve service) discriminant b) ∧
  (OnRoots @AtModel ↔ OnRoots @AtImage) ∧ (OnChildren @AtModel ↔ OnChildren @AtImage)

theorem guarded : GuardCheck := by
  have paid {g : Solver} {b : State} (hr : Partrec g) (hp : Positive g)
      (req : Required g b) (im : AtImage req) :
      ∃ j, j ∈ execute g (serve service) discriminant b :=
    (R31Join65.execution_iff hr hp req).mpr (R31Repair67.atImage req im).2
  refine ⟨@paid,⟨R31Image68.roots,?_⟩,R31Image68.children,?_⟩
  · intro h g hr hp d k hl hk aw st req bad sq dim ns
    exact (st (paid hr hp req (h g hr hp d k hl hk aw st req bad sq dim ns))).elim
  intro h g hr hp p path j job i mem b op aw st req bad sq dim ns
  exact (st (paid hr hp req (h g hr hp p path j job i mem b op aw st req bad sq dim ns))).elim

theorem legal : Freeze.Legal := ⟨doublePoint,R31Centres67.legal⟩
theorem near : Freeze.Near := ⟨zeroPivot,R31Centres67.near⟩
theorem tests : Tests := ⟨escapes,doublePoint,zeroPivot⟩
end Control

end R31Image68
end
