import R31Resolve71Apply
import R31Incidence71Apply
import R31Bridge71Apply

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Roots72.Freeze
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Image68 R31Model69 R31Histories70 R31Resolve71
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad Singular Power wt Dep)
open R31Repair67 (Sq)
open R31Centres67 (Split Actual Arrangement)

def Target : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ (d : Datum) (k : ℕ), live d = true → k < period56 d → Away (seedState d k) →
    (¬ ∃ j, j ∈ execute f (serve service) discriminant (seedState d k)) →
    ∀ req : Required f (seedState d k), Bad req → ¬ Sq req →
      4 ≤ dimQ (ask (seedState d k)) → ¬ Split req → ¬ Matches req → AtResolution req

theorem exactType : Target ↔ OnRoots @Elsewhere := Iff.rfl

def Result : Prop :=
  R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧ R31Plane68.Outside ∧
  SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full

def Consumer : Prop := Target → OnChildren @Elsewhere →
  R31Seven70.Guarded @R31Incidence71.Supply → R31Bridge71.Frames → solveSpec → Result

theorem original (r : Target) (c : OnChildren @Elsewhere)
    (g : R31Seven70.Guarded @R31Seven70.Incidence) (b : R31Refine70.Bridge)
    (s : solveSpec) : Result :=
  R31Resolve71.Freeze.consume (R31Resolve71.reduction r c) g b s

theorem consume (r : Target) (c : OnChildren @Elsewhere)
    (g : R31Seven70.Guarded @R31Incidence71.Supply) (b : R31Bridge71.Frames)
    (s : solveSpec) : Result :=
  original r c (R31Incidence71.Apply.original g) (R31Bridge71.toBridge b) s

/-- A decoded geometric test, independent of any execution. -/
def cubeWord : Poly :=
  [([0,0,0],[(1,1)]),([0,0],[(-3,1)]),([0],[(3,1)]),([],[(-1,1)]),
   ([1],[(1,1)]),([2],[(1,1)])]
def cubeQ (c : FieldCode) : Request := ((Checks.cornerQ c).1,[],4,(cubeWord,atom 1),0)
def base : RingP ℚ := (X 0 - 1)^3 + X 1 + X 2

theorem decode : readP (0:ℚ) cubeWord = base := by
  simp [cubeWord,base,R31Atlas59.readP,word_eval,Coeff.eval]
  rw [map_ofNat]
  ring

open R31Image68.Control (x xx y z t)
def xxx : Power := xx + x
theorem coeff (e : Power) :
    base.coeff e = (if xxx = e then 1 else 0) - (if xx = e then 1 else 0)
      - (if xx = e then 1 else 0) - (if xx = e then 1 else 0)
      + (if x = e then 1 else 0) + (if x = e then 1 else 0) + (if x = e then 1 else 0)
      - (if 0 = e then 1 else 0) + (if y = e then 1 else 0) + (if z = e then 1 else 0) := by
  have eq : base = X 0 * X 0 * X 0 - X 0 * X 0 - X 0 * X 0 - X 0 * X 0 +
      X 0 + X 0 + X 0 - 1 + X 1 + X 2 := by unfold base; ring
  rw [eq,show (1:RingP ℚ) = monomial 0 1 by rw [← C_apply,map_one]]
  simp only [R31Faces66.cadd,MvPolynomial.coeff_sub,X,monomial_mul_monomial,
    MvPolynomial.coeff_monomial,one_mul,xxx,← Control.multi,x,y,z]
  rfl

theorem distinct : xxx ≠ 0 ∧ xxx ≠ x ∧ xxx ≠ xx ∧ xxx ≠ y ∧ xxx ≠ z ∧ xxx ≠ t := by
  repeat' apply And.intro
  all_goals
    intro h
    have bad := congrArg (fun u : Power => u 0) h
    norm_num [xxx,x,xx,y,z,t,Finsupp.single_apply] at bad

theorem singular : Singular (base + X 3) := by
  let g := base + X 3
  let S : Finset Power := {0,x,xx,xxx}
  let w : ℕ → ℤ := fun i => if i = 0 then 0 else 1
  obtain ⟨hx,hh,hxy,hy,hz,ht,hyx,hyh,hzx,hzh,htx,hth⟩ := Control.separated
  obtain ⟨a,b,c,d,e,f⟩ := distinct
  have cf (i : Power) : g.coeff i = base.coeff i + (if t = i then 1 else 0) := by
    simp [g,t,X,MvPolynomial.coeff_monomial]
    rfl
  have c0 : g.coeff 0 = -1 := by rw [cf,coeff];norm_num [hx,hh,hy,hz,ht,a]
  have c1 : g.coeff x = 3 := by rw [cf,coeff]; norm_num [hxy.symm,hx.symm,hyx,hzx,htx,b]
  have c2 : g.coeff xx = -3 := by rw [cf,coeff]; norm_num [hxy,hh.symm,hyh,hzh,hth,c]
  have c3 : g.coeff xxx = 1 := by
    rw [cf,coeff];norm_num [a.symm,b.symm,c.symm,d.symm,e.symm,f.symm]
  have sw (i) (hi : i ∈ S) : wt w i = 0 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
    have eq : xxx = Finsupp.single 0 3 := by rw [xxx,xx,x,← Finsupp.single_add]
    rcases hi with rfl|rfl|rfl|rfl <;> simp [wt,w,eq,x,xx]
  refine ⟨w,0,S,⟨0,by simp [S]⟩,?_,?_,sw,ℚ,inferInstance,RingHom.id ℚ,fun _ => 1,
    fun _ => one_ne_zero,?_⟩
  · intro i hi
    apply mem_support_iff.mpr
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> norm_num [show base + X 3 = g from rfl,c0,c1,c2,c3]
  · intro i hi
    by_cases h : i ∈ S
    · exact ⟨(sw i h).ge,fun _ => h⟩
    have rest : i = y ∨ i = z ∨ i = t := by
      by_contra! hf
      simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at h
      have n : g.coeff i ≠ 0 := mem_support_iff.mp hi
      apply n
      rw [cf,coeff]
      simp [Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2.1,Ne.symm h.2.2.2,
        hf.1.symm,hf.2.1.symm,hf.2.2.symm]
    rcases rest with rfl|rfl|rfl <;> simp [wt,w,y,z,t]
  let u := fun i : Power => (RingHom.id ℚ) (g.coeff i) * i.prod (fun _ n => (1:ℚ) ^ n)
  have sum (v : Power → ℚ) : ∑ i ∈ S, v i = v 0 + (v x + (v xx + v xxx)) := by
    simp [S,hx.symm,hh.symm,hxy,a.symm,b.symm,c.symm]
  have val (i : Power) : u i = g.coeff i := by simp [u]
  change Dep S u
  constructor
  · rw [sum,val,val,val,val,c0,c1,c2,c3];norm_num
  intro i
  rw [sum,val,val,val,val,c0,c1,c2,c3,xxx,← Control.multi,Finsupp.add_apply,Finsupp.add_apply,
    Finsupp.zero_apply,Nat.cast_zero,Nat.cast_add,Nat.cast_add,Finsupp.add_apply,Nat.cast_add]
  ring

theorem prime : Prime base := by
  let b : RingP ℚ := (X 0 - 1)^3 + X 2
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
  have eq : base = e (X 1) := by
    change base = f (X 1)
    simp [f,b,base,add_right_comm]
  rw [eq]
  exact (MulEquiv.prime_iff e).mpr X_prime

theorem noLines : ¬ ∃ L : List (RingP ℚ), base = L.prod ∧ ∀ p ∈ L, p.totalDegree ≤ 1 := by
  obtain ⟨_,h1,h2,_,_,_,_,hy,_,hz,_,_⟩ := Control.separated
  have c : base.coeff xx = -3 := by rw [coeff];norm_num [h1.symm,h2,hy,hz,distinct.2.2.1]
  have big : 2 ≤ base.totalDegree := by
    have e := MvPolynomial.le_totalDegree (mem_support_iff.mpr (show base.coeff xx ≠ 0 by rw [c];decide))
    simpa [xx] using e
  rintro ⟨L,hL,h⟩
  obtain ⟨p,hp,a,eq⟩ := prime.dvd_prod_iff.mp (show base ∣ L.prod by rw [← hL])
  have ha : a ≠ 0 := by
    intro he
    have e : p = 0 := by rw [eq,he,mul_zero]
    apply prime.ne_zero
    rw [hL]
    exact List.prod_eq_zero (e ▸ hp)
  have small := h p hp
  rw [eq,totalDegree_mul_of_isDomain prime.ne_zero ha] at small
  omega

section Charts
variable {A F : Type} [CommRing A] [Field F] {c : FieldCode}

def eq3 (a : Fin 5 → A) :=
  (a 0*a 1*a 2*a 3*a 4)*((a 1-a 0)^3 + a 0^2*(a 2+a 3+a 4))

theorem support3 [Algebra ℚ A] (hc : Isolates c ((algebraMap ℚ ℂ) 0))
    (v : Pivot) (D : ℕ → A) (P : Ideal A) [hp : P.IsPrime] :
    R31Histories70.support (0:ℚ) (cubeQ c) v D P ↔ eq3 (fun i => D i.val) ∈ P := by
  let q := cubeQ c
  have h : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := hc
  let π : RingP ℚ →+* A := eval₂Hom (algebraMap ℚ A) (fun i => D (i % (dimQ q+1)))
  let u := fun i => (X (slot q (v.1,i)) : RingP ℚ)
  have hom : readP (0:ℚ) (graphHom q v) = (u 1-u 0)^3 + u 0^2*(u 2+u 3+u 4) := by
    change readP (0:ℚ) ((cubeWord ++ atom 3).map fun a =>
      ((List.replicate (3 - a.1.length) 0 ++ a.1.map (fun i => i+1)).map
        (fun j => slot q (v.1,j)),a.2)) = _
    norm_num [cubeWord,atom,R31Atlas59.readP,word_eval,Coeff.eval,u]
    rw [map_ofNat]
    ring
  have val (i : ℕ) (hi : i < 5) : π (X (slot q (v.1,i))) = D i := by
    have hd : dimQ q = 4 := rfl
    simp [π,hd,slot,Nat.mod_eq_of_lt hi]
  have law : R31Histories70.support (0:ℚ) q v D P ↔ π (readP (0:ℚ) (boundary q v)) ∈ P :=
    (true_support h v (P.comap π) inferInstance).symm
  rw [law,boundary,read_mul h,map_mul,rowProduct h,hom,show dimQ q = 4 from rfl]
  change (List.map (fun j => π (X (slot q (v.1,j)))) (List.range 5)).prod *
    π ((u 1-u 0)^3 + u 0^2*(u 2+u 3+u 4)) ∈ P ↔ _
  rw [show List.range 5 = [0,1,2,3,4] by decide]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    u,map_add,map_mul,map_pow,map_sub,val 0 (by decide),val 1 (by decide),val 2 (by decide),
    val 3 (by decide),val 4 (by decide),eq3,mul_assoc]
  rfl

def B : Four ℚ := 1 + X 1
def J : Four ℚ := 1 + X 0 * X 1 ^ 3 + X 2 + X 3
def branches := insert J (insert B (axes4 ℚ (4,0,1,1)))

theorem frames (k : Type) [Field k] (ρ : Four ℚ →+* k) : Adapted ℚ 4 ρ branches := by
  apply pairFrame ρ (4,0,1,1) (0,1,0,0) (1,0,1,1)
  all_goals simp [logD,entryV,B,J,Derivation.leibniz_pow] <;> ring

theorem marks (P : Ideal (Four ℚ)) [hp : P.IsPrime] :
    eq3 ((cells 4).N ℚ) ∈ P ↔ ∃ p ∈ branches, p ∈ P := by
  have eq : eq3 ((cells 4).N ℚ) =
      R31Resolve71.mon X (4,0,1,1) * B * J := by
    have tab : (cells 4).col = ![(1,0,0,0),(1,1,0,0),(0,0,0,0),(0,0,1,0),(0,0,0,1)] := by
      decide +kernel
    norm_num [eq3,R31Resolve71.Cell.N,tab,R31Resolve71.mon,B,J]
    ring
  rw [eq,hp.mul_mem_iff_mem_or_mem,hp.mul_mem_iff_mem_or_mem,
    axesMem P (a := (4,0,1,1)) (by decide)]
  simp only [branches,Set.mem_insert_iff,or_and_right,exists_or,exists_eq_left]
  rw [or_comm]
  exact or_congr Iff.rfl or_comm

/-- D chart. Both the vertex and the mixed row use the original column 2. -/
theorem vertex (hc : Isolates c ((algebraMap ℚ ℂ) 0))
    (τ : Laurent (0:ℚ) (cubeQ c) →+* F) (inj : Function.Injective τ)
    (i : Fin 59) (sel : atRow i = 4) :
    ChartTest τ 59 (R31Resolve71.tuple (0:ℚ) (cubeQ c)) (i,2) := by
  let q := cubeQ c
  have h : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := hc
  let : Algebra ℚ F := (τ.comp (scalar (0:ℚ) q)).toAlgebra
  let v : Pivot := (i.val,(2:Fin 5).val)
  let e := pairMap τ 59 (R31Resolve71.tuple (0:ℚ) q) v
  let D := fun l => e.rangeRestrict (colVar ℚ 59 (dimQ q+1) l)
  obtain ⟨f,hf,_,_,_,unit,_,cols⟩ := atlas h rfl τ inj (fun _ => rfl) i 2
  rw [sel] at unit cols
  let u : e.range := f ((cells 4).N ℚ 2)
  change Crosses ℚ 4 (R31Histories70.support (0:ℚ) q v D)
  apply openCrosses hf branches _ _ frames
  intro P hp
  have eq : f (eq3 ((cells 4).N ℚ)) = eq3 (fun j => D j.val) * u ^ 8 := by
    have factor (a b : Fin 5 → e.range) (h : ∀ l, b l * u = a l) : eq3 a = eq3 b * u ^ 8 := by
      simp only [eq3,← h]
      ring
    have eq' : f (eq3 ((cells 4).N ℚ)) = eq3 (fun j => f ((cells 4).N ℚ j)) := by
      simp only [eq3,map_mul,map_pow,map_sub,map_add]
    exact eq'.trans (factor _ _ cols)
  rw [support3 hc,← show f (eq3 ((cells 4).N ℚ)) ∈ P ↔ ∃ p ∈ branches, f p ∈ P from
    marks (P.comap f.toRingHom),eq]
  constructor
  · exact P.mul_mem_right _
  intro mem
  obtain ⟨a,ha⟩ := (unit.pow 8).exists_right_inv
  change u^8 * a = 1 at ha
  simpa only [mul_assoc,ha,mul_one] using P.mul_mem_right a mem

def RatioTest (τ : Laurent (0:ℚ) (cubeQ c) →+* F) : Prop :=
  let q := cubeQ c
  letI := (τ.comp (scalar (0:ℚ) q)).toAlgebra
  let H := R31Resolve71.tuple (0:ℚ) q
  let e := pairMap τ 59 H (13,2)
  let R := fun i => e.rangeRestrict (rowVar ℚ 59 (dimQ q+1) i)
  H 13 ^ 2 = H 15 * H 8 ∧ τ (H 13) ≠ 0 ∧ R 15 * R 8 = 1 ∧ IsUnit (R 15) ∧
    ChartTest τ 59 H (13,2) ∧ ChartTest τ 59 H (15,2)

theorem ratios (hc : Isolates c ((algebraMap ℚ ℂ) 0))
    (τ : Laurent (0:ℚ) (cubeQ c) →+* F) (inj : Function.Injective τ) : RatioTest τ := by
  let q := cubeQ c
  have h : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := hc
  let : Algebra ℚ F := (τ.comp (scalar (0:ℚ) q)).toAlgebra
  let H := R31Resolve71.tuple (0:ℚ) q
  let e := pairMap τ 59 H (13,2)
  let R := fun i => e.rangeRestrict (rowVar ℚ 59 (dimQ q+1) i)
  have eq : H 13 ^ 2 = H 15 * H 8 := by
    have hv (j : Fin 59) : H j = R31Resolve71.mon (orig (0:ℚ) q) (R31Resolve71.row j) := by
      simp [H,R31Resolve71.tuple]
    change H (13:Fin 59).val ^ 2 = H (15:Fin 59).val * H (8:Fin 59).val
    rw [hv,hv,hv,show R31Resolve71.row 13 = (0,2,0,1) by decide,show R31Resolve71.row 15 = (0,3,0,0) by decide,
      show R31Resolve71.row 8 = (0,1,0,2) by decide]
    norm_num [R31Resolve71.mon]
    ring
  have nz : τ (H 13) ≠ 0 := by
    change τ (R31Resolve71.tuple (0:ℚ) q (13:Fin 59).val) ≠ 0
    rw [tupleVal]
    exact ratNZ (nonzeroX (translated h rfl τ inj (fun _ => rfl))) _
  have prod : R 15 * R 8 = 1 := by
    apply Subtype.ext
    change e (rowVar ℚ 59 (dimQ (cubeQ c)+1) 15) * e (rowVar ℚ 59 (dimQ (cubeQ c)+1) 8) = 1
    have val (j) (hj : j < 59) : e (rowVar ℚ 59 (dimQ (cubeQ c)+1) j) = τ (H j) / τ (H 13) := by
      simp [e,pairMap,rowVar,hj]
    rw [val _ (by decide),val _ (by decide),div_mul_div_comm,← map_mul,← eq,map_pow,
      ← pow_two,div_self (pow_ne_zero _ nz)]
  exact ⟨eq,nz,prod,IsUnit.of_mul_eq_one _ prod,vertex hc τ inj 13 (by decide +kernel),
    vertex hc τ inj 15 (by decide +kernel)⟩
end Charts

def Legal : Prop :=
  ∃ c : FieldCode, let q := cubeQ c
    Isolates (fieldQ q) 0 ∧ IsDomain (Laurent (0:ℚ) q) ∧ dimQ q = 4 ∧
    Actual (0:ℚ) q ∧ readP (0:ℚ) (graphP q) = base + X 3 ∧
    Singular (readP (0:ℚ) (graphP q)) ∧ ¬ Arrangement (0:ℚ) q ∧ ¬ R31Resolve71.Shape (0:ℚ) q ∧
    Cover 59 (R31Resolve71.tuple (0:ℚ) q) ∧
    ∀ (F : Type) [Field F] (τ : Laurent (0:ℚ) q →+* F), Function.Injective τ → RatioTest τ

theorem legal : Legal := by
  obtain ⟨c,hc⟩ := isolate (show IsAlgebraic ℤ (0:ℂ) from
    (isIntegral_zero : IsIntegral ℤ (0:ℂ)).isAlgebraic)
  let q := cubeQ c
  have iso : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := by rw [map_zero]; exact hc
  have g : R31Query57.Good 2 cubeWord := by simp [R31Query57.Good,cubeWord]
  have a : Actual (0:ℚ) q :=
    ⟨by change 3 ≤ 4; decide,by change 1 ≤ 3; decide,R31Resolve60.true_degree _ _,
      by rw [graphP,shiftP,read_append,read_atom],R31Atlas59.transverse _ _ g,g⟩
  have eq : readP (0:ℚ) (graphP q) = base + X 3 := by
    change readP _ (cubeWord ++ atom 3) = _
    rw [read_append,decode,read_atom]
  refine ⟨c,hc,domain iso,rfl,a,eq,eq.symm ▸ singular,?_,?_,covered iso rfl,
    fun _ _ τ inj => ratios iso τ inj⟩
  · rintro ⟨L,hL,h⟩
    exact noLines ⟨L,decode.symm.trans hL,fun p hp => (h p hp).1⟩
  intro s
  have bad := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:ℚ))) (eq.symm.trans s.2)
  norm_num [base] at bad

def Near : Prop :=
  ∃ c : FieldCode, let q := Checks.cornerQ c
    Isolates (fieldQ q) 0 ∧ Actual (0:ℚ) q ∧ Singular (readP (0:ℚ) (graphP q)) ∧
    ¬ Arrangement (0:ℚ) q ∧ R31Resolve71.Shape (0:ℚ) q ∧ Resolved (0:ℚ) q ∧
    ¬ (¬ R31Resolve71.Shape (0:ℚ) q)

theorem near : Near := by
  obtain ⟨c,hc⟩ := isolate (show IsAlgebraic ℤ (0:ℂ) from
    (isIntegral_zero : IsIntegral ℤ (0:ℂ)).isAlgebraic)
  let q := Checks.cornerQ c
  have iso : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := by rw [map_zero]; exact hc
  have g : R31Query57.Good 2 sampleWord := by simp [R31Query57.Good,sampleWord]
  have a : Actual (0:ℚ) q :=
    ⟨by change 3 ≤ 4; decide,by change 1 ≤ 2; decide,R31Resolve60.true_degree _ _,
      by rw [graphP,shiftP,read_append,read_atom],R31Atlas59.transverse _ _ g,g⟩
  have s := sampleShape (0:ℚ) c
  refine ⟨c,hc,a,?_,?_,s,R31Resolve71.resolve iso s,fun m => m s⟩
  · rw [s.2];exact Control.face
  rintro ⟨L,hL,h⟩
  exact Control.noLines ⟨L,Control.word.symm.trans hL,fun p hp => (h p hp).1⟩

def PhaseEdge : Prop :=
  let d := R31Faces66.fixed
  live d = true ∧ 0 < period56 d ∧
    (∀ f, Required f (seedState d 0) ∧ Away (seedState d 0)) ∧
    (let k := period56 d
     k ≤ period56 d ∧ ¬ k < period56 d ∧ k % period56 d = 0 ∧ k % period56 d ≠ k)

theorem phase : PhaseEdge := by
  let d := R31Faces66.fixed
  have pos := period_pos d
  have test := R31Faces66.observeFixed
  exact ⟨test.1,pos,fun f => ⟨(test.2 f 0 pos).1,(test.2 f 0 pos).2.1⟩,
    le_rfl,lt_irrefl _,Nat.mod_self _,by rw [Nat.mod_self];exact pos.ne⟩

/-- The ratio is nonzero and even becomes a unit after shrinking. Its
inverse is missing on the full chart, so nonvanishing in F is insufficient. -/
def Edge {c : FieldCode} {F : Type} [Field F] (τ : Laurent (0:ℚ) (cubeQ c) →+* F) : Prop :=
  let q := cubeQ c
  letI := (τ.comp (scalar (0:ℚ) q)).toAlgebra
  let H := R31Resolve71.tuple (0:ℚ) q
  let e := pairMap τ 59 H (44,0)
  let a := e.rangeRestrict (rowVar ℚ 59 (dimQ q+1) 25)
  Cover 59 H ∧ τ (H 44) ≠ 0 ∧ a ≠ 0 ∧ ¬ IsUnit a ∧ (a : F)⁻¹ ∈ Rng τ (25,0)

theorem edge {c : FieldCode} (hc : Isolates c ((algebraMap ℚ ℂ) 0))
    {F : Type} [Field F] (τ : Laurent (0:ℚ) (cubeQ c) →+* F)
    (inj : Function.Injective τ) : Edge τ := by
  let q := cubeQ c
  have h : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := hc
  let : Algebra ℚ F := (τ.comp (scalar (0:ℚ) q)).toAlgebra
  let H := R31Resolve71.tuple (0:ℚ) q
  let e := pairMap τ 59 H (44,0)
  let a := e.rangeRestrict (rowVar ℚ 59 (dimQ q+1) 25)
  have ne (j : Fin 59) : τ (H j) ≠ 0 := by
    unfold H
    rw [tupleVal]
    exact ratNZ (nonzeroX (translated h rfl τ inj (fun _ => rfl))) _
  have eq : (a : F) = τ (H 25) / τ (H 44) := by
    change e (rowVar ℚ 59 (dimQ q+1) 25) = _
    simp [e,rowVar,pairMap]
  have nz : (a : F) ≠ 0 := by rw [eq]; exact div_ne_zero (ne 25) (ne 44)
  obtain ⟨_,yes,no,_⟩ := R31Resolve71.different h rfl τ inj (fun _ => rfl)
  refine ⟨covered h rfl,ne 44,fun b => nz (congrArg (fun u : e.range => (u : F)) b),?_,by change (a:F)⁻¹ ∈ _;rw [eq];exact yes⟩
  intro unit
  obtain ⟨p,hp⟩ := unit.exists_right_inv
  have val : (a : F) * (p : F) = 1 := congrArg (fun u : e.range => (u : F)) hp
  have inv : (a : F)⁻¹ = (p : F) := inv_eq_of_mul_eq_one_right val
  apply no
  rw [← show (a : F) = τ (R31Resolve71.tuple (0:ℚ) q 25) /
    τ (R31Resolve71.tuple (0:ℚ) q 44) from eq,inv]
  exact p.property

def Boundary : Prop :=
  ∃ c : FieldCode, Isolates c 0 ∧ ∃ _ : IsDomain (Laurent (0:ℚ) (cubeQ c)),
    Edge (algebraMap (Laurent (0:ℚ) (cubeQ c)) (FractionRing (Laurent (0:ℚ) (cubeQ c))))

theorem boundary : Boundary := by
  obtain ⟨c,hc⟩ := isolate (show IsAlgebraic ℤ (0:ℂ) from
    (isIntegral_zero : IsIntegral ℤ (0:ℂ)).isAlgebraic)
  have h : Isolates (fieldQ (cubeQ c)) ((algebraMap ℚ ℂ) 0) := by rw [map_zero];exact hc
  let := domain h
  exact ⟨c,hc,inferInstance,edge (c := c) h _ (IsFractionRing.injective _ _)⟩

theorem controls : Legal ∧ Near ∧ PhaseEdge ∧ Boundary := ⟨legal,near,phase,boundary⟩
end R31Roots72.Freeze
end

/- Additional exclusion control. A real seed and a syntactically legal graph have
different constraints. We establish the extra constraint on the actual code. -/
noncomputable section
namespace R31Roots72.Seed
open OAI.NumberTheory.EffectiveVojta
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Power)
open R31Successors57 hiding Request
open MvPolynomial IntermediateField
open scoped ComplexConjugate

variable {s r : ℕ} {d : Datum} {z : ℂ} {β : Fin s → ℂ} {Q : Fin s → Polynomial ℂ}

def slice (n : ℕ) : RingP ℂ →+* RingP ℂ :=
  eval₂Hom C fun j => if j = 0 then C (n:ℂ) else X j

/-- A single nonzero reflection vector serves every pair of specializations.
The exponents are exactly those of the translated, grouped polynomial. -/
def Paired (p : RingP ℂ) : Prop :=
  ∃ D : Power, D ≠ 0 ∧ ∀ (n m : ℕ) (a : Power), a ∈ (slice n p - slice m p).support →
    ∃ b ∈ (slice n p - slice m p).support, a + b = D

theorem conjugate (h : Presented d β Q) :
    ∃ e : Fin s ≃ Fin s, ∀ i ∈ dominantIndices β, e i ∈ dominantIndices β ∧
      β i * β (e i) = (‖β i‖ : ℂ)^2 ∧
      ∀ n : ℕ, (Q (e i)).eval (n:ℂ) = conj ((Q i).eval (n:ℂ)) := by
  obtain ⟨k,H,a,u,l,_,_,_,form,_⟩ := h
  let σ : ℂ →+* ℂ := starRingEnd ℂ
  have hs : Function.Injective σ := σ.injective
  have hd (n : ℕ) (p : Polynomial ℂ) :
      (p.map σ).eval (n:ℂ) = σ (p.eval (n:ℂ)) := by
    simpa only [map_natCast] using p.eval_map_apply σ (n:ℂ)
  have hc : IsClassForm u (skolemPeriod k) l (fun i => σ (β i)) (fun i => (Q i).map σ) := by
    refine ⟨hs.comp form.1, fun i => (map_ne_zero_iff σ hs).mpr (form.2.1 i), ?_, ?_⟩
    · exact fun i => (Polynomial.map_ne_zero_iff hs).mpr (form.2.2.1 i)
    intro n
    have hh := congrArg σ (form.2.2.2 n)
    simp only [expPolySum, map_intCast, map_sum, map_mul, map_pow] at hh
    simpa only [expPolySum, hd] using hh
  obtain ⟨e,he⟩ := unique_form hc form
  refine ⟨e,fun i hi => ⟨?_,?_,?_⟩⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [← (he i).1,show ‖σ (β i)‖ = ‖β i‖ from Complex.norm_conj _]
    exact (Finset.mem_filter.mp hi).2
  · rw [← (he i).1]
    change β i * conj (β i) = _
    simp [Complex.mul_conj']
  intro n
  rw [← (he i).2,hd]

theorem freePowers (g : Fin r → ℚ⟮z⟯ˣ) (hf : FreeWords g) {T : ℕ} (ht : 0 < T)
    (u v : Fin r → ℤ) (eq : imageWord z g u ^ T = imageWord z g v ^ T) : u = v := by
  have eq' : word g u ^ T = word g v ^ T := by
    apply Units.ext
    apply (R31Relations57.place z).injective
    simpa only [Units.val_pow_eq_pow_val,map_pow,imageWord] using eq
  have zero : (fun j => (u j - v j) * (T:ℤ)) = (0 : Fin r → ℤ) := by
    apply hf
    simp only [word,zpow_mul,zpow_natCast,zpow_sub,Finset.prod_pow,Finset.prod_mul_distrib,
      Finset.prod_inv_distrib,mul_pow,inv_pow]
    change word g u ^ T * (word g v ^ T)⁻¹ = 1
    rw [eq',mul_inv_cancel]
  funext j
  have hj : (u j - v j) * (T:ℤ) = 0 := congrFun zero j
  exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right (by omega))

theorem mirror (b : Fin s) (hb : b ∈ dominantIndices β)
    (e : Fin s ≃ Fin s) (he : ∀ i ∈ dominantIndices β, e i ∈ dominantIndices β ∧
      β i * β (e i) = (‖β i‖ : ℂ)^2 ∧
      ∀ n : ℕ, (Q (e i)).eval (n:ℂ) = conj ((Q i).eval (n:ℂ)))
    (g : Fin r → ℚ⟮z⟯ˣ) (hf : FreeWords g) (w : Fin s → Fin r → ℤ)
    (ht : ∀ i, (phases β b i / imageWord z g (w i)) ^ period56 d = 1)
    (i : Fin s) (hi : i ∈ dominantIndices β) :
    w i + w (e i) = w b + w (e b) := by
  have hpow (j) : phases β b j ^ period56 d = imageWord z g (w j) ^ period56 d := by
    have t := ht j
    rw [div_pow] at t
    have nz : imageWord z g (w j) ≠ 0 :=
      (map_ne_zero (R31Relations57.place z)).mpr (word g (w j)).ne_zero
    exact (div_eq_one_iff_eq (pow_ne_zero _ nz)).mp t
  have add (u v : Fin r → ℤ) :
      imageWord z g (u+v) = imageWord z g u * imageWord z g v := by
    have nz (j) : R31Relations57.place z (g j : ℚ⟮z⟯) ≠ 0 :=
      (map_ne_zero (R31Relations57.place z)).mpr (g j).ne_zero
    simp only [imageWord,map_word,Pi.add_apply,zpow_add₀ (nz _),Finset.prod_mul_distrib]
  apply freePowers g hf (period_pos d)
  rw [add,add,mul_pow,mul_pow,← hpow,← hpow,← hpow,← hpow,← mul_pow,← mul_pow]
  have norm : ‖β i‖ = ‖β b‖ :=
    (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hb).2.symm
  rw [phases,phases,phases,phases,ite_eq_left hi,ite_eq_left (he i hi).1,ite_eq_left hb,
    ite_eq_left (he b hb).1,div_mul_div_comm,div_mul_div_comm,(he i hi).2.1,
    (he b hb).2.1,norm]

theorem noZero (t : Grid) (i r : ℕ) : 0 ∉ letters t r i := by
  intro a
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp a
  rw [times_eq,List.mem_replicate] at h
  exact Nat.succ_ne_zero j h.2.symm

theorem project (n : ℕ) (q : Polynomial ℂ) (t : Grid) (i r : ℕ) :
    slice n (Polynomial.eval₂RingHom C (X 0) q * R31Atlas59.mon (letters t r i)) =
    monomial (expo (letters t r i)) (q.eval (n:ℂ)) := by
  have first : slice n (Polynomial.eval₂RingHom C (X 0) q) = C (q.eval (n:ℂ)) := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.eval_add,map_add]
    | monomial i a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [slice]
  have rest : slice n (R31Atlas59.mon (letters t r i)) = R31Atlas59.mon (letters t r i) := by
    rw [R31Atlas59.mon,map_list_prod,List.map_map]
    congr 1
    apply List.map_congr_left
    intro j hj
    have ne : j ≠ 0 := fun hz => noZero t i r (hz ▸ hj)
    simp [slice,ne]
  rw [map_mul,first,rest,word_eval]
  rfl

theorem supportLaw (S : Finset (Fin s)) (E : Fin s → Power) (a : Fin s → ℂ)
    (inj : Set.InjOn E ↑S) (p : RingP ℂ) (eq : p = ∑ i ∈ S, monomial (E i) (a i))
    (v : Power) : v ∈ p.support ↔ ∃ i ∈ S, E i = v ∧ a i ≠ 0 := by
  classical
  rw [mem_support_iff,eq,MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  constructor
  · intro h
    by_contra! no
    apply h
    apply Finset.sum_eq_zero
    intro i hi
    split
    · exact no i hi ‹_›
    rfl
  rintro ⟨i,hi,rfl,nz⟩
  rw [Finset.sum_eq_single_of_mem i hi (fun j hj ne =>
    ite_eq_right (show E j ≠ E i from fun h => ne (inj hj hi h))),ite_eq_left rfl]
  exact nz

theorem born (hl : live d = true) (k : ℕ)
    (manyRows : alone (seedState d k).1.2.1 = false)
    {K : Type} [Field K] [NumberField K] {α : K} {σ : K →+* ℂ}
    (input : InputData σ α (ask (seedState d k))) :
    Paired (MvPolynomial.map σ (readP α (ask (seedState d k)).2.2.2.1.1)) := by
  let q := ask (seedState d k)
  let S := Encode.dom (obtainTicket d).1
  let n := (obtainTicket d).1.length
  let u := findBasis d
  let raw := (chart d k).2
  let grd := R31Successors57.translate S raw u.1
  let w := matrix u.2.2 n u.1
  obtain ⟨z,β,Q,hr⟩ := extracted hl
  obtain ⟨b,hb,hp⟩ := live_pivot hl hr
  let g := lifted (phaseUnit hr b hb) u
  let τ := fun i => phases β b i / imageWord z g (w i)
  let p := fun i => Polynomial.C (τ i ^ k) * Q i
  obtain ⟨hf,ha,_,ht,hi,rows,_⟩ := chart_spec hl hr b hb hp k
  let D := dominantIndices β
  obtain ⟨e,he⟩ := conjugate hr.1
  have mem (i) (h : i ∈ D) : i.val ∈ S :=
    List.mem_toFinset.mp (by rw [show S.toFinset = _ from R31Roots57.selected_indices hr]
                             exact Finset.mem_image_of_mem _ h)
  have hS : S.toFinset.Nonempty := ⟨_,List.mem_toFinset.mpr (mem b hb)⟩
  let E := fun i : Fin n => expo (letters grd u.1 i.val)
  have at0 (i : Fin n) : E i 0 = 0 := by
    unfold E
    rw [expo_apply,List.count_eq_zero]
    exact noZero _ _ _
  have axis (i) (h : i ∈ D) (j : Fin u.1) :
      (E i (j.val+1) : ℤ) = w i j - bottom S raw j.val := by
    obtain ⟨a,ha',hw,_,_⟩ := rows i
    have old : atAxis raw i.val j.val = w i j := by
      rw [atAxis,show line raw i.val = a from line_get ha',hw]
      simp [R31Finite57.coord,w,n,u]
    have sh : atAxis grd i.val j.val = shifted S raw i.val j.val := by
      unfold grd
      rw [atAxis,R31Successors57.translate,line_spec (mem i h)]
      simp [R31Finite57.coord]
    have nonneg := (lowest S raw j.val hS).1 _ (mem i h)
    unfold E
    rw [expo_apply,count_letters,ite_eq_left j.isLt,sh,Int.natCast_natAbs,
      abs_of_nonneg nonneg,shifted,old,sub_eq_add_neg]
  have inj : Set.InjOn E ↑D := by
    intro i h j hj eq
    have z' : w i = w j := by
      funext l
      have a := axis i h l
      rw [eq,axis j hj] at a
      exact (sub_left_inj.mp a).symm
    exact hi h hj (congrArg (imageWord z g) z')
  let U := E b + E (e b)
  have opp (i) (h : i ∈ D) : E i + E (e i) = U := by
    have same := mirror (d := d) b hb e he g hf w ht i h
    ext j
    cases j with
    | zero => simp [U,at0]
    | succ j =>
      by_cases hj : j < u.1
      · let l : Fin u.1 := ⟨j,hj⟩
        have m : w i l + w (e i) l = w b l + w (e b) l := congrFun same l
        have x := axis i h l
        have y := axis (e i) (he i h).1 l
        have a := axis b hb l
        have r := axis (e b) (he b hb).1 l
        change E i (l.val+1) + E (e i) (l.val+1) = E b (l.val+1) + E (e b) (l.val+1)
        omega
      simp [U,E,expo_apply,count_letters,hj]
  have un : U ≠ 0 := by
    intro zero
    have all0 (i) (h : i ∈ D) : E i = 0 := by
      ext j
      have a : E i j + E (e i) j = 0 := DFunLike.congr_fun ((opp i h).trans zero) j
      exact Nat.eq_zero_of_add_eq_zero_right a
    have many' := R31Walk57.many hS manyRows
    rw [show S.toFinset = _ from R31Roots57.selected_indices hr,Finset.card_image_of_injective _
      Fin.val_injective] at many'
    obtain ⟨i,h,j,hj,ne⟩ := Finset.one_lt_card.mp many'
    exact ne (inj h hj ((all0 i h).trans (all0 j hj).symm))
  have val (i) (h : i ∈ D) :
      readP z (termsAt (fieldQ q) grd u.1 i.val) =
        Polynomial.eval₂RingHom C (X 0) (p i) * R31Atlas59.mon (letters grd u.1 i.val) := by
    obtain ⟨a,ha',_,len,words⟩ := rows i
    have l : (line grd i.val).2 = a.2 :=
      (line_translate S raw u.1 _ (mem i h)).trans (congrArg Prod.snd (line_get ha'))
    apply actual_row hr.2.2.1
    · rw [l,len]
      apply Polynomial.natDegree_mul_le.trans_lt
      rw [Polynomial.natDegree_C,zero_add]
      exact (Finset.single_le_sum (f := fun i => (Q i).natDegree+1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (sampled hr.1).2.2.2.2.1
    rw [l,len]
    exact words
  have exactCode : q.2.2.2.1.1 = encodeGrid (fieldQ q) S grd u.1 := by
    change encodeGrid (fieldQ q) S (R31Successors57.translate S raw (chart d k).1.length)
      (chart d k).1.length = _
    rw [ha.1]
  have zz : σ α = z := (input.isolated.2.2 z hr.2.2.1.2.1).symm
  change Paired (MvPolynomial.map σ (readP α q.2.2.2.1.1))
  rw [cast_read,zz,exactCode,read_grid,show S.toFinset = _ from R31Roots57.selected_indices hr,
    Finset.sum_image Fin.val_injective.injOn]
  refine ⟨U,un,?_⟩
  intro a m v
  let diff := fun i => (p i).eval (a:ℂ) - (p i).eval (m:ℂ)
  let V := ∑ i ∈ D, readP z (termsAt (fieldQ q) grd u.1 i.val)
  have formula : slice a V - slice m V = ∑ i ∈ D, monomial (E i) (diff i) := by
    unfold V
    rw [map_sum,map_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i h
    rw [val i h,project,project]
    exact (map_sub (monomial (E i)) _ _).symm
  intro hit
  obtain ⟨i,h,rfl,nz⟩ := (supportLaw D E diff inj _ formula v).mp hit
  refine ⟨E (e i),(supportLaw D E diff inj _ formula _).mpr ⟨e i,(he i h).1,rfl,?_⟩,opp i h⟩
  have t0 : τ (e i) ≠ 0 := by
    intro eq
    have hh : τ (e i) ^ period56 d = 1 := ht _
    rw [eq,zero_pow (period_pos d).ne'] at hh
    exact zero_ne_one hh
  have ne : (Q i).eval (a:ℂ) ≠ (Q i).eval (m:ℂ) := by
    intro eq
    apply nz
    simp [diff,p,eq]
  simp only [diff,p,Polynomial.eval_mul,Polynomial.eval_C,(he i h).2.2,← mul_sub,← map_sub]
  exact mul_ne_zero (pow_ne_zero _ t0)
    ((map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr ne))

theorem noConstant {p : RingP ℂ} (h : Paired p) (n m : ℕ) {c : ℂ}
    (nz : c ≠ 0) (eq : slice n p - slice m p = C c) : False := by
  obtain ⟨D,ne,f⟩ := h
  have hit : (0:Power) ∈ (slice n p - slice m p).support := by
    rw [eq,mem_support_iff];simpa using nz
  obtain ⟨a,ha,e⟩ := f n m 0 hit
  rw [zero_add] at e
  rw [e,eq,mem_support_iff] at ha
  exact ha (by simp [MvPolynomial.coeff_C,Ne.symm ne])

theorem noPower {a b : ℂ} (ha : a ≠ 0) {r : ℕ} (hr : 0 < r)
    (q : RingP ℂ) (fixed : ∀ n, slice n q = q) :
    ¬ Paired (C a * (X 0 - C b)^r + q) := by
  intro pair
  let p : Polynomial ℂ := (Polynomial.X - Polynomial.C b)^r - Polynomial.C ((-b)^r)
  have nz : p ≠ 0 := by
    intro he
    have h0 := congrArg (Polynomial.eval b) he
    have h1 := congrArg (Polynomial.eval (b+1)) he
    simp [p,zero_pow hr.ne'] at h0
    simp [p,h0] at h1
  have someN : ∃ n : ℕ, Polynomial.aeval (n : ℂ) p ≠ 0 := by
    by_contra! hh
    exact Set.infinite_univ (α := ℕ) (((p.rootSet_finite ℂ).preimage
      Nat.cast_injective.injOn).subset fun i _ => (Polynomial.mem_rootSet_of_ne nz).mpr (hh i))
  obtain ⟨n,hn⟩ := someN
  have ne : ((n:ℂ)-b)^r - (-b)^r ≠ 0 := by simpa [p] using hn
  apply noConstant pair n 0 (mul_ne_zero ha ne)
  rw [map_add,map_add,fixed,fixed,add_sub_add_right_eq_sub]
  simp [slice,mul_sub]

theorem excluded {f : Solver} (hl : live d = true) (k : ℕ)
    (req : Required f (seedState d k)) : ¬ R31Resolve71.Matches req := by
  let o := observed req
  let := o.fld
  let := o.nf
  have pair := born hl k req.2.1 o.input
  intro shape
  let q := ask (seedState d k)
  have hd : dimQ q = 4 := shape.1
  have eq : readP o.α (graphP q) = (X 0 - 1)^2 + X 1 + X 2 + X 3 := shape.2
  rw [graphP,shiftP,read_append,read_atom,hd] at eq
  have u : readP o.α q.2.2.2.1.1 = (X 0 - 1)^2 + X 1 + X 2 := add_right_cancel eq
  apply noConstant pair 0 1 (c := 1) one_ne_zero
  change slice 0 (MvPolynomial.map o.σ (readP o.α q.2.2.2.1.1)) -
    slice 1 (MvPolynomial.map o.σ (readP o.α q.2.2.2.1.1)) = C 1
  rw [u]
  norm_num [slice]

end R31Roots72.Seed
end
