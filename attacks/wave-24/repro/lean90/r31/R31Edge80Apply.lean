import R31Edge80

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Edge80
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 hiding axis
open R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Faces66 (Bad)
open R31Repair67 (Sq)
open R31Centres67 (Split)
open R31Image68 R31Histories70 R31Children72 MvPolynomial
open R31Resolve71 (Matches Elsewhere)
open R31Newton67 (Lat axis mono down)
open R31Roots72 (View Transverse monZ form)
open R31Roots72.Apply (Expansion Failure)
open R31Installed76 (Call Derivative Restriction Remains Outstanding Visible Blocked
  Simultaneous Separates)
open scoped Classical

variable {K k : Type} [Field K] [Field k] {r d n : ℕ} {p : Fin d}
  {G : Fin r → Lat d} {B : Fin n → Lat d} {w : Fin n} {a : Fin r → K} {b : K}
  {c : Fin r → ℤ} {δ : ℕ} {S : Finset (Fin r)}

open R31Roots72.Apply (Admissible)
open R31Roots72 (Shifted system)
open R31Installed76 (FaceData)
open R31Successors57 (ratiosAt faceGrid)
variable {q : Request} {α : K} {σ : K →+* ℂ} {f : Solver} {s : State}

/-- The witness tuple precedes the choice of generic field and both
pivots. Every row is nonzero, including outside the chosen chart. -/
theorem uniform [CharZero K] (iso : Isolates (fieldQ q) (σ α))
    (fit : Fits (dimQ q) (graphP q)) (hd : dimQ q = d) (i : Fin r)
    {m : ℕ} (hb : b ≠ 0) (exp : Expansion (readP α (graphP q)) p b G a m)
    (h : Screen p G a b) :
    ∃ n H, Uniform α q n H ∧ ∀ i < n, H i ≠ 0 := by
  obtain ⟨_,ha,hg,bd,eq⟩ := exp
  obtain ⟨n,B,_,_,cov,all⟩ := system iso hd fit p b hb G a i hg m bd eq (screened ha h)
  have := domain iso
  let t := algebraMap (Laurent α q) (FractionRing (Laurent α q))
  have good := all _ t (IsFractionRing.injective _ _)
  refine ⟨n,_,⟨cov,?_⟩,?_⟩
  · intro F fld u inj v hi hj _
    exact (all F u inj).2 v hi hj
  intro j hj hx
  exact good.1 ⟨j,hj⟩ ((congrArg t hx).trans (map_zero t))

theorem advanceTuple (hr : Partrec f) (hp : Positive f) (req : Required f s)
    (tuple : Simultaneous req) :
    Simultaneous req ∧ AtResolution req ∧
      ∃ j', j' ∈ execute f (serve service) discriminant s := by
  refine ⟨tuple,?_⟩
  suffices h : AtResolution req from ⟨h,succeeds hr hp req h⟩
  obtain ⟨n,H,uni,_⟩ := tuple
  refine ⟨n,H,uni.1,?_⟩
  intro dom
  exact uni.2 _ _ (IsFractionRing.injective _ _)

theorem advances : Freeze.UseClaim := by
  intro f s hr hp req o r i p u G a m hu exp hit
  let := o.fld
  let := o.nf
  exact advanceTuple hr hp req
    (uniform o.input.isolated o.input.boundedGraph rfl i hu exp hit)

/-- Higher-nullity constraints in a residue field. These are polynomial
identities for the actual terms. No circuit substitution is implicit. -/
def Restrictions (V : View p G B w) (a : Fin r → K) (b : K)
    (ρ : Small K d →+* k) : Prop :=
  let z := V.terms a ρ
  let φ : K →+* k := ρ.comp C
  (ρ (V.bin b) = 0 ∨ ∑ i, (G i p : k) * z i = 0) ∧
  (∀ c δ, Rel p G c δ → (δ = 0 ∨ ρ (V.bin b) = 0) →
    weight c z * φ (weight (-c) a) = (-φ b)^δ * weight (-c) z * φ (weight c a)) ∧
  (∀ c δ, Rel p G c δ → (∃ u : k, u ≠ 0 ∧ ∀ i, z i = u * (c i : k)) →
    Balance a b c δ)

def Detailed (V : View p G B w) (a : Fin r → K) (b : K) : Prop :=
  ∃ (k : Type) (_ : Field k) (ρ : Small K d →+* k),
    let z := V.terms a ρ
    FailsAt V a b ρ ∧
    liveSet z = faceSet V (Finset.univ.filter fun l => ρ (X l) = 0) ∧
    Alternative p G a b z ∧ Restrictions V a b ρ ∧
    ∀ S, liveSet z ⊆ S → ¬ Safe p G a b S

theorem detail [CharZero K] (V : View p G B w) (ha : ∀ i, a i ≠ 0)
    (miss : Failure V a b) : Detailed V a b := by
  obtain ⟨k,fld,ρ,bad⟩ := miss
  have h : FailsAt V a b ρ := bad
  refine ⟨k,fld,ρ,h,exactSupport V ha ρ,dichotomy V h,?_,fun _ inc => unsafeAt V h inc⟩
  refine ⟨or_iff_not_imp_left.mpr (fun hn => h.2.2 p (fun _ => hn)),?_,?_⟩
  · intro c δ rel cond
    exact evaluated V a b ρ rel (fun hd => cond.resolve_left hd)
  rintro c δ rel ⟨u,hu,eq⟩
  exact represented V rel h hu eq

/-- A finite test per view. The leading term survives any zero pattern. -/
def Pass (V : View p G B w) (a : Fin r → K) (b : K) : Prop :=
  ∀ Z, Safe p G a b (faceSet V Z)

theorem passTest [CharZero K] (V : View p G B w) (ha : ∀ i, a i ≠ 0)
    (h : Pass V a b) : V.Test a b := by
  by_contra miss
  obtain ⟨k,fld,ρ,_,eq,_,_,reject⟩ := detail V ha
    ((R31Roots72.Apply.failure_iff V a ha b).mpr miss)
  exact reject _ eq.subset (h _)

section Rows
open R31Roots72 (moved shiftIndependent coverRows value transfer)
open R31Resolve71 (openCrosses)
open R31Model69 (scalar column)
open R31Newton67 (chi_nz)

/-- A row may use its own view but must keep it for every column and
every field embedding. The same B works throughout. -/
theorem rowUniform [CharZero K] (iso : Isolates (fieldQ q) (σ α))
    (fit : Fits (dimQ q) (graphP q)) {p : Fin (dimQ q)} {G : Fin r → Lat (dimQ q)}
    {B : Fin n → Lat (dimQ q)} {m : ℕ} (hb : b ≠ 0)
    (exp : Expansion (readP α (graphP q)) p b G a m) (ok : Admissible p G B)
    (good : ∀ w, ∃ V : View p G B w, Pass V a b) :
    Uniform α q n (R31Roots72.rows B (Shifted α q p b)) ∧
    ∀ i < n, R31Roots72.rows B (Shifted α q p b) i ≠ 0 := by
  obtain ⟨_,ha,hg,bd,eq⟩ := exp
  refine ⟨⟨coverRows iso rfl ok.2.1 b,?_⟩,?_⟩
  · intro F fld t inj v hw hj _
    let : Algebra K F := (t.comp (scalar α q)).toAlgebra
    have nx := moved (shiftIndependent iso rfl t inj (fun _ => rfl) p b)
    let w : Fin n := ⟨v.1,hw⟩
    let j : Fin (dimQ q+1) := ⟨v.2,hj⟩
    obtain ⟨V,hV⟩ := good w
    let e := pairMap t n (R31Roots72.rows B (Shifted α q p b)) v
    let D := fun i => e.rangeRestrict (colVar K n (dimQ q+1) i)
    obtain ⟨f,hf,fe,unit,law⟩ := R31Roots72.atlas iso rfl ok.1 V b t inj (fun _ => rfl) j
    change Crosses K (dimQ q) (support α q v D)
    exact openCrosses hf (V.branches m a b) (support α q v D)
      (transfer iso rfl fit v j V D t (fun _ => rfl) a b hg eq (V.commonPos hg bd) nx
        e.range.val (fun _ _ h => Subtype.ext h) f fe unit law)
      (V.frames m a b hb (passTest V ha hV))
  intro i hi h
  have := domain iso
  let F := FractionRing (Laurent α q)
  let t := algebraMap (Laurent α q) F
  let : Algebra K F := (t.comp (scalar α q)).toAlgebra
  have inj : Function.Injective t := IsFractionRing.injective _ _
  have nx := moved (shiftIndependent iso rfl t inj (fun _ => rfl) p b)
  have non : t (R31Roots72.rows B (Shifted α q p b) (⟨i,hi⟩ : Fin n).val) ≠ 0 := by
    rw [value ok.1]
    exact chi_nz nx _
  exact non ((congrArg t h).trans (map_zero t))
end Rows

namespace Double

/-- A four-coordinate graph with two independent projected collisions.
In translated coordinates it is x² + 1 + 2x²y + y + z + t. -/
def ex : Fin 6 → Lat 4 :=
  ![![2,0,0,0],![0,0,0,0],![2,1,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]
def coeffs (K : Type) [Field K] : Fin 6 → K := ![1,1,2,1,1,1]
def first : Fin 6 → ℤ := ![1,-1,0,0,0,0]
def second : Fin 6 → ℤ := ![0,0,1,-1,0,0]
def cross : Fin 6 → ℤ := ![1,-1,-1,1,0,0]

theorem relations : Rel 0 ex first 2 ∧ Rel 0 ex second 2 ∧ Rel 0 ex cross 0 := by
  have aux (v : Fin 6 → ℤ) (d : ℕ) (mass : ∑ i, v i = 0)
      (e : ∀ l, ∑ i, v i * ex i l = (d:ℤ) * axis (0:Fin 4) l) :
      Rel 0 ex v d := by
    refine ⟨mass,?_⟩
    funext l
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e l
  refine ⟨aux _ _ ?_ ?_,aux _ _ ?_ ?_,aux _ _ ?_ ?_⟩
  all_goals first | (intro l; fin_cases l) | skip
  all_goals norm_num [Fin.sum_univ_succ,first,second,cross,ex,axis,Pi.single_apply]

theorem high : Higher 0 ex Finset.univ := by
  refine ⟨rational first,rational second,⟨by simp,relKernel relations.1⟩,
    ⟨by simp,relKernel relations.2.1⟩,linearIndependent_fin2.mpr ⟨?_,?_⟩⟩
  · intro h
    have e : rational second 2 = 0 := congrFun h 2
    norm_num [rational,second] at e
  intro u h
  have e : u * rational second 0 = rational first 0 := congrFun h 0
  norm_num [rational,first,second] at e

theorem beyond : ¬ Separates 0 ex ∧ ¬ ∃ c δ, Line 0 ex Finset.univ c δ := by
  constructor
  · intro h
    obtain ⟨a,m,w,hm,h0,h⟩ := h 0
    have x := h 0
    have y := h 1
    norm_num [Fin.sum_univ_four,ex,h0] at x y
    omega
  rintro ⟨c,δ,l⟩
  obtain ⟨v,w,hv,hw,ind⟩ := high
  obtain ⟨nw,sep⟩ := linearIndependent_fin2.mp ind
  change w ≠ 0 at nw
  change ∀ t : ℚ, t • w ≠ v at sep
  have nz : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact nw (funext h)
  have nv : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact sep 0 (by rw [zero_smul]; exact (funext h).symm)
  obtain ⟨u,_,hu⟩ := proportional l hv nv
  obtain ⟨t,ht,eq⟩ := proportional l hw nz
  apply sep (u / t)
  funext i
  rw [Pi.smul_apply,smul_eq_mul,hu,eq,← mul_assoc,div_mul_cancel₀ _ ht]

theorem expansion [CharZero K] : Expansion (form 0 1 ex (coeffs K)) 0 1 ex (coeffs K) 3 := by
  refine ⟨?_,?_,?_,?_,rfl⟩
  · intro i j h
    have a := congrFun h 0
    have b := congrFun h 1
    have c := congrFun h 2
    have d := congrFun h 3
    fin_cases i <;> fin_cases j <;> norm_num [ex] at *
  · intro i
    fin_cases i <;> norm_num [coeffs]
  · intro i l
    fin_cases i <;> fin_cases l <;> norm_num [ex]
  intro i
  fin_cases i <;> norm_num [ex,Fin.sum_univ_four]

/-- At the binomial use each two-term relation on the actual evaluations.
Away from it the full shift moment and a zero-shift four-term relation
eliminate the two simultaneous amplitudes. -/
theorem test [CharZero K] : Transverse 0 ex (coeffs K) 1 := by
  intro n B w V
  by_contra no
  obtain ⟨k,fld,ρ,bad⟩ := (R31Roots72.Apply.failure_iff V _ (expansion (K := K)).2.1 1).mpr no
  let : CharZero k := charOfMap (ρ.comp C)
  let z := V.terms (coeffs K) ρ
  have fail : FailsAt V (coeffs K) 1 ρ := bad
  have sum : ∑ i, z i = 0 := fail.2.1
  have y := fail.2.2 1 (by simp)
  have u := fail.2.2 2 (by simp)
  have v := fail.2.2 3 (by simp)
  change ∑ i, (ex i 1 : k) * z i = 0 at y
  change ∑ i, (ex i 2 : k) * z i = 0 at u
  change ∑ i, (ex i 3 : k) * z i = 0 at v
  norm_num [Fin.sum_univ_succ,ex] at sum y u v
  have f : z 1 = -z 0 := by linear_combination sum - y - u - v
  have g : z 3 = -z 2 := by linear_combination y
  have pair : z 0 = 0 ∧ z 2 = 0 := by
    by_cases edge : ρ (V.bin (1:K)) = 0
    · have e := evaluated V (coeffs K) 1 ρ relations.1 (fun _ => edge)
      have h := evaluated V (coeffs K) 1 ρ relations.2.1 (fun _ => edge)
      norm_num [weight,first,second,coeffs,Fin.prod_univ_succ] at e h
      change z 0 = z 1 at e
      rw [map_ofNat,map_ofNat] at h
      change z 2 = z 3 * 2 at h
      rw [f] at e
      rw [g] at h
      constructor
      · linear_combination e / 2
      linear_combination h / 3
    have s := fail.2.2 0 (fun _ => edge)
    change ∑ i, (ex i 0 : k) * z i = 0 at s
    norm_num [Fin.sum_univ_succ,ex] at s
    have h := evaluated V (coeffs K) 1 ρ relations.2.2 (fun hn => (hn rfl).elim)
    norm_num [weight,cross,coeffs,Fin.prod_univ_succ] at h
    rw [map_ofNat,map_ofNat] at h
    change z 0 * z 3 * 2 = z 1 * z 2 at h
    rw [f,g] at h
    have zero : z 0 * z 2 = 0 := by linear_combination -h
    rcases mul_eq_zero.mp zero with e|e
    · exact ⟨e,by linear_combination s / 2 - e⟩
    exact ⟨by linear_combination s / 2 - e,e⟩
  have non : z V.lead ≠ 0 := fail.1
  apply non
  generalize V.lead = i
  fin_cases i <;> simp [f,g,pair.1,pair.2,u,v]

theorem tuple [CharZero K] (iso : Isolates (fieldQ q) (σ α))
    (fit : Fits (dimQ q) (graphP q)) (hd : dimQ q = 4)
    (eq : readP α (graphP q) = form 0 1 ex (coeffs K)) :
    ∃ n H, Uniform α q n H ∧ ∀ i < n, H i ≠ 0 := by
  have h := expansion (K := K)
  obtain ⟨n,B,_,_,cov,all⟩ := system iso hd fit 0 1 one_ne_zero ex (coeffs K) 0
    h.2.2.1 3 h.2.2.2.1 eq test
  have := domain iso
  let t := algebraMap (Laurent α q) (FractionRing (Laurent α q))
  have good := all _ t (IsFractionRing.injective _ _)
  refine ⟨n,_,⟨cov,?_⟩,?_⟩
  · intro F fld u inj v hi hj _
    exact (all F u inj).2 v hi hj
  intro j hj hx
  exact good.1 ⟨j,hj⟩ ((congrArg t hx).trans (map_zero t))
end Double

/-- Parent data and failure data are evaluated at the same graph. -/
def CutLaw (α : K) (a b : State) (cut : Poly) : Prop :=
  let g := readP α (graphP (ask b))
  (Euler a b → eulerForm α a = R31Installed76.common K a * g ∧
    R31Installed76.common K a ≠ 0) ∧
  (FaceData a b cut → ∃ (k : ℕ) (l : Fac), l ∈ R31Installed76.choices a cut k ∧
    ∃ z ∈ rebase (a.2.1,ratiosAt a.2.1 a.2.2.2.2.1 l),
      active b = l.2.1 ∧ rankOf b = (decodeW z).1 ∧
      rows b = faceGrid a.2.1 (cleared (rankOf a) cut) l (decodeW z) ∧
      g = faceForm α a cut l (decodeW z))

theorem readCut (α : K) {a b : State} {cut : Poly} (tr : Track a b cut) :
    CutLaw α a b cut := by
  refine ⟨fun e => ⟨R31Installed76.firstLaw α e tr.1,R31Installed76.common_ne K a⟩,?_⟩
  rintro ⟨k,l,sel,_,_,act,_,z,hz,len,grid⟩
  exact ⟨k,l,sel,z,hz,act,len,grid,R31Installed76.secondLaw α tr.1 l _ act len grid⟩

def Hard (req : Required f s) (parent : State) (cut : Poly) : Prop :=
  let o := observed req
  letI := o.fld
  let q := ask s
  CutLaw o.α parent s cut ∧
  ∀ (p : Fin (dimQ q)) (u : o.K), u ≠ 0 →
    (∃ (r : ℕ) (_ : Fin r) (G : Fin r → Lat (dimQ q)) (a : Fin r → o.K) (m : ℕ),
      Expansion (readP o.α (graphP q)) p u G a m) ∧
    ∀ (r : ℕ) (_ : Fin r) (G : Fin r → Lat (dimQ q)) (a : Fin r → o.K) (m : ℕ),
      Expansion (readP o.α (graphP q)) p u G a m →
      ¬ Screen p G a u ∧
      (∃ (n : ℕ) (B : Fin n → Lat (dimQ q)), Admissible p G B) ∧
      ∀ (n : ℕ) (B : Fin n → Lat (dimQ q)), Admissible p G B →
        ∃ w, ∀ V : View p G B w, Detailed V a u

/-- For every expansion, there is a single failing row per admissible B.
Each competing view in that row retains its own actual residue and map. -/
theorem necessary (hr : Partrec f) (hp : Positive f) (req : Required f s)
    (stuck : ¬ ∃ j', j' ∈ execute f (serve service) discriminant s)
    {parent : State} {cut : Poly} (tr : Track parent s cut) : Hard req parent cut := by
  let o := observed req
  let := o.fld
  let := o.nf
  refine ⟨readCut o.α tr,?_⟩
  intro p u hu
  refine ⟨R31Roots72.Apply.expand o.input p u,?_⟩
  intro r i G a m exp
  obtain ⟨n,B,hB,hit,views⟩ := R31Roots72.organize p G i
  refine ⟨fun scr => stuck (advances hr hp req i p u G a m hu exp scr).2.2,
    ⟨n,B,hB,hit,views⟩,?_⟩
  intro n B ok
  by_contra! pass
  apply stuck
  apply succeeds hr hp req
  apply R31Roots72.Apply.byRow o.input.isolated o.input.boundedGraph hu exp ok
  intro w
  obtain ⟨V,clean⟩ := pass w
  exact ⟨V,Classical.byContradiction fun no =>
    clean (detail V exp.2.1 ((R31Roots72.Apply.failure_iff V a exp.2.1 u).mpr no))⟩

/-- The only extra premise in each remaining contradiction is derived
from this very stuck child and this very call, including its output cut. -/
def Pending (branch : State → State → Poly → Prop) : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve service) discriminant t →
  ∀ j ∈ runOnce f (serve service) discriminant (install (payload t)),
  ∀ i ∈ (Ready.run (planOf j)).2, ∀ b ∈ openState (install (payload (false,i))),
    Away b → (¬ ∃ j', j' ∈ execute f (serve service) discriminant b) →
    ∀ req : Required f b, Bad req → ¬ Sq req → 4 ≤ dimQ (ask b) → ¬ Split req →
      ¬ Matches req → Installed f t j b → 1 < (active b).toFinset.card →
      ¬ Predicts req t j →
      ∀ a q h ret Δ, Call f t j b a q h ret Δ → branch a b ret.1.2 →
        ¬ Visible req a ret.1.2 → Blocked req → ¬ R31Roots72.Display req →
        ¬ R31Roots72.RectCase req → R31Roots72.Apply.Obstruction req →
        Hard req a ret.1.2 → False

theorem reduceBranch (D : State → State → Poly → Prop) : Remains D ↔ Pending D := by
  constructor
  · intro h f hr hp t path j job i mem b op aw st req bad sq hi ns nm inst card np
      a q serv ret Δ call br vis blk disp rect obs _
    exact h f hr hp t path j job i mem b op aw st req bad sq hi ns nm inst card np
      a q serv ret Δ call br vis blk disp rect obs
  intro h f hr hp t path j job i mem b op aw st req bad sq hi ns nm inst card np
    a q serv ret Δ call br vis blk disp rect obs
  have tr : Track a b ret.1.2 := call.2.2.2.2.2.2.2.2
  exact h f hr hp t path j job i mem b op aw st req bad sq hi ns nm inst card np
    a q serv ret Δ call br vis blk disp rect obs (necessary hr hp req st tr)

theorem atEuler : Remains Derivative ↔ Pending Derivative := reduceBranch _
theorem atFace : Remains Restriction ↔ Pending Restriction := reduceBranch _

def Left : Prop := Pending Derivative ∧ Pending Restriction

theorem both : Outstanding ↔ Left := and_congr atEuler atFace

theorem residual : R31Children72.Residual ↔ Left := R31Installed76.exactSplit.trans both

theorem children : Left ↔ OnChildren @Elsewhere :=
  both.symm.trans R31Installed76.Apply.childIff

theorem original : R31Children72.Apply.Final := R31Children72.Apply.strongest

theorem applyBoth (h : Left) : R31Children72.Residual ∧ OnChildren @Elsewhere :=
  Freeze.joint (atEuler.mpr h.1) (atFace.mpr h.2)

theorem conditional (roots : OnRoots @Elsewhere) (left : Left)
    (supply : R31Seven70.Guarded @R31Incidence71.Supply)
    (frames : R31Bridge71.Frames) (spec : solveSpec) :
    R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
      R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  original roots (applyBoth left).1 supply frames spec

#check (relation : Freeze.RelationClaim)
#check (comparison : Freeze.Comparison)
#check (advances : Freeze.UseClaim)
#check (original : R31Children72.Apply.Final)
#check (residual.mpr : Left → R31Children72.Residual)
#check (both.mpr : Left → Freeze.Target)
#check (children.mp : Left → R31Image68.Freeze.ChildrenLiteral @Elsewhere)
#print Pending
#print Hard
#print Alternative
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 4000000
#check relation
#print relation
#print axioms relation
#check represented
#print represented
#print axioms represented
#check primitiveRelation
#print primitiveRelation
#print axioms primitiveRelation
#check dichotomy
#print dichotomy
#print axioms dichotomy
#check lineAt
#print lineAt
#print axioms lineAt
#check screened
#print screened
#print axioms screened
#check comparison
#print comparison
#print axioms comparison
#check uniform
#print uniform
#print axioms uniform
#check advances
#print advances
#print axioms advances
#check rowUniform
#print rowUniform
#print axioms rowUniform
#check necessary
#print necessary
#print axioms necessary
#check reduceBranch
#print reduceBranch
#print axioms reduceBranch
#check both
#print both
#print axioms both
#check residual
#print residual
#print axioms residual
#check children
#print children
#print axioms children
#check original
#print original
#print axioms original
#check applyBoth
#print applyBoth
#print axioms applyBoth
#check conditional
#print conditional
#print axioms conditional

end R31Edge80
end
