import R31Roots72

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Roots72.Apply
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
open R31Roots57 R31Disc57 R31Join65 R31Image68 R31Model69 R31Histories70 R31Resolve71
open R31Newton67 (Lat mono down)
open scoped Classical
variable {K : Type} [Field K] {d r n : ℕ} {p : Fin d} {q : Request} {α : K} {σ : K →+* ℂ}
  {G : Fin r → Lat d} {B : Fin n → Lat d} {w : Fin n} {f : Solver} {s : State}

def translateVar (p : Fin d) (b : K) (i : ℕ) : Small K d :=
  if h : i < d then if (⟨i,h⟩ : Fin d) = p then X ⟨i,h⟩ + C b else X ⟨i,h⟩ else 0

theorem recover (p : Fin d) (b : K) {P : Poly} (hp : Fits d P) :
    aeval (dx p b) (aeval (translateVar p b) (readP α P)) = readP α P := by
  have coord (i) (hi : i < d) : aeval (dx p b) (translateVar p b i) = X i := by
    rw [translateVar,dite_eq_left hi]
    by_cases h : (⟨i,hi⟩ : Fin d) = p <;> simp [dx,h]
    exact congrArg Fin.val h.symm
  rw [(readP α P).as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [aeval_monomial,algebraMap_eq,map_mul,aeval_C,algebraMap_eq,monomial_eq]
  congr 1
  rw [Finsupp.prod,map_prod,Finsupp.prod]
  exact Finset.prod_congr rfl fun i hi => by
    rw [map_pow,coord i (Finset.mem_range.mp (R31Newton67.graph_bound hp he hi))]

def Expansion (g : RingP K) (p : Fin d) (b : K) (G : Fin r → Lat d) (a : Fin r → K)
    (m : ℕ) : Prop :=
  Function.Injective G ∧ (∀ i, a i ≠ 0) ∧ (∀ i, 0 ≤ G i) ∧
  (∀ i, ∑ j, G i j ≤ (m:ℤ)) ∧ g = form p b G a

/-- Expand the decoded graph *after* translating. Equal exponents have
already been collected over the actual field and zero coefficients removed. -/
theorem expand [NumberField K] (hi : InputData σ α q) (p : Fin (dimQ q)) (b : K) :
    ∃ (r : ℕ) (_ : Fin r) (G : Fin r → Lat (dimQ q)) (a : Fin r → K) (m : ℕ),
      Expansion (readP α (graphP q)) p b G a m := by
  let g := readP α (graphP q)
  let H := aeval (translateVar p b) g
  have back : aeval (dx p b) H = g := recover p b hi.boundedGraph
  have nz : H ≠ 0 := by
    intro zero
    rw [zero,map_zero] at back
    exact R31Newton67.graph_nonzero hi back.symm
  obtain ⟨e,he⟩ := MvPolynomial.support_nonempty.mpr nz
  let r := Fintype.card ↥H.support
  let I := (Fintype.equivFin ↥H.support).symm
  let G : Fin r → Lat (dimQ q) := fun i j => (I i).val j
  let a := fun i : Fin r => H.coeff (I i).val
  let m := ∑ i : Fin r, ∑ j, (I i).val j
  refine ⟨r,I.symm ⟨e,he⟩,G,a,m,?_,fun i => mem_support_iff.mp (I i).property,
    fun i j => Int.natCast_nonneg _,?_,?_⟩
  · intro i j eq
    apply I.injective
    apply Subtype.ext
    ext k
    exact Int.ofNat_inj.mp (congrFun eq k)
  · intro i
    have lt : ∑ j, (I i).val j ≤ m :=
      Finset.single_le_sum (f := fun i => ∑ j, (I i).val j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simpa only [G,Nat.cast_sum] using Int.ofNat_le.mpr lt
  change g = _
  rw [← back,H.as_sum,map_sum,form]
  symm
  apply Finset.sum_bij (fun i _ => (I i).val)
  · exact fun i _ => (I i).property
  · exact fun _ _ _ _ h => I.injective (Subtype.ext h)
  · intro e he
    exact ⟨I.symm ⟨e,he⟩,Finset.mem_univ _,by simp⟩
  intro i _
  rw [aeval_monomial,algebraMap_eq,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
  simp [G,a,down,mono]

def Admissible (p : Fin d) (G : Fin r → Lat d) (B : Fin n → Lat d) : Prop :=
  (∀ i, 0 ≤ B i) ∧ (∃ i, B i p = 0) ∧ ∀ w, Nonempty (View p G B w)

def Failure (V : View p G B w) (a : Fin r → K) (b : K) : Prop :=
  ∃ (k : Type) (_ : Field k) (ρ : Small K d →+* k),
    V.terms a ρ V.lead ≠ 0 ∧ (∑ i, V.terms a ρ i) = 0 ∧
    ∀ l : Fin d, (l = p → ρ (V.bin b) ≠ 0) →
      ∑ i, (G i l : k) * V.terms a ρ i = 0

theorem failure_iff (V : View p G B w) (a : Fin r → K) (ha : ∀ i, a i ≠ 0) (b : K) :
    Failure V a b ↔ ¬ V.Test a b := by
  constructor
  · rintro ⟨k,fld,ρ,_,zero,all⟩ test
    obtain ⟨l,h,nz⟩ := test k ρ zero
    exact nz (all l h)
  intro no
  by_contra h
  apply no
  intro k fld ρ hz
  by_contra! fail
  exact h ⟨k,fld,ρ,V.leadTerm a ha ρ,hz,fail⟩

/-- It suffices to find one good set of coordinates per row. All columns
use it simultaneously, even if some other choices of coordinates fail. -/
theorem byRow (hc : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q))
    {p : Fin (dimQ q)} {G : Fin r → Lat (dimQ q)} {B : Fin n → Lat (dimQ q)}
    {a : Fin r → K} {b : K} {m : ℕ} (hb : b ≠ 0)
    (exp : Expansion (readP α (graphP q)) p b G a m) (ok : Admissible p G B)
    (good : ∀ w, ∃ V : View p G B w, V.Test a b) : Resolved α q := by
  obtain ⟨_,_,hg,bd,eq⟩ := exp
  refine ⟨n,rows B (Shifted α q p b),coverRows hc rfl ok.2.1 b,?_⟩
  intro dom v hw hj _
  let F := FractionRing (Laurent α q)
  let t := algebraMap (Laurent α q) F
  let : Algebra K F := (t.comp (scalar α q)).toAlgebra
  have inj : Function.Injective t := IsFractionRing.injective _ _
  have nx := moved (shiftIndependent hc rfl t inj (fun _ => rfl) p b)
  let w : Fin n := ⟨v.1,hw⟩
  let j : Fin (dimQ q+1) := ⟨v.2,hj⟩
  obtain ⟨V,hV⟩ := good w
  let e := pairMap t n (rows B (Shifted α q p b)) v
  let D := fun i => e.rangeRestrict (colVar K n (dimQ q+1) i)
  obtain ⟨f,hf,fe,unit,law⟩ := R31Roots72.atlas hc rfl ok.1 V b t inj (fun _ => rfl) j
  change Crosses K (dimQ q) (support α q v D)
  exact openCrosses hf (V.branches m a b) (support α q v D)
    (transfer hc rfl fit v j V D t (fun _ => rfl) a b hg eq (V.commonPos hg bd) nx
      e.range.val (fun _ _ h => Subtype.ext h) f fe unit law)
    (V.frames m a b hb hV)

def Obstruction (req : Required f s) : Prop :=
  let o := observed req
  letI := o.fld
  let q := ask s
  ∀ (p : Fin (dimQ q)) (b : o.K), b ≠ 0 →
    ∃ (r : ℕ) (_ : Fin r) (G : Fin r → Lat (dimQ q)) (a : Fin r → o.K) (m : ℕ),
      Expansion (readP o.α (graphP q)) p b G a m ∧
      (∃ (n : ℕ) (B : Fin n → Lat (dimQ q)), Admissible p G B) ∧
      ∀ (n : ℕ) (B : Fin n → Lat (dimQ q)), Admissible p G B →
        ∃ w, ∀ V : View p G B w, Failure V a b

/-- This is a necessary obstruction. A failed moment test does not prove
that a different birational construction, or even this chart, must fail. -/
theorem necessary (req : Required f s) (no : ¬ AtResolution req) : Obstruction req := by
  let o := observed req
  let := o.fld
  let := o.nf
  intro p b hb
  obtain ⟨r,i,G,a,m,exp⟩ := expand o.input p b
  obtain ⟨n,B,hB,hit,views⟩ := organize p G i
  refine ⟨r,i,G,a,m,exp,⟨n,B,hB,hit,views⟩,?_⟩
  intro n B ok
  by_contra! h
  apply no
  apply byRow o.input.isolated o.input.boundedGraph hb exp ok
  intro w
  obtain ⟨V,miss⟩ := h w
  exact ⟨V,Classical.byContradiction (fun e => miss ((failure_iff V a exp.2.1 b).mpr e))⟩

def Remaining (req : Required f s) : Prop :=
  ¬ Matches req → Reflected req → ¬ PowerCase req → ¬ RectCase req → ¬ Display req →
    Obstruction req → AtResolution req

theorem roots (left : OnRoots @Remaining) : OnRoots @Elsewhere := by
  apply R31Roots72.reduce
  intro f hr hp d k live phase away stuck req bad sq high ns ne sym pow rect disp
  by_contra no
  exact no (left f hr hp d k live phase away stuck req bad sq high ns ne sym pow rect disp
    (necessary req no))

theorem iffOriginal : OnRoots @Remaining ↔ Freeze.Target := by
  refine ⟨roots,?_⟩
  intro h f hr hp d k live phase away stuck req bad sq high ns ne _ _ _ _ _
  exact h f hr hp d k live phase away stuck req bad sq high ns ne

theorem histories (left : OnRoots @Remaining) (children : OnChildren @Elsewhere) :
    OnRoots @AtResolution ∧ OnChildren @AtResolution :=
  R31Resolve71.reduction (roots left) children

theorem joint (left : OnRoots @Remaining) (children : OnChildren @Elsewhere) :
    OnRoots @AtModification ∧ OnChildren @AtModification :=
  R31Resolve71.Apply.joint (roots left) children

def Final : Prop :=
  OnRoots @Remaining → OnChildren @Elsewhere → R31Seven70.Guarded @R31Incidence71.Supply →
  R31Bridge71.Frames → solveSpec → Freeze.Result

theorem strongest (left : OnRoots @Remaining) (children : OnChildren @Elsewhere)
    (g : R31Seven70.Guarded @R31Incidence71.Supply) (b : R31Bridge71.Frames)
    (spec : solveSpec) : Freeze.Result :=
  Freeze.consume (roots left) children g b spec

theorem original (left : OnRoots @Remaining) (children : OnChildren @Elsewhere)
    (g : R31Seven70.Guarded @R31Seven70.Incidence) (b : R31Refine70.Bridge)
    (spec : solveSpec) : Freeze.Result :=
  R31Resolve71.Apply.strongest (roots left) children g b spec

#check (strongest : Final)
#check (Freeze.consume : Freeze.Consumer)
#check (R31Resolve71.Apply.strongest : R31Resolve71.Apply.Final)
#check (roots : R31Image68.Freeze.RootsLiteral @Remaining → R31Image68.Freeze.RootsLiteral @Elsewhere)
#check (R31Walk57.positive_iff : solveSpec ↔ ∃ f : Solver, Partrec f ∧ Positive f)
end R31Roots72.Apply
end
