import R31Apart76
import R31Children72Apply
import R31Supply72Apply
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Apart76.Apply
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Arrangement68 R31Tail69
open R31Refine70 (repeatP familyQ framesIff)
open R31Image68 (OnRoots OnChildren)
open R31Resolve71 (Elsewhere)
open scoped Classical
open R31Frames72.Apply (SquareCase Witness)
open R31Faces66 (Singular Power wt Dep)
open R31Refine70 (GenericFrames linP)

theorem target (h : Residual) : Freeze.Target := Freeze.locked.mpr (reduction.mp h)

theorem supply (h : Residual) : R31Tail69.Supply :=
  R31Frames72.Apply.reduced.mpr (reduction.mp h)

theorem exactResidual : R31Tail69.Supply ↔ Residual :=
  R31Frames72.Apply.reduced.trans reduction.symm

theorem strongest (h : Residual) (r : OnRoots @Elsewhere) (c : OnChildren @Elsewhere)
    (g : R31Seven70.Guarded @R31Incidence71.Supply) (s : solveSpec) :
    R31Tail69.Supply ∧ R31Seven70.Bounded ∧ R31Rows69.Need ∧
    R31Plane68.SurfaceInput ∧ R31Plane68.Outside ∧
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  Freeze.consume (target h) r c g s

theorem viaBoundary (h : Boundary) (r : OnRoots @Elsewhere) (c : OnChildren @Elsewhere)
    (g : R31Seven70.Guarded @R31Incidence71.Supply) (s : solveSpec) :
    R31Tail69.Supply ∧ R31Resolve71.Freeze.Result :=
  R31Frames72.Apply.viaApart (reduction.mp (sufficient h)) r c g s

theorem combined (h : Residual) (r : OnRoots @R31Roots72.Apply.Remaining)
    (c : R31Children72.Residual) (g : R31Seven70.Guarded @R31Supply72.Apply.Pivots)
    (s : solveSpec) : R31Tail69.Supply ∧ R31Resolve71.Freeze.Result :=
  strongest h (R31Roots72.Apply.roots r) (R31Children72.split.mp c)
    (R31Supply72.Apply.characterization.mp g) s

theorem atPositive (h : Residual) (r : OnRoots @Elsewhere) (c : OnChildren @Elsewhere)
    (g : R31Seven70.Guarded @R31Incidence71.Supply)
    (f : Solver) (hr : Partrec f) (hp : R31Walk57.Positive f) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  (strongest h r c g (R31Walk57.positive_iff.mpr ⟨f,hr,hp⟩)).2.2.2.2.2

/-- A geometric test over a genuine observed field. No claim that the
modified request is the output of ask. -/
theorem observedPowers (n : ℕ) :
    let r := observed (live_request (fun _ => Part.none) 1)
    letI := r.fld
    let q := familyQ (movingQ 1) (n+1)
    let L := repeatP r.K (n+1)
    dimQ q = 4 ∧ R31Centres67.Actual r.α q ∧ Singular (readP r.α (graphP q)) ∧
    ¬ SquareCase r.α q ∧ SingleShift r.α q ∧ Witness r.α q ∧
    ∃ (F : Type) (_ : Field F) (t : RingP r.K →+* F), RingHom.ker t = ideal r.α [torusEq q] ∧
      ∀ S, Schedule 3 L S → S ≠ [] ∧
        ∃ C : Rows r.K q, PowerRow q C ∧ Live r.α q (prior q L S) C L ∧
          GenericFrames r.α q (tensorRows q (prior q L S) C) L.prod t ∧
          EndFrames r.α q (tensorRows q (prior q L S) C) L.prod ∧
          ReadyFrames r.α q (grow q (startRows q L) (S.map (packet q))) L := by
  intro r
  let := r.fld
  let := r.nf
  exact powers (source := movingQ 1) (σ := r.σ) r.input.isolated (n+1) (Nat.succ_pos _)

namespace Grid
open R31Successors57 hiding Request
open R31Roots72.Seed (slice project)
variable {f : Solver} {a : State} {K : Type} [Field K] {α : K} {σ : K →+* ℂ}

def Varies (a : State) (j : ℕ) :=
  ∃ i ∈ a.1.2.1, shifted a.1.2.1 a.2.2.2.2.2.2 i j ≠ 0

/-- All active rows survive one common specialization of the time
variable. The non-time exponents are distinct and attain zero separately. -/
theorem support (req : Required f a) (iso : Isolates (fieldQ (ask a)) (σ α)) :
    ∃ n : ℕ, let S := (slice n (MvPolynomial.map σ (readP α (ask a).2.2.2.1.1))).support
             S.card = a.1.2.1.toFinset.card ∧ 1 < S.card ∧
             (∀ j, j+1 < dimQ (ask a)-1 → ∃ e ∈ S, e (j+1) = 0) ∧
             ∀ j, j+1 < dimQ (ask a)-1 → Varies a j → ∃ e ∈ S, e (j+1) ≠ 0 := by
  obtain ⟨_,hn,L,fld,nf,τ,β,z,c,o,m,amb,V,v,p,b,G,r,g,fixd,hx,_⟩ := req
  let A := a.1.2.1
  let t := a.2.2.2.2.2.2
  let T := R31Successors57.translate A t r
  have len : a.2.2.2.2.1.length = r := hx.2.2.2.2.2.1.1
  have hd : dimQ (ask a) = r+2 := congrArg (· + 2) len
  have c0 : fieldQ (ask a) = c := hx.1
  have hc := fixd.1.1
  have zz : σ α = z := (iso.2.2 z (c0.symm ▸ hc.2.1)).symm
  have ca := hx.2.2.2.2.2.2.2.1
  obtain ⟨tr,nn⟩ := translation ca
  let E (i) := expo (letters T r i)
  let P (i) := (p i).map τ
  have nz (i) (hi : i ∈ A.toFinset) : P i ≠ 0 :=
    (Polynomial.map_ne_zero_iff τ.injective).mpr (tr.2.2 i hi).2.1
  have axis (i) (hi : i ∈ A.toFinset) (l : Fin r) :
      (E i (l.val+1) : ℤ) = vector T r i l := by
    unfold E
    rw [expo_apply,count_letters,ite_eq_left l.isLt,
      Int.natCast_natAbs,abs_of_nonneg (show 0 ≤ atAxis T i l.val from nn _ (List.mem_toFinset.mp hi) l)]
    rfl
  have inj : Set.InjOn E ↑A.toFinset := by
    intro i hi j hj eq
    apply tr.2.1 hi hj
    rw [(tr.2.2 i hi).1,(tr.2.2 j hj).1]
    have u : vector T r i = vector T r j := by
      funext l
      rw [← axis i hi,← axis j hj,eq]
    rw [show vector (R31Successors57.translate a.1.2.1 a.2.2.2.2.2.2 r) r i =
        vector T r j from u]
  let Q := ∏ i ∈ A.toFinset, P i
  have qn : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr nz
  have survives : ∃ n : ℕ, Polynomial.aeval (n:ℂ) Q ≠ 0 := by
    by_contra! hh
    exact Set.infinite_univ (α := ℕ) (((Q.rootSet_finite ℂ).preimage
      Nat.cast_injective.injOn).subset fun i _ => (Polynomial.mem_rootSet_of_ne qn).mpr (hh i))
  obtain ⟨n,en⟩ := survives
  have ev (i) (hi : i ∈ A.toFinset) : (P i).eval (n:ℂ) ≠ 0 := by
    rw [show Q = ∏ i ∈ A.toFinset, P i from rfl,map_prod] at en
    simpa using Finset.prod_ne_zero_iff.mp en i hi
  have law : slice n (MvPolynomial.map σ (readP α (ask a).2.2.2.1.1)) =
      ∑ i ∈ A.toFinset, monomial (E i) ((P i).eval (n:ℂ)) := by
    have read : (ask a).2.2.2.1.1 = encodeGrid (fieldQ (ask a)) A T r := by
      change encodeGrid _ A (R31Successors57.translate A t a.2.2.2.2.1.length)
        a.2.2.2.2.1.length = _
      rw [len];rfl
    rw [cast_read,zz,read,c0,read_grid,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have desc : Describes τ z (line T i).2 (p i) := (tr.2.2 _ hi).2.2
    rw [actual_row hc T i r (P i) (Polynomial.natDegree_map_le.trans_lt desc.1) ?_,R31Roots72.Seed.project]
    intro k hk
    refine ⟨_,List.getElem?_eq_getElem hk,?_⟩
    rw [show P i = (p i).map τ from rfl,Polynomial.coeff_map]
    exact desc.2 ⟨k,hk⟩
  have supp : (slice n (MvPolynomial.map σ (readP α (ask a).2.2.2.1.1))).support =
      A.toFinset.image E := by
    ext v
    rw [mem_support_iff,law,MvPolynomial.coeff_sum,Finset.mem_image]
    simp only [MvPolynomial.coeff_monomial]
    constructor
    · intro h
      by_contra! none
      exact h (Finset.sum_eq_zero fun i hi => ite_eq_right (none i hi))
    rintro ⟨i,hi,rfl⟩
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj ne =>
      ite_eq_right (show E j ≠ E i from fun h => ne (inj hj hi h))),ite_eq_left rfl]
    exact ev i hi
  refine ⟨n,?_⟩
  dsimp only
  rw [supp,Finset.card_image_iff.mpr inj]
  refine ⟨rfl,many ca.1 hn,?_,?_⟩
  · intro j hj
    have lt : j < r := by omega
    obtain ⟨i,hi,zero⟩ := (lowest A t j ca.1).2
    refine ⟨E i,Finset.mem_image.mpr ⟨i,List.mem_toFinset.mpr hi,rfl⟩,?_⟩
    unfold E T
    rw [expo_apply,count_letters,ite_eq_left lt,R31Children72.translateAxis t hi lt,zero]
    rfl
  intro j hj
  have lt : j < r := by omega
  rintro ⟨i,hi,nz0⟩
  refine ⟨E i,Finset.mem_image.mpr ⟨i,List.mem_toFinset.mpr hi,rfl⟩,?_⟩
  unfold E T
  rw [expo_apply,count_letters,ite_eq_left lt,R31Children72.translateAxis t hi lt]
  exact (Int.natAbs_pos.mpr nz0).ne'

theorem noTimePower (req : Required f a) (iso : Isolates (fieldQ (ask a)) (σ α)) (n : ℕ) :
    readP α (ask a).2.2.2.1.1 ≠ (linP K)^n := by
  intro eq
  obtain ⟨m,_,many,_⟩ := support req iso
  rw [eq,linP,map_pow,map_sub,map_X,map_one,map_pow,map_sub,map_one] at many
  have small (z : ℂ) : (C z : RingP ℂ).support.card ≤ 1 := by
    rw [C_apply]
    exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (Finset.card_singleton _).le
  apply (not_le.mpr many)
  simpa [slice] using small (((m:ℂ)-1)^n)

theorem noSquare (req : Required f a) :
    let r := observed req
    letI := r.fld
    ¬ SquareCase r.α (ask a) := by
  intro r
  let := r.fld
  let := r.nf
  intro h
  apply noTimePower req r.input.isolated 2
  rw [h.2.2.1,repeatP,List.prod_replicate]

/-- Every non-time variable attains exponent zero after the minimum
translation. Consequently no such coordinate can divide the decoded base. -/
theorem primitive (req : Required f a) (iso : Isolates (fieldQ (ask a)) (σ α))
    {j : ℕ} (hj : j+1 < dimQ (ask a)-1) :
    ¬ (X (j+1) : RingP K) ∣ readP α (ask a).2.2.2.1.1 := by
  obtain ⟨n,_,_,low,_⟩ := support req iso
  obtain ⟨e,he,hz⟩ := low j hj
  rintro ⟨b,eq⟩
  let w := slice n (MvPolynomial.map σ b)
  have xx : slice n (X (j+1)) = X (j+1) := by simp [slice]
  rw [eq,map_mul,map_X,map_mul,xx,mem_support_iff] at he
  apply he
  change (X (j+1) * w).coeff e = 0
  rw [w.as_sum,Finset.mul_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro d _
  have ne : Finsupp.single (j+1) 1 + d ≠ e := by
    intro h
    have v := DFunLike.congr_fun h (j+1)
    simp [hz] at v
  rw [X,monomial_mul_monomial,MvPolynomial.coeff_monomial,ite_eq_right ne]

theorem activeAxis (req : Required f a) (iso : Isolates (fieldQ (ask a)) (σ α))
    {d : ℕ} {p l : Fin d} {b : K} {L : List (RingP K)}
    (sl : splitList α (ask a) L) (lines : ∀ z ∈ L, Line p l b z) : 0 < p.val := by
  by_contra! h
  obtain ⟨n,_,many,_⟩ := support req iso
  let φ := (slice n).comp (MvPolynomial.map σ)
  have one (z) (hz : z ∈ L) : ∃ (e : Power) (r : ℂ), φ z = monomial e r := by
    rcases lines _ hz with ⟨u,_,rfl⟩|⟨i,ne,_,rfl⟩
    · refine ⟨0,σ u * ((n:ℂ) - σ b),?_⟩
      rw [← C_apply]
      simp [φ,R31Roots72.dx,show p.val = 0 by omega,slice]
    have hi : i.val ≠ 0 := fun e => ne (Fin.ext (by omega))
    refine ⟨Finsupp.single i.val 1,1,?_⟩
    change φ (X i.val) = X i.val
    simp [φ,slice,hi]
  have prod (D : List (RingP K)) (sub : D ⊆ L) :
      ∃ (e : Power) (r : ℂ), φ D.prod = monomial e r := by
    induction D with
    | nil => exact ⟨0,1,by rw [← C_apply];simp⟩
    | cons z D ih =>
      obtain ⟨e,r,eq⟩ := one z (sub List.mem_cons_self)
      obtain ⟨e',r',eq'⟩ := ih (fun _ a => sub (List.mem_cons_of_mem _ a))
      exact ⟨e+e',r*r',by rw [List.prod_cons,map_mul,eq,eq',monomial_mul_monomial]⟩
  obtain ⟨e,r,eq⟩ := prod L (fun _ m => m)
  change 1 < (φ (readP α (ask a).2.2.2.1.1)).support.card at many
  rw [sl.1,eq] at many
  exact (not_le.mpr many) ((Finset.card_le_card MvPolynomial.support_monomial_subset).trans
    (Finset.card_singleton _).le)

def GridShift (α : K) (q : Request) : Prop :=
  ∃ (p l : Fin (dimQ q)) (b : K) (L : List (RingP K)), l.val = dimQ q-1 ∧ l ≠ p ∧
    0 < p.val ∧ b ≠ 0 ∧ splitList α q L ∧
    ∀ z ∈ L, (∃ u : K, u ≠ 0 ∧ z = C u * (X p.val - C b)) ∨ z = X 0

/-- Sharpens the interpretation of the geometric result for actual requests.
Only one positive grid index can vary and only time-axis factors may accompany it. -/
theorem classify (req : Required f a) (iso : Isolates (fieldQ (ask a)) (σ α)) :
    SingleShift α (ask a) ↔ GridShift α (ask a) := by
  have hd : 3 ≤ dimQ (ask a) := by
    let r := observed req
    let := r.fld
    let := r.nf
    exact (R31Centres67.actual r.input).1
  constructor
  · rintro ⟨p,l,b,L,hl,ne,hb,sl,all⟩
    refine ⟨p,l,b,L,hl,ne,activeAxis req iso sl all,hb,sl,?_⟩
    intro z hz
    rcases all z hz with ⟨u,hn,eq⟩|⟨i,_,nl,eq⟩
    · exact .inl ⟨u,hn,by simpa [R31Roots72.dx] using eq⟩
    have lt : i.val < dimQ (ask a)-1 := by
      have no : i.val ≠ l.val := fun h => nl (Fin.ext h)
      omega
    suffices hi : i.val = 0 from .inr (by rw [eq,hi])
    by_contra nz
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero nz
    apply primitive req iso (j := j) (by omega)
    rw [sl.1,← show i.val = j+1 from hj,← eq]
    exact List.dvd_prod hz
  rintro ⟨p,l,b,L,hl,ne,pos,hb,sl,all⟩
  refine ⟨p,l,b,L,hl,ne,hb,sl,?_⟩
  intro z hz
  rcases all z hz with ⟨u,hn,eq⟩|eq
  · exact .inl ⟨u,hn,by simpa [R31Roots72.dx] using eq⟩
  right
  let i : Fin (dimQ (ask a)) := ⟨0,by omega⟩
  have zero : i.val = 0 := rfl
  exact ⟨i,fun e => by have := congrArg Fin.val e;omega,
    fun e => by have := congrArg Fin.val e;omega,eq⟩

/-- Every basis direction at a genuine live seed is visible in the
translated grid. Raising to the given period removes phase torsion. -/
theorem seedVaries {d : Datum} (hl : live d = true) (k : ℕ)
    (j : ℕ) (hj : j+1 < dimQ (ask (seedState d k))-1) :
    Varies (seedState d k) j := by
  let S := Encode.dom (obtainTicket d).1
  let n := (obtainTicket d).1.length
  let u := findBasis d
  let raw := (chart d k).2
  let w := matrix u.2.2 n u.1
  obtain ⟨z,β,Q,hr⟩ := extracted hl
  obtain ⟨b,hb,hp⟩ := live_pivot hl hr
  let v := phaseUnit hr b hb
  let g := lifted v u
  obtain ⟨hf,ha,_,ht,_,rows,_⟩ := chart_spec hl hr b hb hp k
  have len : (chart d k).1.length = u.1 := ha.1
  change j+1 < (chart d k).1.length+2-1 at hj
  let l : Fin u.1 := ⟨j,by omega⟩
  have powers (i : Fin n) : v i ^ period56 d = word g (w i) ^ period56 d := by
    have h : (phases β b i / imageWord z g (w i)) ^ period56 d = 1 := ht i
    rw [div_pow] at h
    have nz : imageWord z g (w i) ≠ 0 :=
      (map_ne_zero (R31Relations57.place z)).mpr (word g (w i)).ne_zero
    apply Units.ext
    apply (R31Relations57.place z).injective
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,map_pow,map_pow]
    exact (div_eq_one_iff_eq (pow_ne_zero _ nz)).mp h
  have zero (i : Fin n) (eq : v i = 1) : w i = 0 := by
    apply R31Roots72.Seed.freePowers g hf (period_pos d)
    have h := (powers i).symm
    rw [eq,one_pow] at h
    unfold imageWord
    rw [← map_pow,← Units.val_pow_eq_pow_val,h]
    simp [word]
  have one : v b = 1 := by
    apply Units.ext
    apply (R31Relations57.place z).injective
    change phases β b b = R31Relations57.place z 1
    rw [phases,ite_eq_left hb,div_self ((sampled hr.1).2.2.1 b),map_one]
  by_contra no
  have col (i : Fin n) (hi : i ∈ dominantIndices β) : w i l = bottom S raw j := by
    have mem : i.val ∈ S := List.mem_toFinset.mp (by
      rw [show S.toFinset = _ from R31Roots57.selected_indices hr]
      exact Finset.mem_image_of_mem _ hi)
    have z0 : shifted S raw i.val j = 0 := Classical.byContradiction (fun nz => no ⟨i.val,mem,nz⟩)
    obtain ⟨a,ha',hw,_,_⟩ := rows i
    have old : atAxis raw i.val l.val = w i l := by
      rw [atAxis,show line raw i.val = a from line_get ha',hw]
      simp [R31Finite57.coord,w,n,u]
    change atAxis raw i.val l.val + -bottom S raw j = 0 at z0
    rw [old,← sub_eq_add_neg] at z0
    exact sub_eq_zero.mp z0
  have vanish (i : Fin n) : w i l = 0 := by
    by_cases h : i ∈ dominantIndices β
    · rw [col i h,← col b hb,zero b one];rfl
    have e : v i = 1 := by
      apply Units.ext
      apply (R31Relations57.place z).injective
      change phases β b i = R31Relations57.place z 1
      rw [phases,ite_eq_right h,div_self ((sampled hr.1).2.2.1 b),map_one]
    rw [zero i e];rfl
  let e := matrix u.2.1 u.1 n l
  let m := fun k => ∑ i : Fin n, w i k * e i
  have eq : word g (axisRow l) ^ period56 d = word g m ^ period56 d := by
    unfold m
    rw [axis_word,show g l = word v e from rfl,← expand_words]
    rw [word,word,← Finset.prod_pow,← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    change (v i ^ e i) ^ period56 d = (word g (w i) ^ e i) ^ period56 d
    have swap (x : (IntermediateField.adjoin ℚ ({z} : Set ℂ))ˣ) : (x ^ e i) ^ period56 d = (x ^ period56 d) ^ e i := by
      rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
    rw [swap,swap (word g (w i)),powers i]
  have same : axisRow l = m := by
    apply R31Roots72.Seed.freePowers g hf (period_pos d)
    simpa only [imageWord,map_pow,Units.val_pow_eq_pow_val] using
      congrArg (fun u : (IntermediateField.adjoin ℚ ({z} : Set ℂ))ˣ => R31Relations57.place z (u : _)) eq
  have h := congrFun same l
  simp [axisRow,m,vanish] at h

theorem direction (req : Required f a) (iso : Isolates (fieldQ (ask a)) (σ α))
    (sh : SingleShift α (ask a)) :
    ∃ p : ℕ, ∀ j, j+1 < dimQ (ask a)-1 → Varies a j → j+1 = p := by
  obtain ⟨p,l,b,L,_,_,pos,_,sl,all⟩ := (classify req iso).mp sh
  obtain ⟨n,_,_,_,visible⟩ := support req iso
  let φ := (slice n).comp (MvPolynomial.map σ)
  refine ⟨p.val,?_⟩
  intro j hj var
  obtain ⟨e,he,ne⟩ := visible j hj var
  have use : j+1 ∈ (φ L.prod).vars := by
    apply (mem_vars_iff_mem_support _).mpr
    rw [sl.1] at he
    exact ⟨e,he,Finsupp.mem_support_iff.mpr ne⟩
  have one (z) (hz : z ∈ L) (hit : j+1 ∈ (φ z).vars) : j+1 = p.val := by
    rcases all z hz with ⟨u,_,rfl⟩|rfl
    · have p0 := pos.ne'
      have eq : φ (C u * (X p.val - C b)) = C (σ u) * (X p.val - C (σ b)) := by
        simp [φ,slice,p0]
      rw [eq] at hit
      rcases Finset.mem_union.mp (vars_mul _ _ hit) with h|h
      · simp at h
      simpa using Finset.mem_union.mp (vars_sub_subset _ h)
    have eq : φ (X 0) = C (n:ℂ) := by simp [φ,slice]
    rw [eq,vars_C] at hit
    simp at hit
  have prod (D : List (RingP K)) (sub : D ⊆ L) (hit : j+1 ∈ (φ D.prod).vars) : j+1 = p.val := by
    induction D with
    | nil => simp at hit
    | cons z D ih =>
      rw [List.prod_cons,map_mul] at hit
      exact (Finset.mem_union.mp (vars_mul _ _ hit)).elim (one z (sub List.mem_cons_self))
        (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))
  exact prod L (fun _ h => h) use

theorem noHighSeed {d : Datum} (hl : live d = true) (k : ℕ) (req : Required f (seedState d k))
    (hi : 4 ≤ dimQ (ask (seedState d k))) :
    let r := observed req
    letI := r.fld
    ¬ SingleShift r.α (ask (seedState d k)) := by
  intro r
  let := r.fld
  let := r.nf
  intro h
  obtain ⟨p,all⟩ := direction req r.input.isolated h
  have a := all 0 (by omega) (seedVaries hl k 0 (by omega))
  have b := all 1 (by omega) (seedVaries hl k 1 (by omega))
  omega

end Grid

/- A second family uses the *grid* coordinate. Start from an explicit
bill and restore its Euler child. Neither Path nor Observed is assumed
or asserted for this artificial parent. -/
namespace Example
open R31Successors57 (Context cache weights derived euler_restore)
open R31Children72.Freeze (node)
variable {K : Type} [Field K] {α : K} {σ : K →+* ℂ} {c : FieldCode}

def grid : R31Successors57.Grid :=
  [([0,1],[intF 1]),([1,0],[intF (-1)]),([2,0],[([(0,3)],[(0,2)])]),
   ([3,0],[intF (-1)]),([4,0],[([(0,1)],[(0,4)])])]
def frame (c : FieldCode) : Context :=
  (c,[intF 2,intF 3],(true,0),[intF 2,intF 3],eye 2,grid)
def step (c : FieldCode) := billJob node (frame c) [] 0 1
def child (c : FieldCode) : State :=
  (diff (cache node (frame c) []) (weights node.2.1 grid 2),
    c,(frame c).2.1,(true,0),(frame c).2.2.2.1,eye 2,derived node.2.1 grid 2)
def code (c : FieldCode) := Encodable.encode (child c).1
def word (c : FieldCode) : Poly :=
  [([],emit c (mulF (intF 1) (intF (-1)))),
   ([1],emit c (mulF (intF 2) ([(0,3)],[(0,2)]))),
   ([1,1],emit c (mulF (intF 3) (intF (-1)))),
   ([1,1,1],emit c (mulF (intF 4) ([(0,1)],[(0,4)])))]

theorem opened (c : FieldCode) :
    (Ready.run (planOf (step c))).2 = [code c] ∧
    child c ∈ openState (install (payload (false,code c))) ∧
    (child c).1.2.1 = [1,2,3,4] ∧ alone (child c).1.2.1 = false ∧
    dimQ (ask (child c)) = 4 ∧ (ask (child c)).2.2.2.1.1 = word c ∧
    Away (child c) ∧
    ¬ ∃ j, j ∈ execute (fun _ => Part.none) (serve service) discriminant (child c) := by
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl,?_,?_⟩
  · rw [code,(open_child (child c).1).1]
    change child c ∈ Part.map _ (R31Successors57.restore
      (diff (cache node (frame c) []) (weights node.2.1 grid 2)))
    rw [euler_restore]
    exact Part.mem_map _ (Part.mem_some _)
  · intro m _ eq
    let r := observed (live_request (fun _ => Part.none) m)
    let := r.fld
    let := r.nf
    have rank : dimQ (ask (Start m)) = 3 := (moving_rank (M := m) r.input).1
    rw [← eq] at rank
    exact (by decide : (4:ℕ) ≠ 3) rank
  rintro ⟨j,hj⟩
  have hn : alone (child c).1.2.1 = false := rfl
  simp only [execute,hn,Bool.cond_false] at hj
  obtain ⟨u,hu,_⟩ := Part.mem_bind_iff.mp hj
  obtain ⟨_,_,hu⟩ := Part.mem_bind_iff.mp hu
  obtain ⟨impossible,_⟩ := hu
  exact impossible

theorem decoded (hc : Isolates c (σ α)) :
    R31Query57.Good 2 (word c) ∧ readP α (word c) = (X 1 - 1)^3 := by
  have coeff {p : Fr} {m : ℤ} (r : R31Expand56.Reads (σ α) p (m : ℂ)) :
      (emit c p).eval α = m ∧ (∀ t ∈ emit c p, 0 < t.2) := by
    refine ⟨σ.injective ?_,(emit_spec hc r).2.1⟩
    rw [cast_coeff,map_intCast,(emit_spec hc r).1]
  have a := coeff (p := mulF (intF 1) (intF (-1))) (m := -1)
    (by norm_num [R31Expand56.Reads,mulF,intF,timesP,valP])
  have b := coeff (p := mulF (intF 2) ([(0,3)],[(0,2)])) (m := 3)
    (by norm_num [R31Expand56.Reads,mulF,intF,timesP,valP])
  have d := coeff (p := mulF (intF 3) (intF (-1))) (m := -3)
    (by norm_num [R31Expand56.Reads,mulF,intF,timesP,valP])
  have e := coeff (p := mulF (intF 4) ([(0,1)],[(0,4)])) (m := 1)
    (by norm_num [R31Expand56.Reads,mulF,intF,timesP,valP])
  constructor
  · simp [R31Query57.Good,word]
    exact ⟨fun i j => a.2 (i,j),fun i j => b.2 (i,j),fun i j => d.2 (i,j),fun i j => e.2 (i,j)⟩
  simp [word,R31Atlas59.readP,word_eval,a.1,b.1,d.1,e.1]
  simp only [map_ofNat]
  ring

def factors (K : Type) [Field K] : List (RingP K) := List.replicate 3 (X 1 - 1)

theorem nonempty {S : List (List (RingP K))} (hs : Schedule 3 (factors K) S) : S ≠ [] := by
  let p : RingP K := X 1 - 1
  let z : K × (ℕ → K) := (1,fun j => if j = 0 then 0 else 1)
  let t : K × (ℕ → K) := (1,fun _ => 1)
  have hit : z ∈ locus 3 [X 0,p] := by simp [locus,lin,z,p]
  have hp : t ∈ locus 3 [p] := by simp [locus,lin,t,p]
  have non (c) (h : c ∈ axes K 3) : locus 3 [p] ≠ locus 3 [c] := by
    intro eq
    have ht : t ∈ locus 3 [c] := eq ▸ hp
    rcases List.mem_cons.mp h with rfl|h
    · simp [t,locus,lin] at ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    simp [t,locus,lin] at ht
  have m : marked 3 (factors K) [X 0,p] := by
    refine ⟨?_,?_,⟨z,hit⟩,p,by simp,non,X 0,by simp,non _ ?_⟩
    · rw [factors,List.prod_replicate]
      apply pow_ne_zero
      intro h
      have ev := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:K))) h
      simp at ev
    · apply List.mem_sublists.mpr
      change [X 0,p].Sublist (1::X 0::X 1::X 2::p::p::p::[])
      exact .cons _ (.cons_cons _ (.cons _ (.cons _ (.cons_cons _ (List.nil_sublist _)))))
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩)
  obtain ⟨A,hA,_⟩ := List.mem_map.mp (hs.2.1 _ m)
  exact List.ne_nil_of_mem hA

def Real (α : K) (c : FieldCode) : Prop :=
  let q := ask (child c)
  let L := factors K
  dimQ q = 4 ∧ degreeP (graphP q) = 3 ∧
    readP α (graphP q) = (X 1 - 1)^3 + X 3 ∧ R31Centres67.Actual α q ∧
    Singular (readP α (graphP q)) ∧ splitList α q L ∧
    ¬ SquareCase α q ∧ SingleShift α q ∧ Witness α q ∧
    ∃ (F : Type) (_ : Field F) (t : RingP K →+* F), RingHom.ker t = ideal α [torusEq q] ∧
      (∃ S, Schedule 3 L S) ∧ ∀ S, Schedule 3 L S → S ≠ [] ∧
        ∃ C : Rows K q, PowerRow q C ∧ Live α q (prior q L S) C L ∧
          GenericFrames α q (tensorRows q (prior q L S) C) L.prod t ∧
          ReadyFrames α q (grow q (startRows q L) (S.map (packet q))) L

theorem realized (hc : Isolates c (σ α)) : Real α c := by
  unfold Real
  intro q L
  have iso : Isolates (fieldQ q) (σ α) := hc
  have hd : dimQ q = 4 := rfl
  have deg : degreeP (graphP q) = 3 := rfl
  have enc : q.2.2.2.1.1 = word c := rfl
  obtain ⟨good,dec⟩ := decoded hc
  have base : readP α q.2.2.2.1.1 = (X 1-1)^3 := by rw [enc,dec]
  have eq : readP α (graphP q) = readP α q.2.2.2.1.1 + X 3 := by
    rw [graphP,shiftP,read_append,read_atom];rfl
  have graph := eq.trans (congrArg (· + X 3) base)
  have g : R31Query57.Good 2 q.2.2.2.1.1 := enc.symm ▸ good
  have ac : R31Centres67.Actual α q := ⟨by rw [hd];decide,by rw [deg];decide,
    R31Resolve60.true_degree _ _,eq,R31Atlas59.transverse _ _ g,g⟩
  have bad : Singular (readP α (graphP q)) := by
    rw [graph]
    simpa [linP,Equiv.swap_apply_def] using R31Children72.Example.singularRename
      (Equiv.swap 0 1) (R31Refine70.singularPower K 1)
  have sl : splitList α q L := by
    refine ⟨by rw [base];simp only [L,factors,List.prod_replicate],?_⟩
    intro p hp
    obtain rfl := (List.mem_replicate.mp hp).2
    refine ⟨(totalDegree_sub _ _).trans (by simp),?_⟩
    intro i hi
    have hx := Finset.mem_union.mp (vars_sub_subset _ hi)
    simp at hx
    rw [hd,hx];decide
  have lines : ∀ z ∈ L, Line (1 : Fin 4) 3 (1:K) z := by
    intro z hz
    obtain rfl := (List.mem_replicate.mp hz).2
    exact .inl ⟨1,one_ne_zero,by simp [R31Roots72.dx]⟩
  have sh : SingleShift α q := ⟨(1 : Fin 4),(3 : Fin 4),1,L,rfl,(by decide : (3 : Fin 4) ≠ 1),
    one_ne_zero,sl,lines⟩
  obtain ⟨F,fld,t,ker⟩ := torus_field iso
  refine ⟨hd,deg,graph,ac,bad,sl,fun h => (by decide : (3:ℕ) ≠ 2) (deg.symm.trans h.2.1),
    sh,witness iso sh,F,fld,t,ker,schedule _ _,?_⟩
  intro S sch
  obtain ⟨C,pow,live,fr⟩ := terminal iso (d := 4) rfl (l := 3) rfl (by decide : (3 : Fin 4) ≠ 1)
    one_ne_zero lines sl sch ker
  refine ⟨nonempty sch,C,pow,live,fr,[C],fun Z h => (List.mem_singleton.mp h).symm ▸ pow,?_⟩
  rw [grow,List.foldl_append]
  exact (framesIff ker _ _).mpr fr

theorem observedChild :
    let r := observed (live_request (fun _ => Part.none) 1)
    letI := r.fld
    Real r.α (fieldQ (movingQ 1)) := by
  intro r
  let := r.fld
  let := r.nf
  exact realized (σ := r.σ) r.input.isolated

end Example

#check (Freeze.consume : Freeze.Consumer)
#check (R31Frames72.Apply.viaApart : Freeze.Consumer)
#check (R31Frames72.Apply.reduced.mpr : Freeze.Target → R31Tail69.Supply)
#check (target : Residual → Freeze.Target)
#check (supply : Residual → R31Tail69.Supply)
#check (strongest : Residual → R31Image68.Freeze.RootsLiteral @Elsewhere →
  R31Image68.Freeze.ChildrenLiteral @Elsewhere →
  R31Seven70.Guarded @R31Incidence71.Supply → solveSpec →
  R31Tail69.Supply ∧ R31Resolve71.Freeze.Result)
#check (combined : Residual → OnRoots @R31Roots72.Apply.Remaining →
  R31Children72.Residual → R31Seven70.Guarded @R31Supply72.Apply.Pivots → solveSpec →
  R31Tail69.Supply ∧ R31Resolve71.Freeze.Result)
#check (viaBoundary : Boundary → OnRoots @Elsewhere → OnChildren @Elsewhere →
  R31Seven70.Guarded @R31Incidence71.Supply → solveSpec →
  R31Tail69.Supply ∧ R31Resolve71.Freeze.Result)
#check (R31Walk57.positive_iff : solveSpec ↔ ∃ f : Solver, Partrec f ∧ R31Walk57.Positive f)
end R31Apart76.Apply
end
