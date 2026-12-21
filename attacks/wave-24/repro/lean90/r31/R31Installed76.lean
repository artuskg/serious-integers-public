import R31Installed76Freeze
import R31Roots72Apply

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Installed76
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 hiding axis
open R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Successors57 hiding Request
open R31Pullback57 (groupRow exps linked)
open R31Faces66 (Bad)
open R31Repair67 (Sq)
open R31Centres67 (Split)
open R31Image68 R31Histories70 R31Children72 MvPolynomial
open R31Resolve71 (Matches Elsewhere)
open R31Newton67 (Lat axis mono down)
open scoped Classical

variable {K : Type} [Field K] {σ : K →+* ℂ} {α : K} {q : Request}
  {r d s : ℕ} {f : Solver} {a b : State} {t : Tag} {j : Job} {cut : Poly}

section Rank
/-- A rank bound in the additive group of units over Z. -/
theorem spanBound {ι κ : Type} [Fintype ι] [Fintype κ]
    (x : ι → Additive Kˣ) (y : κ → Additive Kˣ)
    (ind : LinearIndependent ℤ x)
    (mem : ∀ i, x i ∈ Submodule.span ℤ (Set.range y)) :
    Fintype.card ι ≤ Fintype.card κ := by
  have le : Submodule.span ℤ (Set.range x) ≤ Submodule.span ℤ (Set.range y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem i
  rw [← finrank_span_eq_card ind]
  let : Module.Finite ℤ (Submodule.span ℤ (Set.range y)) := Module.Finite.span_of_finite ℤ (Set.finite_range y)
  apply (Submodule.finrank_mono le).trans
  apply (finrank_span_le_card (R := ℤ) (Set.range y)).trans
  rw [Set.toFinset_card]
  exact Fintype.card_range_le y

theorem wordSpan (W : Submodule ℤ (Additive Kˣ)) (u : Fin r → Kˣ)
    (h : ∀ i, Additive.ofMul (u i) ∈ W) (e : Fin r → ℤ) :
    Additive.ofMul (word u e) ∈ W := by
  rw [word,ofMul_prod]
  apply W.sum_mem
  intro i _
  rw [ofMul_zpow]
  exact W.smul_mem _ (h i)

theorem independent (u : Fin s → Kˣ) (hu : FreeWords u) :
    LinearIndependent ℤ (fun i => Additive.ofMul (u i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have eq : word u c = 1 := by
    rw [← ofMul_eq_zero,word,ofMul_prod]
    simpa only [ofMul_zpow] using hc
  exact congrFun (hu c eq) i

/-- Appending one strictly contracting word to the rebased generators gives
one more independent integral vector. This uses no logarithmic approximation. -/
theorem plusOne (u : Fin s → Kˣ) (hu : FreeWords u) (v : AbsoluteValue K ℝ)
    (unit : ∀ i, v (u i : K) = 1) (z : Kˣ) (lt : v (z : K) < 1) :
    LinearIndependent ℤ (fun i : Option (Fin s) =>
      Additive.ofMul (i.elim z u)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  rw [Fintype.sum_option] at hc
  have eq : z ^ c none * word u (fun j => c (some j)) = 1 := by
    rw [← ofMul_eq_zero,ofMul_mul,ofMul_zpow,word,ofMul_prod]
    simp only [ofMul_zpow]
    exact hc
  have h := congrArg (fun x : Kˣ => v (x : K)) eq
  change v ((z ^ c none * word u (fun j => c (some j)) : Kˣ) : K) = v (1 : K) at h
  rw [Units.val_mul,Units.val_zpow_eq_zpow_val,map_mul,map_zpow₀,map_one] at h
  have one : v (word u (fun j => c (some j)) : K) = 1 := by
    change v (Units.coeHom K (∏ j, u j ^ c (some j))) = 1
    simp only [map_prod,Units.coeHom_apply,Units.val_zpow_eq_zpow_val,
      map_zpow₀,unit,one_zpow,Finset.prod_const_one]
  rw [one,mul_one] at h
  have zero : c none = 0 := (zpow_right_strictAnti₀ (v.pos z.ne_zero) lt).injective
    (h.trans (zpow_zero _).symm)
  rw [zero,zpow_zero,one_mul] at eq
  cases i with
  | none => exact zero
  | some i => exact congrFun (hu _ eq) i

/-- The pivot contributes the trivial ratio. Repeated labels contribute
only once. No nodup assumption on the returned list is needed. -/
theorem rankByLabels (g : Fin r → Kˣ) (l : Fac) (w : Witness)
    (piv : l.2.2.2 ∈ l.2.1.toFinset) (free : FreeWords (lifted (family g l) w)) :
    w.1 < l.2.1.toFinset.card := by
  let S := l.2.1.toFinset.erase l.2.2.2
  let y := fun i : S => Additive.ofMul (groupRow g i.val / groupRow g l.2.2.2)
  let W := Submodule.span ℤ (Set.range y)
  have mem (i) : Additive.ofMul (family g l i) ∈ W := by
    rw [family_eq]
    by_cases e : l.2.1.get i = l.2.2.2
    · rw [e,div_self',ofMul_one]
      exact W.zero_mem
    exact Submodule.subset_span (s := Set.range y)
      ⟨⟨_,Finset.mem_erase.mpr ⟨e,List.mem_toFinset.mpr (List.get_mem _ _)⟩⟩,rfl⟩
  have h := spanBound _ y (independent _ free) (fun i => wordSpan W _ mem (matrix w.2.1 _ _ i))
  rw [Fintype.card_fin,Fintype.card_coe] at h
  exact h.trans_lt (Finset.card_erase_lt_of_mem piv)

theorem rankByPlace (g : Fin r → Kˣ) (l : Fac) (w : Witness)
    (free : FreeWords (lifted (family g l) w)) (v : AbsoluteValue K ℝ)
    (unit : ∀ i, v (lifted (family g l) w i : K) = 1)
    (i : ℕ) (lower : v (groupRow g i : K) < v (groupRow g l.2.2.2 : K)) :
    w.1 < r := by
  let z := groupRow g i / groupRow g l.2.2.2
  have lt : v (z : K) < 1 := by
    unfold z
    rw [Units.val_div_eq_div_val,map_div₀,div_lt_one
      (v.pos (groupRow g l.2.2.2).ne_zero)]
    exact lower
  let y := fun j => Additive.ofMul (g j)
  let W := Submodule.span ℤ (Set.range y)
  have mem (e) : Additive.ofMul (word g e) ∈ W :=
    wordSpan W g (fun j => Submodule.subset_span (Set.mem_range_self j)) e
  have fam (j) : Additive.ofMul (family g l j) ∈ W := mem _
  have incl (o : Option (Fin w.1)) :
      Additive.ofMul (o.elim z (lifted (family g l) w)) ∈ W := by
    cases o with
    | none =>
      change Additive.ofMul (groupRow g i / groupRow g l.2.2.2) ∈ W
      rw [ofMul_div]
      exact W.sub_mem (mem _) (mem _)
    | some j => exact wordSpan W _ fam (matrix w.2.1 _ _ j)
  have h := spanBound _ y (plusOne _ free v unit z lt) incl
  rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin] at h
  exact h

def choices (a : State) (cut : Poly) (k : ℕ) :=
  let s := cleared (rankOf a) cut
  picked (cache a.1 a.2 cut) (labels a.2.1 s)
    (R31Finite57.comparisons (R31Finite57.inventory a.2.1 a.2.2.1 (dim a.2.1))
      (linked a.2.1 a.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 s)) k

/-- Selection is stronger than the abstract Face relation. In particular
the strict comparison is about the same place as the rebase. -/
theorem selectedRank (req : Required f a) {k z : ℕ} {l : Fac}
    (sel : l ∈ choices a cut k)
    (ret : z ∈ rebase (a.2.1,ratiosAt a.2.1 a.2.2.2.2.1 l)) :
    (decodeW z).1 < rankOf a ∧ (decodeW z).1 < l.2.1.toFinset.card := by
  obtain ⟨_,_,K,fld,nf,σ,α,ζ,c,o,n,amb,V,v,p,d,G,r,g,fixd,hx,_⟩ := req
  obtain ⟨hc,ho,_,sub,free,based,hm,_,det,hmem,_⟩ := hx
  obtain ⟨⟨iso,hs,hd,orig,models⟩,sep,_⟩ := fixd
  unfold choices rankOf at sel
  rw [hc,ho,based.1] at sel
  let x := cache a.1 a.2 cut
  let s := cleared r cut
  have acc := R31Finite57.accurate sep hs
    (R31Pullback57.transported iso based orig hm cut) models x sub
  rw [(R31Pullback57.lists c o a.2.2.2.2.1 a.2.2.2.2.2.1 s).1,
    (R31Pullback57.lists c o a.2.2.2.2.1 a.2.2.2.2.2.1 s).2] at acc
  obtain ⟨face,_,strict⟩ := picked_sound acc (G := G) det
    (fun i _ => word_mem g G hmem (exps r i)) sel
  obtain ⟨i,m,miss⟩ := SetLike.exists_of_lt face.2.2.1
  have lt := strict i (Finset.mem_sdiff.mpr ⟨m,miss⟩)
  rw [hc] at ret
  obtain ⟨z',ret',ind,_⟩ := rebase_spec σ g free (matrix (differences r l) l.2.1.length r)
    iso (ratio_reads iso based l) hd
  have same := Part.mem_unique ret ret'
  subst z'
  have unit := (R31Successors57.inherited hm face (decodeW z)).2.2.1
  rw [rankOf,based.1]
  exact ⟨rankByPlace g l _ ind (V l.1) unit i lt,rankByLabels g l _ face.2.1 ind⟩

def FaceData (a b : State) (cut : Poly) : Prop :=
  ∃ (k : ℕ) (l : Fac), l ∈ choices a cut k ∧ l.1 ∈ a.1.1 ∧
    b.1.1.toFinset = a.1.1.toFinset.erase l.1 ∧ active b = l.2.1 ∧
    (active b).toFinset ⊂ (labels a.2.1 (cleared (rankOf a) cut)).toFinset ∧
    ∃ z ∈ rebase (a.2.1,ratiosAt a.2.1 a.2.2.2.2.1 l),
      rankOf b = (decodeW z).1 ∧
      rows b = faceGrid a.2.1 (cleared (rankOf a) cut) l (decodeW z)

theorem faceDrop (req : Required f a) (data : FaceData a b cut) :
    Face a b cut ∧ dimQ (ask b) < dimQ (ask a) ∧ rankOf b < (active b).toFinset.card := by
  obtain ⟨k,l,sel,mem,er,act,sub,z,ret,len,grid⟩ := data
  obtain ⟨ht,hc⟩ := selectedRank req sel ret
  refine ⟨⟨l,mem,er,act,sub,z,ret,len,grid⟩,?_,?_⟩
  · change rankOf b + 2 < rankOf a + 2
    exact Nat.add_lt_add_right (len.trans_lt ht) 2
  rw [len,act]
  exact hc

/-- Recover the selected face from the ordered output, rather than
silently strengthening an arbitrary Track to a selected one. -/
theorem splitBill (req : Required f a) (cut : Poly) (Δ price i : ℕ)
    (hi : i ∈ (Ready.run (planOf (billJob a.1 a.2 cut Δ price))).2)
    (op : b ∈ openState (install (payload (false,i)))) :
    Euler a b ∨ FaceData a b cut := by
  let x := cache a.1 a.2 cut
  let s := cleared (rankOf a) cut
  let j := billJob a.1 a.2 cut Δ price
  let k := j.2.2.2.2.2.2.1.1
  change i ∈ Encodable.encode (diff x (rates a)) ::
    (choices a cut k).map (fun l => Encodable.encode (Ready.restrict x l)) at hi
  rcases List.mem_cons.mp hi with rfl|m
  · rw [(open_child _).1] at op
    unfold x at op
    rw [euler_restore] at op
    have e := Part.mem_unique op (Part.mem_map _ (Part.mem_some _))
    subst b
    exact .inl ⟨rfl,rfl,rfl,filterDrop req,rfl⟩
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp m
  obtain ⟨inX,sub⟩ := pickedSub hl
  rw [(open_child _).1] at op
  unfold x at op
  rw [face_restore a.1 a.2 cut l inX] at op
  let r := request a.2.1 a.2.2.2.2.1 a.2.2.1.length a.2.2.2.2.2.1 s l
  obtain ⟨dom,eq⟩ := op
  let z := (rebase (R31Successors57.query r)).get dom
  subst b
  refine .inr ⟨k,l,hl,inX,Ready.erase x l,rfl,sub,z,⟨dom,rfl⟩,?_,rfl⟩
  change (generators a.2.1 (R31Successors57.query r).2 (decodeW z)).length = _
  simp [generators]
end Rank

section Separation
open R31Roots72 (View Transverse form system Shifted)

/-- Integer affine functions on the projected exponents separate individual
terms. The diagonal may have any nonzero index. The translation coordinate
is never used for separation, even away from the translated divisor. -/
def Separates (p : Fin d) (G : Fin r → Lat d) : Prop :=
  ∀ i, ∃ (c m : ℤ) (w : Fin d → ℤ), m ≠ 0 ∧ w p = 0 ∧
    ∀ j, c + ∑ l, w l * G j l = if j = i then m else 0

theorem transverse [CharZero K] {G : Fin r → Lat d} {p : Fin d}
    (sep : Separates p G) (a : Fin r → K) (nz : ∀ i, a i ≠ 0) (b : K) :
    Transverse p G a b := by
  intro n B v V k fld ρ zero
  let z := V.terms a ρ
  let φ : K →+* k := ρ.comp C
  obtain ⟨c,m,w,hm,hp,eq⟩ := sep V.lead
  have ne : (m : k) ≠ 0 := by
    rw [← map_intCast φ]
    exact (map_ne_zero φ).mpr (by exact_mod_cast hm)
  have diag (j) : (c:k) + ∑ l, (w l : k) * (G j l : k) =
      if j = V.lead then (m:k) else 0 := by
    simpa only [Int.cast_add,Int.cast_sum,Int.cast_mul,apply_ite (Int.cast (R := k)),
      Int.cast_zero] using congrArg (fun u : ℤ => (u:k)) (eq j)
  by_contra! no
  have vanish (l) : (w l : k) * ∑ j, (G j l : k) * z j = 0 := by
    by_cases e : l = p
    · rw [e,hp,Int.cast_zero,zero_mul]
    exact mul_eq_zero_of_right _ (no l (fun h => (e h).elim))
  apply mul_ne_zero ne (show z V.lead ≠ 0 from V.leadTerm a nz ρ)
  calc
    (m:k) * z V.lead = ∑ j, ((c:k) + ∑ l, (w l : k) * (G j l : k)) * z j := by
      simp_rw [diag]
      simp
    _ = (c:k) * ∑ j, z j + ∑ l, (w l : k) * ∑ j, (G j l : k) * z j := by
      simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      congr 1
      exact Finset.sum_comm
    _ = 0 := by
      change ∑ i, z i = 0 at zero
      simp only [zero,mul_zero,vanish,Finset.sum_const_zero,add_zero]

def Normal (d : ℕ) (P : RingP K) : Prop :=
  ∃ (r : ℕ) (_ : Fin r) (p : Fin d) (b : K) (G : Fin r → Lat d) (a : Fin r → K),
    b ≠ 0 ∧ (∀ i, a i ≠ 0) ∧ (∀ i, 0 ≤ G i) ∧ Separates p G ∧ P = form p b G a

theorem resolve [CharZero K] (iso : Isolates (fieldQ q) (σ α))
    (fit : Fits (dimQ q) (graphP q)) (hd : dimQ q = d)
    (h : Normal d (readP α (graphP q))) :
    ∃ n H, Uniform α q n H ∧ (∀ i < n, H i ≠ 0) := by
  obtain ⟨r,i,p,b,G,a,hb,nz,pos,sep,eq⟩ := h
  let m := ∑ i, (∑ l, G i l).toNat
  have bd (j) : ∑ l, G j l ≤ (m:ℤ) := by
    have le : (∑ l, G j l).toNat ≤ m :=
      Finset.single_le_sum (f := fun i => (∑ l, G i l).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  obtain ⟨n,B,_,_,cov,all⟩ := system iso hd fit p b hb G a i pos m bd eq
    (transverse sep a nz b)
  have := domain iso
  let t := algebraMap (Laurent α q) (FractionRing (Laurent α q))
  have good := all _ t (IsFractionRing.injective _ _)
  refine ⟨n,_,⟨cov,?_⟩,?_⟩
  · intro F fld u hu v hi hj _
    exact (all F u hu).2 v hi hj
  intro j hj hx
  have e := good.1 ⟨j,hj⟩
  exact e ((congrArg t hx).trans (map_zero t))

/-- The Euler forecast includes the removed monomial. Record the factor
from the parent grid, not a free unit chosen after reading a chart. -/
def common (K : Type) [Field K] (a : State) : RingP K :=
  offsetWord K ((active a).filter (keep (rates a)))
    (derived (active a) (rows a) (rankOf a)) (rankOf a)

theorem common_ne (K : Type) [Field K] (a : State) : common K a ≠ 0 := by
  rw [common,offsetWord,Ne,List.prod_eq_zero_iff]
  intro h
  obtain ⟨i,_,eq⟩ := List.mem_map.mp h
  exact pow_ne_zero _ (X_ne_zero _ ) eq

def Source (α : K) (a b : State) (cut : Poly) : Prop :=
  (Euler a b ∧ ∃ P, eulerForm α a = common K a * P ∧ Normal (rankOf a+2) P) ∨
  (∃ (l : Fac) (z : ℕ), z ∈ rebase (a.2.1,ratiosAt a.2.1 a.2.2.2.2.1 l) ∧
    active b = l.2.1 ∧ rankOf b = (decodeW z).1 ∧
    rows b = faceGrid a.2.1 (cleared (rankOf a) cut) l (decodeW z) ∧
    Normal ((decodeW z).1+2) (faceForm α a cut l (decodeW z)))

theorem graph (α : K) (b : State) : readP α (graphP (ask b)) =
    readP α (ask b).2.2.2.1.1 + X (rankOf b+1) := by
  rw [graphP,shiftP,read_append,read_atom]
  rfl

theorem firstLaw (α : K) (e : Euler a b)
    (field : fieldQ (ask b) = fieldQ (ask a)) :
    eulerForm α a = common K a * readP α (graphP (ask b)) := by
  have h := eulerLaw α e field
  rw [show offsetWord K (active b) (rows b) (rankOf b) = common K a by
    rw [e.2.2.1,e.2.2.2.2,e.1]; rfl] at h
  rw [graph,mul_add,h,e.1]
  rfl

theorem secondLaw (α : K) (field : fieldQ (ask b) = fieldQ (ask a))
    (l : Fac) (w : Witness) (act : active b = l.2.1) (len : rankOf b = w.1)
    (gr : rows b = faceGrid a.2.1 (cleared (rankOf a) cut) l w) :
    readP α (graphP (ask b)) = faceForm α a cut l w := by
  have base : readP α (ask b).2.2.2.1.1 =
      readP α (encodeGrid (fieldQ (ask b)) (active b) (coeffRows b) (rankOf b)) := rfl
  rw [graph,base,field,coeffRows,act,gr,len,read_grid]
  rfl

theorem source_iff (α : K) (tr : Track a b cut) :
    Source α a b cut ↔ Normal (dimQ (ask b)) (readP α (graphP (ask b))) := by
  change Source α a b cut ↔ Normal (rankOf b+2) _
  constructor
  · rintro (⟨e,P,eq,h⟩|⟨l,z,_,act,len,gr,h⟩)
    · have same := mul_left_cancel₀ (common_ne K a) ((firstLaw α e tr.1).symm.trans eq)
      rw [same,e.1]
      exact h
    rw [secondLaw α tr.1 l _ act len gr,len]
    exact h
  intro h
  rcases tr.2.2 with e|⟨l,_,_,act,_,z,ret,len,gr⟩
  · exact .inl ⟨e,_,firstLaw α e tr.1,by rwa [← e.1]⟩
  exact .inr ⟨l,z,ret,act,len,gr,by rwa [← secondLaw α tr.1 l _ act len gr,← len]⟩

def Visible (req : Required f b) (a : State) (cut : Poly) : Prop :=
  @Source (observed req).K (observed req).fld (observed req).α a b cut

def Simultaneous (req : Required f b) : Prop :=
  let o := observed req
  letI := o.fld
  ∃ n H, Uniform o.α (ask b) n H ∧ ∀ i < n, H i ≠ 0

theorem newResolution (req : Required f b) (tr : Track a b cut) (h : Visible req a cut) :
    Simultaneous req ∧ AtResolution req := by
  let o := observed req
  let := o.fld
  let := o.nf
  obtain ⟨n,H,uni,nz⟩ := resolve o.input.isolated o.input.boundedGraph rfl
    ((source_iff o.α tr).mp h)
  refine ⟨⟨n,H,uni,nz⟩,n,H,uni.1,?_⟩
  intro dom
  exact uni.2 _ _ (IsFractionRing.injective _ _)

theorem advances (hr : Partrec f) (hp : Positive f) (req : Required f b)
    (tr : Track a b cut) (h : Visible req a cut) :
    Simultaneous req ∧ AtResolution req ∧
    ∃ j', j' ∈ execute f (serve service) discriminant b := by
  obtain ⟨sim,res⟩ := newResolution req tr h
  exact ⟨sim,res,succeeds hr hp req res⟩

/-- A necessary failure of the integer separator test after every
nonzero translation, in the actual observed field. -/
def Blocked (req : Required f b) : Prop :=
  let o := observed req
  letI := o.fld
  let q := ask b
  ∀ (p : Fin (dimQ q)) (u : o.K), u ≠ 0 →
    ∃ (r : ℕ) (_ : Fin r) (G : Fin r → Lat (dimQ q)) (a : Fin r → o.K) (m : ℕ),
      R31Roots72.Apply.Expansion (readP o.α (graphP q)) p u G a m ∧ ¬ Separates p G

theorem obstruction (req : Required f b) (tr : Track a b cut) (h : ¬ Visible req a cut) :
    Blocked req := by
  let o := observed req
  let := o.fld
  let := o.nf
  intro p u nz
  obtain ⟨r,i,G,c,m,exp⟩ := R31Roots72.Apply.expand o.input p u
  exact ⟨r,i,G,c,m,exp,fun sep => h ((source_iff o.α tr).mpr
    ⟨r,i,p,u,G,c,nz,exp.2.1,exp.2.2.1,sep,exp.2.2.2.2⟩)⟩
end Separation

namespace Mixed
open Freeze (child3 parent3 frame3 index3)
open R31Faces66 (Power wt Dep Singular)
open R31Image68.Control (x xx y)
open R31Roots72 (dx form axisNN monAxisPower powerGraph)

def word3 (c : FieldCode) : Poly :=
  [([],emit c (mulF (intF 1) (intF 1))),
   ([0],emit c (mulF (intF 1) (intF 1))),
   ([1],emit c (mulF (intF 2) (intF (-1)))),
   ([1,1],emit c (mulF (intF 3) ([(0,1)],[(0,3)]))),
   ([2,3],emit c (mulF (intF 1) (intF 1)))]

def base : RingP ℚ := (X 1 - 1)^2 + X 0 + X 2 * X 3

theorem decoded {c : FieldCode} (hc : Isolates c 0) :
    (ask (child3 c)).2.2.2.1.1 = word3 c ∧ R31Query57.Good 3 (word3 c) ∧
    readP (0:ℚ) (word3 c) = base := by
  have coeff {p : Fr} {m : ℤ} (r : Reads 0 p (m : ℂ)) : (emit c p).eval (0:ℚ) = m := by
    apply (algebraMap ℚ ℂ).injective
    rw [cast_coeff,map_zero,map_intCast,(emit_spec hc r).1]
  have a := coeff (p := mulF (intF 1) (intF 1)) (m := 1) (by norm_num [Reads,mulF,intF,timesP,valP])
  have d := coeff (p := mulF (intF 2) (intF (-1))) (m := -2)
    (by norm_num [Reads,mulF,intF,timesP,valP])
  have e := coeff (p := mulF (intF 3) ([(0,1)],[(0,3)])) (m := 1)
    (by norm_num [Reads,mulF,intF,timesP,valP])
  refine ⟨rfl,?_,?_⟩
  · have pos {p : Fr} {m : ℤ} (r : Reads 0 p (m : ℂ)) := (emit_spec hc r).2.1
    have a' := pos (p := mulF (intF 1) (intF 1)) (m := 1) (by norm_num [Reads,mulF,intF,timesP,valP])
    have d' := pos (p := mulF (intF 2) (intF (-1))) (m := -2)
      (by norm_num [Reads,mulF,intF,timesP,valP])
    have e' := pos (p := mulF (intF 3) ([(0,1)],[(0,3)])) (m := 1)
      (by norm_num [Reads,mulF,intF,timesP,valP])
    simp [R31Query57.Good,word3]
    exact ⟨fun i j => a' (i,j),fun i j => d' (i,j),fun i j => e' (i,j),fun i j => a' (i,j)⟩
  simp [word3,R31Atlas59.readP,word_eval,a,d,e,base]
  rw [map_ofNat]
  ring

def exponents : Fin 4 → Lat 5 :=
  ![(2:ℤ) • axis 1,axis 0,axis 2 + axis 3,axis 4]

theorem separation : Separates 1 exponents := by
  let w : Fin 4 → Fin 5 → ℤ :=
    ![![-1,0,-1,0,-1],![1,0,0,0,0],![0,0,1,0,0],![0,0,0,0,1]]
  intro i
  refine ⟨if i = 0 then 1 else 0,1,w i,one_ne_zero,?_,?_⟩
  · fin_cases i <;> rfl
  intro j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_five,w,exponents,axis,Pi.single_apply]

theorem normal : Normal 5 (base + X 4) := by
  refine ⟨4,0,1,1,exponents,fun _ => 1,one_ne_zero,fun _ => one_ne_zero,?_,separation,?_⟩
  · intro i
    fin_cases i
    · exact smul_nonneg (by decide : (0:ℤ) ≤ 2) (axisNN 1)
    · exact axisNN 0
    · exact add_nonneg (axisNN 2) (axisNN 3)
    exact axisNN 4
  have plus : mono (dx (1:Fin 5) (1:ℚ)) (down (axis 2 + axis 3)) =
      mono (dx 1 (1:ℚ)) (down (axis (2:Fin 5))) *
      mono (dx 1 (1:ℚ)) (down (axis (3:Fin 5))) := by
    simp only [mono,R31Newton67.down,Pi.add_apply,Int.toNat_add (axisNN 2 _) (axisNN 3 _),
      pow_add,Finset.prod_mul_distrib]
  have sq := monAxisPower (1:Fin 5) 2 (dx 1 (1:ℚ))
  norm_num only [Nat.cast_ofNat] at sq
  rw [R31Roots72.form,Fin.sum_univ_four]
  simp only [map_one,one_mul]
  change _ = mono (dx (1:Fin 5) (1:ℚ)) (down ((2:ℤ) • axis 1)) +
    mono (dx (1:Fin 5) (1:ℚ)) (down (axis 0)) +
    mono (dx (1:Fin 5) (1:ℚ)) (down (axis 2 + axis 3)) +
    mono (dx (1:Fin 5) (1:ℚ)) (down (axis 4))
  rw [plus,sq]
  simp [R31Newton67.mono_axis,base,dx]

theorem unsplit {q : Request} (eq : readP (0:ℚ) q.2.2.2.1.1 = base) :
    ¬ R31Centres67.Arrangement (0:ℚ) q := by
  let u : ℕ → RingP ℚ := fun i => if i = 3 then 1 else X (Equiv.swap 0 1 i)
  have lin (i) : (u i).totalDegree ≤ 1 := by unfold u; split <;> simp
  have map : aeval u base = testBase := by simp [base,testBase,u,Equiv.swap_apply_def]
  rintro ⟨L,e,h⟩
  rw [eq] at e
  refine Control.noLines ⟨L.map (aeval u),by rw [← map,e,map_list_prod],?_⟩
  intro f hf
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
  exact R31Roots72.ReflectedExample.linear u lin p (h p hp).1

def mixed : Power := Finsupp.single 2 1 + Finsupp.single 3 1
def last : Power := Finsupp.single 4 1
def shifted : RingP ℚ := (X 0 - 1)^2 + X 1 + X 2 * X 3 + X 4

theorem faces : Singular (base + X 4) := by
  suffices Singular shifted by
    simpa [shifted,base,Equiv.swap_apply_def] using
      R31Children72.Example.singularRename (Equiv.swap 0 1) this
  let S : Finset Power := {0,x,xx}
  let w : ℕ → ℤ := fun i => if i = 0 then 0 else 1
  obtain ⟨hx,hh,hxy,hy,_,_,hyx,hyh,_⟩ := Control.separated
  have sep : mixed ≠ 0 ∧ mixed ≠ x ∧ mixed ≠ xx ∧ last ≠ 0 ∧ last ≠ x ∧ last ≠ xx := by
    repeat' apply And.intro
    all_goals
      intro h
      first
      | solve | simpa [mixed,last,x,xx,Finsupp.single_apply] using congrArg (fun e : Power => e 2) h
      | solve | simpa [mixed,last,x,xx,Finsupp.single_apply] using congrArg (fun e : Power => e 4) h
  obtain ⟨hm,hmx,hmh,hl,hlx,hlh⟩ := sep
  have cf (e : Power) :
      shifted.coeff e = (if xx = e then 1 else 0) - (if x = e then 1 else 0)
      - (if x = e then 1 else 0) + (if 0 = e then 1 else 0)
      + (if y = e then 1 else 0) + (if mixed = e then 1 else 0) + (if last = e then 1 else 0) := by
    have eq : shifted = X 0 * X 0 - X 0 - X 0 + 1 + X 1 + X 2 * X 3 + X 4 := by
      unfold shifted; ring
    rw [eq,show (1:RingP ℚ) = monomial 0 1 by rw [← C_apply,map_one]]
    simp only [R31Faces66.cadd,MvPolynomial.coeff_sub,X,monomial_mul_monomial,
      MvPolynomial.coeff_monomial,one_mul,← Control.multi,x,y,mixed,last]
    rfl
  have c0 : shifted.coeff 0 = 1 := by rw [cf];simp [hx,hh,hy,hm,hl]
  have c1 : shifted.coeff x = -2 := by rw [cf];norm_num [hxy.symm,hx.symm,hyx,hmx,hlx]
  have c2 : shifted.coeff xx = 1 := by rw [cf];simp [hxy,hh.symm,hyh,hmh,hlh]
  have sw (e) (he : e ∈ S) : wt w e = 0 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> simp [wt,w,x,xx]
  refine ⟨w,0,S,⟨0,by simp [S]⟩,?_,?_,sw,ℚ,inferInstance,RingHom.id ℚ,fun _ => 1,
    fun _ => one_ne_zero,?_⟩
  · intro e he
    apply mem_support_iff.mpr
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> norm_num [c0,c1,c2]
  · intro e he
    by_cases h : e ∈ S
    · exact ⟨(sw e h).ge,fun _ => h⟩
    have rest : e = y ∨ e = mixed ∨ e = last := by
      by_contra! hf
      simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at h
      apply mem_support_iff.mp he
      rw [cf]
      simp [Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2,hf.1.symm,hf.2.1.symm,hf.2.2.symm]
    rcases rest with rfl|rfl|rfl
    · simp [wt,w,y]
    · have mg : wt w mixed = 2 := by
        unfold wt mixed
        rw [Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]
        norm_num [w]
      rw [mg]
      exact ⟨by decide,fun h => (by decide : (2 : ℤ) ≠ 0) h |>.elim⟩
    · simp [wt,w,last]
  let u := fun e : Power => (RingHom.id ℚ) (shifted.coeff e) * e.prod (fun _ n => (1:ℚ) ^ n)
  have sum (v : Power → ℚ) : ∑ e ∈ S, v e = v 0 + (v x + v xx) := by
    simp [S,hx.symm,hh.symm,hxy]
  have val (e : Power) : u e = shifted.coeff e := by simp [u]
  change Dep S u
  constructor
  · rw [sum,val,val,val,c0,c1,c2];norm_num
  intro i
  rw [sum,val,val,val,c0,c1,c2,← Control.multi,Finsupp.add_apply,Finsupp.zero_apply,
    Nat.cast_zero,Nat.cast_add]
  ring

def valAt (u v : ℚ) : RingP ℚ →+* ℚ :=
  eval (fun i : ℕ => if i = 2 then u else if i = 3 then v else 0)

/-- Axis powers have zero mixed finite difference, even with arbitrary
coefficients, exponent and centre. Our opened component has difference one. -/
theorem notPower (p : Fin 5) (m : ℕ) (a : Fin 5 → ℚ) (b : ℚ) :
    base + X 4 ≠ powerGraph p m a b := by
  intro eq
  let g := base + X 4
  have mixedEq : valAt 1 1 g + valAt 0 0 g = valAt 1 0 g + valAt 0 1 g := by
    unfold g
    rw [eq,powerGraph,map_sum,map_sum,map_sum,map_sum,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i = p
    · by_cases e : i.val = 2
      · simp [h.symm,e,valAt]
      simp [h.symm,e,valAt,add_comm]
    by_cases e : i.val = 2
    · simp [h,e,valAt]
    simp [h,e,valAt,add_comm]
  norm_num [g,base,valAt] at mixedEq

/-- The component is opened from an actual bill. Neither a parent Path
nor a global solver is posited for this concrete grid. -/
theorem exampleOutside :
    ∃ c : FieldCode, let q := ask (child3 c)
      Isolates c 0 ∧ index3 c ∈ (Ready.run (planOf (billJob R31Children72.Freeze.node
        (frame3 c) [] 0 1))).2 ∧ child3 c ∈ openState (install (payload (false,index3 c))) ∧
      Track (parent3 c) (child3 c) [] ∧ dimQ q = 5 ∧
      (active (parent3 c)).toFinset.card = 5 ∧ (active (child3 c)).toFinset.card = 4 ∧
      readP (0:ℚ) (graphP q) = base + X 4 ∧ Singular (readP (0:ℚ) (graphP q)) ∧
      ¬ R31Centres67.Arrangement (0:ℚ) q ∧ ¬ Orbit (0:ℚ) q ∧
      (∀ p : Fin 5, ∀ m a b, readP (0:ℚ) (graphP q) ≠ powerGraph p m a b) ∧
      Source (0:ℚ) (parent3 c) (child3 c) [] ∧
      (∃ n H, Uniform (0:ℚ) q n H ∧ ∀ i < n, H i ≠ 0) ∧ Resolved (0:ℚ) q := by
  obtain ⟨c,hc,_⟩ := Freeze.legal
  obtain ⟨mem,op,tr,act,dim,_,out⟩ := Freeze.dimension c
  obtain ⟨code,good,read⟩ := decoded hc
  let q := ask (child3 c)
  have iso : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := by rw [map_zero];exact hc
  rw [← code] at good read
  have fit : Fits (dimQ q) (graphP q) := R31Atlas59.graph_fits (r := 3) dim good
  have eq : readP (0:ℚ) (graphP q) = base + X 4 := by
    rw [graphP,shiftP,read_append,read_atom,dim,read]
  have shape : Normal 5 (readP (0:ℚ) (graphP q)) := eq.symm ▸ normal
  have src := (source_iff (0:ℚ) tr).mpr shape
  obtain ⟨n,H,uni,nz⟩ := resolve iso fit dim shape
  refine ⟨c,hc,mem,op,tr,dim,(show [0,1,2,3,4].toFinset.card = 5 by decide),
    (show [1,2,3,4].toFinset.card = 4 by decide),eq,eq.symm ▸ faces,unsplit read,out,
    fun p m a b => by rw [eq];exact notPower p m a b,src,⟨n,H,uni,nz⟩,n,H,uni.1,?_⟩
  intro dom
  exact uni.2 _ _ (IsFractionRing.injective _ _)
end Mixed

section Residue

/-- Preserve the actual call, including the pre-answer recipe witness,
the entire return (not just its cut), and the very same bill and track. -/
def Call (f : Solver) (t : Tag) (j : Job) (b a : State) (q : Request)
    (h : Recipes) (ret : Ret) (Δ : ℕ) : Prop :=
  a ∈ openState (install (payload t)) ∧ Required f a ∧ q = ask a ∧ h ∈ service q ∧
  (∃ u, verify q u = true ∧ h = extract q u) ∧
  ret ∈ f (R31Effective.Code.packet (fill q h)) ∧ Δ ∈ discriminant a.2.1 ∧
  j = readBill a ret Δ ∧ Track a b ret.1.2

def Derivative (a b : State) (_ : Poly) : Prop :=
  Euler a b ∧ dimQ (ask b) = dimQ (ask a) ∧
    (active b).toFinset.card < (active a).toFinset.card

def Restriction (a b : State) (cut : Poly) : Prop :=
  FaceData a b cut ∧ Face a b cut ∧ dimQ (ask b) < dimQ (ask a) ∧
    rankOf b < (active b).toFinset.card

theorem actual (edge : Installed f t j b) {i : ℕ} (mem : i ∈ (Ready.run (planOf j)).2)
    (op : b ∈ openState (install (payload (false,i)))) :
    ∃ a q h ret Δ, Call f t j b a q h ret Δ ∧
      (Derivative a b ret.1.2 ∨ Restriction a b ret.1.2) := by
  obtain ⟨a,ha,req,h,hh,ret,hr,Δ,hΔ,eq,tr⟩ := edge
  obtain ⟨_,_,_,_,u,ok,he,_⟩ := exact_request hh
  refine ⟨a,ask a,h,ret,Δ,⟨ha,req,rfl,hh,⟨u,ok,he⟩,hr,hΔ,eq,tr⟩,?_⟩
  rw [eq] at mem
  rcases splitBill req ret.1.2 Δ ret.2.toNat i mem op with e|face
  · exact .inl ⟨e,congrArg (·+2) e.1,Finset.card_lt_card e.2.2.2.1⟩
  exact .inr ⟨face,faceDrop req face⟩

theorem noLowFace (h : Restriction a b cut) (hi : 4 ≤ dimQ (ask b)) :
    5 ≤ dimQ (ask a) ∧ 3 ≤ (active b).toFinset.card := by
  have drop := h.2.2.1
  have short := h.2.2.2
  have dim : dimQ (ask b) = rankOf b + 2 := rfl
  omega

/-- At the original four-dimensional threshold only a derivative can
come from a parent of dimension at most four, or leave two labels. -/
theorem forcedEuler (edge : Installed f t j b) {i : ℕ}
    (mem : i ∈ (Ready.run (planOf j)).2)
    (op : b ∈ openState (install (payload (false,i)))) (hi : 4 ≤ dimQ (ask b)) :
    ∃ a q h ret Δ, Call f t j b a q h ret Δ ∧
      (dimQ (ask a) ≤ 4 ∨ (active b).toFinset.card ≤ 2 → Derivative a b ret.1.2) := by
  obtain ⟨a,q,h,ret,Δ,call,alt⟩ := actual edge mem op
  refine ⟨a,q,h,ret,Δ,call,fun low => alt.resolve_right fun face => ?_⟩
  obtain ⟨x,y⟩ := noLowFace face hi
  omega

def Remains (branch : State → State → Poly → Prop) : Prop :=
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
        ¬ R31Roots72.RectCase req → R31Roots72.Apply.Obstruction req → False

def Outstanding : Prop := Remains Derivative ∧ Remains Restriction

theorem restrictTo (h : Freeze.Target) (branch : State → State → Poly → Prop) :
    Remains branch := by
  intro f hr hp t path j job i mem b op aw stuck req bad sq high ns nm inst card np
  exact fun _ _ _ _ _ _ _ _ _ _ _ _ =>
    h f hr hp t path j job i mem b op aw stuck req bad sq high ns nm inst card np

theorem discharge (left : Outstanding) : Freeze.Target := by
  intro f hr hp t path j job i mem b op aw stuck req bad sq high ns nm inst card np
  obtain ⟨a,q,h,ret,Δ,call,alt⟩ := actual inst mem op
  have tr : Track a b ret.1.2 := call.2.2.2.2.2.2.2.2
  have invisible : ¬ Visible req a ret.1.2 := fun hit => stuck (advances hr hp req tr hit).2.2
  have block := obstruction req tr invisible
  have no : ¬ AtResolution req := fun res => stuck (succeeds hr hp req res)
  have display : ¬ R31Roots72.Display req := fun hit => no (R31Roots72.atDisplay req hit)
  have rect : ¬ R31Roots72.RectCase req := fun hit => no (R31Roots72.atRect req hit)
  have needed := R31Roots72.Apply.necessary req no
  rcases alt with e|face
  · exact left.1 f hr hp t path j job i mem b op aw stuck req bad sq high ns nm inst card np
      a q h ret Δ call e invisible block display rect needed
  exact left.2 f hr hp t path j job i mem b op aw stuck req bad sq high ns nm inst card np
    a q h ret Δ call face invisible block display rect needed

theorem exactSplit : R31Children72.Residual ↔ Outstanding :=
  ⟨fun h => ⟨restrictTo h _,restrictTo h _⟩,discharge⟩
end Residue
end R31Installed76
end
