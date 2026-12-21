import R31Children72Freeze

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Children72
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Successors57 hiding Request
open R31Faces66 (Bad)
open R31Repair67 (Sq)
open R31Centres67 (Split)
open R31Image68 R31Histories70 MvPolynomial
open R31Model69 (scalar column poly)
open R31Resolve71 (Matches Elsewhere)
variable {K F A : Type} [Field K] [Field F] [CommRing A] {σ : K →+* ℂ}
  {α : K} {q u : Request} {d n : ℕ} {f : Solver} {a b : State}

section Installation
def active (a : State) := a.1.2.1
def rankOf (a : State) := a.2.2.2.2.1.length
def rows (a : State) := a.2.2.2.2.2.2
def coeffRows (a : State) := translate (active a) (rows a) (rankOf a)
def rates (a : State) := weights (active a) (rows a) (rankOf a)

def Euler (a b : State) : Prop :=
  rankOf b = rankOf a ∧ b.1.1 = a.1.1 ∧
  active b = (active a).filter (keep (rates a)) ∧
  (active b).toFinset ⊂ (active a).toFinset ∧
  rows b = derived (active a) (rows a) (rankOf a)

def Face (a b : State) (cut : Poly) : Prop :=
  let s := cleared (rankOf a) cut
  ∃ l : Fac, l.1 ∈ a.1.1 ∧ b.1.1.toFinset = a.1.1.toFinset.erase l.1 ∧
    active b = l.2.1 ∧ (active b).toFinset ⊂ (labels a.2.1 s).toFinset ∧
    ∃ j ∈ rebase (R31Successors57.query
      (request a.2.1 a.2.2.2.2.1 a.2.2.1.length a.2.2.2.2.2.1 s l)),
      rankOf b = (decodeW j).1 ∧ rows b = faceGrid a.2.1 s l (decodeW j)

def Track (a b : State) (cut : Poly) : Prop :=
  fieldQ (ask b) = fieldQ (ask a) ∧ b.2.2.1 = a.2.2.1 ∧
    (Euler a b ∨ Face a b cut)

theorem filterDrop (req : Required f a) :
    ((active a).filter (keep (rates a))).toFinset ⊂ (active a).toFinset := by
  obtain ⟨_,hn,K,fld,nf,σ,α,z,c,o,n,amb,V,v,p,d,G,r,g,_,hx,_⟩ := req
  have ca := hx.2.2.2.2.2.2.2.1
  obtain ⟨_,_,⟨i,hi,hz⟩,_⟩ := weights_spec ca (many ca.1 hn)
  have h : weight (rates a) i = 0 := by
    unfold rates rankOf
    rw [hx.2.2.2.2.2.1.1]
    exact hz
  refine ⟨fun _ m => List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp m)).1,?_⟩
  intro sub
  have nz := (List.mem_filter.mp (List.mem_toFinset.mp (sub (List.mem_toFinset.mpr hi)))).2
  simp [keep,h] at nz

theorem pickedSub {x : Node} {L : List ℕ} {T : R31Producer57.Tests} {k : ℕ} {l : Fac}
    (h : l ∈ picked x L T k) : l.1 ∈ x.1 ∧ l.2.1.toFinset ⊂ L.toFinset := by
  obtain ⟨⟨w,u⟩,hw,rfl⟩ := List.mem_map.mp h
  obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hw)
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp hm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨_,win⟩ := List.mem_filter.mp hi
  simp only [wins,Bool.and_eq_true,List.any_eq_true] at win
  obtain ⟨j,hj,lt⟩ := win.2
  refine ⟨hv,fun _ m => List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp m)).1,?_⟩
  intro sub
  have miss := (List.mem_filter.mp (List.mem_toFinset.mp (sub (List.mem_toFinset.mpr hj)))).2
  change (!ltAt T v j i) = true at miss
  rw [lt] at miss
  contradiction

theorem unpackBill (req : Required f a) (cut : Poly) (Δ C₀ i : ℕ)
    (hi : i ∈ (Ready.run (planOf (billJob a.1 a.2 cut Δ C₀))).2)
    (op : b ∈ openState (install (payload (false,i)))) : Track a b cut := by
  let x := cache a.1 a.2 cut
  let s := cleared (rankOf a) cut
  let j := billJob a.1 a.2 cut Δ C₀
  let T := j.2.2.2.2.2.1
  let k := j.2.2.2.2.2.2.1.1
  change i ∈ Encodable.encode (diff x (rates a)) ::
    (picked x (labels a.2.1 s) T k).map (fun l => Encodable.encode (Ready.restrict x l)) at hi
  rcases List.mem_cons.mp hi with rfl|m
  · rw [(open_child _).1] at op
    unfold x at op
    rw [euler_restore] at op
    have e := Part.mem_unique op (Part.mem_map _ (Part.mem_some _))
    subst b
    exact ⟨rfl,rfl,.inl ⟨rfl,rfl,rfl,filterDrop req,rfl⟩⟩
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp m
  obtain ⟨inX,sub⟩ := pickedSub hl
  rw [(open_child _).1] at op
  unfold x at op
  rw [face_restore a.1 a.2 cut l inX] at op
  let r := request a.2.1 a.2.2.2.2.1 a.2.2.1.length a.2.2.2.2.2.1 s l
  obtain ⟨dom,eq⟩ := op
  let z := (rebase (R31Successors57.query r)).get dom
  subst b
  refine ⟨rfl,rfl,.inr ⟨l,inX,Ready.erase x l,rfl,sub,z,⟨dom,rfl⟩,?_,rfl⟩⟩
  change (generators a.2.1 (R31Successors57.query r).2 (decodeW z)).length = _
  simp [generators]

/-- Decompose the actual successful call. Keep its input, cut, price and disc. -/
def Installed (f : Solver) (t : Tag) (j : Job) (b : State) : Prop :=
  ∃ a ∈ openState (install (payload t)), Required f a ∧
    ∃ h ∈ service (ask a), ∃ ret ∈ f (R31Effective.Code.packet (fill (ask a) h)),
    ∃ Δ ∈ discriminant a.2.1, j = readBill a ret Δ ∧ Track a b ret.1.2

theorem installedEdge (hr : Partrec f) (hp : Positive f) {t : Tag}
    (path : R31Roots57.Path f (serve service) discriminant t) {j : Job}
    (job : j ∈ runOnce f (serve service) discriminant (install (payload t)))
    {i : ℕ} (mem : i ∈ (Ready.run (planOf j)).2)
    (op : b ∈ openState (install (payload (false,i)))) : Installed f t j b := by
  obtain ⟨a,ha,ex⟩ := Part.mem_bind_iff.mp job
  change j ∈ execute f (serve service) discriminant a at ex
  cases hn : alone a.1.2.1 with
  | true =>
    simp only [R31Walk57.execute,hn,Bool.cond_true] at ex
    have eq := Part.mem_unique ex (Part.mem_some _)
    subst j
    exact (List.not_mem_nil mem).elim
  | false =>
    have req := (R31General64.domain_iff hr hp a).mpr ⟨⟨t,path,ha⟩,hn⟩
    simp only [R31Walk57.execute,hn,Bool.cond_false] at ex
    obtain ⟨ret,ans,pay⟩ := Part.mem_bind_iff.mp ex
    obtain ⟨u,hu,hit⟩ := Part.mem_bind_iff.mp ans
    obtain ⟨hu,eu⟩ := hu
    obtain ⟨hd,ed⟩ := pay
    subst u
    subst j
    exact ⟨a,ha,req,_,⟨hu,rfl⟩,ret,hit,_,⟨hd,rfl⟩,rfl,unpackBill req _ _ _ i mem op⟩
end Installation

section Support
def offsetWord (K : Type) [Field K] (s : List ℕ) (t : Grid) (r : ℕ) : RingP K :=
  ((List.range r).map fun j => (X (j+1) : RingP K) ^ (bottom s t j).natAbs).prod

theorem translateAxis {s : List ℕ} {i j r : ℕ} (t : Grid)
    (hi : i ∈ s) (hj : j < r) :
    atAxis (translate s t r) i j = shifted s t i j := by
  rw [atAxis,R31Successors57.translate,line_spec hi]
  simp [R31Finite57.coord,hj]

theorem lettersProd (t : Grid) (r i : ℕ) :
    ((letters t r i).map (X (R := K))).prod =
      ((List.range r).map fun j => (X (j+1) : RingP K) ^ (atAxis t i j).natAbs).prod := by
  simp [letters,List.flatMap_def,List.map_flatten,List.prod_flatten,
    List.map_map,Function.comp_def,times_eq]

theorem translatedBase (α : K) (c : FieldCode) (s : List ℕ) (t : Grid) (r : ℕ)
    (pos : ∀ i ∈ s, ∀ j < r, 0 ≤ atAxis t i j) :
    offsetWord K s t r * readP α (encodeGrid c s (translate s t r) r) =
      readP α (encodeGrid c s t r) := by
  rw [read_grid,read_grid,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have mem := List.mem_toFinset.mp hi
  have ne : s.toFinset.Nonempty := ⟨i,hi⟩
  have mon : offsetWord K s t r * ((letters (translate s t r) r i).map X).prod =
      ((letters t r i).map (X (R := K))).prod := by
    rw [lettersProd,lettersProd,offsetWord,← List.prod_toFinset _ List.nodup_range,
      ← List.prod_toFinset _ List.nodup_range,← List.prod_toFinset _ List.nodup_range,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have lt := List.mem_range.mp (List.mem_toFinset.mp hj)
    obtain ⟨nn,m,hm,zero⟩ := lowest s t j ne
    have h := nn i mem
    have h' := pos m hm j lt
    rw [translateAxis t mem lt,← pow_add]
    unfold shifted at *
    congr 1
    omega
  simp only [termsAt,R31Atlas59.readP,line_translate s t r i mem,List.map_map,
    Function.comp_def,word_eval,List.map_append,List.prod_append,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  rw [← mon]
  ring

theorem eulerLaw (α : K) (e : Euler a b)
    (field : fieldQ (ask b) = fieldQ (ask a)) :
    offsetWord K (active b) (rows b) (rankOf b) * readP α (ask b).2.2.2.1.1 =
      readP α (ask a).2.2.2.1.2 := by
  change _ * readP α (encodeGrid (fieldQ (ask b)) (active b) (coeffRows b) (rankOf b)) =
    readP α (encodeGrid (fieldQ (ask a)) ((active a).filter (keep (rates a)))
      (derived (active a) (rows a) (rankOf a)) (rankOf a))
  obtain ⟨len,_,act,_,grid⟩ := e
  have pos : ∀ i ∈ active b, ∀ j < rankOf b, 0 ≤ atAxis (rows b) i j := by
    intro i hi j hj
    rw [act] at hi
    have m := (List.mem_filter.mp hi).1
    rw [len] at hj
    rw [grid,atAxis,derived,multiply,line_spec m]
    change 0 ≤ atAxis (translate (active a) (rows a) (rankOf a)) i j
    rw [translateAxis _ m hj]
    exact (lowest _ _ _ ⟨i,List.mem_toFinset.mpr m⟩).1 i m
  rw [field,coeffRows,translatedBase _ _ _ _ _ pos,grid,act,len]

/-- The restored face reads the coefficients of the cleared cut in its new basis. -/
def Expansion (α : K) (a b : State) (cut : Poly) : Prop :=
  let s := cleared (rankOf a) cut
  ∃ l : Fac, l.1 ∈ a.1.1 ∧ b.1.1.toFinset = a.1.1.toFinset.erase l.1 ∧
    active b = l.2.1 ∧ (active b).toFinset ⊂ (labels a.2.1 s).toFinset ∧
    ∃ w : Witness, dimQ (ask b) = w.1+2 ∧
      readP α (ask b).2.2.2.1.1 = ∑ i ∈ l.2.1.toFinset,
        readP α (termsAt a.2.1 (translate l.2.1 (faceGrid a.2.1 s l w) w.1) w.1 i)

theorem alternatives (α : K) {cut : Poly} (tr : Track a b cut) :
    fieldQ (ask b) = fieldQ (ask a) ∧
    ((Euler a b ∧ dimQ (ask b) = dimQ (ask a) ∧
      offsetWord K (active b) (rows b) (rankOf b) * readP α (ask b).2.2.2.1.1 =
        readP α (ask a).2.2.2.1.2) ∨ Expansion α a b cut) := by
  obtain ⟨field,_,h⟩ := tr
  refine ⟨field,?_⟩
  rcases h with e|face
  · exact .inl ⟨e,congrArg (· + 2) e.1,eulerLaw α e field⟩
  obtain ⟨l,h,er,act,sub,j,_,dim,gr⟩ := face
  right
  refine ⟨l,h,er,act,sub,decodeW j,congrArg (· + 2) dim,?_⟩
  change readP α (encodeGrid (fieldQ (ask b)) (active b) (coeffRows b) (rankOf b)) = _
  rw [field,coeffRows,act,gr,dim,read_grid]
  rfl

theorem noSingleton (req : Required f b) : 1 < (active b).toFinset.card := by
  obtain ⟨_,hn,K,fld,nf,σ,α,z,c,o,n,amb,V,v,p,d,G,r,g,fixd,hx,_⟩ := req
  exact many hx.2.2.2.2.2.2.2.1.1 hn
end Support

section Torus
/-- Permutation and diagonal action on the bounded affine variables. -/
structure Action (K : Type) [Field K] (d : ℕ) where
  p : Equiv.Perm ℕ
  bound : ∀ i, p i < d ↔ i < d
  w : ℕ → Kˣ

namespace Action
def back (s : Action K d) : Action K d where
  p := s.p.symm
  bound i := by simpa using (s.bound (s.p.symm i)).symm
  w i := (s.w (s.p.symm i))⁻¹

def idx (s : Action K d) : ℕ → ℕ
  | 0 => 0
  | i+1 => s.p i + 1
def factor (s : Action K d) : ℕ → Kˣ
  | 0 => 1
  | i+1 => s.w i

theorem idxLt (s : Action K d) (i : ℕ) : s.idx i < d+1 ↔ i < d+1 := by
  cases i <;> simp [idx,s.bound]
theorem right (s : Action K d) (i : ℕ) : s.idx (s.back.idx i) = i := by
  cases i <;> simp [idx,back]
end Action

theorem colUnit (hq : Isolates (fieldQ q) (σ α)) (i : ℕ) (hi : i < dimQ q+1) :
    IsUnit (column α q i) := by
  cases i with
  | zero => rw [R31Resolve71.columnZero];exact isUnit_one
  | succ i =>
    let π := (Ideal.Quotient.mk (rel α q)).comp (trim K (dimQ q+1))
    have z : π (readP α (torusEq q)) = 0 := by
      rw [RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem]
      change inc (trim K (dimQ q+1) (readP α (torusEq q))) ∈ ideal α [torusEq q]
      have e : inc (trim K (dimQ q+1) (readP α (torusEq q))) = readP α (torusEq q) := by
        rw [R31Construct62.torus_read hq]
        simp only [inc,trim,map_sub,map_mul,map_one,eval₂Hom_X',lt_add_one,
          dite_true,rename_X]
        congr 1
        unfold productX
        rw [map_list_prod,List.map_map,map_list_prod,List.map_map]
        congr 1
        apply congrArg List.prod
        apply List.map_congr_left
        intro j hj
        simp [(List.mem_range.mp hj).le]
      rw [e]
      exact gen α List.mem_cons_self
    rw [R31Construct62.torus_read hq,map_sub,map_one,sub_eq_zero] at z
    have h : X i ∣ productX K (dimQ q) :=
      List.dvd_prod (List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_of_succ_lt_succ hi),rfl⟩)
    exact isUnit_of_dvd_one (z ▸ map_dvd π (dvd_mul_of_dvd_left h (X (dimQ q))) :
      π (X i) ∣ 1)

/-- Send the spare variable to the inverse of the entire new head product. -/
theorem liftHead (hu : Isolates (fieldQ u) (σ α)) (c : K →+* A) (z : ℕ → A)
    (unit : ∀ i < dimQ u, IsUnit (z i)) :
    ∃ e : Laurent α u →+* A, (∀ a, e (scalar α u a) = c a) ∧
      ∀ i < dimQ u, e (column α u (i+1)) = z i := by
  have h : IsUnit (((List.range (dimQ u)).map z).prod) := by
    apply List.prod_isUnit
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact unit _ (List.mem_range.mp hi)
  obtain ⟨b,hb⟩ := h.exists_right_inv
  let g := eval₂Hom c (fun i => if i = dimQ u then b else z i)
  have prod : g (productX K (dimQ u)) = ((List.range (dimQ u)).map z).prod := by
    rw [productX,map_list_prod,List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i hi => by
      simp [g,(List.mem_range.mp hi).ne])
  have le : ideal α [torusEq u] ≤ RingHom.ker g := by
    apply (below_ideal _ _ _).mpr
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [RingHom.mem_ker,R31Construct62.torus_read hu,map_sub,map_mul,map_one,prod]
    simp [g,hb]
  let e := Ideal.Quotient.lift (rel α u) (g.comp (R31Repair67.SmallInc K (dimQ u+1)))
    (fun _ m => RingHom.mem_ker.mp (le m))
  refine ⟨e,?_,?_⟩
  · intro a
    change g (inc (C a : Small K (dimQ u+1))) = _
    simp [inc,g]
  intro i hi
  change g (inc (trim K (dimQ u+1) (coordP K (i+1)))) = _
  simp [inc,trim,g,coordP,hi.le,hi.ne]

theorem headExt (hu : Isolates (fieldQ u) (σ α)) (e : Laurent α u →+* Laurent α u)
    (sc : ∀ c, e (scalar α u c) = scalar α u c)
    (cols : ∀ i < dimQ u, e (column α u (i+1)) = column α u (i+1)) :
    ∀ x, e x = x := by
  have fixed (p : R31Atlas59.Small K (dimQ u)) : e (poly α u p) = poly α u p := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa [poly,scalar] using sc c
    | add x y a b => rw [map_add,map_add,a,b]
    | mul_X x i ih =>
      rw [map_mul,map_mul,ih]
      have h : poly α u (X i) = column α u (i.val+1) := by
        simp [poly,R31Model69.column,trim,coordP]
        rfl
      rw [h,cols i i.isLt]
  intro x
  obtain ⟨a,b,unit,eq⟩ := clearOne hu x
  apply unit.mul_right_inj.mp
  have mapped := congrArg e eq
  rw [fixed,map_mul,fixed] at mapped
  exact mapped.symm.trans eq

theorem actionMap (hu : Isolates (fieldQ u) (σ α)) (hq : Isolates (fieldQ q) (σ α))
    (du : dimQ u = d) (dq : dimQ q = d) (s : Action K d) :
    ∃ e : Laurent α u →+* Laurent α q, (∀ a, e (scalar α u a) = scalar α q a) ∧
      ∀ i < d+1, e (column α u i) =
        scalar α q (s.factor i) * column α q (s.idx i) := by
  obtain ⟨e,sc,cols⟩ := liftHead hu (scalar α q)
    (fun i => scalar α q (s.w i) * column α q (s.p i+1))
    (fun i hi => ((s.w i).isUnit.map _).mul (colUnit hq _ (by
      rw [dq];exact Nat.succ_lt_succ ((s.bound i).mpr (du ▸ hi)))))
  refine ⟨e,sc,?_⟩
  rintro (_|i) hi
  · simp [Action.idx,Action.factor,R31Resolve71.columnZero]
  exact cols i (by omega)

theorem torusAction (hu : Isolates (fieldQ u) (σ α)) (hq : Isolates (fieldQ q) (σ α))
    (du : dimQ u = d) (dq : dimQ q = d) (s : Action K d) :
    ∃ e : Laurent α u →+* Laurent α q, Function.Injective e ∧
      (∀ a, e (scalar α u a) = scalar α q a) ∧
      ∀ i < d+1, e (column α u i) =
        scalar α q (s.factor i) * column α q (s.idx i) := by
  obtain ⟨e,sc,col⟩ := actionMap hu hq du dq s
  obtain ⟨r,rs,rc⟩ := actionMap hq hu dq du s.back
  refine ⟨e,?_,sc,col⟩
  have inv : Function.LeftInverse r e := by
    apply headExt hu (r.comp e) (fun a => by rw [RingHom.comp_apply,sc,rs])
    intro i hi
    have lt : i+1 < d+1 := by omega
    rw [RingHom.comp_apply,col _ lt,map_mul,rs,rc _ ((s.idxLt _).mpr lt),← mul_assoc,← map_mul]
    simp [Action.idx,Action.factor,Action.back]
  exact inv.injective
end Torus

section Boundary
/-- Dehomogenize only after checking the leading column. This identity
keeps the syntactic degree, even if the highest coefficients cancel. -/
theorem dehom (α : K) (v : Pivot) (r : RingP K →+* F) (y : ℕ → F)
    (col : ∀ j < dimQ q+1, r (X (slot q (v.1,j))) = y j)
    (nz : y 0 ≠ 0) (fit : Fits (dimQ q) (graphP q)) :
    r (readP α (graphHom q v)) = y 0 ^ degreeP (graphP q) *
      eval₂Hom (r.comp C) (fun i => y (i+1) / y 0) (readP α (graphP q)) := by
  have word (w : Words) (hw : ∀ i ∈ w, i < dimQ q) :
      (w.map (fun i => r (X (slot q (v.1,i+1))))).prod =
        y 0 ^ w.length * (w.map fun i => y (i+1) / y 0).prod := by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons,List.prod_cons,col _ (Nat.succ_lt_succ (hw i List.mem_cons_self)),
        ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)),List.length_cons,pow_succ,
        List.map_cons,List.prod_cons]
      field_simp
  simp only [graphHom,R31Atlas59.readP,map_list_sum,List.map_map,
    Function.comp_def,word_eval,map_mul,map_list_prod,eval₂Hom_X',eval₂Hom_C,
    RingHom.comp_apply,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  simp only [List.map_append,List.prod_append,List.map_replicate,
    List.prod_replicate,List.map_map,Function.comp_def,col 0 (Nat.succ_pos _),
    word a.1 (fit _ ha).1]
  have pow := (pow_add (y 0) (degreeP (graphP q)-a.1.length) a.1.length).symm
  rw [Nat.sub_add_cancel (degree_ge ha)] at pow
  rw [← pow]
  ring

def Vanishes (α : K) (q : Request) (ι : K →+* F) (x : ℕ → F) : Prop :=
  eval₂Hom ι x (readP α (graphP q)) = 0

theorem testPrime [Algebra K A] (hq : Isolates (fieldQ q) (σ α))
    (fit : Fits (dimQ q) (graphP q)) (v : Pivot) (D : ℕ → A) (P : Ideal A) [P.IsPrime]
    (τ : A →+* F) (ker : ∀ x, τ x = 0 ↔ x ∈ P) :
    R31Histories70.support α q v D P ↔ (∃ i < dimQ q+1, τ (D i) = 0) ∨
      Vanishes α q (τ.comp (algebraMap K A)) (fun i => τ (D (i+1)) / τ (D 0)) := by
  let π : RingP K →+* A := eval₂Hom (algebraMap K A) (fun i => D (i % (dimQ q+1)))
  let r := τ.comp π
  have col (j) (hj : j < dimQ q+1) : r (X (slot q (v.1,j))) = τ (D j) := by
    simp [r,π,slot,Nat.mod_eq_of_lt hj]
  have sc : r.comp C = τ.comp (algebraMap K A) := by
    ext c
    simp [r,π]
  have original : R31Histories70.support α q v D P ↔ r (readP α (boundary q v)) = 0 := by
    rw [show r (readP α (boundary q v)) = τ (π (readP α (boundary q v))) from rfl,ker]
    exact (true_support hq v (P.comap π) inferInstance).symm
  rw [original,R31Recipes58.boundary,read_mul hq,map_mul,mul_eq_zero,rowProduct hq,List.prod_eq_zero_iff]
  have hit : 0 ∈ ((List.range (dimQ q+1)).map fun j => r (X (slot q (v.1,j)))) ↔
      ∃ i < dimQ q+1, τ (D i) = 0 := by
    rw [List.mem_map]
    simp only [List.mem_range]
    exact exists_congr fun i => and_congr_right fun hi => by rw [col i hi]
  rw [hit]
  by_cases h : ∃ i < dimQ q+1, τ (D i) = 0
  · exact iff_of_true (.inl h) (.inl h)
  have nz : τ (D 0) ≠ 0 := fun eq => h ⟨0,Nat.succ_pos _,eq⟩
  rw [dehom α v r (fun i => τ (D i)) col nz fit,sc,mul_eq_zero,
    or_iff_right (pow_ne_zero _ nz)]
  rfl
end Boundary

section Transport
/-- Compare vanishing on the torus, before choosing a prime, pivot or tuple.
No restriction on the number of coded terms or their padding. -/
def SameZeros (α : K) (u q : Request) (s : Action K d) : Prop :=
  ∀ (L : Type) [Field L] (ι : K →+* L) (x y : ℕ → L),
    (∀ i < d, x i ≠ 0) → (∀ i < d, y i = ι (s.w i) * x (s.p i)) →
      (Vanishes α u ι y ↔ Vanishes α q ι x)

def ratio (s : Action K d) (i j : ℕ) : K := (s.factor i : K) / (s.factor j : K)

theorem ratioNe (s : Action K d) (i j : ℕ) : ratio s i j ≠ 0 :=
  div_ne_zero (s.factor i).ne_zero (s.factor j).ne_zero

theorem transportSupport [Algebra K A]
    (hu : Isolates (fieldQ u) (σ α)) (hq : Isolates (fieldQ q) (σ α))
    (fu : Fits (dimQ u) (graphP u)) (fq : Fits (dimQ q) (graphP q))
    (du : dimQ u = d) (dq : dimQ q = d) {s : Action K d} (same : SameZeros α u q s)
    (v v' : Pivot) (B D : ℕ → A)
    (cols : ∀ i < d+1, B i = algebraMap K A (ratio s i v.2) * D (s.idx i))
    (P : Ideal A) [P.IsPrime] :
    R31Histories70.support α u v B P ↔ R31Histories70.support α q v' D P := by
  let L := FractionRing (A ⧸ P)
  let τ := (algebraMap (A ⧸ P) L).comp (Ideal.Quotient.mk P)
  let ι := τ.comp (algebraMap K A)
  have ker (x) : τ x = 0 ↔ x ∈ P := by
    rw [RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem]
  rw [testPrime hu fu v B P τ ker,testPrime hq fq v' D P τ ker,du,dq]
  have transfer (i) (hi : i < d+1) :
      τ (B i) = ι (ratio s i v.2) * τ (D (s.idx i)) := by rw [cols _ hi,map_mul];rfl
  have axis (i) (hi : i < d+1) : τ (B i) = 0 ↔ τ (D (s.idx i)) = 0 := by
    rw [transfer i hi,mul_eq_zero,or_iff_right ((map_ne_zero_iff ι ι.injective).mpr (ratioNe _ _ _))]
  have eq : (∃ i < d+1, τ (B i) = 0) ↔ ∃ i < d+1, τ (D i) = 0 := by
    constructor
    · rintro ⟨i,hi,z⟩
      exact ⟨s.idx i,(s.idxLt _).mpr hi,(axis i hi).mp z⟩
    rintro ⟨i,hi,z⟩
    have h := (s.back.idxLt i).mpr hi
    exact ⟨_,h,(axis _ h).mpr (by rw [s.right,z])⟩
  rw [eq]
  by_cases hit : ∃ i < d+1, τ (D i) = 0
  · exact iff_of_true (.inl hit) (.inl hit)
  have nz (i) (hi : i < d+1) : τ (D i) ≠ 0 := fun z => hit ⟨i,hi,z⟩
  refine or_congr Iff.rfl (same L ι _ _ (fun i hi =>
    div_ne_zero (nz _ (Nat.succ_lt_succ hi)) (nz _ (Nat.succ_pos _))) ?_)
  intro i hi
  rw [transfer _ (Nat.succ_lt_succ hi),transfer 0 (Nat.succ_pos _)]
  simp only [ratio,Action.idx,Action.factor,Units.val_one,map_div₀,map_one]
  have nu := (map_ne_zero_iff ι ι.injective).mpr (s.factor v.2).ne_zero
  simp only [Action.factor] at nu
  rw [mul_div_mul_comm,div_div_div_cancel_right₀ nu,div_one]

theorem sameRange [Algebra K F] {t : Laurent α q →+* F} {g : Laurent α u →+* F}
    (du : dimQ u = d) (dq : dimQ q = d) (s : Action K d)
    {H : ℕ → Laurent α u} {G : ℕ → Laurent α q}
    (row : ∀ i, g (H i) = t (G i))
    (col : ∀ i < d+1, g (column α u i) =
      algebraMap K F (s.factor i) * t (column α q (s.idx i)))
    (n i j : ℕ) (hj : j < d+1) :
    let e := pairMap g n H (i,j)
    let z := pairMap t n G (i,s.idx j)
    e.range = z.range ∧ ∀ k < d+1, e (colVar K n (dimQ u+1) k) =
      algebraMap K F (ratio s k j) * z (colVar K n (dimQ q+1) (s.idx k)) := by
  intro e z
  have law (k) (hk : k < d+1) :
      e (colVar K n (dimQ u+1) k) =
      algebraMap K F (ratio s k j) * z (colVar K n (dimQ q+1) (s.idx k)) := by
    have hu : k < dimQ u + 1 := by omega
    have hq : s.idx k < dimQ q + 1 := dq.symm ▸ (s.idxLt _).mpr hk
    simp only [e,z,pairMap,colVar,dite_eq_left hu,dite_eq_left hq,aeval_X,Sum.elim_inr,
      col k hk,col j hj,ratio,map_div₀,mul_div_mul_comm]
  have generated {m : ℕ} (h : MvPolynomial (Coord n m) K →ₐ[K] F) (S : Subalgebra K F)
      (r : ∀ l : Fin n, h (X (Sum.inl l)) ∈ S)
      (c : ∀ k < m, h (colVar K n m k) ∈ S) : h.range ≤ S := by
    rintro _ ⟨x,rfl⟩
    induction x using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ a b => rw [map_add];exact S.add_mem a b
    | mul_X _ l a =>
      rw [map_mul]
      apply S.mul_mem a
      rcases l with l|l
      · exact r l
      change h (X (Sum.inr l)) ∈ S
      simpa only [colVar,dite_eq_left l.isLt,Fin.eta] using c l l.isLt
  refine ⟨le_antisymm (generated e _ ?_ ?_) (generated z _ ?_ ?_),law⟩
  · intro l
    exact ⟨X (Sum.inl l),by simp [e,z,pairMap,row]⟩
  · intro k hk
    rw [law k (by omega)]
    exact z.range.mul_mem (z.range.algebraMap_mem _) ⟨_,rfl⟩
  · intro l
    exact ⟨X (Sum.inl l),by simp [e,z,pairMap,row]⟩
  intro k hk
  let l := s.back.idx k
  have hl := (s.back.idxLt k).mpr (by omega)
  have m := e.range.mul_mem (e.range.algebraMap_mem (ratio s l j)⁻¹)
    (show e (colVar K n (dimQ u+1) l) ∈ e.range from ⟨_,rfl⟩)
  rw [law l hl,← mul_assoc,← map_mul,inv_mul_cancel₀ (ratioNe _ _ _),map_one,one_mul,
    show s.idx l = k from s.right k] at m
  exact m

theorem crossEquiv {B : Type} [CommRing B] [Algebra K A] [Algebra K B]
    (e : A ≃ₐ[K] B) {Z : Ideal A → Prop} {W : Ideal B → Prop}
    (eq : ∀ (P : Ideal B) [P.IsPrime], Z (P.comap e.toRingEquiv.toRingHom) ↔ W P)
    (h : Crosses K d Z) : Crosses K d W := by
  have := h.1
  refine ⟨Algebra.FormallySmooth.of_equiv e,?_⟩
  intro k fld ρ onto
  let τ := ρ.comp e.toRingEquiv.toRingHom
  obtain ⟨x,I,⟨dual,sep⟩,pr,hit⟩ := h.2 k τ (onto.comp e.surjective)
  refine ⟨fun i => e (x i),I,⟨?_,?_⟩,?_,?_⟩
  · intro i
    obtain ⟨δ,⟨c,a,m⟩,v⟩ := dual i
    refine ⟨fun b => δ (e.symm b),⟨fun t => by simp only [e.symm.commutes,c],
      fun b b' => by simp only [map_add,a],fun b b' => ?_⟩,fun j => by simp only [e.symm_apply_apply,v]⟩
    simp only [map_mul,m]
    simp [τ]
  · rintro δ ⟨c,a,m⟩ v b
    have z := sep (fun y => δ (e y)) ⟨fun t => by simp only [e.commutes,c],
      fun y y' => by simp only [map_add,a],fun y y' => by simp only [map_mul,m];rfl⟩ v (e.symm b)
    rwa [e.apply_symm_apply] at z
  · intro i hi
    refine ⟨(pr i hi).1,?_⟩
    intro b c hd
    have r : x i ∣ e.symm b * e.symm c := by simpa using map_dvd e.symm hd
    rcases (pr i hi).2 _ _ r with ⟨u,nu,dv⟩|⟨u,nu,dv⟩
    · exact .inl ⟨e u,nu,by simpa using map_dvd e dv⟩
    exact .inr ⟨e u,nu,by simpa using map_dvd e dv⟩
  intro P hp le
  exact (eq P).symm.trans (hit _ (fun _ m => le m))

theorem crossOf [alg : Algebra K F] {t : Laurent α q →+* F} {H : ℕ → Laurent α q} {v : Pivot}
    (co : ∀ c, algebraMap K F c = t (scalar α q c)) (test : ChartTest t n H v) :
    let e := pairMap t n H v
    Crosses K (dimQ q) (R31Histories70.support α q v
      (fun i => e.rangeRestrict (colVar K n (dimQ q+1) i))) := by
  have eq : alg = (t.comp (scalar α q)).toAlgebra := Algebra.algebra_ext _ _ co
  subst alg
  exact test

theorem pushCover (e : Laurent α u →+* Laurent α q) {H : ℕ → Laurent α u}
    (cov : Cover n H) : Cover n (fun i => e (H i)) := by
  intro M hm
  have ne : M.comap e ≠ ⊤ :=
    (M.comap e).ne_top_iff_one.mpr (fun h => M.ne_top_iff_one.mp hm.ne_top
      (by simpa using (show e 1 ∈ M from h)))
  obtain ⟨P,hp,le⟩ := Ideal.exists_le_maximal _ ne
  obtain ⟨i,hi,miss⟩ := cov P
  exact ⟨i,hi,fun m => miss (le m)⟩


theorem changeRing {B : Type} [CommRing B] [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B)
    (v : Pivot) (D : ℕ → A) (E : ℕ → B)
    (col : ∀ i, e (D i) = E i)
    (cr : Crosses K (dimQ q) (R31Histories70.support α q v D)) :
    Crosses K (dimQ q) (R31Histories70.support α q v E) := by
  apply crossEquiv e _ cr
  intro P _
  let r := eval₂Hom (algebraMap K A) (fun i => D (i % (dimQ q+1)))
  let t := eval₂Hom (algebraMap K B) (fun i => E (i % (dimQ q+1)))
  have comm (p : RingP K) : e (r p) = t p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [r,t]
    | add _ _ a b => rw [map_add,map_add,map_add,a,b]
    | mul_X _ i a => rw [map_mul,map_mul,map_mul,a];simp [r,t,col]
  change e (r _) ∈ P ∨ e (r _) ∈ P ↔ t _ ∈ P ∨ t _ ∈ P
  rw [comm,comm]

theorem changeField {L : Type} [Field L] (t : Laurent α u →+* L)
    (r : L →+* F) {H : ℕ → Laurent α u} {v : Pivot} (h : ChartTest t n H v) :
    ChartTest (r.comp t) n H v := by
  let : Algebra K L := (t.comp (scalar α u)).toAlgebra
  let : Algebra K F := ((r.comp t).comp (scalar α u)).toAlgebra
  let g : L →ₐ[K] F := { r with commutes' := fun _ => rfl }
  let a := pairMap t n H v
  let b := pairMap (r.comp t) n H v
  have comm (p) : g (a p) = b p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add _ _ e f => rw [map_add,map_add,map_add,e,f]
    | mul_X _ i ih =>
      rw [map_mul,map_mul,map_mul,ih]
      congr 1
      cases i <;> simp [a,b,pairMap,g]
  let m := (g.comp a.range.val).codRestrict b.range (by
    rintro ⟨x,⟨p,rfl⟩⟩
    exact ⟨p,(comm p).symm⟩)
  have bij : Function.Bijective m := by
    refine ⟨fun x y hxy => Subtype.ext (r.injective (congrArg Subtype.val hxy)),?_⟩
    rintro ⟨y,⟨p,rfl⟩⟩
    exact ⟨a.rangeRestrict p,Subtype.ext (comm p)⟩
  exact changeRing (AlgEquiv.ofBijective m bij) v
    (fun i => a.rangeRestrict (colVar K n (dimQ u+1) i))
    (fun i => b.rangeRestrict (colVar K n (dimQ u+1) i))
    (fun i => Subtype.ext (comm _)) h


theorem upgrade (hu : Isolates (fieldQ u) (σ α)) {H : ℕ → Laurent α u} {v : Pivot}
    (h : ∀ [IsDomain (Laurent α u)],
      ChartTest (algebraMap (Laurent α u) (FractionRing (Laurent α u))) n H v)
    (g : Laurent α u →+* F) (hg : Function.Injective g) : ChartTest g n H v := by
  have := domain hu
  let r : FractionRing (Laurent α u) →+* F := IsFractionRing.lift hg
  have eq : r.comp (algebraMap (Laurent α u) (FractionRing (Laurent α u))) = g :=
    RingHom.ext (fun x => IsFractionRing.lift_algebraMap hg x)
  exact eq ▸ changeField _ r h

theorem matchChart [Algebra K F] {S T : Subalgebra K F}
    (hu : Isolates (fieldQ u) (σ α)) (hq : Isolates (fieldQ q) (σ α))
    (fu : Fits (dimQ u) (graphP u)) (fq : Fits (dimQ q) (graphP q))
    (du : dimQ u = d) (dq : dimQ q = d) {s : Action K d} (same : SameZeros α u q s)
    (v v' : Pivot) (B : ℕ → S) (D : ℕ → T)
    (eq : S = T) (cols : ∀ i < d+1, (B i : F) =
      algebraMap K F (ratio s i v.2) * (D (s.idx i) : F))
    (test : Crosses K (dimQ u) (R31Histories70.support α u v B)) :
    Crosses K (dimQ q) (R31Histories70.support α q v' D) := by
  subst S
  have cr : Crosses K (dimQ q) (R31Histories70.support α u v B) :=
    (congrArg (fun l => Crosses K l (R31Histories70.support α u v B)) (du.trans dq.symm)).mp test
  refine ⟨cr.1,?_⟩
  intro k fl ρ onto
  obtain ⟨x,I,p,pr,hit⟩ := cr.2 k ρ onto
  refine ⟨x,I,p,pr,?_⟩
  intro P hp le
  exact (transportSupport hu hq fu fq du dq same v v' B D
    (fun i hi => Subtype.ext (cols i hi)) P).symm.trans (hit P le)

/-- A single pushed tuple works for every pivot, generic field and residue.
The source can be any resolved request of this dimension. -/
def Uniform (α : K) (q : Request) (n : ℕ) (H : ℕ → Laurent α q) : Prop :=
  Cover n H ∧ ∀ (F : Type) [Field F] (t : Laurent α q →+* F), Function.Injective t →
    ∀ v : Pivot, v.1 < n → v.2 < dimQ q+1 → H v.1 ≠ 0 → ChartTest t n H v

theorem transportTuple (hu : Isolates (fieldQ u) (σ α)) (hq : Isolates (fieldQ q) (σ α))
    (fu : Fits (dimQ u) (graphP u)) (fq : Fits (dimQ q) (graphP q))
    (du : dimQ u = d) (dq : dimQ q = d) {s : Action K d} (same : SameZeros α u q s)
    {H : ℕ → Laurent α u} (cov : Cover n H)
    (tests : ∀ [IsDomain (Laurent α u)] (v : Pivot), v.1 < n → v.2 < dimQ u+1 →
      H v.1 ≠ 0 → ChartTest (algebraMap (Laurent α u) (FractionRing (Laurent α u))) n H v) :
    ∃ e : Laurent α u →+* Laurent α q, Function.Injective e ∧
      Uniform α q n (fun i => e (H i)) := by
  obtain ⟨e,inj,sc,col⟩ := torusAction hu hq du dq s
  refine ⟨e,inj,pushCover e cov,?_⟩
  rintro L fld t ht ⟨i,j'⟩ hi hj nz
  change j' < dimQ q + 1 at hj
  let j := s.back.idx j'
  have hj' : j < d + 1 := (s.back.idxLt _).mpr (by omega)
  have nu : H i ≠ 0 := fun z => nz (by change e (H i) = 0;rw [z,map_zero])
  let g := t.comp e
  let : Algebra K L := (t.comp (scalar α q)).toAlgebra
  have co (c) : algebraMap K L c = g (scalar α u c) := by rw [RingHom.comp_apply,sc];rfl
  have cw (k) (hk : k < d+1) : g (column α u k) =
      algebraMap K L (s.factor k) * t (column α q (s.idx k)) := by
    rw [RingHom.comp_apply,col k hk,map_mul];rfl
  have src : ChartTest g n H (i,j) := upgrade hu (fun {_} =>
    tests (i,j) hi (by change j < dimQ u+1;omega) nu) g (ht.comp inj)
  let G := fun l => e (H l)
  obtain ⟨eq,cols⟩ := sameRange (t := t) (g := g) (G := G) (H := H) du dq s
    (fun _ => rfl) cw n i j hj'
  suffices ChartTest t n G (i,s.idx j) by rwa [show s.idx j = j' from s.right j'] at this
  exact matchChart hu hq fu fq du dq same (i,j) (i,s.idx j) _
    (fun k => (pairMap t n G (i,s.idx j)).rangeRestrict (colVar K n (dimQ q+1) k))
    eq cols (crossOf co src)

theorem transport (hu : Isolates (fieldQ u) (σ α)) (hq : Isolates (fieldQ q) (σ α))
    (fu : Fits (dimQ u) (graphP u)) (fq : Fits (dimQ q) (graphP q))
    (du : dimQ u = d) (dq : dimQ q = d) {s : Action K d} (same : SameZeros α u q s)
    (h : Resolved α u) : Resolved α q := by
  obtain ⟨n,H,cov,tests⟩ := h
  obtain ⟨e,_,cov',all⟩ := transportTuple hu hq fu fq du dq same cov tests
  refine ⟨n,fun i => e (H i),cov',?_⟩
  intro dom
  exact all _ _ (IsFractionRing.injective _ _)
end Transport


section Recognition
/-- A test on the decoded equation, including arbitrary diagonal scalings. -/
def Orbit (α : K) (q : Request) : Prop :=
  dimQ q = 4 ∧ ∃ s : Action K 4, SameZeros α (R31Resolve71.normalQ q) q s

def InOrbit (req : Required f b) : Prop :=
  @Orbit (observed req).K (observed req).fld (observed req).α (ask b)

def quad (s : Action K 4) : RingP K :=
  (C (s.w 0 : K) * X (s.p 0) - 1)^2 + C (s.w 1 : K) * X (s.p 1) +
    C (s.w 2 : K) * X (s.p 2) + C (s.w 3 : K) * X (s.p 3)

theorem scaled (hd : dimQ q = 4) (s : Action K 4) (c : Kˣ)
    (eq : readP α (graphP q) = C (c : K) * quad s) : Orbit α q := by
  refine ⟨hd,s,?_⟩
  intro L fld ι x y _ hy
  simp only [Vanishes,(R31Resolve71.normalShape α q).2,eq,quad,map_mul,map_add,map_pow,
    map_sub,map_one,eval₂Hom_C,eval₂Hom_X',hy 0 (by decide),hy 1 (by decide),
    hy 2 (by decide),hy 3 (by decide)]
  rw [mul_eq_zero,or_iff_right ((map_ne_zero_iff ι ι.injective).mpr c.ne_zero)]

theorem orbitSystem (hq : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q))
    (o : Orbit α q) :
    ∃ H : ℕ → Laurent α q, Uniform α q 59 H := by
  obtain ⟨hd,s,same⟩ := o
  let u := R31Resolve71.normalQ q
  have hu : Isolates (fieldQ u) (σ α) := hq
  have fu : Fits (dimQ u) (graphP u) := R31Atlas59.graph_fits (r := 2) rfl
    (show R31Query57.Good 2 sampleWord by simp [R31Query57.Good,sampleWord])
  obtain ⟨e,_,h⟩ := transportTuple hu hq fu fit rfl hd same (R31Resolve71.covered hu rfl)
    (fun {_} v hi hj _ => R31Resolve71.allPivots hu (R31Resolve71.normalShape α q) _
      (IsFractionRing.injective _ _) v hi hj)
  exact ⟨_,h⟩

theorem orbitResolved (hq : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q))
    (o : Orbit α q) : Resolved α q := by
  obtain ⟨H,cov,all⟩ := orbitSystem hq fit o
  refine ⟨59,H,cov,?_⟩
  intro dom
  exact all _ _ (IsFractionRing.injective _ _)

theorem atOrbit (req : Required f b) (h : InOrbit req) : AtResolution req := by
  let o := observed req
  let := o.fld
  let := o.nf
  exact orbitResolved o.input.isolated o.input.boundedGraph h

/-- Compute the Euler test from the parent's second equation. The new graph
variable must also be multiplied by the common monomial of the surviving rows. -/
def eulerForm (α : K) (a : State) : RingP K :=
  let s := (active a).filter (keep (rates a))
  let t := derived (active a) (rows a) (rankOf a)
  readP α (ask a).2.2.2.1.2 + offsetWord K s t (rankOf a) * X (rankOf a+1)

def faceForm (α : K) (a : State) (cut : Poly) (l : Fac) (w : Witness) : RingP K :=
  let s := cleared (rankOf a) cut
  let t := translate l.2.1 (faceGrid a.2.1 s l w) w.1
  (∑ i ∈ l.2.1.toFinset, readP α (termsAt a.2.1 t w.1 i)) + X (w.1+1)

def Forecast (α : K) (a b : State) (cut : Poly) (p : RingP K) : Prop :=
  let s := cleared (rankOf a) cut
  (Euler a b ∧ p = eulerForm α a) ∨
    ∃ l : Fac, l.1 ∈ a.1.1 ∧ b.1.1.toFinset = a.1.1.toFinset.erase l.1 ∧
      active b = l.2.1 ∧ (active b).toFinset ⊂ (labels a.2.1 s).toFinset ∧
      ∃ j ∈ rebase (R31Successors57.query
        (request a.2.1 a.2.2.2.2.1 a.2.2.1.length a.2.2.2.2.2.1 s l)),
        rankOf b = (decodeW j).1 ∧ rows b = faceGrid a.2.1 s l (decodeW j) ∧
          p = faceForm α a cut l (decodeW j)

theorem forecast (α : K) {cut : Poly} (tr : Track a b cut) :
    ∃ p, Forecast α a b cut p := by
  rcases tr.2.2 with h|⟨l,m,er,act,drop,j,hj,len,gr⟩
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  exact ⟨_,.inr ⟨l,m,er,act,drop,j,hj,len,gr,rfl⟩⟩

theorem forecastLaw {cut : Poly} {p : RingP K}
    (field : fieldQ (ask b) = fieldQ (ask a)) (h : Forecast α a b cut p)
    (ι : K →+* F) (x : ℕ → F) (nz : ∀ i < dimQ (ask b), x i ≠ 0) :
    eval₂Hom ι x p = 0 ↔ Vanishes α (ask b) ι x := by
  have graph : readP α (graphP (ask b)) =
      readP α (ask b).2.2.2.1.1 + X (rankOf b+1) := by
    rw [graphP,shiftP,read_append,read_atom]
    rfl
  rw [Vanishes,graph]
  rcases h with ⟨e,rfl⟩|⟨l,_,_,act,_,j,_,len,gr,rfl⟩
  · have eq : eulerForm α a = offsetWord K (active b) (rows b) (rankOf b) *
        (readP α (ask b).2.2.2.1.1 + X (rankOf b+1)) := by
      rw [mul_add,eulerLaw α e field,e.2.2.1,e.2.2.2.2,e.1]
      rfl
    have non : eval₂Hom ι x (offsetWord K (active b) (rows b) (rankOf b)) ≠ 0 := by
      rw [offsetWord,map_list_prod,List.map_map,Ne,List.prod_eq_zero_iff]
      rintro m
      obtain ⟨i,hi,z⟩ := List.mem_map.mp m
      have hn := nz (i+1) (show i+1 < rankOf b+2 by have := List.mem_range.mp hi;omega)
      simp [hn] at z
    rw [eq,map_mul,mul_eq_zero,or_iff_right non]
  have base : readP α (ask b).2.2.2.1.1 =
      readP α (encodeGrid (fieldQ (ask b)) (active b) (coeffRows b) (rankOf b)) := rfl
  rw [base,field,coeffRows,act,gr,len,read_grid]
  rfl


def Recognized (d : ℕ) (p : RingP K) : Prop :=
  d = 4 ∧ ∃ s : Action K 4, ∀ (L : Type) [Field L] (ι : K →+* L) (x : ℕ → L),
    (∀ i < 4, x i ≠ 0) → (eval₂Hom ι x (quad s) = 0 ↔ eval₂Hom ι x p = 0)

theorem recognition {cut : Poly} {p : RingP K}
    (field : fieldQ (ask b) = fieldQ (ask a)) (h : Forecast α a b cut p) :
    Recognized (dimQ (ask b)) p ↔ Orbit α (ask b) := by
  refine and_congr_right fun hd => exists_congr fun s => ?_
  have eq (L : Type) [Field L] (ι : K →+* L) (x y : ℕ → L)
      (hy : ∀ i < 4, y i = ι (s.w i) * x (s.p i)) :
      Vanishes α (R31Resolve71.normalQ (ask b)) ι y ↔ eval₂Hom ι x (quad s) = 0 := by
    simp only [Vanishes,(R31Resolve71.normalShape α (ask b)).2,quad,map_add,map_pow,map_sub,
      map_one,map_mul,eval₂Hom_C,eval₂Hom_X',hy 0 (by decide),hy 1 (by decide),
      hy 2 (by decide),hy 3 (by decide)]
  constructor
  · intro law L fld ι x y nz hy
    exact (eq L ι x y hy).trans ((law L ι x nz).trans
      (forecastLaw field h ι x (by rw [hd];exact nz)))
  intro law L fld ι x nz
  let y := fun i => ι (s.w i) * x (s.p i)
  exact (eq L ι x y (fun _ _ => rfl)).symm.trans
    ((law L ι x y nz (fun _ _ => rfl)).trans
      (forecastLaw field h ι x (by rw [hd];exact nz)).symm)

def Predicts (req : Required f b) (t : Tag) (j : Job) : Prop :=
  let o := observed req
  letI := o.fld
  ∃ a ∈ openState (install (payload t)), Required f a ∧
    ∃ h ∈ service (ask a), ∃ ret ∈ f (R31Effective.Code.packet (fill (ask a) h)),
    ∃ Δ ∈ discriminant a.2.1, j = readBill a ret Δ ∧ Track a b ret.1.2 ∧
    ∃ p, Forecast o.α a b ret.1.2 p ∧ Recognized (dimQ (ask b)) p

theorem predicted (req : Required f b) {t : Tag} {j : Job} (edge : Installed f t j b) :
    Predicts req t j ↔ InOrbit req := by
  let o := observed req
  let := o.fld
  constructor
  · rintro ⟨a,_,_,_,_,_,_,_,_,_,tr,p,h,hp⟩
    exact (recognition tr.1 h).mp hp
  intro h
  obtain ⟨a,ha,req',u,hu,ret,hr,Δ,hΔ,eq,tr⟩ := edge
  obtain ⟨p,hp⟩ := forecast o.α tr
  exact ⟨a,ha,req',u,hu,ret,hr,Δ,hΔ,eq,tr,p,hp,(recognition tr.1 hp).mpr h⟩

theorem succeeds (hr : Partrec f) (hp : Positive f) (req : Required f b)
    (res : AtResolution req) : ∃ j', j' ∈ execute f (serve service) discriminant b := by
  let o := observed req
  let := o.fld
  apply (execution_iff hr hp req).mpr
  exact (R31Repair67.atImage req (R31Image68.atRequest req
    (R31Model69.realization (R31Histories70.atRequest req res)))).2

/-- No failure premise. The actual installation supplies the parent computation. -/
theorem coveredEdge (hr : Partrec f) (hp : Positive f) {t : Tag}
    (path : R31Roots57.Path f (serve service) discriminant t) {j : Job}
    (job : j ∈ runOnce f (serve service) discriminant (install (payload t)))
    {i : ℕ} (mem : i ∈ (Ready.run (planOf j)).2)
    (op : b ∈ openState (install (payload (false,i)))) (req : Required f b) :
    Installed f t j b ∧ 1 < (active b).toFinset.card ∧ (Predicts req t j ↔ InOrbit req) ∧
      ((Matches req ∨ Predicts req t j) → AtResolution req ∧
        ∃ j', j' ∈ execute f (serve service) discriminant b) := by
  have edge := installedEdge hr hp path job mem op
  have law := predicted req edge
  refine ⟨edge,noSingleton req,law,fun h => ?_⟩
  have r := h.elim (R31Resolve71.atSelected req) (fun p => atOrbit req (law.mp p))
  exact ⟨r,succeeds hr hp req r⟩

/-- Only failures outside the predicted class remain. The job, path,
solver and all five additional guards are the original ones. -/
def Residual : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve service) discriminant t →
  ∀ j ∈ runOnce f (serve service) discriminant (install (payload t)),
  ∀ i ∈ (Ready.run (planOf j)).2, ∀ b ∈ openState (install (payload (false,i))),
    Away b → (¬ ∃ j', j' ∈ execute f (serve service) discriminant b) →
    ∀ req : Required f b, Bad req → ¬ Sq req → 4 ≤ dimQ (ask b) → ¬ Split req →
      ¬ Matches req → Installed f t j b → 1 < (active b).toFinset.card →
      ¬ Predicts req t j → False

theorem reduceChildren (rest : Residual) : Freeze.Target := by
  intro f hr hp t path j job i mem b op aw st req bad sq hi ns nm
  obtain ⟨edge,card,_,good⟩ := coveredEdge hr hp path job mem op req
  by_cases h : Predicts req t j
  · exact (good (.inr h)).1
  exact (rest f hr hp t path j job i mem b op aw st req bad sq hi ns nm edge card h).elim

theorem split : Residual ↔ OnChildren @Elsewhere := by
  refine ⟨fun h => Freeze.locked.mp (reduceChildren h),?_⟩
  intro all f hr hp t path j job i mem b op aw st req bad sq hi ns nm _ _ _
  exact st (succeeds hr hp req (all f hr hp t path j job i mem b op aw st req bad sq hi ns nm))

theorem both (roots : OnRoots @Elsewhere) (rest : Residual) :
    R31Resolve71.Freeze.Target := R31Resolve71.reduction roots (split.mp rest)
end Recognition


namespace Example
open Freeze (child grid frame node step code)
open R31Faces66 (Singular Power wt Dep)
def word (c : FieldCode) : Poly :=
  [([],emit c (mulF (intF 1) (intF 1))),
   ([0],emit c (mulF (intF 1) (intF 1))),
   ([0,0],emit c (mulF (intF 1) (intF 0))),
   ([0,0,0],emit c (mulF (intF 1) (intF 0))),
   ([1],emit c (mulF (intF 2) (intF (-1)))),
   ([1,1],emit c (mulF (intF 3) ([(0,1)],[(0,3)]))),
   ([2],emit c (mulF (intF 1) (intF 1)))]

theorem encoded (c : FieldCode) : (ask (child c)).2.2.2.1.1 = word c := by
  rfl

def base : RingP ℚ := (X 1 - 1)^2 + X 0 + X 2

theorem decoded {c : FieldCode} (hc : Isolates c 0) :
    R31Query57.Good 2 (word c) ∧ readP (0:ℚ) (word c) = base := by
  have coeff {p : Fr} {m : ℤ} (r : Reads 0 p (m : ℂ)) :
      (emit c p).eval (0:ℚ) = m ∧ (∀ t ∈ emit c p, 0 < t.2) := by
    refine ⟨(algebraMap ℚ ℂ).injective ?_,(emit_spec hc r).2.1⟩
    rw [cast_coeff,map_zero,map_intCast,(emit_spec hc r).1]
  have a := coeff (p := mulF (intF 1) (intF 1)) (m := 1) (by norm_num [Reads,mulF,intF,timesP,valP])
  have b := coeff (p := mulF (intF 1) (intF 0)) (m := 0) (by norm_num [Reads,mulF,intF,timesP,valP])
  have d := coeff (p := mulF (intF 2) (intF (-1))) (m := -2)
    (by norm_num [Reads,mulF,intF,timesP,valP])
  have e := coeff (p := mulF (intF 3) ([(0,1)],[(0,3)])) (m := 1)
    (by norm_num [Reads,mulF,intF,timesP,valP])
  constructor
  · simp [R31Query57.Good,word]
    exact ⟨fun i j => a.2 (i,j),fun i j => b.2 (i,j),fun i j => d.2 (i,j),
      fun i j => e.2 (i,j),fun i j => a.2 (i,j)⟩
  simp [word,R31Atlas59.readP,word_eval,a.1,b.1,d.1,e.1,base]
  rw [map_ofNat]
  ring

def swap : Action ℚ 4 where
  p := Equiv.swap 0 1
  bound i := by simp only [Equiv.swap_apply_def];split_ifs <;> omega
  w _ := 1

theorem outside {q : Request} (eq : readP (0:ℚ) (graphP q) = base + X 3) :
    ¬ R31Resolve71.Shape (0:ℚ) q ∧ (dimQ q = 4 → Orbit (0:ℚ) q) := by
  constructor
  · intro h
    have bad := congrArg (eval (fun i : ℕ => if i = 0 then (1:ℚ) else 0)) (eq.symm.trans h.2)
    norm_num [base] at bad
  intro hd
  refine scaled hd swap 1 ?_
  simp [eq,quad,base,swap,Equiv.swap_apply_def]

theorem unsplit {q : Request} (eq : readP (0:ℚ) q.2.2.2.1.1 = base) :
    ¬ R31Centres67.Arrangement (0:ℚ) q := by
  rintro ⟨L,hL,h⟩
  let p := Equiv.swap (0:ℕ) 1
  have form : rename p base = testBase := by simp [base,testBase,p,Equiv.swap_apply_def]
  apply Control.noLines
  refine ⟨L.map (rename p),?_,?_⟩
  · rw [← map_list_prod,← hL,eq,form]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact (MvPolynomial.totalDegree_rename_le _ _).trans (h y hy).1


theorem singularRename {p : RingP K} (e : Equiv.Perm ℕ) (h : Singular p) :
    Singular (rename e p) := by
  obtain ⟨w,c,S,ne,sub,lo,eq,E,fld,φ,x,nz,dep⟩ := h
  let m : Power → Power := Finsupp.mapDomain e
  have inj : Function.Injective m := Finsupp.mapDomain_injective e.injective
  have law (u : Power) : wt (w ∘ e.symm) (m u) = wt w u := by
    simp [m,wt,Finsupp.sum_mapDomain_index_inj e.injective]
  refine ⟨w ∘ e.symm,c,S.image m,ne.image _,?_,?_,?_,E,fld,φ,x ∘ e.symm,fun _ => nz _,?_⟩
  · rw [support_rename_of_injective e.injective]
    exact Finset.image_mono m sub
  · rw [support_rename_of_injective e.injective]
    intro a ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    rw [law]
    exact ⟨(lo u hu).1,fun v => Finset.mem_image_of_mem _ ((lo u hu).2 v)⟩
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    exact (law _).trans (eq u hu)
  constructor
  · rw [Finset.sum_image inj.injOn]
    simpa only [m,coeff_rename_mapDomain e e.injective,
      Finsupp.prod_mapDomain_index_inj e.injective,Function.comp_apply,
      Equiv.symm_apply_apply] using dep.1
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [Finset.sum_image inj.injOn]
  simpa only [m,coeff_rename_mapDomain e e.injective,
    Finsupp.prod_mapDomain_index_inj e.injective,Function.comp_apply,
    Equiv.symm_apply_apply,Finsupp.mapDomain_apply_of_injective e.injective] using dep.2 j

theorem singular : Singular (base + X 3) := by
  simpa [testBase,base,Equiv.swap_apply_def] using singularRename (Equiv.swap 0 1) Control.face

theorem oneRow {α : K} {q : Request} (hq : Isolates (fieldQ q) (σ α))
    {H : ℕ → Laurent α q} (h : Uniform α q 1 H)
    (t : Laurent α q →+* F) (ht : Function.Injective t)
    (j : ℕ) (hj : j < dimQ q+1) :
    ChartTest t 1 (fun _ => 1) (0,j) := by
  have := domain hq
  obtain ⟨M,hm⟩ := Ideal.exists_maximal (Laurent α q)
  obtain ⟨i,hi,miss⟩ := h.1 M
  have z : i = 0 := by omega
  subst i
  have nz : H 0 ≠ 0 := fun he => miss (he.symm ▸ M.zero_mem)
  have nh := (map_ne_zero_iff _ ht).mpr nz
  let : Algebra K F := (t.comp (scalar α q)).toAlgebra
  have eq : pairMap t 1 H (0,j) = pairMap t 1 (fun _ => 1) (0,j) := by
    apply MvPolynomial.algHom_ext
    rintro (i|i)
    · simp [pairMap,div_self nh]
    simp [pairMap]
  have cr := crossOf (t := t) (fun _ => rfl) (h.2 F t ht (0,j) (show 0 < 1 by decide) hj nz)
  dsimp only at cr
  rw [eq] at cr
  exact cr

theorem moreThanOne {c : FieldCode} (hc : Isolates c 0)
    (hz : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0))
    (hd : dimQ q = 4) (fit : Fits (dimQ q) (graphP q))
    (eq : readP (0:ℚ) (graphP q) = base + X 3) :
    ¬ ∃ H, Uniform (0:ℚ) q 1 H := by
  let u := Checks.cornerQ c
  have hu : Isolates (fieldQ u) ((algebraMap ℚ ℂ) 0) := by rw [map_zero];exact hc
  have fu : Fits (dimQ u) (graphP u) := R31Atlas59.graph_fits (r := 2) rfl
    (show R31Query57.Good 2 sampleWord by simp [R31Query57.Good,sampleWord])
  have same : SameZeros (0:ℚ) q u swap := by
    intro L fld ι x y _ hy
    simp only [Vanishes,eq,base,u,(R31Resolve71.sampleShape (0:ℚ) c).2,map_add,
      map_pow,map_sub,map_one,eval₂Hom_X',hy 0 (by decide),hy 1 (by decide),
      hy 2 (by decide),hy 3 (by decide)]
    simp [swap,Equiv.swap_apply_def]
  rintro ⟨H,h⟩
  obtain ⟨_,_,uni⟩ := transportTuple hz hu fit fu hd rfl same h.1 (fun {_} =>
    h.2 _ _ (IsFractionRing.injective _ _))
  have := domain hu
  let t := algebraMap (Laurent (0:ℚ) u) (FractionRing (Laurent (0:ℚ) u))
  let : Algebra ℚ (FractionRing (Laurent (0:ℚ) u)) := (t.comp (scalar (0:ℚ) u)).toAlgebra
  obtain ⟨g,ge⟩ := chartCoordinates hu t (IsFractionRing.injective _ _) (fun _ => rfl)
    (0,4) (show 4 < 5 by decide)
  exact Checks.cornerFailure c hc g (fun i => (pairMap t 1 (fun _ => 1) (0,4)).rangeRestrict
    (colVar ℚ 1 (dimQ u+1) i)) ge
    (oneRow hu uni t (IsFractionRing.injective _ _) 4 (show 4 < 5 by decide))


def Features (q : Request) : Prop :=
  dimQ q = 4 ∧ R31Centres67.Actual (0:ℚ) q ∧
  readP (0:ℚ) (graphP q) = base + X 3 ∧
  degreeP (graphP q) = 3 ∧ (readP (0:ℚ) (graphP q)).totalDegree < degreeP (graphP q) ∧
  Singular (readP (0:ℚ) (graphP q)) ∧ ¬ R31Centres67.Arrangement (0:ℚ) q ∧
  ¬ R31Resolve71.Shape (0:ℚ) q ∧ Orbit (0:ℚ) q ∧ IsDomain (Laurent (0:ℚ) q) ∧
  (¬ ∃ H, Uniform (0:ℚ) q 1 H) ∧ (∃ H, Uniform (0:ℚ) q 59 H) ∧
  Resolved (0:ℚ) q ∧ R31Model69.Modification (0:ℚ) q

theorem features {c : FieldCode} (hc : Isolates c 0) (field : fieldQ q = c)
    (hd : dimQ q = 4) (code : q.2.2.2.1.1 = word c) : Features q := by
  have hz : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := by rw [field,map_zero];exact hc
  obtain ⟨good,eq⟩ := decoded hc
  rw [← code] at good eq
  have fit := R31Atlas59.graph_fits (q := q) (r := 2) hd good
  have graph : readP (0:ℚ) (graphP q) = base + X 3 := by
    rw [graphP,shiftP,read_append,read_atom,hd,eq]
  have degree : degreeP (graphP q) = 3 := by rw [graphP,shiftP,hd,code];rfl
  have bound : (base + X 3).totalDegree ≤ 2 := by
    have small : (X 1 - 1 : RingP ℚ).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
    have sq : ((X 1 - 1 : RingP ℚ)^2).totalDegree ≤ 2 := by
      rw [pow_two]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add small small)
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le ((totalDegree_add _ _).trans (max_le sq (by simp))) (by simp))) (by simp))
  have ac : R31Centres67.Actual (0:ℚ) q :=
    ⟨by omega,by omega,R31Resolve60.true_degree _ _,
      by rw [graphP,shiftP,read_append,read_atom],
      by rw [graphP,shiftP,hd];exact R31Atlas59.transverse _ _ good,
      by rw [hd];exact good⟩
  obtain ⟨nm,o⟩ := outside graph
  have res := orbitResolved hz fit (o hd)
  exact ⟨hd,ac,graph,degree,by rw [graph,degree];exact Nat.lt_succ_of_le bound,
    graph.symm ▸ singular,unsplit eq,nm,o hd,domain hz,moreThanOne hc hz hd fit graph,
    orbitSystem hz fit (o hd),res,R31Histories70.construct hz fit res⟩

def parent (c : FieldCode) : State := (node,frame c)

theorem edge (c : FieldCode) : Euler (parent c) (child c) := by
  refine ⟨rfl,rfl,rfl,?_,rfl⟩
  exact (show [1,2,3,4].toFinset ⊂ [0,1,2,3,4].toFinset by decide)

/-- A genuine bill, list member and opened state. This component model
does not assert that the parent was reached by a positive solver. -/
def Model : Prop :=
  ∃ c : FieldCode, Isolates c 0 ∧ code c ∈ (Ready.run (planOf (step c))).2 ∧
    child c ∈ openState (install (payload (false,code c))) ∧
    (active (parent c)).toFinset.card = 5 ∧ (active (child c)).toFinset.card = 4 ∧
    Euler (parent c) (child c) ∧
    Forecast (0:ℚ) (parent c) (child c) [] (eulerForm (0:ℚ) (parent c)) ∧
    Recognized (dimQ (ask (child c))) (eulerForm (0:ℚ) (parent c)) ∧
    Features (ask (child c))

theorem model : Model := by
  obtain ⟨c,hc⟩ := isolate (show IsAlgebraic ℤ (0:ℂ) from
    (isIntegral_zero : IsIntegral ℤ (0:ℂ)).isAlgebraic)
  obtain ⟨_,_,_,mem,op,_⟩ := Freeze.boundary c
  have h := features hc (q := ask (child c)) rfl rfl (encoded c)
  have fc : Forecast (0:ℚ) (parent c) (child c) [] (eulerForm (0:ℚ) (parent c)) :=
    .inl ⟨edge c,rfl⟩
  have o := h.2.2.2.2.2.2.2.2.1
  exact ⟨c,hc,mem,op,(show [0,1,2,3,4].toFinset.card = 5 by decide),
    (show [1,2,3,4].toFinset.card = 4 by decide),edge c,fc,(recognition (a := parent c) (b := child c) rfl fc).mpr o,h⟩
end Example
end R31Children72
end
