import R31Recipes58
import R31Realize58

set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 6000

noncomputable section
namespace R31Model59
open R31Recipes58 R31Expand56 R31Producer57 R31Query57 R31Target57 R31Walk57
open Row31 Row31.Machine OAI.NumberTheory.EffectiveVojta
open R31Expand56.Ready

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  {α : K} {σ : K →+* ℂ} {q : Request} {u : Cert} {c : FieldCode}

-- Coefficients are decoded in K before the change of scalars, even for non-domains.
def ev (α : K) (x : ℕ → R) (p : Poly) : R :=
  (p.map fun t => algebraMap K R (t.2.eval α) * (t.1.map x).prod).sum

def row (α : K) (x : ℕ → R) (a : Polys) (i : ℕ) := ev α x (getP a i)

theorem map_ev (f : R →ₐ[K] S) (x : ℕ → R) (p : Poly) :
    f (ev α x p) = ev α (f ∘ x) p := by
  simp [ev,map_list_sum,map_list_prod,Function.comp_def]

theorem ev_val (x : ℕ → R) (p : Poly) {n : ℕ} (hx : ∀ i, n ≤ i → x i = 0) :
    MvPolynomial.aeval (fun i : Fin n => x i) (p.val α n) = ev α x p := by
  unfold Poly.val OAI.NumberTheory.Transcendence.Effective.decodePoly ev
  rw [map_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,map_mul,MvPolynomial.aeval_C,map_list_prod,List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  by_cases hi : i < n
  · simp [hi]
  · simp [hi,hx i (Nat.le_of_not_lt hi)]

theorem ev_field {L : Type} [Field L] [Algebra K L] (xs : List L) (p : Poly) :
    ev α (fun i => xs[i]?.getD 0) p = p.eval (algebraMap K L α) xs := by
  simp only [ev,Poly.eval,R31Graph57.coeffMap]

@[simp] theorem ev_unit (α : K) (x : ℕ → R) : ev α x unitP = 1 := by
  simp [ev,unitP,Coeff.eval]

@[simp] theorem ev_atom (α : K) (x : ℕ → R) (j : ℕ) : ev α x (atom j) = x j := by
  simp [ev,atom,Coeff.eval]

theorem ev_append (x : ℕ → R) (p l : Poly) : ev α x (p ++ l) = ev α x p + ev α x l := by
  simp only [ev,List.map_append,List.sum_append]

theorem ev_sub (x : ℕ → R) (p l : Poly) :
    ev α x (subP p l) = ev α x p - ev α x l := by
  have he (a : Coeff) : Coeff.eval (a.map fun b => (-b.1,b.2)) α = -a.eval α := by
    induction a with
    | nil => simp [Coeff.eval]
    | cons b a ih =>
      simp only [Coeff.eval,List.map_cons,List.foldr_cons,Int.cast_neg,neg_div,neg_add] at *
      rw [ih,mul_neg]
  rw [subP,ev_append,sub_eq_add_neg]
  congr 1
  induction l with
  | nil => simp [minusP,ev]
  | cons a l ih =>
    simp only [minusP,ev,List.map_cons,List.sum_cons,he,map_neg,neg_mul,neg_add] at *
    rw [ih]

section Sound
variable (hc : Isolates c (σ α))
include hc

theorem ev_mul (x : ℕ → R) (p l : Poly) :
    ev α x (mulP c p l) = ev α x p * ev α x l := by
  have hm (a b : Coeff) : (coeffMul c a b).eval α = a.eval α * b.eval α := by
    apply σ.injective
    rw [map_mul,R31Graph57.coeffMap,R31Graph57.coeffMap,R31Graph57.coeffMap]
    exact (emit_spec hc (readMul (decodeF_spec hc _) (decodeF_spec hc _))).1
  induction p with
  | nil => simp [mulP,ev]
  | cons a p ih =>
    rw [mulP,List.flatMap_cons,ev_append]
    change _ + ev α x (mulP c p l) = (algebraMap K R (a.2.eval α) *
      (a.1.map x).prod + ev α x p) * ev α x l
    rw [ih,add_mul]
    congr 1
    rw [ev,ev,List.map_map,← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply,hm,map_mul,List.map_append,List.prod_append]
    ring

theorem ev_prod (x : ℕ → R) (l : Polys) :
    ev α x (prodP c l) = (l.map (ev α x)).prod := by
  induction l with
  | nil => exact ev_unit α x
  | cons a l ih =>
    change ev α x (mulP c a (prodP c l)) = _
    rw [ev_mul hc,ih,List.map_cons,List.prod_cons]

theorem ev_power (x : ℕ → R) (p : Poly) (k : ℕ) :
    ev α x (power c p k) = ev α x p ^ k := by
  induction k with
  | zero => rw [pow_zero]; exact ev_unit α x
  | succ k ih =>
    change ev α x (mulP c p (power c p k)) = _
    rw [ev_mul hc,ih,pow_succ']

theorem ev_subst (x : ℕ → R) (l : Polys) (p : Poly) :
    ev α x (substP c l p) = ev α (row α x l) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [substP,List.flatMap_cons,ev_append,ev_mul hc,ev_prod hc,← substP,ih]
    simp [ev,List.map_map,Function.comp_def]
    rfl

theorem ev_zero {p : Poly} (hv : vanishes c p = true) (x : ℕ → R) : ev α x p = 0 := by
  have hs : survivors c (keys p) = [] := List.isEmpty_iff.mp hv
  let key := fun w : Words => ((0,Encodable.encode (ordered w),0) : Key)
  let F := ((keys p).map Prod.fst).toFinset
  let v := fun w : Words => (w.map x).prod
  let V := fun j : Key => v ((Encodable.decode (α := Words) j.2.1).getD [])
  let sumK := fun (l : Poly) (j : Key) =>
    (l.map fun a => if j = key a.1 then a.2.eval α else 0).sum
  have hv' (w : Words) : V (key w) = v w := by
    simp only [V,key,Encodable.encodek,Option.getD_some,v]
    exact ((ordered_perm w).map _).prod_eq
  have he (l : Poly) (hh : ∀ a ∈ l, key a.1 ∈ F) :
      ev α x l = ∑ j ∈ F, algebraMap K R (sumK l j) * V j := by
    induction l with
    | nil => simp [ev,sumK]
    | cons a l ih =>
      have ha := hh a List.mem_cons_self
      change algebraMap K R (a.2.eval α) * v a.1 + ev α x l =
        ∑ j ∈ F, algebraMap K R ((if j = key a.1 then a.2.eval α else 0) + sumK l j) * V j
      rw [ih (fun b hb => hh b (List.mem_cons_of_mem _ hb))]
      simp only [map_add,apply_ite,map_zero,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
        Finset.sum_ite_eq',ite_eq_left ha,hv']
  have allKeys (a) (ha : a ∈ p) : key a.1 ∈ F :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨(key a.1,a.2),
      List.mem_map.mpr ⟨a,ha,rfl⟩,rfl⟩)
  rw [he p allKeys]
  apply Finset.sum_eq_zero
  intro j _
  have hx : sumAt (keys p) (σ α) j = 0 := by
    by_contra hn
    have hm := (survival hc _ _).mpr hn
    simp [hs] at hm
  have hz : sumK p j = 0 := by
    apply σ.injective
    simpa only [sumK,key,map_list_sum,List.map_map,Function.comp_def,apply_ite,
      R31Graph57.coeffMap,map_zero,sumAt,keys] using hx
  rw [hz,map_zero,zero_mul]

end Sound

variable (hc : Isolates (fieldQ q) (σ α)) (hu : verify q u = true)
include hc hu in
theorem task_mem {t : R31Recipes58.Task} (ht : t ∈ goalsFor q u)
    (x : ℕ → R) (I : Ideal R) (hx : ∀ p ∈ t.1, ev α x p ∈ I) : ev α x t.2 ∈ I := by
  simp only [R31Recipes58.verify,checks,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false] at hu
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem ht
  have h := hu.2.2 i (List.mem_range.mpr hi)
  simp only [List.getElem?_eq_getElem hi,Option.getD_some,he] at h
  have hl := Bool.eq_true_of_not_eq_false h
  simp only [proves,Bool.and_eq_true] at hl
  have hv := ev_zero hc hl.2 x
  rw [ev_sub,sub_eq_zero] at hv
  rw [hv,dotP]
  generalize (u.2.1[i]?.getD []) = l
  have aux (js : List ℕ) (hj : ∀ j ∈ js, j < t.1.length) :
      ev α x (js.flatMap fun j => mulP (fieldQ q) (getP t.1 j) (getP l j)) ∈ I := by
    induction js with
    | nil => exact I.zero_mem
    | cons j js ih =>
      rw [List.flatMap_cons,ev_append,ev_mul hc]
      apply I.add_mem _ (ih (fun b hb => hj b (List.mem_cons_of_mem _ hb)))
      apply I.mul_mem_right
      exact hx _ (by simp [getP,hj j List.mem_cons_self])
  exact aux _ (fun _ h' => List.mem_range.mp h')

include hc hu in
theorem task_eq {a : Polys} {p : Poly} (ht : (a,p) ∈ goalsFor q u)
    (x : ℕ → R) (hx : ∀ w ∈ a, ev α x w = 0) : ev α x p = 0 :=
  Ideal.mem_bot.mp (task_mem hc hu ht x ⊥ fun w hw => Ideal.mem_bot.mpr (hx w hw))

-- Principal opens of affine presentations, with the imported finite polynomial decoder.
structure PatchData where
  n : ℕ
  eqs : Polys
  den : Poly

namespace PatchData
open MvPolynomial
variable (D : PatchData)

def Holds (α : K) (x : ℕ → R) : Prop :=
  (∀ i, D.n ≤ i → x i = 0) ∧ (∀ p ∈ D.eqs, ev α x p = 0) ∧ IsUnit (ev α x D.den)

def ideal (α : K) : Ideal (MvPolynomial (Fin D.n) K) :=
  Ideal.span {p | ∃ l ∈ D.eqs, l.val α D.n = p}

abbrev Base (α : K) := MvPolynomial (Fin D.n) K ⧸ D.ideal α

def baseDen (α : K) : D.Base α := Ideal.Quotient.mk (D.ideal α) (D.den.val α D.n)

abbrev RingOn (α : K) := Localization.Away (D.baseDen α)

def incl (α : K) : MvPolynomial (Fin D.n) K →ₐ[K] D.RingOn α :=
  (Algebra.algHom K (D.Base α) (D.RingOn α)).comp (Ideal.Quotient.mkₐ K (D.ideal α))

def point (α : K) (i : ℕ) : D.RingOn α :=
  if hi : i < D.n then D.incl α (X ⟨i,hi⟩) else 0

theorem point_x (α : K) (i : Fin D.n) : D.point α i = D.incl α (X i) := by
  simp [point]

theorem coord_eval (α : K) (p : Poly) :
    ev α (D.point α) p = D.incl α (p.val α D.n) := by
  have h : aeval (fun i : Fin D.n => D.point α i) = D.incl α := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X,point_x]
  rw [← ev_val (n := D.n) _ _ (fun i hi => by simp [point, Nat.not_lt.mpr hi]),h]

theorem generic (α : K) : D.Holds α (D.point α) := by
  refine ⟨fun i hi => by simp [point,Nat.not_lt.mpr hi],?_,?_⟩
  · intro p hp
    rw [coord_eval]
    change algebraMap (D.Base α) (D.RingOn α) (Ideal.Quotient.mk _ _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr
      (show p.val α D.n ∈ D.ideal α from Ideal.subset_span ⟨p,hp,rfl⟩),map_zero]
  · rw [coord_eval]
    exact IsLocalization.Away.algebraMap_isUnit (S := D.RingOn α) (D.baseDen α)

theorem lift_point {x : ℕ → R} (hx : D.Holds α x) :
    ∃ f : D.RingOn α →ₐ[K] R, f ∘ D.point α = x := by
  let a := aeval (R := K) (fun i : Fin D.n => x i)
  have hker : D.ideal α ≤ RingHom.ker a.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact (ev_val x p hx.1).trans (hx.2.1 p hp)
  let g := Ideal.Quotient.liftₐ (D.ideal α) a fun b hb => hker hb
  have hd : IsUnit (g (D.baseDen α)) := by
    change IsUnit (a (D.den.val α D.n))
    unfold a
    rw [ev_val _ _ hx.1]
    exact hx.2.2
  have hg : ∀ w : Submonoid.powers (D.baseDen α), IsUnit (g w.val) := by
    rintro ⟨w,j,hj⟩
    change D.baseDen α ^ j = w at hj
    subst w
    rw [map_pow]
    exact hd.pow _
  let f : D.RingOn α →ₐ[K] R := IsLocalization.liftAlgHom hg
  refine ⟨f,?_⟩
  funext i
  simp only [Function.comp_apply,point]
  split
  next hi =>
    change (IsLocalization.liftAlgHom hg : D.RingOn α →ₐ[K] R)
      (algebraMap (D.Base α) (D.RingOn α) (Ideal.Quotient.mk (D.ideal α) (X ⟨i,hi⟩))) = _
    rw [IsLocalization.liftAlgHom_apply,IsLocalization.lift_eq]
    exact aeval_X (R := K) (fun i : Fin D.n => x i) ⟨i,hi⟩
  next hi => rw [map_zero,hx.1 i (Nat.le_of_not_lt hi)]

theorem hom_ext {f g : D.RingOn α →ₐ[K] R} (h : f ∘ D.point α = g ∘ D.point α) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (D.baseDen α))
  apply Ideal.Quotient.algHom_ext K
  apply MvPolynomial.algHom_ext
  intro i
  have he := congrFun h i.val
  rw [Function.comp_apply,Function.comp_apply,point_x] at he
  exact he

theorem map_holds {x : ℕ → R} (hx : D.Holds α x) (f : R →ₐ[K] S) :
    D.Holds α (f ∘ x) := by
  refine ⟨fun i hi => by simp [hx.1 i hi],fun p hp => ?_,?_⟩
  · rw [← map_ev,hx.2.1 p hp,map_zero]
  · rw [← map_ev]
    exact hx.2.2.map f

end PatchData

variable {s : R31Recipes58.Spec} {v : Pivot}

def tor (q : Request) (s : R31Recipes58.Spec) (v : Pivot) : PatchData :=
  ⟨dimQ q + 1,[torusEq q],getP (embedP q s) (slot q v)⟩

def chart (q : Request) (s : R31Recipes58.Spec) (v : Pivot) : PatchData :=
  ⟨widthQ q s,baseI q s v,divisorP q v⟩

def Matched (α : K) (q : Request) (s : R31Recipes58.Spec) (v : Pivot)
    (x y : ℕ → R) : Prop :=
  ∀ j, row α y (embedP q s) j = x j * row α y (embedP q s) (slot q v)

theorem map_match {x y : ℕ → R} (h : Matched α q s v x y) (f : R →ₐ[K] S) :
    Matched α q s v (f ∘ x) (f ∘ y) := by
  intro j
  simpa only [row,map_ev,map_mul,Function.comp_apply] using congrArg f (h j)

theorem pivot_bounds (hv : v ∈ pivots q s) :
    v.1 < s.1.1.length ∧ v.2 < dimQ q + 1 := by
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ⟨List.mem_range.mp hb,List.mem_range.mp hi⟩

theorem slot_lt (hb : v.1 < s.1.1.length) (hi : v.2 < dimQ q + 1) :
    slot q v < widthQ q s := by
  have h := Nat.mul_le_mul_right (dimQ q + 1) hb
  unfold widthQ slot
  rw [Nat.succ_mul] at h
  omega

theorem embed_len (q : Request) (s : R31Recipes58.Spec) :
    (embedP q s).length = widthQ q s := by
  have h (l : Polys) : (crossP (fieldQ q) l (errorPlus q)).length = l.length * (dimQ q + 1) := by
    induction l with
    | nil => simp [crossP]
    | cons p l ih =>
      unfold crossP at *
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
      simp [errorPlus,Nat.add_comm]
  exact h _

theorem get_cross (c : FieldCode) (l a : Polys) {b i : ℕ}
    (hb : b < l.length) (hi : i < a.length) :
    getP (crossP c l a) (b * a.length + i) = mulP c (getP l b) (getP a i) := by
  induction l generalizing b with
  | nil => simp at hb
  | cons p l ih =>
    rw [crossP,List.flatMap_cons]
    cases b with
    | zero =>
      simp only [getP,zero_mul,zero_add,List.getElem?_append_left
        (show i < (a.map (mulP c p)).length by simpa using hi),List.getElem?_map,
        List.getElem?_eq_getElem hi,List.getElem?_cons_zero,Option.map_some,Option.getD_some]
    | succ b =>
      rw [Nat.succ_mul,Nat.add_right_comm]
      simp only [getP,List.getElem?_cons_succ,List.getElem?_append_right
        (show (a.map (mulP c p)).length ≤ b * a.length + i + a.length by simp),
        List.length_map,Nat.add_sub_cancel]
      exact ih (Nat.lt_of_succ_lt_succ hb)

theorem get_embed (hb : v.1 < s.1.1.length) (hi : v.2 < dimQ q + 1) :
    getP (embedP q s) (slot q v) =
    mulP (fieldQ q) (getP s.1.1 v.1) (getP (errorPlus q) v.2) := by
  simpa only [errorPlus,List.length_cons,List.length_map,List.length_range,embedP,slot]
    using get_cross (fieldQ q) s.1.1 (errorPlus q) hb
      (show v.2 < (errorPlus q).length by simpa [errorPlus] using hi)

theorem row_over (x : ℕ → R) (l : Polys) {i : ℕ} (hi : l.length ≤ i) :
    row α x l i = 0 := by simp [row,getP,List.getElem?_eq_none hi,ev]

theorem ev_homog {p : Poly} (hp : homog p = true) (x : ℕ → R) (a : R) :
    ev α (fun i => a * x i) p = a ^ degreeP p * ev α x p := by
  simp only [homog,Bool.not_eq_true',List.any_eq_false,Bool.not_eq_false,
    same,decide_eq_true_eq] at hp
  unfold ev
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  rw [List.prod_map_mul,List.map_const',List.prod_replicate,hp b hb]
  ring

theorem ev_bound {p : Poly} {m : ℕ} (hp : clean m p = true)
    {x y : ℕ → R} (he : ∀ j < m, x j = y j) : ev α x p = ev α y p := by
  simp [clean,below] at hp
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [List.map_congr_left (l := a.1) (f := x) (g := y) (fun j hj => he j ((hp a.1 a.2 ha).1 j hj))]

include hu in
theorem shape_info : (∀ p ∈ u.1.1.1.2, clean (widthQ q u.1.1) p = true ∧ homog p = true) ∧
    (∀ ls ∈ u.1.2, ∀ l ∈ ls, siteOK q u.1.1 l = true) := by
  simp only [R31Recipes58.verify,shaped,neat,Bool.and_eq_true,Bool.not_eq_true',
    List.any_eq_false,Bool.not_eq_false] at hu
  have h := hu.1.1.2
  exact ⟨fun p hp => ⟨h.1.1.2 p hp,h.1.2 p hp⟩,by simpa using h.2⟩

include hc in
theorem tor_eq (y : ℕ → R) :
    ev α y (torusEq q) = 0 ↔ ((List.range (dimQ q)).map y).prod * y (dimQ q) = 1 := by
  rw [torusEq,ev_sub,ev_prod hc,ev_unit,sub_eq_zero,List.range_succ]
  simp [Function.comp_def]

include hc in
theorem divisor_eq (v : Pivot) (x : ℕ → R) :
    ev α x (divisorP q v) = x (slot q (v.1,0)) *
      ((List.range (dimQ q)).map fun j => x (slot q (v.1,j+1))).prod := by
  simp [divisorP,ev_prod hc,y0,tailY,Function.comp_def]

include hc in
theorem recover_column {x y : ℕ → R} (hv : v ∈ pivots q s)
    (hy : (tor q s v).Holds α y) (hm : Matched α q s v x y) :
    IsUnit (ev α x (divisorP q v)) ∧ IsUnit (x (slot q (v.1,0))) ∧
    ∀ j < dimQ q, x (slot q (v.1,j+1)) = x (slot q (v.1,0)) * y j := by
  obtain ⟨hb,hi⟩ := pivot_bounds hv
  have hp : IsUnit (row α y (embedP q s) (slot q v)) := hy.2.2
  have hH : IsUnit (ev α y (getP s.1.1 v.1)) := by
    have he := hp
    rw [row,get_embed hb hi,ev_mul hc] at he
    exact (IsUnit.mul_iff.mp he).1
  have h0 := hm (slot q (v.1,0))
  rw [row,get_embed (v := (v.1,0)) hb (Nat.succ_pos _),ev_mul hc] at h0
  change ev α y _ * ev α y unitP = _ at h0
  rw [ev_unit,mul_one] at h0
  have hz : IsUnit (x (slot q (v.1,0))) := (IsUnit.mul_iff.mp (h0 ▸ hH :
    IsUnit (x (slot q (v.1,0)) * row α y (embedP q s) (slot q v)))).1
  have hx (j : ℕ) (hj : j < dimQ q) :
      x (slot q (v.1,j+1)) = x (slot q (v.1,0)) * y j := by
    have h := hm (slot q (v.1,j+1))
    rw [row,get_embed (v := (v.1,j+1)) hb (Nat.succ_lt_succ hj),ev_mul hc] at h
    have he : getP (errorPlus q) (j+1) = atom j := by simp [getP,errorPlus,List.getElem?_range hj]
    rw [he,ev_atom,h0] at h
    apply hp.mul_right_cancel
    rw [← h,mul_right_comm]
  refine ⟨?_,hz,hx⟩
  rw [divisor_eq hc]
  apply hz.mul
  apply List.prod_isUnit_iff.mpr
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  rw [hx j (List.mem_range.mp hj)]
  have he := (tor_eq hc y).mp (hy.2.1 _ List.mem_cons_self)
  exact hz.mul (List.prod_isUnit_iff.mp (IsUnit.of_mul_eq_one _ he) _
    (List.mem_map_of_mem hj))

include hc hu in
theorem normalized {y : ℕ → R} (hv : v ∈ pivots q u.1.1)
    (hy : (tor q u.1.1 v).Holds α y) :
    ∃ x, (chart q u.1.1 v).Holds α x ∧ Matched α q u.1.1 v x y := by
  let a := row α y (embedP q u.1.1)
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (show IsUnit (a (slot q v)) from hy.2.2)
  let x := fun j => b * a j
  have hm : Matched α q u.1.1 v x y := by
    intro j
    change a j = b * a j * a (slot q v)
    rw [mul_comm b,mul_assoc,mul_comm b,hb,mul_one]
  refine ⟨x,⟨?_,?_,(recover_column hc hv hy hm).1⟩,hm⟩
  · intro j hj
    change b * row α y (embedP q u.1.1) j = 0
    rw [row_over _ _ (by rw [embed_len]; exact hj),mul_zero]
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [ev_sub,ev_atom,ev_unit,sub_eq_zero]
      exact (mul_comm _ _).trans hb
    · have ht : ([torusEq q],substP (fieldQ q) (embedP q u.1.1) p) ∈ goalsFor q u :=
        List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_,List.mem_map_of_mem hp,rfl⟩))
      have he := task_eq hc hu ht y hy.2.1
      rw [ev_subst hc] at he
      rw [ev_homog ((shape_info hu).1 _ hp).2 a b,show ev α a p = 0 from he,mul_zero]

include hc in
theorem back_torus (s : R31Recipes58.Spec) (v : Pivot) (x : ℕ → R)
    (hd : ev α x (divisorP q v) * x (widthQ q s + 1) = 1) :
    let y := row α x (back q s v)
    (∀ i, dimQ q + 1 ≤ i → y i = 0) ∧ ev α y (torusEq q) = 0 := by
  intro y
  let t := tailY q v
  let w := atom (widthQ q s + 1)
  let a := mulP (fieldQ q) (prodP (fieldQ q) t) w
  let b := mulP (fieldQ q) (power (fieldQ q) (y0 q v) (dimQ q+1)) w
  have ht : t.length = dimQ q := by simp [t,tailY]
  have hy : ((List.range (dimQ q)).map y) = t.map (fun p => ev α x (mulP (fieldQ q) a p)) := by
    apply List.ext_getElem
    · simp [ht]
    · intro i hi hi'
      have hi₀ : i < dimQ q := by simpa using hi
      rw [List.getElem_map,List.getElem_range]
      change row α x ((t.map (mulP (fieldQ q) a)) ++ [b]) i = _
      simp [row,getP,List.getElem?_append_left (show i < (t.map (mulP (fieldQ q) a)).length
        by simpa [ht] using hi₀),List.getElem?_eq_getElem (show i < t.length by omega)]
  have hy' : y (dimQ q) = ev α x b := by
    change row α x (t.map (mulP (fieldQ q) a) ++ [b]) (dimQ q) = _
    simp [row,getP,ht]
  constructor
  · intro i hi
    exact row_over _ _ (by simpa [back,tailY] using hi)
  · rw [tor_eq hc,hy,hy']
    simp only [ev_mul hc,List.prod_map_mul,List.map_const',List.prod_replicate,ht]
    have hh : ev α x (y0 q v) * (t.map (ev α x)).prod * ev α x w = 1 := by
      simpa only [divisorP,ev_prod hc,List.map_cons,List.prod_cons,ev_atom,t,w] using hd
    unfold a b
    rw [ev_mul hc,ev_prod hc,ev_mul hc,ev_power hc]
    calc
      _ = (ev α x (y0 q v) * (t.map (ev α x)).prod * ev α x w) ^ (dimQ q + 1) := by
          rw [mul_pow,mul_pow,pow_succ _ (dimQ q),pow_succ _ (dimQ q),pow_succ _ (dimQ q)]
          ring
      _ = 1 := by rw [hh,one_pow]

theorem chart_exists (hv : v ∈ pivots q u.1.1) :
    ∃ i, i < (pivots q u.1.1).length ∧
      ∀ t ∈ chartTasks q u.1.1 v (atChart u.1.2 i) u.2.2, t ∈ goalsFor q u := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hv
  refine ⟨i,hi,fun t ht => chart_in hi ?_⟩
  rwa [List.getElem?_eq_getElem hi,Option.getD_some,he]

include hc hu in
theorem rank_one {x : ℕ → R} (hv : v ∈ pivots q u.1.1)
    (hx : ∀ p ∈ baseI q u.1.1 v, ev α x p = 0) :
    ∀ j ∈ pivots q u.1.1, x (slot q j) = x (slot q (v.1,j.2)) * x (slot q (j.1,v.2)) := by
  obtain ⟨_,_,hin⟩ := chart_exists hv
  intro j hj
  have h := task_eq hc hu (hin _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_map_of_mem
      (f := fun k : Pivot => subP (atom (slot q k)) (mulP (fieldQ q)
        (atom (slot q (v.1,k.2))) (atom (slot q (k.1,v.2))))) hj,rfl⟩))))) x hx
  rwa [ev_sub,ev_mul hc,ev_atom,ev_atom,ev_atom,sub_eq_zero] at h

include hc hu in
theorem inverse_chart {x : ℕ → R} (hv : v ∈ pivots q u.1.1)
    (hx : (chart q u.1.1 v).Holds α x) :
    ∃ y, (tor q u.1.1 v).Holds α y ∧ Matched α q u.1.1 v x y := by
  let s := u.1.1
  let m := widthQ q s
  obtain ⟨i,_,hin⟩ := chart_exists hv
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hx.2.2
  let z := Function.update x (m+1) w
  have hz (j : ℕ) (hj : j < m) : z j = x j := Function.update_of_ne (by omega) _ _
  have hd : ev α z (divisorP q v) * z (widthQ q s + 1) = 1 := by
    obtain ⟨hb,_⟩ := pivot_bounds hv
    have he : ev α z (divisorP q v) = ev α x (divisorP q v) := by
      rw [divisor_eq hc,divisor_eq hc,hz _ (slot_lt (v := (v.1,0)) hb (Nat.succ_pos _))]
      congr 2
      apply List.map_congr_left
      intro j hj
      exact hz _ (slot_lt (v := (v.1,j+1)) hb (Nat.succ_lt_succ (List.mem_range.mp hj)))
    rw [he,show z (widthQ q s+1) = w from Function.update_self ..]
    exact hw
  have ht : ∀ p ∈ torusI q s v, ev α z p = 0 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [inverseEq,ev_sub,ev_mul hc,ev_atom,ev_unit,hd,sub_self]
    have h := hx.2.1 p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨hb,hi⟩ := pivot_bounds hv
      rw [ev_sub,ev_atom,hz _ (slot_lt hb hi),ev_unit]
      rwa [ev_sub,ev_atom,ev_unit] at h
    · rw [ev_bound ((shape_info hu).1 p hp).1 hz]
      exact h
  let y := row α z (back q s v)
  obtain ⟨hlen,hy⟩ := back_torus hc s v z hd
  have he (j : ℕ) (hj : j < m) : ev α z (getP (forward q s v) j) = row α y (embedP q s) j := by
    have hl : j < (embedP q s).length := by rwa [embed_len]
    simp only [forward,getP,row,List.getElem?_map,List.getElem?_eq_getElem hl,
      Option.map_some,Option.getD_some,ev_subst hc]
    rfl
  have hm : Matched α q s v x y := by
    intro j
    by_cases hj : j < m
    · have ht' : (torusI q s v, subP (getP (forward q s v) j)
          (mulP (fieldQ q) (atom j) (getP (forward q s v) (slot q v)))) ∈ goalsFor q u :=
        hin _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,rfl⟩)))
      have hr := task_eq hc hu ht' z ht
      obtain ⟨hb,hi⟩ := pivot_bounds hv
      rwa [ev_sub,ev_mul hc,ev_atom,hz _ hj,he _ hj,he _ (slot_lt hb hi),sub_eq_zero] at hr
    · have hn := Nat.le_of_not_lt hj
      rw [row_over _ _ (by rw [embed_len];exact hn),hx.1 _ hn,zero_mul]
  refine ⟨y,⟨hlen,fun p hp => ?_,?_⟩,hm⟩
  · rw [List.mem_singleton.mp hp]
    exact hy
  · let I : Ideal R := Ideal.span {row α y (embedP q s) (slot q v)}
    have hunit : (torusEq q :: embedP q s,unitP) ∈ goalsFor q u :=
      List.mem_append_left _ List.mem_cons_self
    apply Ideal.span_singleton_eq_top.mp
    apply (Ideal.eq_top_iff_one _).mpr
    rw [← ev_unit α y]
    apply task_mem hc hu hunit
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hy]; exact I.zero_mem
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hp
    have h := hm j
    rw [row,getP,hj,Option.getD_some] at h
    exact Ideal.mem_span_singleton'.mpr ⟨x j,h.symm⟩

include hc in
theorem match_unique_y {x y z : ℕ → R} (hv : v ∈ pivots q s)
    (hy : (tor q s v).Holds α y) (hz : (tor q s v).Holds α z)
    (h : Matched α q s v x y) (h' : Matched α q s v x z) : y = z := by
  obtain ⟨_,hu₀,he⟩ := recover_column hc hv hy h
  have he' := (recover_column hc hv hz h').2.2
  have hsmall (j : ℕ) (hj : j < dimQ q) : y j = z j :=
    hu₀.mul_left_cancel ((he j hj).symm.trans (he' j hj))
  funext j
  rcases lt_trichotomy j (dimQ q) with hj | rfl' | hj
  · exact hsmall _ hj
  · rw [rfl']
    have h₁ := (tor_eq hc y).mp (hy.2.1 _ List.mem_cons_self)
    have h₂ := (tor_eq hc z).mp (hz.2.1 _ List.mem_cons_self)
    rw [List.map_congr_left (f := z) (g := y) (fun i hi =>
      (hsmall i (List.mem_range.mp hi)).symm)] at h₂
    exact (IsUnit.of_mul_eq_one _ h₁).mul_left_cancel (h₁.trans h₂.symm)
  · rw [hy.1 j hj,hz.1 j hj]

theorem match_unique_x {x x' y : ℕ → R}
    (hy : (tor q s v).Holds α y) (h : Matched α q s v x y)
    (h' : Matched α q s v x' y) : x = x' := by
  funext j
  exact hy.2.2.mul_right_cancel ((h j).symm.trans (h' j))

-- The ring equivalence remembers the actual column ratios, including over nonreduced rings.
include hc hu in
theorem localized (hv : v ∈ pivots q u.1.1) :
    let A := chart q u.1.1 v
    let B := tor q u.1.1 v
    ∃ e : A.RingOn α ≃ₐ[K] B.RingOn α,
      Matched α q u.1.1 v (e ∘ A.point α) (B.point α) ∧
      Matched α q u.1.1 v (A.point α) (e.symm ∘ B.point α) := by
  intro A B
  obtain ⟨x,hx,hm⟩ := normalized hc hu hv (B.generic α)
  obtain ⟨y,hy,hn⟩ := inverse_chart hc hu hv (A.generic α)
  obtain ⟨f,hf⟩ := A.lift_point hx
  obtain ⟨g,hg⟩ := B.lift_point hy
  subst x y
  have h₁ : f.comp g = AlgHom.id K (B.RingOn α) := by
    apply B.hom_ext
    exact match_unique_y hc hv (B.map_holds hy f) (B.generic α) (map_match hn f) hm
  have h₂ : g.comp f = AlgHom.id K (A.RingOn α) := by
    apply A.hom_ext
    exact match_unique_x hy (map_match hm g) hn
  exact ⟨AlgEquiv.ofAlgHom f g h₁ h₂,hm,hn⟩

open CategoryTheory in
include hc hu in
theorem affine_iso (hv : v ∈ pivots q u.1.1) :
    Nonempty (AlgebraicGeometry.Spec (CommRingCat.of ((tor q u.1.1 v).RingOn α)) ≅
      AlgebraicGeometry.Spec (CommRingCat.of ((chart q u.1.1 v).RingOn α))) := by
  obtain ⟨e,_⟩ := localized hc hu hv
  exact ⟨AlgebraicGeometry.Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op⟩

def validSite (q : Request) (u : Cert) (v : Pivot) (l : Site) : Prop :=
  v ∈ pivots q u.1.1 ∧ siteOK q u.1.1 l = true ∧
  ∀ t ∈ localTasks q u.1.1 v l u.2.2, t ∈ goalsFor q u

def spanAt (α : K) (x : ℕ → R) (l : Polys) : Ideal R :=
  Ideal.span {a | ∃ p ∈ l, ev α x p = a}

theorem in_span {x : ℕ → R} {p : Poly} {l : Polys} (hp : p ∈ l) :
    ev α x p ∈ spanAt α x l := Ideal.subset_span ⟨p,hp,rfl⟩

include hc hu in
theorem full_cover (hv : v ∈ pivots q u.1.1) :
    ∃ ls : List Site, (∀ l ∈ ls, validSite q u v l) ∧
      ∀ (R : Type) [CommRing R] [Algebra K R] (x : ℕ → R),
        (∀ p ∈ baseI q u.1.1 v, ev α x p = 0) →
        spanAt α x (ls.map fun l => l.1.1) = ⊤ := by
  obtain ⟨i,hi,hin⟩ := chart_exists hv
  have hl : u.1.2.length = (pivots q u.1.1).length := by
    simp only [R31Recipes58.verify,shaped,Bool.and_eq_true,same,decide_eq_true_eq] at hu
    exact hu.1.1.2.1.1.1.1.2
  let ls := atChart u.1.2 i
  refine ⟨ls,fun l h => ⟨hv,(shape_info hu).2 ls ?_ l h,fun t ht => hin t
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,h,ht⟩))⟩,?_⟩
  · simp [ls,atChart,show i < u.1.2.length by omega]
  · intro R _ _ x hx
    have ht : (ls.map (fun l => l.1.1) ++ baseI q u.1.1 v,unitP) ∈ goalsFor q u :=
      hin _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        List.mem_cons_self)))
    rw [Ideal.eq_top_iff_one,← ev_unit α x]
    apply task_mem hc hu ht
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact in_span h
    · rw [hx _ h]; exact Ideal.zero_mem _

variable {l : Site}
include hc hu in
theorem site_equal (hl : validSite q u v l) (x : ℕ → R)
    (hi : ev α x l.1.1 * x (widthQ q u.1.1) = 1) :
    spanAt α x (baseI q u.1.1 v) = spanAt α x l.1.2 := by
  let s := u.1.1
  let inv := inverseEq (fieldQ q) l.1.1 (widthQ q s)
  have h0 : ev α x inv = 0 := by
    unfold inv
    rw [inverseEq,ev_sub,ev_mul hc,ev_atom,ev_unit,hi,sub_self]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    have ht : (inv :: l.1.2,p) ∈ goalsFor q u := hl.2.2 _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_,hp,rfl⟩))))
    apply task_mem hc hu ht
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [h0]; exact Ideal.zero_mem _
    · exact in_span hw
  · apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    have ht : (siteI q s v l,p) ∈ goalsFor q u := hl.2.2 _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_,hp,rfl⟩))))
    apply task_mem hc hu ht
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [h0]; exact Ideal.zero_mem _
    · exact in_span hw

include hc hu in
theorem site_tests (hl : validSite q u v l) (x : ℕ → R)
    (hx : ∀ p ∈ siteI q u.1.1 v l, ev α x p = 0) :
    IsUnit (ev α x (frameJ q u.1.1 l)) ∧ spanAt α x l.2.2 = ⊤ ∧
    ev α x (reducedP q l) ∣ ev α x (boundary q v) ∧
    ev α x (boundary q v) ∣ ev α x (reducedP q l) ^ (u.2.2 + 1) := by
  let s := u.1.1
  let a := siteI q s v l
  have H {p r : Poly} (ht : (p :: a,r) ∈ localTasks q s v l u.2.2) :
      ev α x r ∈ Ideal.span {ev α x p} := by
    apply task_mem hc hu (hl.2.2 _ ht)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Ideal.subset_span (Set.mem_singleton _)
    · rw [hx _ hw]; exact Ideal.zero_mem _
  refine ⟨?_,?_,?_,?_⟩
  · rw [← Ideal.span_singleton_eq_top,Ideal.eq_top_iff_one,← ev_unit α x]
    exact H (by simp [localTasks,a,s])
  · rw [Ideal.eq_top_iff_one,← ev_unit α x]
    have ht : (l.2.2 ++ a,unitP) ∈ goalsFor q u := hl.2.2 _ (by simp [localTasks,a,s])
    apply task_mem hc hu ht
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact in_span hw
    · rw [hx _ hw]; exact Ideal.zero_mem _
  · exact Ideal.mem_span_singleton.mp (H (by simp [localTasks,a,s]))
  · rw [← ev_power hc]
    exact Ideal.mem_span_singleton.mp (H (by simp [localTasks,a,s]))

include hc hu in
theorem division (hl : validSite q u v l) (x : ℕ → R)
    (hx : ∀ p ∈ siteI q u.1.1 v l, ev α x p = 0)
    (hd : ev α x (divisorP q v) * x (widthQ q u.1.1 + 1) = 1)
    {j : ℕ} (hj : j < (positives q u.1.1).length) :
    ev α x (factorLeft q u.1.1 v l) *
      row α (row α x (back q u.1.1 v)) (positives q u.1.1) j =
    ev α x (factorRight q u.1.1 v l) * row α x l.2.2 j := by
  let s := u.1.1
  have ht : (inverseEq (fieldQ q) l.1.1 (widthQ q s) :: torusI q s v,
      divisionEq q s v l j) ∈ goalsFor q u :=
    hl.2.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_map.mpr
      ⟨j,List.mem_range.mpr hj,rfl⟩,rfl⟩))
  have h := task_eq hc hu ht x (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hx _ List.mem_cons_self
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [inverseEq,ev_sub,ev_mul hc,ev_atom,ev_unit,hd,sub_self]
    · exact hx _ (List.mem_cons_of_mem _ hp))
  rwa [divisionEq,ev_sub,ev_mul hc,ev_mul hc,ev_subst hc,sub_eq_zero] at h

section Determinants
open Matrix R31Disc57

theorem cut_eq {w : Words} {i : ℕ} (hi : i < w.length) : cutWord w i = w.eraseIdx i := by
  apply List.ext_getElem
  · simp [cutWord,deleteColumn,List.length_eraseIdx_of_lt hi]
  intro j hj hk
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hj,← List.getElem?_eq_getElem hk,List.getElem?_eraseIdx]
  have hj' : j < w.length - 1 := by simpa [cutWord,deleteColumn] using hj
  rw [cutWord,deleteColumn,List.getElem?_map,List.getElem?_range hj',Option.map_some]
  split
  next h => simp [R31Disc57.col,below,h,List.getElem?_eq_getElem (show j < w.length by omega)]
  next h => simp [R31Disc57.col,below,h,List.getElem?_eq_getElem (show j+1 < w.length by omega)]

def minors (c : FieldCode) (rs : List Polys) (b : List Minor) :=
  (rs.foldl (fun l a => l.flatMap (expansion c a)) b).flatMap Prod.fst

theorem minors_add (c : FieldCode) (rs : List Polys) (b b' : List Minor) :
    minors c rs (b ++ b') = minors c rs b ++ minors c rs b' := by
  induction rs generalizing b b' with
  | nil => exact List.flatMap_append
  | cons a rs ih =>
    simp only [minors,List.foldl_cons,List.flatMap_append]
    exact ih _ _

theorem minors_sum (α : K) (x : ℕ → R) (c : FieldCode) (rs : List Polys) (b : List Minor) :
    ev α x (minors c rs b) = (b.map fun a => ev α x (minors c rs [a])).sum := by
  induction b with
  | nil =>
    have h : minors c rs [] = [] := by
      induction rs with
      | nil => rfl
      | cons a rs ih => exact ih
    rw [h]; rfl
  | cons a b ih =>
    rw [List.map_cons,List.sum_cons,← ih,← ev_append,← minors_add]
    rfl

def mat (α : K) (x : ℕ → R) (rs : List Polys) (w : Words) (d : ℕ) :
    Matrix (Fin d) (Fin d) R :=
  of fun i j => row α x (rs[i.val]?.getD []) (col w j.val)

theorem mat_minor (α : K) (x : ℕ → R) (r : Polys) (rs : List Polys)
    (w : Words) (d : ℕ) (h : w.length = d+1) (j : Fin (d+1)) :
    mat α x rs (cutWord w j.val) d =
      (mat α x (r::rs) w (d+1)).submatrix Fin.succ j.succAbove := by
  ext i k
  have he : col (cutWord w j.val) k.val = col w (j.succAbove k).val := by
    rw [cut_eq (by rw [h]; exact j.isLt),R31Disc57.col,List.getElem?_eraseIdx]
    rcases lt_or_ge k.castSucc j with hl|hl
    · rw [Fin.succAbove_of_castSucc_lt _ _ hl,ite_eq_left (show k.val < j.val from hl)]
      rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ hl,ite_eq_right (show ¬k.val < j.val from not_lt.mpr hl)]
      rfl
  simp only [mat,of_apply,submatrix_apply,he,Fin.val_succ,List.getElem?_cons_succ]

variable (hc' : Isolates c (σ α))
include hc' in
theorem eval_minor (x : ℕ → R) (rs : List Polys) (p : Poly) (w : Words)
    (d : ℕ) (hr : rs.length = d) (hw : w.length = d) :
    ev α x (minors c rs [(p,w)]) = ev α x p * (mat α x rs w d).det := by
  induction d generalizing rs p w with
  | zero =>
    rw [det_fin_zero,mul_one,List.length_eq_zero_iff.mp hr]
    simp [minors]
  | succ d ih =>
    cases rs with
    | nil => simp at hr
    | cons r rs =>
      have hr' : rs.length = d := Nat.succ.inj hr
      change ev α x (minors c rs ([(p,w)].flatMap (expansion c r))) = _
      rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,minors_sum,expansion]
      simp only [hw,List.map_map]
      rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
        ← Fin.sum_univ_eq_sum_range,det_succ_row_zero,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hj : (cutWord w j.val).length = d := by simp [cutWord,deleteColumn,hw]
      rw [Function.comp_apply,ih _ _ _ hr' hj,mat_minor _ _ r _ _ _ hw,ev_mul hc',ev_mul hc']
      have hs : ev α x [([],[(signAt j.val,1)])] = (-1:R) ^ j.val := by
        simp [ev,Coeff.eval,sign_eq]
      rw [hs]
      simp only [mat,of_apply,Fin.val_zero,List.getElem?_cons_zero,Option.getD_some,row,mul_assoc]

include hc' in
theorem eval_det (x : ℕ → R) (rs : List Polys) (d : ℕ) (hr : rs.length = d) :
    ev α x (detP c rs) =
      (of fun i j : Fin d => row α x (rs[i.val]?.getD []) j.val).det := by
  change ev α x (minors c rs [(unitP,List.range rs.length)]) = _
  rw [hr,eval_minor hc' _ _ _ _ d hr List.length_range,ev_unit,one_mul]
  congr 1
  ext i j
  simp [mat,R31Disc57.col]

end Determinants

section Differential
open TrivSqZeroExt

def tangent (x y : ℕ → R) (i : ℕ) : DualNumber R := inl (x i) + inr (y i)

@[simp] theorem tangent_fst (x y : ℕ → R) (i : ℕ) : (tangent x y i).fst = x i := by
  simp [tangent]

@[simp] theorem tangent_snd (x y : ℕ → R) (i : ℕ) : (tangent x y i).snd = y i := by
  simp [tangent]

theorem tangent_base (x y : ℕ → R) (p : Poly) : (ev α (tangent x y) p).fst = ev α x p := by
  simpa [Function.comp_def] using map_ev (α := α) (fstHom K R R) (tangent x y) p

theorem word_diff (x y : ℕ → R) (w : Words) :
    (w.map (tangent x y)).prod.snd =
      ((List.range w.length).map fun i => (List.map x (w.eraseIdx i)).prod *
        y (R31Disc57.col w i)).sum := by
  have hf (l : Words) : (l.map (tangent x y)).prod.fst = (l.map x).prod := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons,List.prod_cons,fst_mul,tangent_fst,ih]; rfl
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,snd_mul,tangent_fst,tangent_snd,op_smul_eq_mul,
      smul_eq_mul,hf,ih,← List.sum_map_mul_left,List.length_cons,List.range_succ_eq_map,
      List.map_cons,List.sum_cons,List.map_map]
    simp only [Function.comp_def,List.eraseIdx_cons_succ,List.map_cons,List.prod_cons,
      R31Disc57.col,List.getElem?_cons_succ,List.eraseIdx_cons_zero,List.getElem?_cons_zero,
      Option.getD_some,mul_assoc]
    rw [add_comm,mul_comm (y a)]

theorem partial_term (α : K) (x : ℕ → R) (j : ℕ) (w : Words) (b : Coeff) :
    ev α x (partialP j [(w,b)]) =
      ((List.range w.length).map fun i => if R31Disc57.col w i = j then
        algebraMap K R (b.eval α) * (List.map x (w.eraseIdx i)).prod else 0).sum := by
  rw [List.sum_map_ite]
  simp only [partialP,List.flatMap_cons,List.flatMap_nil,List.append_nil,ev,
    List.map_map,Function.comp_def,same,List.map_const',List.sum_replicate,smul_zero,add_zero]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [cut_eq (List.mem_range.mp (List.mem_filter.mp hi).1)]

theorem differential (α : K) (x y : ℕ → R) {m : ℕ} (hy : ∀ j, m ≤ j → y j = 0) (p : Poly) :
    (ev α (tangent x y) p).snd = ∑ j : Fin m, ev α x (partialP j.val p) * y j.val := by
  have term (w : Words) (b : Coeff) :
      (ev α (tangent x y) [(w,b)]).snd =
        ∑ j : Fin m, ev α x (partialP j.val [(w,b)]) * y j.val := by
    have hs : (algebraMap K (DualNumber R) (b.eval α)).snd = 0 := rfl
    have hf : (algebraMap K (DualNumber R) (b.eval α)).fst = algebraMap K R (b.eval α) := rfl
    rw [ev,List.map_singleton,List.sum_singleton,snd_mul,hs,hf,smul_zero,add_zero,
      smul_eq_mul,word_diff,← List.sum_map_mul_left,Fin.sum_univ_eq_sum_range
        (fun j => ev α x (partialP j [(w,b)]) * y j) m]
    simp_rw [partial_term,← List.sum_map_mul_right,← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_range]
    split
    · rw [mul_assoc]
    next h => rw [hy _ (Nat.le_of_not_lt h),mul_zero,mul_zero]
  induction p with
  | nil => simp [partialP,ev]
  | cons a p ih =>
    have ht (j : ℕ) : partialP j (a::p) = partialP j [a] ++ partialP j p := by
      simp [partialP]
    rw [show a::p = [a] ++ p from rfl,ev_append,snd_add,ih,term a.1 a.2]
    simp only [List.singleton_append,ht,ev_append,add_mul,Finset.sum_add_distrib]

end Differential

section Regular
open TrivSqZeroExt

-- If δt = 1 then t is regular. Descend the stabilized chain of annihilators
-- by differentiating t^(k+1) a = 0. No reducedness or domain assumption.
theorem regular_by_jet [CharZero K] [IsNoetherianRing R] (d : R →ₐ[K] DualNumber R)
    (hd : ∀ a, (d a).fst = a) {t : R} (ht : (d t).snd = 1) :
    t ∈ nonZeroDivisors R := by
  let L := fun n : ℕ => LinearMap.ker (LinearMap.mulLeft R (t^n))
  have step (n : ℕ) : L n ≤ L (n+1) := by
    intro b hb
    change t^n * b = 0 at hb
    change t^(n+1) * b = 0
    rw [pow_succ',mul_assoc,hb,mul_zero]
  have : WellFoundedGT (Submodule R R) := IsNoetherian.wellFoundedGT
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := wellFounded_gt.has_min (Set.range L) ⟨_,0,rfl⟩
  have stop : L (k+1) ≤ L k :=
    Classical.byContradiction fun hn => hk _ ⟨k+1,rfl⟩ (lt_of_le_not_ge (step k) hn)
  have desc (n : ℕ) (h : L (n+2) ≤ L (n+1)) : L (n+1) ≤ L n := by
    intro a ha
    change t^(n+1) * a = 0 at ha
    change t^n * a = 0
    have e := congrArg (fun b => (d b).snd) ha
    simp only [map_mul,map_pow,map_zero,snd_mul,snd_zero,fst_pow,hd,snd_pow,ht,
      smul_eq_mul,mul_one,op_smul_eq_mul,nsmul_eq_mul,Nat.pred_succ,mul_assoc] at e
    have h₁ : t^(n+2) * (d a).snd = 0 := by
      rw [pow_succ',mul_assoc,eq_neg_of_add_eq_zero_left e,mul_neg,← mul_assoc,
        mul_comm t, mul_assoc,← mul_assoc t,← pow_succ',ha,mul_zero,neg_zero]
    have h₂ : t^(n+1) * (d a).snd = 0 := h h₁
    rw [h₂,zero_add] at e
    have hK : IsUnit ((n+1 : ℕ) : K) := isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n)
    have hR : IsUnit ((n+1 : ℕ) : R) := by simpa only [map_natCast] using hK.map (algebraMap K R)
    exact hR.mul_left_cancel (e.trans (mul_zero _).symm)
  have endstep (i : ℕ) : L (i+1) ≤ L i → L 1 ≤ L 0 := by
    induction i with
    | zero => exact id
    | succ i ih => exact fun h => ih (desc i h)
  apply mem_nonZeroDivisors_iff_left.mpr
  intro a ha
  have h : t^0 * a = 0 := endstep k stop (show t^1 * a = 0 by rwa [pow_one])
  simpa using h

theorem regular_dense {t : R} (ht : t ∈ nonZeroDivisors R) :
    Function.Injective (algebraMap R (Localization.Away t)) ∧
      Dense (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum R)) := by
  have hi := IsLocalization.injective (Localization.Away t) (Submonoid.powers_le.mpr ht)
  refine ⟨hi,?_⟩
  rw [dense_iff_closure_eq,← PrimeSpectrum.localization_away_comap_range (Localization.Away t),
    PrimeSpectrum.closure_range_comap,(RingHom.injective_iff_ker_eq_bot _).mp hi,
    PrimeSpectrum.zeroLocus_bot]

end Regular

def equations (l : Site) := l.1.2 ++ l.2.1.1 ++ l.2.1.2

def patch (q : Request) (s : R31Recipes58.Spec) (l : Site) : PatchData :=
  ⟨widthQ q s,l.1.2,l.1.1⟩

theorem site_shape (hl : validSite q u v l) :
    (equations l).length = widthQ q u.1.1 ∧
    ∀ p ∈ l.1.1 :: equations l, clean (widthQ q u.1.1) p = true := by
  have h := hl.2.1
  simp only [siteOK,same,decide_eq_true_eq,Bool.and_eq_true,neat,Bool.not_eq_true',
    List.any_eq_false,Bool.not_eq_false] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,_⟩,h₃⟩,_⟩ := h
  rw [equations,List.append_assoc,List.length_append,h₂,h₁]
  exact ⟨rfl,h₃⟩

include hc hu in
theorem site_coords (hl : validSite q u v l) {x : ℕ → R} (hx : IsUnit (ev α x l.1.1)) :
    ∃ z : ℕ → R, (∀ i < widthQ q u.1.1, z i = x i) ∧
      ev α z l.1.1 * z (widthQ q u.1.1) = 1 ∧
      spanAt α x (baseI q u.1.1 v) = spanAt α x l.1.2 ∧
      ((∀ p ∈ l.1.2, ev α x p = 0) → ∀ p ∈ siteI q u.1.1 v l, ev α z p = 0) := by
  let m := widthQ q u.1.1
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hx
  let z := Function.update x m b
  have he (i : ℕ) (hi : i < m) : z i = x i := Function.update_of_ne hi.ne _ _
  have hi : ev α z l.1.1 * z m = 1 := by
    rw [ev_bound ((site_shape hl).2 _ List.mem_cons_self) he,show z m = b from
      Function.update_self ..,hb]
  have ha (p : Poly) (hp : p ∈ baseI q u.1.1 v) : ev α z p = ev α x p := by
    rcases List.mem_cons.mp hp with rfl|hp
    · obtain ⟨ha,hb'⟩ := pivot_bounds hl.1
      rw [ev_sub,ev_sub,ev_atom,ev_atom,ev_unit,ev_unit,he _ (slot_lt ha hb')]
    exact ev_bound ((shape_info hu).1 _ hp).1 he
  have hf (p : Poly) (hp : p ∈ l.1.2) : ev α z p = ev α x p :=
    ev_bound ((site_shape hl).2 _ (by simp [equations,hp])) he
  have hspan (a : Polys) (h : ∀ p ∈ a, ev α z p = ev α x p) :
      spanAt α z a = spanAt α x a := by
    unfold spanAt
    congr 1
    ext t
    exact exists_congr fun p => and_congr_right fun hp => by rw [h p hp]
  have h := site_equal hc hu hl z hi
  refine ⟨z,he,hi,by rwa [hspan _ ha,hspan _ hf] at h,?_⟩
  intro h0 p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [inverseEq,ev_sub,ev_mul hc,ev_atom,ev_unit,hi,sub_self]
  have hm : ev α z p ∈ spanAt α z (baseI q u.1.1 v) := in_span hp
  rw [h,show spanAt α z l.1.2 = ⊥ from Ideal.span_eq_bot.mpr (by
    rintro _ ⟨w,hw,rfl⟩;rw [hf _ hw,h0 _ hw])] at hm
  exact Ideal.mem_bot.mp hm

open Matrix in
include hc in
theorem solve_tangent (m : ℕ) (ps : Polys) (z : ℕ → R) (hn : ps.length = m)
    (hJ : IsUnit (ev α z (detP (fieldQ q) (ps.map (jac m))))) (b : ℕ → R) :
    ∃ y : ℕ → R, (∀ j, m ≤ j → y j = 0) ∧
      ∀ i < m, (ev α (tangent z y) (getP ps i)).snd = b i := by
  let A : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun i j => ev α z (partialP j.val (getP ps i.val))
  have hj : IsUnit A.det := by
    rw [eval_det hc _ _ m (by simp [hn])] at hJ
    suffices (Matrix.of fun i j : Fin m =>
        row α z ((ps.map (jac m))[i.val]?.getD []) j.val) = A by rwa [this] at hJ
    ext i j
    simp [A,row,getP,jac,show i.val < ps.length by rw [hn];exact i.isLt]
  let d := A⁻¹ *ᵥ (fun i : Fin m => b i)
  let y := fun j => if h : j < m then d ⟨j,h⟩ else 0
  have hy (j : ℕ) (h : m ≤ j) : y j = 0 := by simp [y,Nat.not_lt.mpr h]
  refine ⟨y,hy,?_⟩
  intro i hi
  have he : A *ᵥ d = (fun i : Fin m => b i) := by
    rw [show d = _ from rfl]
    exact (mulVec_mulVec _ _ _).trans (by rw [mul_nonsing_inv A hj,one_mulVec])
  rw [differential _ _ _ hy]
  simpa only [A,mulVec,dotProduct,of_apply,y,Fin.isLt,↓reduceDIte] using congrFun he ⟨i,hi⟩

open TrivSqZeroExt in
include hc hu in
theorem site_jet (hl : validSite q u v l) :
    let D := patch q u.1.1 l
    let A := D.RingOn α
    ∃ d : A →ₐ[K] DualNumber A, (∀ a, (d a).fst = a) ∧
      ∀ p ∈ l.2.1.1, (d (ev α (D.point α) p)).snd = 1 := by
  intro D A
  let x := D.point α
  let m := widthQ q u.1.1
  have hx := D.generic α
  obtain ⟨z,hz,_,_,h⟩ := site_coords hc hu hl hx.2.2
  have hj := (site_tests hc hu hl z (h hx.2.1)).1
  let b := fun i : ℕ => if i < l.1.2.length then (0 : A) else 1
  obtain ⟨y,hy,he⟩ := solve_tangent hc m (equations l) z (site_shape hl).1 hj b
  have he' (i : ℕ) (hi : i < m) (p : Poly) (hp : (equations l)[i]? = some p) :
      (ev α (tangent x y) p).snd = b i := by
    have ht := (site_shape hl).2 p (List.mem_cons_of_mem _ (List.mem_iff_getElem?.mpr ⟨i,hp⟩))
    rw [ev_bound ht (y := tangent z y) (fun j hj => by simp [tangent,x,hz j hj])]
    simpa only [getP,hp,Option.getD_some] using he i hi
  have hd : D.Holds α (tangent x y) := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      have h0 : x i = 0 := hx.1 i hi
      simp [tangent,h0,hy i hi]
    · intro p hp
      obtain ⟨i,hp'⟩ := List.mem_iff_getElem?.mp (show p ∈ l.1.2 from hp)
      have hi := (List.getElem?_eq_some_iff.mp hp').choose
      have hi' : i < m := by
        have hn : (equations l).length = m := (site_shape hl).1
        simp only [equations,List.length_append] at hn
        omega
      have h0 : (equations l)[i]? = some p := by
        rw [equations,List.append_assoc,List.getElem?_append_left hi,hp']
      apply TrivSqZeroExt.ext
      · rw [tangent_base];exact hx.2.1 p hp
      · rw [he' _ hi' _ h0,snd_zero,show b i = 0 by simp [b,hi]]
    · rw [isUnit_iff_isUnit_fst,tangent_base]
      exact hx.2.2
  obtain ⟨d,hd'⟩ := D.lift_point hd
  have hbase : (fstHom K A A).comp d = AlgHom.id K A := by
    apply D.hom_ext
    rw [show ⇑((fstHom K A A).comp d) ∘ D.point α =
      (fstHom K A A) ∘ (d ∘ D.point α) from rfl,hd']
    funext i
    exact tangent_fst x y i
  refine ⟨d,fun a => DFunLike.congr_fun hbase a,?_⟩
  intro p hp
  obtain ⟨i,hp'⟩ := List.mem_iff_getElem?.mp hp
  have hi := (List.getElem?_eq_some_iff.mp hp').choose
  have hn : (equations l).length = m := (site_shape hl).1
  simp only [equations,List.length_append] at hn
  have heq : (equations l)[l.1.2.length+i]? = some p := by
    rw [equations,List.append_assoc,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,List.getElem?_append_left hi,hp']
  rw [map_ev,hd',he' _ (by omega) _ heq]
  simp [b]

include hc hu in
theorem site_regular [CharZero K] (hl : validSite q u v l) :
    let D := patch q u.1.1 l
    let x := D.point α
    ev α x (reducedP q l) ∈ nonZeroDivisors (D.RingOn α) ∧
    ev α x (divisorP q v) ∈ nonZeroDivisors (D.RingOn α) := by
  intro D x
  have : IsNoetherianRing (D.RingOn α) := IsLocalization.isNoetherianRing
    (Submonoid.powers (D.baseDen α)) _ (by infer_instance)
  obtain ⟨d,hd,ht⟩ := site_jet hc hu hl
  have hp (p : Poly) (h : p ∈ l.2.1.1) : ev α x p ∈ nonZeroDivisors (D.RingOn α) :=
    regular_by_jet d hd (ht p h)
  have he : ev α x (reducedP q l) ∈ nonZeroDivisors (D.RingOn α) := by
    rw [reducedP,ev_prod hc]
    exact Submonoid.list_prod_mem _ (by
      intro a ha
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha
      exact hp p hp')
  refine ⟨he,?_⟩
  have hx := D.generic α
  obtain ⟨z,hz,_,_,h⟩ := site_coords hc hu hl hx.2.2
  have heq : ev α z (reducedP q l) = ev α x (reducedP q l) := by
    rw [reducedP,ev_prod hc,ev_prod hc]
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp'
    exact ev_bound ((site_shape hl).2 p (by simp [equations,hp'])) hz
  obtain ⟨a,ha⟩ := (site_tests hc hu hl z (h hx.2.1)).2.2.2
  have hd' : ev α z (divisorP q v) = ev α x (divisorP q v) := by
    obtain ⟨hb,_⟩ := pivot_bounds hl.1
    rw [divisor_eq hc,divisor_eq hc,hz _ (slot_lt (v := (v.1,0)) hb (Nat.succ_pos _))]
    congr 2
    apply List.map_congr_left
    intro j hj
    exact hz _ (slot_lt (v := (v.1,j+1)) hb (Nat.succ_lt_succ (List.mem_range.mp hj)))
  rw [heq,boundary,ev_mul hc,hd'] at ha
  have hr := pow_mem he (u.2.2+1)
  rw [ha] at hr
  exact (mul_mem_nonZeroDivisors.mp (mul_mem_nonZeroDivisors.mp hr).1).1

namespace PatchData
open MvPolynomial
variable (D : PatchData)

def coord (α : K) (i : ℕ) : D.Base α :=
  if h : i < D.n then Ideal.Quotient.mk (D.ideal α) (X ⟨i,h⟩) else 0

theorem coord_small (α : K) (i : Fin D.n) :
    D.coord α i = Ideal.Quotient.mk (D.ideal α) (X i) := by simp [coord]

theorem coord_bounded (α : K) (i : ℕ) (hi : D.n ≤ i) : D.coord α i = 0 := by
  simp [coord,Nat.not_lt.mpr hi]

theorem base_eval (α : K) (p : Poly) :
    ev α (D.coord α) p = Ideal.Quotient.mk (D.ideal α) (p.val α D.n) := by
  have h : aeval (R := K) (fun i : Fin D.n => D.coord α i) =
      Ideal.Quotient.mkₐ K (D.ideal α) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X,coord_small]
    rfl
  rw [← ev_val (n := D.n) _ _ (D.coord_bounded α),h]
  rfl

theorem base_zero (α : K) (p : Poly) (hp : p ∈ D.eqs) : ev α (D.coord α) p = 0 := by
  rw [base_eval]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨p,hp,rfl⟩)

theorem base_lift {x : ℕ → R} (hx : ∀ i, D.n ≤ i → x i = 0)
    (he : ∀ p ∈ D.eqs, ev α x p = 0) :
    ∃ f : D.Base α →ₐ[K] R, f ∘ D.coord α = x := by
  let a := aeval (R := K) (fun i : Fin D.n => x i)
  have hker : D.ideal α ≤ RingHom.ker a.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact (ev_val x p hx).trans (he p hp)
  let g := Ideal.Quotient.liftₐ (D.ideal α) a fun b hb => hker hb
  refine ⟨g,?_⟩
  funext i
  by_cases hi : i < D.n
  · rw [Function.comp_apply,coord,dite_eq_left hi]
    exact aeval_X (R := K) (fun i : Fin D.n => x i) ⟨i,hi⟩
  · rw [Function.comp_apply,coord_bounded _ _ _ (Nat.le_of_not_lt hi),map_zero,
      hx i (Nat.le_of_not_lt hi)]

theorem base_ext {f g : D.Base α →ₐ[K] R} (h : f ∘ D.coord α = g ∘ D.coord α) : f = g := by
  apply Ideal.Quotient.algHom_ext K
  apply MvPolynomial.algHom_ext
  intro i
  have he := congrFun h i.val
  rw [Function.comp_apply,Function.comp_apply,coord_small] at he
  exact he

end PatchData

theorem span_zero {x : ℕ → R} {a : Polys} :
    spanAt α x a = ⊥ ↔ ∀ p ∈ a, ev α x p = 0 := by
  constructor
  · intro h p hp
    have he : ev α x p ∈ spanAt α x a := in_span hp
    rw [h] at he
    exact Ideal.mem_bot.mp he
  · intro h
    apply Ideal.span_eq_bot.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact h _ hp

include hc hu in
theorem patch_iff (hl : validSite q u v l) (x : ℕ → R) :
    (patch q u.1.1 l).Holds α x ↔
    (∀ i, widthQ q u.1.1 ≤ i → x i = 0) ∧
      (∀ p ∈ baseI q u.1.1 v, ev α x p = 0) ∧ IsUnit (ev α x l.1.1) := by
  have h (h0 : IsUnit (ev α x l.1.1)) :
      (∀ p ∈ baseI q u.1.1 v, ev α x p = 0) ↔ ∀ p ∈ l.1.2, ev α x p = 0 := by
    obtain ⟨_,_,_,he,_⟩ := site_coords hc hu hl h0
    rw [← span_zero,← span_zero,he]
  exact ⟨fun a => ⟨a.1,(h a.2.2).mpr a.2.1,a.2.2⟩,
    fun a => ⟨a.1,(h a.2.2).mp a.2.1,a.2.2⟩⟩

include hc hu in
theorem patch_local (hl : validSite q u v l) :
    let C := chart q u.1.1 v
    let D := patch q u.1.1 l
    let A := C.Base α
    let t := ev α (C.coord α) l.1.1
    ∃ f : A →ₐ[K] D.RingOn α, f ∘ C.coord α = D.point α ∧
      ∀ a, f a = 0 → ∃ n : ℕ, t^n * a = 0 := by
  intro C D A t
  have hd := (patch_iff hc hu hl _).mp (D.generic α)
  obtain ⟨f,hf⟩ := C.base_lift hd.1 hd.2.1
  refine ⟨f,hf,?_⟩
  let B := Localization.Away t
  let i := Algebra.algHom K A B
  have hh : D.Holds α (i ∘ C.coord α) := by
    apply (patch_iff hc hu hl _).mpr
    refine ⟨fun j hj => ?_,fun p hp => ?_,?_⟩
    · rw [Function.comp_apply,C.coord_bounded α j hj,map_zero]
    · rw [← map_ev,C.base_zero α p hp,map_zero]
    · rw [← map_ev]
      exact IsLocalization.Away.algebraMap_isUnit (S := B) t
  obtain ⟨g,hg⟩ := D.lift_point hh
  have hi : g.comp f = i := by
    apply C.base_ext
    rw [show ⇑(g.comp f) ∘ C.coord α = g ∘ (f ∘ C.coord α) from rfl,hf,hg]
  intro a ha
  have he : algebraMap A B a = 0 := by
    change i a = 0
    rw [← hi,AlgHom.comp_apply,ha,map_zero]
  obtain ⟨⟨_,n,rfl⟩,hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers t) B a).mp he
  exact ⟨n,hn⟩

include hc hu in
theorem pivot_regular [CharZero K] (hv : v ∈ pivots q u.1.1) :
    let C := chart q u.1.1 v
    C.baseDen α ∈ nonZeroDivisors (C.Base α) := by
  intro C
  obtain ⟨ls,hs,hcover⟩ := full_cover hc hu hv
  let A := C.Base α
  let x := C.coord α
  have he := hcover A x (C.base_zero α)
  apply mem_nonZeroDivisors_iff_left.mpr
  intro a ha
  let I : Ideal A := LinearMap.ker (LinearMap.mulLeft A a)
  have h : spanAt α x (ls.map fun l => l.1.1) ≤ I.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_,hp,rfl⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    obtain ⟨f,hf,hkill⟩ := patch_local hc hu (hs l hl)
    have ht := congrArg f ha
    change f (Ideal.Quotient.mk (C.ideal α) (C.den.val α C.n) * a) = f 0 at ht
    rw [← C.base_eval,map_mul,map_zero,map_ev,hf] at ht
    obtain ⟨n,hn⟩ := hkill a (mem_nonZeroDivisors_iff_left.mp (site_regular hc hu (hs l hl)).2 _ ht)
    exact ⟨n,(mul_comm _ _).trans hn⟩
  rw [he] at h
  obtain ⟨n,hn⟩ := h (show (1 : A) ∈ (⊤ : Ideal A) from trivial)
  change a * (1 : A)^n = 0 at hn
  simpa using hn

include hc hu in
theorem pivot_dense [CharZero K] (hv : v ∈ pivots q u.1.1) :
    let C := chart q u.1.1 v
    Function.Injective (algebraMap (C.Base α) (C.RingOn α)) ∧
      Dense (PrimeSpectrum.basicOpen (C.baseDen α) : Set (PrimeSpectrum (C.Base α))) :=
  regular_dense (pivot_regular hc hu hv)

open MvPolynomial in
include hc in
theorem tor_domain (s : R31Recipes58.Spec) (v : Pivot) :
    IsDomain ((tor q s v).Base α) := by
  let T := tor q s v
  let n := dimQ q
  let A := MvPolynomial (Fin n) K
  let a := fun i => if h : i < n then (X ⟨i,h⟩ : A) else 0
  let P : A := ((List.range n).map a).prod
  have hp : P ≠ 0 := by
    apply List.prod_ne_zero
    intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    simp [a,List.mem_range.mp hj] at he
    exact X_ne_zero _ he
  let B := Localization.Away P
  have : IsDomain B := IsLocalization.Away.isDomain B hp
  let φ := algebraMap A B
  let t := T.coord α
  have ht : ((List.range n).map t).prod * t n = 1 :=
    (tor_eq hc t).mp (T.base_zero α _ List.mem_cons_self)
  have hu' : IsUnit (φ P) := IsLocalization.Away.algebraMap_isUnit P
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hu'
  let y := fun i => if i = n then w else φ (a i)
  have hy (i : ℕ) (hi : i < n) : y i = φ (a i) := by simp [y,hi.ne]
  have ht' : ev α y (torusEq q) = 0 := by
    rw [tor_eq hc,show y (dimQ q) = w by simp [y,n]]
    unfold P at hw
    rw [map_list_prod,List.map_map] at hw
    rw [List.map_congr_left (f := y) (g := φ ∘ a) (fun j hj => hy j (List.mem_range.mp hj))]
    exact hw
  obtain ⟨f,hf⟩ := T.base_lift (x := y) (α := α) (fun i hi => by
    have h : n < i := hi
    simp [y,a,h.ne',Nat.not_lt.mpr h.le]) (fun p hp' => by rw [List.mem_singleton.mp hp'];exact ht')
  let g := aeval (R := K) (fun i : Fin n => t i)
  have hg (i : ℕ) (hi : i < n) : g (a i) = t i := by simp [a,hi,g]
  have hgP : g P = ((List.range n).map t).prod := by
    unfold P
    rw [map_list_prod,List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i hi => hg i (List.mem_range.mp hi))
  have hgu : ∀ b : Submonoid.powers P, IsUnit (g b.val) := by
    rintro ⟨_,j,rfl⟩
    change IsUnit (g (P^j))
    rw [map_pow,hgP]
    exact (IsUnit.of_mul_eq_one _ ht).pow _
  let ψ : B →ₐ[K] T.Base α := IsLocalization.liftAlgHom hgu
  have hψ (r : A) : ψ (φ r) = g r := by
    unfold ψ φ
    rw [IsLocalization.liftAlgHom_apply,IsLocalization.lift_eq]
    rfl
  have hinv : ψ.comp f = AlgHom.id K (T.Base α) := by
    apply T.base_ext
    rw [show ⇑(ψ.comp f) ∘ T.coord α = ψ ∘ (f ∘ T.coord α) from rfl,hf]
    funext i
    change ψ (y i) = t i
    rcases lt_trichotomy i n with hi | hi | hi
    · rw [hy _ hi,hψ,hg _ hi]
    · rw [hi,show y n = w by simp [y]]
      apply (IsUnit.of_mul_eq_one _ ht).mul_left_cancel
      rw [ht,← hgP,← hψ,← map_mul,hw,map_one]
    · rw [show y i = 0 by simp [y,a,hi.ne',Nat.not_lt.mpr hi.le],map_zero]
      exact (T.coord_bounded α i hi).symm
  exact Function.Injective.isDomain f (Function.LeftInverse.injective
    (show Function.LeftInverse ψ f from fun b => DFunLike.congr_fun hinv b))

include hc hu in
theorem pivot_domain [CharZero K] (hv : v ∈ pivots q u.1.1)
    (hne : Nontrivial ((chart q u.1.1 v).Base α)) :
    IsDomain ((chart q u.1.1 v).Base α) := by
  let T := tor q u.1.1 v
  let C := chart q u.1.1 v
  obtain ⟨e,_⟩ := localized hc hu hv
  let f := e.toAlgHom.comp (Algebra.algHom K (C.Base α) (C.RingOn α))
  have hf : Function.Injective f := e.injective.comp (pivot_dense hc hu hv).1
  have ht : Nontrivial (T.RingOn α) := Function.Injective.nontrivial hf
  have : IsDomain (T.Base α) := tor_domain hc _ _
  have hp : T.baseDen α ≠ 0 := by
    intro h
    have h0 := (IsLocalization.Away.algebraMap_isUnit (S := T.RingOn α) (T.baseDen α)).ne_zero
    exact h0 ((congrArg (algebraMap (T.Base α) (T.RingOn α)) h).trans (map_zero _))
  have : IsDomain (T.RingOn α) := IsLocalization.Away.isDomain _ hp
  exact Function.Injective.isDomain f hf

include hc hu in
theorem tor_cover (s' : R31Recipes58.Spec) (v' : Pivot) :
    let T := tor q s' v'
    spanAt α (T.coord α) (embedP q u.1.1) = ⊤ := by
  intro T
  rw [Ideal.eq_top_iff_one,← ev_unit α (T.coord α)]
  have ht : (torusEq q :: embedP q u.1.1,unitP) ∈ goalsFor q u :=
    List.mem_append_left _ List.mem_cons_self
  apply task_mem hc hu ht
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [T.base_zero _ _ List.mem_cons_self];exact Ideal.zero_mem _
  · exact in_span hp

section Global
open CategoryTheory AlgebraicGeometry R31Realize58 OAI.NumberTheory.Vojta
open R31Plane56 (trivialLine oneSection fibreUnit unitLin value_unit)
open R31Plane56.Frames (value_res value_smul mapFibre map_value)
open R31Graph57 (Torus sectionEv)
open scoped FixedRank
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

variable {Y : Scheme.{0}} {π : Y ⟶ Sp K} {U V : Y.Opens} {n : ℕ}
  {F : Type} [Field F] {G : Generator Y} {T : Torus π U n}

theorem all_spec (x : Y.pt F) (hx : x.support ∈ U) : ⊤ ≤ x.hom ⁻¹ᵁ U := by
  intro a _
  rw [Subsingleton.elim a (IsLocalRing.closedPoint F)]
  exact hx

def read (x : Sp R ⟶ Y) (h : ⊤ ≤ x ⁻¹ᵁ U) : Γ(Y,U) →+* R :=
  (Scheme.ΓSpecIso (.of R)).hom.hom.comp (x.appLE U ⊤ h).hom

theorem read_res (x : Sp R ⟶ Y) (h : ⊤ ≤ x ⁻¹ᵁ V) (hv : V ≤ U) (s : Γ(Y,U)) :
    read x h (Y.presheaf.map (homOfLE hv).op s) =
    read x (h.trans (x.preimage_mono hv)) s := by
  have e := x.map_appLE h (homOfLE hv).op
  exact congrArg Sp.global.symm (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) s)

theorem read_ext (x : Sp F ⟶ Y) (f : F →+* R) (h : ⊤ ≤ x ⁻¹ᵁ U)
    (h' : ⊤ ≤ (Sp.map f ≫ x) ⁻¹ᵁ U) (s : Γ(Y,U)) :
    read (Sp.map f ≫ x) h' s = f (read x h s) := by
  have e : (Sp.map f ≫ x).appLE U ⊤ h' ≫ (Scheme.ΓSpecIso (.of R)).hom =
      x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of F)).hom ≫ CommRingCat.ofHom f := by
    rw [← Scheme.ΓSpecIso_naturality]
    have eq : (Sp.map f).appLE ⊤ ⊤ le_rfl = (Sp.map f).appTop := (Sp.map f).appLE_eq_app
    unfold Sp.map at eq ⊢
    rw [← Category.assoc,← eq]
    exact congrArg (fun k => k ≫ (Scheme.ΓSpecIso (.of R)).hom)
      (Scheme.Hom.appLE_comp_appLE (Sp.map f) x U ⊤ ⊤ h le_rfl).symm
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) s

theorem read_torus (T : Torus π U n) (α : K) (x : Y.pt F) (hx : x.support ∈ U) (p : Poly) :
    read x.hom (all_spec x hx) (T.ρ (p.val α (n+1))) =
      p.eval ((π.pt x).toRingHom α) (T.patch.coord x) := by
  have e : (sectionEv x hx).comp T.ρ = MvPolynomial.eval₂Hom (π.pt x).toRingHom
      (fun i => sectionEv x hx (T.ρ (MvPolynomial.X i))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,T.base,MvPolynomial.eval₂Hom_C]
      exact DFunLike.congr_fun (R31Graph57.sectionScalar T.aff x hx) a
    · intro i
      rw [MvPolynomial.eval₂Hom_X']
      rfl
  let s := T.ρ (p.val α (n+1))
  have h : sectionEv x hx s = read x.hom (all_spec x hx) s := by
    have h' := R31Plane56.readout s x hx (all_spec x hx)
    change x.evalOs (R31Plane56.extend U s x.support) = _ at h'
    rw [R31Plane56.extend,dite_eq_left hx] at h'
    exact h'
  rw [← h,T.coords x hx,← R31Graph57.polyEval]
  exact DFunLike.congr_fun e _

-- These are identities of sections on ordinary opens of the base scheme.
-- They do not quantify over extension fields or fibre trivializations.
def SectionData (T : Torus π U n) (α : K) (G : Generator Y) (ps : Polys) : Prop :=
  ∃ w : Fin G.n → Poly, List.ofFn w = ps ∧
    ∀ y ∈ U, ∃ (V : Y.Opens) (_ : y ∈ V) (hV : V ≤ U)
      (a : trivialLine Y ⟶ G.L) (c : Γ(Y,V)), IsUnit c ∧
      IsIso ((Scheme.Modules.pullback V.ι).map a) ∧
      ∀ i, G.L.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (G.s i) =
        (Y.presheaf.map (homOfLE hV).op (T.ρ ((w i).val α (n+1))) * c) •
          G.L.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (a.app ⊤ (oneSection Y))

open Scheme.Modules in
theorem eval_basis {L : Y.Modules} (a : trivialLine Y ⟶ L)
    (h : IsIso ((Scheme.Modules.pullback V.ι).map a)) (x : Y.pt F) (hx : x.support ∈ V) :
    ∃ e : FixedRank.Fibre L x.hom ≃ₗ[F] F,
      e (FixedRank.value (a.app ⊤ (oneSection Y)) x.hom le_rfl) = 1 := by
  have h' : IsIso ((Scheme.Modules.pullback x.hom).map a) := by
    have hr : Set.range ⇑x.hom ⊆ Set.range ⇑V.ι := by
      rw [V.range_ι]
      rintro _ ⟨z,rfl⟩
      exact all_spec x hx (show z ∈ (⊤ : (Sp F).Opens) from trivial)
    let t := IsOpenImmersion.lift V.ι x.hom hr
    have et : t ≫ V.ι = x.hom := IsOpenImmersion.lift_fac _ _ _
    rw [← et,← NatIso.isIso_map_iff (pullbackComp t V.ι)]
    exact (Scheme.Modules.pullback t).map_isIso _
  let b := asIso ((Scheme.Modules.pullback x.hom).map a)
  have hb : Function.Bijective (mapFibre a x.hom) := by
    have : IsIso (b.hom.app ⊤) :=
      ⟨b.inv.app ⊤,by rw [← Hom.comp_app,Iso.hom_inv_id,Hom.id_app],
        by rw [← Hom.comp_app,Iso.inv_hom_id,Hom.id_app]⟩
    exact ConcreteCategory.bijective_of_isIso (b.hom.app ⊤)
  let e := LinearEquiv.ofBijective _ hb
  refine ⟨e.symm.trans (fibreUnit x.hom),?_⟩
  rw [← map_value,LinearEquiv.trans_apply]
  have hh : ∀ t, e.symm (mapFibre a x.hom t) = t := e.symm_apply_apply
  rw [hh]
  change Sp.global.symm (unitLin x.hom (FixedRank.value (oneSection Y) x.hom le_rfl)) = 1
  rw [show unitLin x.hom (FixedRank.value (oneSection Y) x.hom le_rfl) = 1 from
    value_unit x.hom,map_one]

theorem fibre {ps : Polys} (h : SectionData T α G ps) : FibreFrame T α G ps := by
  obtain ⟨w,rfl,h⟩ := h
  intro L _ _ x he hx
  obtain ⟨V,hx',hv,a,c,hc',ha,hs⟩ := h x.support hx
  obtain ⟨e,he'⟩ := eval_basis a ha x hx'
  let hv' := all_spec x hx'
  let d := read x.hom hv' c
  have hd : IsUnit d := hc'.map (read x.hom hv')
  let e' : L ≃ₗ[L] L := LinearEquiv.smulOfUnit hd.unit⁻¹
  refine ⟨e.trans e',?_⟩
  rw [list_values,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  have hbase : (π.pt x).toRingHom = algebraMap K L := by
    rw [he]
    change (Spec.preimage (Spec.map (CommRingCat.ofHom (algebraMap K L)))).hom = _
    rw [Spec.preimage_map];rfl
  have hw := read_torus T α x hx (w i)
  rw [hbase] at hw
  rw [Function.comp_apply,← hw,Generator.values,LinearEquiv.trans_apply,
    ← value_res x.hom hv' (G.s i),hs i,value_smul,value_res,_root_.map_smul,he',smul_eq_mul,
    mul_one]
  change _ = (↑hd.unit⁻¹ : L) * read x.hom hv' (_ * c)
  rw [map_mul,read_res,mul_left_comm,show (↑hd.unit⁻¹ : L) * read x.hom hv' c = 1 from
    hd.val_inv_mul,mul_one]

def RatioData (T : Torus π U n) (α : K) (e : ProjectiveEmbedding π) (ps : Polys) : Prop :=
  ∃ w : Fin e.n → Poly, List.ofFn w = ps ∧
    ∀ i j : e.ι, let r := PSpace.coordinateRatio i j
                 let V := U ⊓ e.j ⁻¹ᵁ r.1
                 let c := fun k => Y.presheaf.map (homOfLE (show V ≤ U from inf_le_left)).op
                   (T.ρ ((w (e.index.symm k)).val α (n+1)))
                 c i * e.j.appLE r.1 V inf_le_right r.2 = c j

theorem read_ratio {e : ProjectiveEmbedding π} (x : Y.pt F) (hx : x.support ∈ U)
    (w : Fin e.n → Γ(Y,U))
    (hw : ∀ i j : e.ι, let r := PSpace.coordinateRatio i j
                       let V := U ⊓ e.j ⁻¹ᵁ r.1
                       let c := fun k => Y.presheaf.map (homOfLE (show V ≤ U from inf_le_left)).op
                         (w (e.index.symm k))
                       c i * e.j.appLE r.1 V inf_le_right r.2 = c j)
    (hu' : Ideal.span (Set.range (fun k => read x.hom (all_spec x hx) (w (e.index.symm k)))) = ⊤) :
    e.HasCoordinates x (fun k => read x.hom (all_spec x hx) (w k)) := by
  refine ⟨hu',?_⟩
  intro L _ _ f i j r h
  let V := U ⊓ e.j ⁻¹ᵁ r.1
  let g := Sp.map f ≫ x.hom
  have hV : ⊤ ≤ g ⁻¹ᵁ V := by
    intro z _
    refine ⟨?_,?_⟩
    · exact all_spec x hx (show Sp.map f z ∈ (⊤ : (Sp F).Opens) from trivial)
    · exact h (show z ∈ (⊤ : (Sp L).Opens) from trivial)
  have h1 (k : e.ι) :
      read g hV (Y.presheaf.map (homOfLE (show V ≤ U from inf_le_left)).op (w (e.index.symm k))) =
        f (read x.hom (all_spec x hx) (w (e.index.symm k))) := by
    rw [read_res,read_ext _ _ (all_spec x hx)]
  have h2 : read g hV (e.j.appLE r.1 V inf_le_right r.2) =
      Sp.global.symm (((e.j.pt x).map f).hom.appLE _ _ h r.2) := by
    have e1 : e.j.appLE r.1 V inf_le_right ≫ g.appLE V ⊤ hV =
        ((e.j.pt x).map f).hom.appLE r.1 ⊤ h := by
      rw [Scheme.Hom.appLE_comp_appLE]
      unfold g Scheme.pt.map Scheme.Hom.pt
      simp only [Category.assoc]
    exact congrArg Sp.global.symm (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e1) r.2)
  have h3 := congrArg (read g hV) (hw i j)
  dsimp only at h3
  rw [map_mul,h1,h1,h2] at h3
  exact h3

include hc hu in
theorem no_base {xs : List F} (φ : K →+* F)
    (hlen : xs.length = dimQ q + 1) (hp : xs.prod = 1) :
    ∃ p ∈ embedP q u.1.1, p.eval (φ α) xs ≠ 0 := by
  let := φ.toAlgebra
  let y := fun i : ℕ => xs[i]?.getD (0:F)
  have he : (List.range (dimQ q + 1)).map y = xs := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i _ hi
      simp [y,hi]
  have ht : ev α y (torusEq q) = 0 := by
    rw [torusEq,ev_sub,ev_unit,ev_prod hc,List.map_map]
    simp only [Function.comp_def,ev_atom,he,hp,sub_self]
  by_contra! h
  have hz : ev α y unitP = 0 :=
    task_eq hc hu (a := torusEq q :: embedP q u.1.1)
      (List.mem_append_left _ List.mem_cons_self) y (by
        intro p h'
        rcases List.mem_cons.mp h' with rfl|h'
        · exact ht
        exact (ev_field xs p).trans (h p h'))
  exact one_ne_zero ((ev_unit _ _).symm.trans hz)

include hc hu in
theorem coordinates {e : ProjectiveEmbedding π} (hn : dimQ q = n)
    (hr : RatioData T α e (embedP q u.1.1)) (x : Y.pt F) (hx : x.support ∈ U) :
    ∃ w, e.HasCoordinates x w ∧ List.ofFn w =
      (embedP q u.1.1).map (fun p => p.eval ((π.pt x).toRingHom α) (T.patch.coord x)) := by
  obtain ⟨w,hw,h⟩ := hr
  let φ := (π.pt x).toRingHom
  let := φ.toAlgebra
  have hh : π.pt x = Sp.pt (algebraMap K F) :=
    congrArg Scheme.pt.mk (Spec.map_preimage (π.pt x).hom).symm
  have ht := ((T.encoded 0).2 (T.patch.coord x)).mpr ⟨x,hh,hx,rfl⟩
  rw [R31Effective.Code.equation_spec] at ht
  obtain ⟨p,hp,he⟩ := no_base hc hu φ (ht.1.trans (by rw [hn])) ht.2
  let c := fun i => T.ρ ((w i).val α (n+1))
  refine ⟨_,read_ratio (e := e) x hx c h ?_,?_⟩
  · rw [← hw] at hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (isUnit_iff_ne_zero.mpr he)
    exact Ideal.subset_span ⟨e.index i,by simp only [e.index.symm_apply_apply];exact read_torus T α x hx _⟩
  · rw [← hw,List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => read_torus T α x hx (w i))

variable {r : ℕ}

def colWord (q : Request) (a : Words) : Words :=
  List.range (dimQ q+1) ++ List.replicate (degreeP (graphP q) - a.length) 0 ++
    a.map (fun i => i+1)

def colForm (q : Request) (r : ℕ) : R31Graph57.Column.Form (r+3) :=
  (graphP q).map fun a =>
    ((colWord q a.1).map fun i => (⟨i % (r+3),Nat.mod_lt _ (by omega)⟩ : Fin (r+3)),a.2)

theorem degree_ge (p : Poly) (a : List ℕ × Coeff) (ha : a ∈ p) : a.1.length ≤ degreeP p := by
  induction p with
  | nil => simp at ha
  | cons b p ih =>
    change a.1.length ≤ max b.1.length (degreeP p)
    rcases List.mem_cons.mp ha with rfl|ha
    · exact le_max_left _ _
    · exact (ih ha).trans (le_max_right _ _)

theorem slot_surj {m n k : ℕ} (h : k < m * n) (hn : 0 < n) :
    ∃ b : Fin m, ∃ i : Fin n, b.val * n + i.val = k :=
  ⟨⟨k/n,(Nat.div_lt_iff_lt_mul hn).mpr h⟩,⟨k%n,Nat.mod_lt _ hn⟩,by
    simp only [mul_comm (k/n),add_comm _ (k%n),Nat.mod_add_div]⟩

def project (s : R31Recipes58.Spec) (e : ProjectiveEmbedding π) (ρ : Y ⟶ PSpace (Fin (r+3)))
    (hn : dimQ q = r+2) (he : e.n = widthQ q s) : Projection π (r+3) where
  ρ := ρ
  e := e
  s := s.1.1.length
  j b i := ⟨slot q (b.val,i.val),by
    rw [he]
    exact slot_lt (v := (b.val,i.val)) b.isLt (by rw [hn];exact i.isLt)⟩
  cover k := by
    obtain ⟨b,i,hi⟩ := slot_surj (m := s.1.1.length) (n := r+3) (k := k.val)
      (by have h := k.isLt;exact h.trans_eq (he.trans (by rw [widthQ,hn]))) (by omega)
    exact ⟨b,i,Fin.ext (by simp only [slot,hn];exact hi)⟩
  l := colForm q r
  d := dimQ q + 1 + degreeP (graphP q)
  degree := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    have h := degree_ge _ _ ht
    simp only [List.length_map,colWord,List.length_append,List.length_range,List.length_replicate]
    omega

theorem col_bound (hn : dimQ q = r+2) (hg : Good r q.2.2.2.1.1)
    (t : List ℕ × Coeff) (ht : t ∈ graphP q) (i : ℕ) (hi : i ∈ colWord q t.1) :
    i < r+3 := by
  rcases List.mem_append.mp hi with hi|hi
  · rcases List.mem_append.mp hi with hi|hi
    · have := List.mem_range.mp hi;omega
    · rw [(List.mem_replicate.mp hi).2];omega
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  rcases List.mem_append.mp ht with ht|ht
  · have := (hg _ ht).1 j hj;omega
  · rw [List.mem_singleton.mp ht] at hj
    change j ∈ [dimQ q - 1] at hj
    rw [List.mem_singleton.mp hj,hn];omega

theorem project_words (e : ProjectiveEmbedding π) (ρ : Y ⟶ PSpace (Fin (r+3)))
    (hn : dimQ q = r+2) (he : e.n = widthQ q s) (hg : Good r q.2.2.2.1.1) :
    (project s e ρ hn he).words = forms q s := by
  let A := project s e ρ hn he
  have h (b : Fin s.1.1.length) : R31Graph57.Column.code A.l (A.j b) =
      (graphP q).map fun t => ((colWord q t.1).map fun i => slot q (b.val,i),t.2) := by
    change R31Graph57.Column.code (colForm q r) (A.j b) = _
    rw [R31Graph57.Column.code,colForm,List.map_map]
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro i hi
    exact congrArg (fun j => slot q (b.val,j)) (Nat.mod_eq_of_lt (col_bound hn hg t ht i hi))
  change (List.ofFn fun b : Fin s.1.1.length => R31Graph57.Column.code A.l (A.j b)) = _
  rw [funext h]
  unfold forms
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_ofFn,List.getElem_map,List.getElem_range]
  rfl

end Global

section Charts
open CategoryTheory AlgebraicGeometry R31Realize58
open R31Graph57 (Torus)
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra

variable {Y : Scheme.{0}} {π : Y ⟶ Sp K} {U : Y.Opens} {r : ℕ} {F : Type} [Field F]

theorem col_ident (hn : dimQ q = r+2) (hg : Good r q.2.2.2.1.1) :
    colForm q r = Homogenize.form (r+2) (degreeP (graphP q)) (graphWord r q.2.2.2.1.1) := by
  have he : graphP q = graphWord r q.2.2.2.1.1 := by rw [graphP,shiftP,hn];rfl
  rw [colForm,Homogenize.form,he]
  apply List.map_congr_left
  intro a ha
  let f := fun i => (⟨i % (r+3),Nat.mod_lt _ (by omega)⟩ : Fin (r+3))
  have h0 : f 0 = 0 := by ext;simp [f]
  have h1 : (List.range (dimQ q+1)).map f = List.finRange (r+3) := by
    apply List.ext_getElem
    · simp [hn]
    · intro i _ hi
      have hi' : i < r+3 := by simpa using hi
      apply Fin.ext
      simp [f,Nat.mod_eq_of_lt hi']
  have h2 : a.1.map (fun i => f (i+1)) = a.1.map (Homogenize.index (r+2)) := by
    apply List.map_congr_left
    intro i hi
    have h := Homogenize.letters hg _ ha _ hi
    apply Fin.ext
    simp [f,Homogenize.index,h,Nat.mod_eq_of_lt (Nat.succ_lt_succ h)]
  change ((colWord q a.1).map f,a.2) = _
  rw [colWord,List.map_append,List.map_append,h1,List.map_replicate,h0,List.map_map,
    Function.comp_def,h2,he]
  rfl

theorem scale_coords {ι : Type} {x : (PSpace ι).pt F} {a : ι → F}
    (h : PSpace.HasCoordinates x a) (d : F) (hd : d ≠ 0) :
    PSpace.HasCoordinates x (fun i => d * a i) := by
  constructor
  · obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hn
      have h0 : Ideal.span (Set.range a) = ⊥ := Ideal.span_eq_bot.mpr
        (by rintro _ ⟨i,rfl⟩;exact hn i)
      exact bot_ne_top (h0.symm.trans h.1)
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i,rfl⟩)
      (isUnit_iff_ne_zero.mpr (mul_ne_zero hd hi))
  · intro L _ _ f i j r he
    rw [map_mul,mul_assoc,h.2 f i j he,map_mul]

open MvPolynomial in
theorem common_scale {ι : Type} {x : (PSpace ι).pt F} {a b : ι → F}
    (ha : PSpace.HasCoordinates x a) (hb : PSpace.HasCoordinates x b) :
    ∃ d : F, ∀ j, b j = d * a j := by
  let H := homogeneousSubmodule ι ℤ
  have hadj : Algebra.adjoin (↥(H 0)) (Set.range (X : ι → MvPolynomial ι ℤ)) = ⊤ := by
    apply top_unique
    intro p hp0
    clear hp0
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact (Algebra.adjoin (↥(H 0)) (Set.range (X : ι → MvPolynomial ι ℤ))).algebraMap_mem
        ⟨C a,isHomogeneous_C ι a⟩
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i,rfl⟩)
  have hcov : (⨆ i, Proj.basicOpen H (X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' H X (fun i => ⟨1,isHomogeneous_X _ i⟩) hadj
  obtain ⟨i,hi⟩ := (TopologicalSpace.Opens.mem_iSup
    (s := fun i => Proj.basicOpen H (X i))).mp
      (show x.support ∈ (⨆ i, Proj.basicOpen H (X i)) by rw [hcov];trivial)
  have he : x.map (RingHom.id F) = x := by
    change Scheme.pt.mk (Spec.map (𝟙 (CommRingCat.of F)) ≫ _) = _
    rw [Spec.map_id, Category.id_comp]
  have h (z : ι → F) (hz : PSpace.HasCoordinates x z) (j : ι) :
      z i * read x.hom (all_spec x hi) (PSpace.coordinateRatio i j).2 = z j := by
    have h' := hz.2 (RingHom.id F) i j
    rw [he] at h'
    exact h' (all_spec x hi)
  have hn : a i ≠ 0 := by
    intro hn
    apply bot_ne_top (α := Ideal F)
    refine Eq.trans ?_ ha.1
    symm
    apply Ideal.span_eq_bot.mpr
    rintro _ ⟨j,rfl⟩
    rw [← h a ha j,hn,zero_mul]
  refine ⟨b i / a i,fun j => ?_⟩
  rw [← h b hb j,← h a ha j,← mul_assoc,div_mul_cancel₀ _ hn]

-- On a normalized pivot we only require the original equations, the chosen
-- projection and the inclusion of the D-open in U, not rank or a chart law.
def Incidence (q : Request) (s : R31Recipes58.Spec) (α : K) (U : Y.Opens)
    (A : Projection π (r+3)) : Prop :=
  ∀ {L : Type} [Field L] (x : Y.pt L) (a : Fin A.e.n → L), A.e.HasCoordinates x a →
    ∃ (v : Pivot) (z : ℕ → L) (d : L), v ∈ pivots q s ∧ d ≠ 0 ∧
      (∀ p ∈ baseI q s v, p.eval ((π.pt x).toRingHom α) (List.ofFn fun i : Fin A.e.n => z i) = 0) ∧
      (∀ b i, z (slot q (b.val,i.val)) = d * a (A.j b i)) ∧
      PSpace.HasCoordinates (A.ρ.pt x) (fun i => z (slot q (v.1,i.val))) ∧
      (x.support ∉ U → ∃ i : Fin (r+3), z (slot q (v.1,i.val)) = 0)

theorem pivot_mem (hb : v.1 < s.1.1.length) (hi : v.2 < dimQ q+1) : v ∈ pivots q s :=
  List.mem_flatMap.mpr ⟨_,List.mem_range.mpr hb,List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩⟩

include hc hu in
theorem incidence_shape (e : ProjectiveEmbedding π) (ρ : Y ⟶ PSpace (Fin (r+3)))
    (hn : dimQ q = r+2) (he : e.n = widthQ q u.1.1)
    (h : Incidence q u.1.1 α U (project u.1.1 e ρ hn he))
    (x : Y.pt F) (a : Fin e.n → F) (ha : e.HasCoordinates x a) :
    ∃ z, PSpace.HasCoordinates (ρ.pt x) z ∧ (project u.1.1 e ρ hn he).Shape a z ∧
      (x.support ∉ U → ∃ i, z i = 0) := by
  obtain ⟨v,z,d,hv,hd,hb,hz,hρ,ho⟩ := h x a ha
  refine ⟨_,hρ,?_,ho⟩
  let := (π.pt x).toRingHom.toAlgebra
  let xs := List.ofFn fun i : Fin e.n => z i
  let w := fun i : ℕ => xs[i]?.getD (0:F)
  have hbase : ∀ p ∈ baseI q u.1.1 v, ev α w p = 0 := fun p hp =>
    (ev_field xs p).trans (hb p hp)
  have hw (j : Pivot) (hj : j ∈ pivots q u.1.1) : w (slot q j) = z (slot q j) := by
    obtain ⟨ha',hb'⟩ := pivot_bounds hj
    have hlt := (slot_lt ha' hb').trans_eq he.symm
    simp [w,xs,hlt]
  obtain ⟨hv1,hv2⟩ := pivot_bounds hv
  intro b
  have hbb : b.val < u.1.1.1.1.length := b.isLt
  refine ⟨z (slot q (b.val,v.2)) / d,fun i => ?_⟩
  have hii : i.val < dimQ q + 1 := by rw [hn];exact i.isLt
  have hm := rank_one hc hu hv hbase (b.val,i.val) (pivot_mem (v := (b.val,i.val)) hbb hii)
  rw [hw _ (pivot_mem (v := (b.val,i.val)) hbb hii),hw _ (pivot_mem (v := (v.1,i.val)) hv1 hii),
    hw _ (pivot_mem (v := (b.val,v.2)) hbb hv2),hz b i] at hm
  apply mul_left_cancel₀ hd
  rw [hm,← mul_assoc,mul_div_cancel₀ _ hd,mul_comm]

theorem error_eval (hn : dimQ q = r+2) (a : F) (w : Fin (r+1) → F) (t : F) (i : Fin (r+3)) :
    (getP (errorPlus q) i.val).eval a (grid w t) = baseVector w t i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [baseVector,getP,errorPlus,unitP,Poly.eval,Coeff.eval]
  · have h : (grid w t)[j.val]? = some ((Fin.snoc w t : Fin (r+2) → F) j) := by
      rw [grid,← Homogenize.snoc]
      have hj : j.val < (List.ofFn (Fin.snoc w t : Fin (r+2) → F)).length := by
        rw [List.length_ofFn];exact j.isLt
      rw [List.getElem?_append_left hj,List.getElem?_eq_getElem hj,List.getElem_ofFn]
    simp [baseVector,getP,errorPlus,hn,atom,Poly.eval,Coeff.eval,h]

include hc in
theorem embedded_shape (e : ProjectiveEmbedding π) (ρ : Y ⟶ PSpace (Fin (r+3)))
    (hn : dimQ q = r+2) (he : e.n = widthQ q s) (w : Fin (r+1) → F) (t : F)
    (φ : K →+* F) (a : Fin e.n → F)
    (ha : List.ofFn a = (embedP q s).map (fun p => p.eval (φ α) (grid w t))) :
    (project s e ρ hn he).Shape a (baseVector w t) := by
  let := φ.toAlgebra
  let xs := grid w t
  let y := fun i : ℕ => xs[i]?.getD (0:F)
  intro b
  refine ⟨ev α y (getP s.1.1 b.val),fun i => ?_⟩
  have hi : i.val < dimQ q + 1 := by rw [hn];exact i.isLt
  have hj := slot_lt (q := q) (s := s) (v := (b.val,i.val)) b.isLt hi
  have hi' : slot q (b.val,i.val) < (embedP q s).length := by rwa [embed_len]
  let k := (project s e ρ hn he).j b i
  have hk : a k = ev α y (getP (embedP q s) (slot q (b.val,i.val))) := by
    have heq := congrArg (fun l : List F => l[k.val]?) ha
    rw [List.getElem?_eq_getElem (show k.val < (List.ofFn a).length by
      rw [List.length_ofFn];exact k.isLt),List.getElem_ofFn,List.getElem?_map] at heq
    rw [List.getElem?_eq_getElem (show k.val < (embedP q s).length from hi')] at heq
    change a k = ev α (fun i => xs[i]?.getD 0) _
    rw [ev_field,getP,List.getElem?_eq_getElem hi',Option.getD_some]
    exact Option.some.inj heq
  rw [hk,get_embed (v := (b.val,i.val)) b.isLt hi,ev_mul hc,
    show ev α y (getP (errorPlus q) i.val) = _ from ev_field (α := α) xs (getP (errorPlus q) i.val)]
  exact congrArg (ev α y (getP s.1.1 b.val) * ·) (error_eval hn (φ α) w t i)

include hc hu in
theorem actual_chart (e : ProjectiveEmbedding π) (ρ : Y ⟶ PSpace (Fin (r+3)))
    (hn : dimQ q = r+2) (he : e.n = widthQ q u.1.1) (hg : Good r q.2.2.2.1.1)
    (T : Torus π U (r+2))
    (hr : RatioData T α e (embedP q u.1.1))
    (hi : Incidence q u.1.1 α U (project u.1.1 e ρ hn he)) :
    Chart T α q.2.2.2.1.1 (project u.1.1 e ρ hn he) := by
  let A := project u.1.1 e ρ hn he
  apply Homogenize.chart hg (col_ident hn hg)
  · intro L _ x hx a ha
    obtain ⟨z,hz,hs,h0⟩ := incidence_shape hc hu e ρ hn he hi x a ha
    exact ⟨z,hz,hs,h0 hx⟩
  intro L _ x hx w t hx'
  obtain ⟨a,ha,heq⟩ := coordinates hc hu hn hr x hx
  rw [hx'] at heq
  have hb := embedded_shape hc e ρ hn he w t (π.pt x).toRingHom a heq
  obtain ⟨z,hz,hs,_⟩ := incidence_shape hc hu e ρ hn he hi x a ha
  have hproj : PSpace.HasCoordinates (ρ.pt x) (baseVector w t) := by
    obtain ⟨k,hk⟩ : ∃ k, a k ≠ 0 := by
      by_contra! hn'
      have h0 : Ideal.span (Set.range (a ∘ e.index.symm)) = ⊥ :=
        Ideal.span_eq_bot.mpr (by rintro _ ⟨k,rfl⟩;exact hn' _)
      exact bot_ne_top (h0.symm.trans ha.1)
    obtain ⟨b,i,rfl⟩ := A.cover k
    obtain ⟨c,hc'⟩ := hs b
    obtain ⟨d,hd⟩ := hb b
    have hh (j) : c * z j = d * baseVector w t j := (hc' j).symm.trans (hd j)
    have hc0 := left_ne_zero_of_mul (show c * z i ≠ 0 by rw [← hc'];exact hk)
    have hd0 := left_ne_zero_of_mul (show d * baseVector w t i ≠ 0 by rw [← hd];exact hk)
    have hv : (fun j => c / d * z j) = baseVector w t := by
      funext j
      rw [div_mul_eq_mul_div,hh, mul_div_cancel_left₀ _ hd0]
    exact hv ▸ scale_coords hz (c/d) (div_ne_zero hc0 hd0)
  refine ⟨hproj,?_⟩
  intro a' ha'
  obtain ⟨z',hz',hs',_⟩ := incidence_shape hc hu e ρ hn he hi x a' ha'
  obtain ⟨d,hd⟩ := common_scale hproj hz'
  intro b
  obtain ⟨c,hc'⟩ := hs' b
  exact ⟨c*d,fun j => by rw [hc',hd,mul_assoc]⟩

end Charts

-- The all-ones torus point lies in some actual pivot open, with a K-valued lift.
include hc hu in
theorem live_pivot :
    ∃ v ∈ pivots q u.1.1, ∃ x : ℕ → K, (chart q u.1.1 v).Holds α x := by
  let n := dimQ q + 1
  let xs := List.replicate n (1 : K)
  have hlen : xs.length = dimQ q + 1 := List.length_replicate
  obtain ⟨p,hp,hne⟩ := no_base hc hu (RingHom.id K) hlen (by simp [xs])
  obtain ⟨k,hk,hw⟩ := List.getElem_of_mem hp
  rw [embed_len] at hk
  obtain ⟨b,i,hi⟩ := slot_surj (m := u.1.1.1.1.length) (n := n) hk (by unfold n;omega)
  let v : Pivot := (b.val,i.val)
  have hv : v ∈ pivots q u.1.1 := pivot_mem b.isLt i.isLt
  let y := fun i : ℕ => xs[i]?.getD (0:K)
  have ht : (tor q u.1.1 v).Holds α y := by
    refine ⟨fun i h => ?_,fun w hw' => ?_,?_⟩
    · simp [y,List.getElem?_eq_none (show xs.length ≤ i by rw [hlen];exact h)]
    · rw [List.mem_singleton.mp hw',tor_eq hc]
      have he (j : ℕ) (hj : j ≤ dimQ q) : y j = 1 := by
        simp [y,xs,n,show j < dimQ q+1 by omega]
      rw [List.map_congr_left (f := y) (g := fun _ => (1:K)) (fun j hj =>
        he j (List.mem_range.mp hj).le),he _ le_rfl]
      simp
    · have hp' : getP (embedP q u.1.1) (slot q v) = p := by
        rw [show slot q v = k from hi,getP,List.getElem?_eq_getElem
          (show k < (embedP q u.1.1).length from by rw [embed_len];exact hk),Option.getD_some]
        exact hw
      change IsUnit (ev α y (getP _ _))
      rw [hp',isUnit_iff_ne_zero,show ev α y p = p.eval α xs from ev_field xs p]
      exact hne
  obtain ⟨x,hx,_⟩ := normalized hc hu hv ht
  exact ⟨v,hv,x,hx⟩

-- A square-zero thickening has the same field-valued tests as its reduction.
-- Over the test algebra the equation X = 0 already distinguishes the two.
theorem nilpotent_control :
    (∀ (L : Type) [Field L] (a : L), a^2 = 0 → a = 0) ∧
    ∃ a : DualNumber ℚ, a^2 = 0 ∧ a ≠ 0 ∧ ¬ IsUnit (2*a) := by
  refine ⟨fun _ _ _ h => sq_eq_zero_iff.mp h,DualNumber.eps,?_,?_,?_⟩
  · rw [pow_two]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul,show (DualNumber.eps : DualNumber ℚ).fst = 0 from rfl,zero_mul]
      rfl
    · rw [TrivSqZeroExt.snd_mul,show (DualNumber.eps : DualNumber ℚ).fst = 0 from rfl,
        op_smul_eq_mul,zero_smul,mul_zero,zero_add]
      rfl
  · intro h
    exact one_ne_zero (α := ℚ) (congrArg TrivSqZeroExt.snd h)
  · rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,TrivSqZeroExt.fst_mul,
      show (DualNumber.eps : DualNumber ℚ).fst = 0 from rfl,mul_zero]
    exact not_isUnit_zero

section Assembly
open CategoryTheory AlgebraicGeometry R31Realize58 OAI.NumberTheory.Vojta
open R31Graph57 (Torus)
open R31Roots57 R31Relations57 Row31.Ladder
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

-- A single dependent existential, including the slot ordering.
def Output (α : K) (r : ℕ) (q : Request) (s : R31Recipes58.Spec) : Prop :=
  ∃ M : Model α r q.2.2.2.1.1,
    M.A.words = forms q s ∧ M.A.s = s.1.1.length ∧ M.A.e.n = widthQ q s ∧
    (∀ b i, (M.A.j b i).val = b.val * (dimQ q + 1) + i.val) ∧
    (∀ {L : Type} [Field L] (x : M.S.pt L), x.support ∈ M.U →
      ∃ w, M.A.e.HasCoordinates x w ∧ List.ofFn w =
        (embedP q s).map (fun p => p.eval ((M.π.pt x).toRingHom α) (M.T.patch.coord x))) ∧
    FibreFrame M.T α M.plus (positives q s) ∧
    FibreFrame M.T α M.minus (negatives q s) ∧
    FibreFrame M.T α M.err (R31Graph57.Request.proj (r+2))

-- Outstanding global construction. No Model, Chart, Packet, words equality,
-- embedding-coordinate witness on the torus or FibreFrame is supplied.
def GlobalData (α : K) (r : ℕ) (q : Request) (s : R31Recipes58.Spec) : Prop :=
  ∃ (Y : Scheme.{0}) (π : Y ⟶ Sp K) (U : Y.Opens) (T : Torus π U (r+2))
    (e : ProjectiveEmbedding π) (ρ : Y ⟶ PSpace (Fin (r+3)))
    (Ω B : Y.Modules) (plus minus err : Generator Y)
    (hn : dimQ q = r+2) (he : e.n = widthQ q s),
    let D := R31Realize58.boundary (T.patch.outside α (graphWord r q.2.2.2.1.1))
    IsProper π ∧ Smooth π ∧ AlgebraicGeometry.IsIntegral Y ∧
    (∀ x, ∃ (Z : Scheme.{0}) (p : Z ⟶ Y), Etale p ∧
      ∃ y, p y = x ∧ Crossing (idealAt (D.comap p) y)) ∧
    FixedRank.Canonical π Ω ∧ LineOf D B ∧
    Nonempty (tensor (tensor Ω B) minus.L ≅ plus.L) ∧ Big π err.L ∧
    Incidence q s α U (project s e ρ hn he) ∧ RatioData T α e (embedP q s) ∧
    SectionData T α plus (positives q s) ∧ SectionData T α minus (negatives q s) ∧
    SectionData T α err (errorPlus q)

include hc hu in
theorem assemble {r : ℕ} (hg : Good r q.2.2.2.1.1)
    (h : GlobalData α r q u.1.1) : Output α r q u.1.1 := by
  obtain ⟨Y,π,U,T,e,ρ,Ω,B,plus,minus,err,hn,he,hp,hs,hi,hnc,hΩ,hB,ht,hbig,hinc,hr,ha,hb,hd⟩ := h
  let A := project u.1.1 e ρ hn he
  let M : Model α r q.2.2.2.1.1 :=
    ⟨Y,π,hp,hs,hi,U,T,A,actual_chart hc hu e ρ hn he hg T hr hinc,hnc,
      Ω,B,hΩ,hB,plus,minus,err,ht,hbig⟩
  have hd' : errorPlus q = R31Graph57.Request.proj (r+2) := by rw [errorPlus,hn];rfl
  rw [hd'] at hd
  exact ⟨M,project_words e ρ hn he hg,rfl,he,fun _ _ => rfl,
    fun x hx => coordinates hc hu hn hr x hx,fibre ha,fibre hb,fibre hd⟩

def AffineResult (α : K) (q : Request) (u : Cert) : Prop :=
  let s := u.1.1
  (∃ v ∈ pivots q s, ∃ x : ℕ → K, (chart q s v).Holds α x) ∧
  ∀ v ∈ pivots q s,
    let C := chart q s v
    let T := tor q s v
    (∃ e : C.RingOn α ≃ₐ[K] T.RingOn α,
      Matched α q s v (e ∘ C.point α) (T.point α) ∧
      Matched α q s v (C.point α) (e.symm ∘ T.point α)) ∧
    Nonempty (AlgebraicGeometry.Spec (CommRingCat.of (T.RingOn α)) ≅
      AlgebraicGeometry.Spec (CommRingCat.of (C.RingOn α))) ∧
    Function.Injective (algebraMap (C.Base α) (C.RingOn α)) ∧
    Dense (PrimeSpectrum.basicOpen (C.baseDen α) : Set (PrimeSpectrum (C.Base α))) ∧
    (Nontrivial (C.Base α) → IsDomain (C.Base α)) ∧
    (∀ (R : Type) [CommRing R] [Algebra K R] (x : ℕ → R),
      (∀ p ∈ baseI q s v, ev α x p = 0) → ∀ j ∈ pivots q s,
        x (slot q j) = x (slot q (v.1,j.2)) * x (slot q (j.1,v.2)))

include hc hu in
theorem affine_result [CharZero K] : AffineResult α q u := by
  refine ⟨live_pivot hc hu,fun v hv => ?_⟩
  exact ⟨localized hc hu hv,affine_iso hc hu hv,(pivot_dense hc hu hv).1,
    (pivot_dense hc hu hv).2,pivot_domain hc hu hv,fun _ _ _ _ hx => rank_one hc hu hv hx⟩

-- Same telescope as Certified, up to its final existence conclusion.
theorem application (f : Solver) :
    ∀ t, R31Roots57.Path f (serve R31Recipes58.service) R31Disc57.discriminant t →
    ∀ a ∈ openState (install (payload t)), alone a.1.2.1 = false →
    ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
      (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
      (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
      (p : ℕ → Polynomial K) (b : ℕ → K) (G : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    Fixed σ α z c o ambient V v → Local σ z c o ambient V v a.1 a.2 p b G g →
    ∀ u : Cert, R31Recipes58.verify (ask a) u = true →
      AffineResult α (ask a) u ∧
      (GlobalData α r (ask a) u.1.1 → Output α r (ask a) u.1.1) := by
  intro t _ a _ hn K hK hN σ α z c o n ambient V v p b G r g hf hx u hu
  have hc : Isolates (fieldQ (ask a)) (σ α) := by
    change Isolates a.2.1 (σ α)
    rw [hx.1,hf.1.2.1];exact hf.1.1
  exact ⟨affine_result hc hu,assemble hc hu (ask_spec hf.1 hx hn).2.2.1⟩

end Assembly
end R31Model59
