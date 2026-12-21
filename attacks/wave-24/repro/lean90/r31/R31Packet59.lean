import R31Recipes58
import R31Realize58

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Packet59
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open R31Expand56 R31Producer57 R31Relations57 R31Places57
open R31Finite57 R31Successors57 R31Walk57 R31Roots57 R31Disc57
open R31Query57 R31Target57 R31Expand56.Ready Row31 Row31.Machine Row31.Ladder
open R31Recipes58 R31Realize58
open R31Graph57.Request (proj unitCode)
open Polynomial NumberField
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

variable {K : Type} [Field K] {α : K} {σ : K →+* ℂ} {c : FieldCode} {z : ℂ}
  {r n : ℕ} {q : R31Query57.Request} {u : Cert}

theorem equal_unit : unitP = unitCode := rfl
theorem equal_error (hd : dimQ q = r+2) : errorPlus q = proj (r+2) := by
  rw [← hd]; rfl

/- The producer uses a square of the leading coefficient in every slot.
   The element itself need not be integral. -/
def lead (c : FieldCode) := (top (select c)).natAbs

theorem minimum_cost (c : FieldCode) :
    denomC (minimal c) = lead c ^ (2 * (select c).length) := by
  unfold minimal rationals denomC lead
  rw [pow_mul,sq,← Int.natAbs_mul]
  generalize top (select c) = a
  induction select c with
  | nil => simp
  | cons x l ih => rw [List.map_cons,List.foldr_cons,List.length_cons,pow_succ',ih]

theorem scaled_root [NumberField K] (hc : Isolates c z) (he : σ α = z) :
    IsIntegral ℤ ((lead c : K) * α) := by
  obtain ⟨ht,hg,_⟩ := chosen hc
  let v := select c
  have hz : aeval α (outP (dense v)) = 0 := by
    apply σ.injective
    rw [← map_integer_eval,he,map_zero]
    exact hg
  have hi := isIntegral_leadingCoeff_smul _ _ hz
  rw [leadingCoeff,dense_degree v ht,top_eq,zsmul_eq_mul] at hi
  change IsIntegral ℤ (((top v).natAbs : K) * α)
  rcases (Int.natAbs_eq_iff (a := top v)).mp rfl with h|h
  · rw [h,Int.cast_natCast] at hi
    exact hi
  · rw [h,Int.cast_neg,Int.cast_natCast,neg_mul] at hi
    simpa only [neg_neg] using hi.neg

theorem lead_dvd (hc : Isolates c z) : lead c ∣ denomC (minimal c) := by
  have hn : select c ≠ [] := fun h => (chosen hc).1 (by rw [h]; rfl)
  rw [minimum_cost]
  exact dvd_pow_self _ (Nat.mul_ne_zero (by decide) (List.length_pos_iff.mpr hn).ne')

theorem horner [CharZero K] {d : ℕ} (ha : IsIntegral ℤ ((d : K) * α)) (l : Coeff) :
    IsIntegral ℤ (((denomC l * d^(l.length-1) : ℕ) : K) * l.eval α) := by
  induction l with
  | nil => simp [Coeff.eval,isIntegral_zero]
  | cons t l ih =>
    change IsIntegral ℤ (((t.2 * denomC l * d^l.length : ℕ) : K) *
      ((t.1 : K) / (t.2 : K) + α * Coeff.eval l α))
    rw [mul_add]
    apply IsIntegral.add
    · apply clear_dvd ((dvd_mul_right t.2 (denomC l)).trans (dvd_mul_right _ _))
      by_cases ht : t.2 = 0
      · simp [ht,isIntegral_zero]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero (R := K) |>.mpr ht)]
      exact isIntegral_intCast _
    · cases l with
      | nil => simp [Coeff.eval,isIntegral_zero]
      | cons t' l =>
        apply clear_dvd (m := d * (denomC (t' :: l) * d^((t' :: l).length-1)))
        · refine ⟨t.2,?_⟩
          rw [List.length_cons,Nat.add_sub_cancel,pow_succ]
          ring
        rw [Nat.cast_mul,mul_mul_mul_comm]
        exact ha.mul ih

theorem fold_factor {A : Type} (w : A → ℕ) (l : List A) {a : A} (ha : a ∈ l) :
    w a ∣ l.foldr (fun b k => w b * k) 1 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl|h
    · exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_right (ih h) _

def guard (q : R31Query57.Request) (u : Cert) := primeGuard q u.1.1 u.2.1

theorem paid_term {p : Poly} (hp : p ∈ forms q u.1.1) {t : List ℕ × Coeff} (ht : t ∈ p) :
    denomC t.2 * denomC q.2.1 ∣ guard q u := by
  have h : denomC t.2 ∣ denomP p := fold_factor (fun a : List ℕ × Coeff => denomC a.2) p ht
  unfold guard primeGuard
  rw [mul_comm (denomC t.2)]
  apply mul_dvd_mul (dvd_mul_left _ _)
  exact h.trans (fold_factor denomP _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ hp))))

open MvPolynomial in
theorem word_product {b : ℕ} (j : Fin n → Fin b) (l : List (Fin n)) :
    ∃ e, (l.map fun i => (MvPolynomial.X (j i) : MvPolynomial (Fin b) K)).prod = MvPolynomial.monomial e 1 := by
  induction l with
  | nil => exact ⟨0,by rw [List.map_nil,List.prod_nil,← MvPolynomial.C_apply,map_one]⟩
  | cons i l ih =>
    obtain ⟨e,he⟩ := ih
    rw [List.map_cons,List.prod_cons,he,MvPolynomial.X,MvPolynomial.monomial_mul_monomial,one_mul]
    exact ⟨_,rfl⟩

open R31Graph57.Column in
theorem column_clear {b H : ℕ} (j : Fin n → Fin b) (l : Form n)
    (h : ∀ t ∈ l, IsIntegral ℤ ((H : K) * t.2.eval α)) (e : Fin b →₀ ℕ) :
    IsIntegral ℤ ((H : K) * (((code l j).val α b).coeff e)) := by
  classical
  rw [decode]
  induction l with
  | nil => simp [isIntegral_zero]
  | cons t l ih =>
    obtain ⟨i,hi⟩ := word_product (K := K) j t.1
    rw [List.map_cons,List.sum_cons,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mul_add,hi,
      MvPolynomial.C_mul_monomial,mul_one,MvPolynomial.coeff_monomial]
    refine IsIntegral.add ?_ (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))
    split
    · exact h _ List.mem_cons_self
    · simp [isIntegral_zero]

def heightOf (l : List Poly) :=
  (l.flatMap id).foldr (fun t k => max (t.2.length-1) k) 0

theorem term_bound {p : Poly} {l : List Poly} (hp : p ∈ l) {t : List ℕ × Coeff} (ht : t ∈ p) :
    t.2.length - 1 ≤ heightOf l := by
  have hm : t ∈ l.flatMap id := List.mem_flatMap.mpr ⟨p,hp,ht⟩
  unfold heightOf
  generalize l.flatMap id = w at *
  induction w with
  | nil => simp at hm
  | cons a w ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hm with rfl|h
    · exact le_max_left _ _
    exact (ih h).trans (le_max_right _ _)

theorem from_terms [NumberField K] {p : Poly} {M : Model α r p}
    (hw : M.A.words = forms q u.1.1) {H : ℕ}
    (h : ∀ f ∈ forms q u.1.1, ∀ t ∈ f, IsIntegral ℤ ((H : K) * t.2.eval α)) :
    ∀ b e, IsIntegral ℤ ((H : K) *
      (((R31Graph57.Column.code M.A.l (M.A.j b)).val α M.A.e.n).coeff e)) := by
  intro b e
  apply column_clear
  intro t ht
  have hm : R31Graph57.Column.code M.A.l (M.A.j b) ∈ forms q u.1.1 := by
    rw [← hw]
    exact List.mem_ofFn.mpr ⟨b,rfl⟩
  exact h _ hm _ (List.mem_map.mpr ⟨t,ht,rfl⟩)

def ClearsAt [NumberField K] {p : Poly} (M : Model α r p) (H : ℕ) :=
  ∀ b e, IsIntegral ℤ ((H : K) *
    (((R31Graph57.Column.code M.A.l (M.A.j b)).val α M.A.e.n).coeff e))

theorem budget [NumberField K] {p : Poly} {M : Model α r p}
    (hw : M.A.words = forms q u.1.1) {H d : ℕ}
    (ha : IsIntegral ℤ ((d : K) * α))
    (hd : ∀ f ∈ forms q u.1.1, ∀ t ∈ f, denomC t.2 * d^(t.2.length-1) ∣ H) :
    ClearsAt M H :=
  from_terms hw fun f hf t ht => clear_dvd (hd f hf t ht) _ (horner ha _)

theorem single [NumberField K] {p : Poly} {M : Model α r p}
    (hw : M.A.words = forms q u.1.1) (hc : Isolates c z) (he : σ α = z)
    (hm : q.2.1 = minimal c)
    (h : IsIntegral ℤ α ∨ heightOf (forms q u.1.1) ≤ 2 * (select c).length) :
    ClearsAt M (guard q u) := by
  rcases h with h|h
  · apply budget hw (d := 1) (by simpa using h)
    intro f hf t ht
    rw [one_pow,mul_one]
    exact (dvd_mul_right _ _).trans (paid_term hf ht)
  apply budget hw (scaled_root hc he)
  intro f hf t ht
  apply dvd_trans _ (paid_term hf ht)
  rw [hm,minimum_cost]
  exact mul_dvd_mul_left _ (pow_dvd_pow _ ((term_bound hf ht).trans h))

theorem powered [NumberField K] {p : Poly} {M : Model α r p}
    (hw : M.A.words = forms q u.1.1) (hc : Isolates c z) (he : σ α = z)
    (hm : q.2.1 = minimal c) :
    ClearsAt M (guard q u ^ (heightOf (forms q u.1.1)+1)) := by
  apply budget hw (scaled_root hc he)
  intro f hf t ht
  have h := paid_term (u := u) hf ht
  have hd : lead c ∣ guard q u :=
    (lead_dvd hc).trans (by rw [← hm]; exact (dvd_mul_left _ _).trans h)
  rw [pow_succ']
  exact mul_dvd_mul ((dvd_mul_right _ _).trans h)
    ((pow_dvd_pow_of_dvd hd _).trans (pow_dvd_pow _ (term_bound hf ht)))

/- Ordered products. No quotient by permutations or by repetitions. -/
theorem product_eval (hc : Isolates c z) (xs : List ℂ) (l : Polys) :
    (prodP c l).eval z xs = (l.map (fun a => a.eval z xs)).prod := by
  induction l with
  | nil => simp [prodP,unitP,Poly.eval,Coeff.eval]
  | cons a l ih =>
    change (mulP c a (prodP c l)).eval z xs = _
    rw [mul_eval hc,ih,List.map_cons,List.prod_cons]

theorem torus (hc : Isolates (fieldQ q) z) (hd : dimQ q = r+2)
    (w : Fin (r+1) → ℂ) (t : ℂ) (h : (List.ofFn w ++ [t]).prod ≠ 0) :
    (torusEq q).eval z (grid w t) = 0 := by
  let xs := grid w t
  have he : ((List.range (dimQ q+1)).map atom).map (fun p => p.eval z xs) = xs := by
    have hl : xs.length = dimQ q + 1 := by simp [xs,grid,hd]
    apply List.ext_getElem
    · simp [hl]
    intro i _ hi
    simp [atom,Poly.eval,Coeff.eval,List.getElem?_eq_getElem hi]
  rw [torusEq,sub_eval,product_eval hc,he]
  have hp : xs.prod = 1 := by
    unfold xs grid
    rw [List.prod_append,List.prod_singleton,mul_inv_cancel₀ h]
  rw [hp]
  simp [unitP,Poly.eval,Coeff.eval]

theorem repeated {i m : ℕ} (hi : i < m) (e : ℕ) :
    List.replicate e i ∈ Nat.repeat (nextWords m) e [[]] := by
  induction e with
  | zero => exact List.mem_cons_self
  | succ e ih =>
    rw [List.replicate_succ]
    refine List.mem_flatMap.mpr ⟨_,ih,List.mem_map.mpr ⟨i,List.mem_filter.mpr
      ⟨List.mem_range.mpr hi,?_⟩,rfl⟩⟩
    simp [below]

theorem width (q : R31Query57.Request) (s : R31Recipes58.Spec) :
    (embedP q s).length = widthQ q s := by
  unfold embedP crossP widthQ
  generalize s.1.1 = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    simp [errorPlus,add_comm]

theorem negative_point (hc : Isolates (fieldQ q) z) (hu : R31Recipes58.verify q u = true)
    (xs : List ℂ) (ht : (torusEq q).eval z xs = 0) :
    ∃ a ∈ negatives q u.1.1, a.eval z xs ≠ 0 := by
  obtain ⟨p,hp,hv⟩ := (two_units hc hu).1 xs ht
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hp
  have hh := repeated (m := widthQ q u.1.1) (i := i) (by rwa [← width]) u.1.1.2.2
  refine ⟨_,List.mem_map.mpr ⟨_,hh,rfl⟩,?_⟩
  rw [product_eval hc,List.map_replicate,List.map_replicate,List.prod_replicate]
  apply pow_ne_zero
  rw [getP,List.getElem?_eq_getElem hi,Option.getD_some,he]
  exact hv

theorem negative_grid (hc : Isolates (fieldQ q) z) (hu : R31Recipes58.verify q u = true)
    (he : σ α = z) (hd : dimQ q = r+2)
    (w : Fin (r+1) → K) (t : K) (h : (List.ofFn w ++ [t]).prod ≠ 0) :
    values (negatives q u.1.1) α (grid w t) ≠ 0 := by
  have hn : (List.ofFn (σ ∘ w) ++ [σ t]).prod ≠ 0 := by
    simpa only [map_list_prod,List.map_append,List.map_ofFn,List.map_singleton] using
      (map_ne_zero σ).mpr h
  obtain ⟨a,ha,hv⟩ := negative_point hc hu _ (torus hc hd (σ ∘ w) (σ t) hn)
  obtain ⟨i,hi,hi'⟩ := List.getElem_of_mem ha
  intro hz
  have hx : a.eval α (grid w t) = 0 := by
    rw [← hi']
    exact congrFun hz ⟨i,hi⟩
  apply hv
  rw [← he,← grid_map,← map_eval,hx,map_zero]

theorem pos_order (q : R31Query57.Request) (s : R31Recipes58.Spec) :
    let l := negatives q s
    let f := mulP (fieldQ q)
    positives q s = l.map (f (graphP q)) ++
      (l.map (f (shiftP q)) ++ (l.map (f q.2.2.2.1.2) ++ s.2.1)) := by
  simp [positives,crossP,basics]

def block (q : R31Query57.Request) (s : R31Recipes58.Spec)
    (b : Fin 3 × Fin (negatives q s).length) : Fin (positives q s).length :=
  ⟨b.1.val * (negatives q s).length + b.2.val,by
    rw [pos_order]
    simp only [List.length_append,List.length_map]
    obtain ⟨i,j⟩ := b
    fin_cases i <;> simp <;> omega⟩

theorem block_get (q : R31Query57.Request) (s : R31Recipes58.Spec)
    (b : Fin 3 × Fin (negatives q s).length) :
    (positives q s).get (block q s b) =
      mulP (fieldQ q) (![graphP q,shiftP q,q.2.2.2.1.2] b.1) ((negatives q s).get b.2) := by
  let l := negatives q s
  have go (j : Fin l.length) (f g h : Poly → Poly) (a : Polys) (i : Fin 3) :
      (l.map f ++ (l.map g ++ (l.map h ++ a)))[i.val*l.length+j.val]? =
        some (![f,g,h] i (l.get j)) := by
    have hj := j.isLt
    fin_cases i <;>
      simp only [Fin.reduceFinMk,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,List.getElem?_append,List.length_map,zero_mul,one_mul,
        two_mul,Nat.zero_add] <;>
      simp [show ¬ l.length + j.val < l.length by omega,
        show ¬ l.length + l.length + j.val < l.length by omega,
        show l.length + l.length + j.val - l.length = l.length + j.val by omega,
        hj]
  rw [List.get_eq_getElem,← Option.some_inj,← List.getElem?_eq_getElem]
  change (positives q s)[b.1.val*l.length+b.2.val]? = _
  rw [pos_order]
  have ht := go b.2 (mulP (fieldQ q) (graphP q)) (mulP (fieldQ q) (shiftP q))
    (mulP (fieldQ q) q.2.2.2.1.2) s.2.1 b.1
  rw [ht]
  obtain ⟨i,j⟩ := b
  fin_cases i <;> rfl

theorem block_formula (hc : Isolates (fieldQ q) z) (he : σ α = z)
    (hd : dimQ q = r+2) (s : R31Recipes58.Spec) (w : Fin (r+1) → K) (t : K)
    (b : Fin 3 × Fin (negatives q s).length) :
    let xs := grid w t
    values (positives q s) α xs (block q s b) =
      ![q.2.2.2.1.1.eval α xs + t,t,q.2.2.2.1.2.eval α xs] b.1 *
        values (negatives q s) α xs b.2 := by
  intro xs
  have hm (a d : Poly) : (mulP (fieldQ q) a d).eval α xs = a.eval α xs * d.eval α xs := by
    apply σ.injective
    rw [map_mul,map_eval,map_eval,map_eval,he,mul_eval hc]
  have ht : (shiftP q).eval α xs = t := by
    have hi : xs[r+1]? = some t := by simp [xs,grid]
    simp [shiftP,hd,atom,Poly.eval,Coeff.eval,hi]
  have hg : (graphP q).eval α xs = q.2.2.2.1.1.eval α xs + t := by
    rw [graphP,Poly.eval,List.map_append,List.sum_append]
    exact congrArg (_ + ·) ht
  rw [values,block_get,hm]
  congr 1
  obtain ⟨i,j⟩ := b
  fin_cases i
  · exact hg
  · exact ht
  · rfl

variable [NumberField K] {a : State} {o : List Fr} {ambient : Fin n → Kˣ}
  {V : ℕ → AbsoluteValue K ℝ} {v : AbsoluteValue K ℝ} {p : ℕ → K[X]} {b : ℕ → K}
  {G : Subgroup Kˣ} {g : Fin r → Kˣ}

theorem guard_data (hf : Fixed σ α z c o ambient V v)
    (hx : Local σ z c o ambient V v a.1 a.2 p b G g)
    (hu : R31Recipes58.verify (ask a) u = true) :
    let D := guard (ask a) u
    0 < D ∧ 2 * separator c o ∣ D ∧ separator c a.2.2.2.2.1 ∣ D ∧
    ∀ j, IsIntegral ℤ ((D : K)*(g j : K)) ∧ IsIntegral ℤ ((D : K)*(g j : K)⁻¹) := by
  intro D
  have h0 : 0 < D := by
    simp only [R31Recipes58.verify,Bool.and_eq_true,below,decide_eq_true_eq] at hu
    exact hu.1.2
  have hd : 2 * separator c o * separator c a.2.2.2.2.1 ∣ D := by
    have h1 : fieldQ (ask a) = c := hx.1
    have h2 : (ask a).1.2.2.1 = o := hx.2.1
    unfold D guard primeGuard
    rw [h1,h2]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hcur := (dvd_mul_left _ _).trans hd
  refine ⟨h0,(dvd_mul_right _ _).trans hd,hcur,fun j => ?_⟩
  have hg := (generator_clear hf.1.1 hx.2.2.2.2.2.1).2 j
  exact ⟨clear_dvd hcur _ hg.1,clear_dvd hcur _ hg.2⟩

open AlgebraicGeometry in
def Frames (q : R31Query57.Request) (u : Cert) {A : Poly} (M : Model α r A) : Prop :=
  let s := u.1.1
  M.A.words = forms q s ∧
  (∀ {L : Type} [Field L] (x : M.S.pt L), x.support ∈ M.U →
    ∃ y, M.A.e.HasCoordinates x y ∧ List.ofFn y =
      (embedP q s).map (fun w => w.eval ((M.π.pt x).toRingHom α) (M.T.patch.coord x))) ∧
  FibreFrame M.T α M.plus (positives q s) ∧
  FibreFrame M.T α M.minus (negatives q s) ∧
  FibreFrame M.T α M.err (proj (r+2))

variable {M : Model α r (FJ a.1 a.2).1}

def assemble (hf : Fixed σ α z c o ambient V v)
    (hx : Local σ z c o ambient V v a.1 a.2 p b G g)
    (hn : alone a.1.2.1 = false) (hu : R31Recipes58.verify (ask a) u = true)
    (hs : Frames (ask a) u M) (k : ℕ)
    (h : ClearsAt M (guard (ask a) u ^ (k+1))) :
    R31Realize58.Packet M (FJ a.1 a.2).2 g (separator c o) := by
  have hd : dimQ (ask a) = r+2 := (ask_spec hf.1 hx hn).2.1
  have hc : Isolates (fieldQ (ask a)) z := by
    rw [show fieldQ (ask a) = c from hx.1]
    exact hf.1.1
  have hg := guard_data hf hx hu
  have dv := dvd_pow_self (guard (ask a) u) (Nat.succ_ne_zero k)
  exact {
    guard := guard (ask a) u ^ (k+1)
    pos := positives (ask a) u.1.1
    neg := negatives (ask a) u.1.1
    emb := embedP (ask a) u.1.1
    nonzero := pow_pos hg.1 _
    away := hg.2.1.trans dv
    units := fun j => ⟨clear_dvd dv _ (hg.2.2.2 j).1,clear_dvd dv _ (hg.2.2.2 j).2⟩
    integral := h
    coordinates := hs.2.1
    kdPos := hs.2.2.1
    kdNeg := hs.2.2.2.1
    error := hs.2.2.2.2
    j := block (ask a) u.1.1
    products := fun w t ht => ⟨negative_grid hc hu hf.1.2.1 hd w t ht,
      block_formula hc hf.1.2.1 hd _ w t⟩ }

theorem exact_iff (hf : Fixed σ α z c o ambient V v)
    (hx : Local σ z c o ambient V v a.1 a.2 p b G g)
    (hn : alone a.1.2.1 = false) (hu : R31Recipes58.verify (ask a) u = true)
    (hs : Frames (ask a) u M) :
    (∃ R : R31Realize58.Packet M (FJ a.1 a.2).2 g (separator c o),
      R.lists = extract (ask a) u) ↔ ClearsAt M (guard (ask a) u) := by
  constructor
  · rintro ⟨R,hr⟩
    have hg : R.guard = guard (ask a) u := by
      have he := congrArg (fun l : Recipes => l.2.2.1) hr
      simpa [R31Realize58.Packet.lists,extract,guard] using he
    rw [← hg]
    exact R.integral
  intro h
  refine ⟨assemble hf hx hn hu hs 0 (by rwa [pow_one]),?_⟩
  have hd : dimQ (ask a) = r+2 := (ask_spec hf.1 hx hn).2.1
  change ((positives (ask a) u.1.1,negatives (ask a) u.1.1),(proj (r+2),[unitCode]),
    [[(Int.ofNat (guard (ask a) u ^ (0+1)),1)]],embedP (ask a) u.1.1,M.A.words) = _
  rw [pow_one,hs.1,← equal_error hd]
  rfl

/- The one-copy question lives precisely at the excluded places. -/
theorem bad_iff {A : Poly} (M : Model α r A) {D k : ℕ}
    (h : ClearsAt M (D ^ (k+1))) :
    ClearsAt M D ↔ ∀ b e, ∀ w : FinitePlace K, w (D : K) < 1 →
      w ((D : K)*(((R31Graph57.Column.code M.A.l (M.A.j b)).val α M.A.e.n).coeff e)) ≤ 1 := by
  refine ⟨fun hs b e w _ => finite_le w (hs b e),?_⟩
  intro hs b e
  apply (local_global _).mpr
  intro w
  by_cases hw : w (D : K) < 1
  · exact hs b e w hw
  have h1 := le_antisymm (finite_le w (isIntegral_natCast D)) (not_lt.mp hw)
  have hv := finite_le w (h b e)
  rw [Nat.cast_pow,map_mul,map_pow,h1,one_pow] at hv
  rwa [map_mul,h1]

open OAI.NumberTheory.Transcendence.Arith in
theorem same_exclusions {D : ℕ} (h : 0 < D) (k : ℕ) :
    excluded K (D^(k+1)) = excluded K D := by
  ext w
  rw [mem_excluded (pow_pos h _),mem_excluded h,Nat.cast_pow,map_pow]
  constructor
  · exact fun hw => lt_of_not_ge fun he => hw.not_ge (one_le_pow₀ he)
  · intro hw
    exact pow_lt_one₀ zero_le hw (Nat.succ_ne_zero _)

/- The homogeneous contact code reads the support, not the multiplicities,
   of this positive integer. Keep the on-wire value literally unchanged. -/
open CategoryTheory AlgebraicGeometry in
theorem encoded_at {A J : Poly} {M : Model α r A} {N D : ℕ}
    (R : R31Realize58.Packet M J g N) (hD : 0 < D) (hB : R.B = excluded K D)
    {l : Coeff} (ha : l.Represents α) (k cap : ℕ) (hu : 0 < cap) :
    (R.P k cap hu).Encoded α (R31Effective.Code.packet
      (R31Graph57.Request.data l (r+2) R.pos R.neg R.emb M.A.words D
       (Module.finrank ℚ K) k cap)) := by
  refine R31Graph57.Request.encoded (P := R.P k cap hu) M.T rfl α l ha
    _ _ _ _ D k cap hD hu rfl rfl ⟨?_,?_⟩
    ⟨?_,?_⟩ (M.hom R.B) rfl (fun w hw => ?_) ?_ rfl
  · change M.plus.Realizes (𝟙 M.S) M.T.patch α (R31Effective.Code.recipe R.pos)
    exact realizes R.kdPos
  · change M.minus.Realizes (𝟙 M.S) M.T.patch α (R31Effective.Code.recipe R.neg)
    exact realizes R.kdNeg
  · change M.err.Realizes (𝟙 M.S) M.T.patch α (R31Effective.Code.recipe (proj (r+2)))
    exact realizes R.error
  · change (R31Plane56.negative M.S).Realizes (𝟙 M.S) M.T.patch α (R31Effective.Code.recipe [unitCode])
    apply R31Graph57.Request.realizes
    intro L _ _ y _ _
    simpa [unitCode,Poly.eval,Coeff.eval] using R31Plane56.negative_value y
  · change w ∈ R.B at hw
    rw [hB] at hw
    exact ((mem_excluded hD w).mp hw).ne
  · intro L _ x hx
    rw [R31Effective.Code.recipe_spec]
    exact ⟨Set.singleton_nonempty _,fun ys hy => by
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact R.coordinates x hx⟩

theorem invoiced (hf : Fixed σ α z c o ambient V v)
    (hx : Local σ z c o ambient V v a.1 a.2 p b G g)
    (hn : alone a.1.2.1 = false) (hu : R31Recipes58.verify (ask a) u = true)
    (hs : Frames (ask a) u M) :
    let D := guard (ask a) u
    let P := M.problem (excluded K D) a.1.2.2.1 (quotaAt c o a.2) (quota_pos c o a.2)
    P.Encoded α (R31Effective.Code.packet (fill (ask a) (extract (ask a) u))) ∧
    ∀ e C, 0 < C → P.Solved α e C →
      Invoice σ z V v a.1 a.2 p b g e.2 (NumberField.discr K).natAbs C.toNat := by
  intro D P
  have hd : dimQ (ask a) = r+2 := (ask_spec hf.1 hx hn).2.1
  have hm : (ask a).2.1 = minimal c := (ask_spec hf.1 hx hn).1
  have hp : 0 < D := (guard_data hf hx hu).1
  let R := assemble hf hx hn hu hs (heightOf (forms (ask a) u.1.1))
    (powered hs.1 hf.1.1 hf.1.2.1 hm)
  have he : R.B = excluded K D := same_exclusions hp _
  unfold P
  rw [← he]
  refine ⟨?_,all_answers hf hx hn R⟩
  have hfills : fill (ask a) (extract (ask a) u) =
      R31Graph57.Request.data (minimal c) (r+2) R.pos R.neg R.emb M.A.words D
        (Module.finrank ℚ K) a.1.2.2.1 (quotaAt c o a.2) := by
    rw [actual_data,hd,hs.1,hx.1,hx.2.1,scene_dim hf.1]
    rfl
  rw [hfills]
  exact encoded_at R hp he hf.2.2.2.2.1 _ _ _

/- Only the finite algebra and the displayed geometric data are external. -/
def Builders :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve service) discriminant t →
  ∀ a ∈ openState (install (payload t)), alone a.1.2.1 = false →
  ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → K[X]) (b : ℕ → K) (G : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    Fixed σ α z c o ambient V v → Local σ z c o ambient V v a.1 a.2 p b G g →
    ∀ u, R31Recipes58.verify (ask a) u = true →
      ∃ M : Model α r (FJ a.1 a.2).1, Frames (ask a) u M

variable (hc : ∀ f : Solver, Partrec f → Positive f → ∀ a, Required f a → Algebraic (ask a))
  (build : Builders)
include hc build

/-- An exact literal application on the range paid for by the stored minimal code. -/
theorem literal (f : Solver) (hf : Partrec f) (hp : Positive f)
    (hs : ∀ a, Required f a → ∀ u, R31Recipes58.verify (ask a) u = true →
      lead (fieldQ (ask a)) = 1 ∨
      heightOf (forms (ask a) u.1.1) ≤ 2 * (select (fieldQ (ask a))).length) :
    R31Realize58.Certified f service := by
  intro t ht a ha hn K hK hN σ α z c o n ambient V v p b G r g hfixed hx
  have req : Required f a :=
    ⟨⟨t,ht,ha⟩,hn,K,hK,hN,σ,α,z,c,o,n,ambient,V,v,p,b,G,r,g,hfixed,hx,by simp⟩
  obtain ⟨h,hh,u,hu,he⟩ := terminates ((certification_iff req).mpr (hc f hf hp a req))
  obtain ⟨M,hM⟩ := build f hf hp t ht a ha hn K hK hN σ α z c o n ambient V v p b G r g
    hfixed hx u hu
  have hshort := hs a req u hu
  rw [show fieldQ (ask a) = c from hx.1] at hshort
  have hpaid := single hM.1 hfixed.1.1 hfixed.1.2.1 (ask_spec hfixed.1 hx hn).1
    (hshort.imp_left fun hl => by
      have hh' := scaled_root hfixed.1.1 hfixed.1.2.1
      simpa [hl] using hh')
  obtain ⟨R,hR⟩ := (exact_iff hfixed hx hn hu hM).mpr hpaid
  exact ⟨M,R,by rw [hR,← he]; exact hh⟩

set_option maxHeartbeats 550000 in
theorem supply (f : Solver) (hf : Partrec f) (hp : Positive f) :
    Provides f (serve service) := by
  intro t ht a ha hn K hK hN σ α z c o n ambient V v p b G r g hfixed hx
  have req : Required f a :=
    ⟨⟨t,ht,ha⟩,hn,K,hK,hN,σ,α,z,c,o,n,ambient,V,v,p,b,G,r,g,hfixed,hx,by simp⟩
  obtain ⟨h,hh,u,hu,he⟩ := terminates ((certification_iff req).mpr (hc f hf hp a req))
  obtain ⟨M,hM⟩ := build f hf hp t ht a ha hn K hK hN σ α z c o n ambient V v p b G r g
    hfixed hx u hu
  rw [he] at hh
  refine ⟨fill (ask a) (extract (ask a) u),Part.mem_map (fill (ask a)) hh,rfl,
    (ask_spec hfixed.1 hx hn).2.1,
    M.problem (excluded K (guard (ask a) u)) a.1.2.2.1 (quotaAt c o a.2) (quota_pos c o a.2),α,?_⟩
  exact invoiced hfixed hx hn hu hM

omit hc build in
def Short (f : Solver) :=
  ∀ a, Required f a → ∀ u, R31Recipes58.verify (ask a) u = true →
    lead (fieldQ (ask a)) = 1 ∨
    heightOf (forms (ask a) u.1.1) ≤ 2 * (select (fieldQ (ask a))).length

theorem normalized (f : Solver) (hf : Partrec f) (hp : Positive f) :
    ∃ B : Datum → ℕ, Computable B ∧
      (∀ d, B d ∈ PFun.fix (walkStep (prepared (runOnce f (serve service) discriminant)))
        (R31Effective.beginWork first d)) ∧
      ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false := by
  apply cutoff_normalized hf hp service_partrec
  by_cases h : Short f
  · exact R31Realize58.provides (literal hc build f hf hp h)
  exact supply hc build f hf hp

theorem persistent (hs : solveSpec) : Row31.PersistentLast := by
  by_cases h : ∀ f : Solver, Partrec f → Positive f → Short f
  · exact R31Realize58.positive_cutoff hs service_partrec
      (fun f hf hp => literal hc build f hf hp (h f hf hp))
  obtain ⟨f,hf,hp⟩ := positive_iff.mp hs
  obtain ⟨B,hB,_,ht⟩ := normalized hc build f hf hp
  exact ⟨B,hB,ht⟩

theorem consumer : solveSpec → SkolemPositivity.Statement :=
  fun hs => Frozen.direct (persistent hc build hs)

omit hc build

theorem live_control (f : Solver) (m : ℕ) :
    Required f (seedState (Moving.datum m) 0) ∧
    admissible (ask (seedState (Moving.datum m) 0)) = true :=
  ⟨live_request f m,(preconditions (live_request f m)).1⟩

theorem zero_twist (q : R31Query57.Request) (s : R31Recipes58.Spec) (h : s.2.2 = 0) :
    negatives q s = [unitP] := by rw [negatives,h]; rfl

end R31Packet59
