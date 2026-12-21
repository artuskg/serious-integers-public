import R31Expand56

set_option maxHeartbeats 500000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 1500
noncomputable section
namespace R31Producer57
open Polynomial R31Expand56 R31Effective Row31 Row31.Machine Row31.Ladder
open OAI.NumberTheory.EffectiveVojta
open scoped nonZeroDivisors

/- The annihilator may have repeated or redundant factors.  Work at the
original isolated element throughout. -/
def ceilingDeg (l : IP) := l.foldr (fun t n => max t.1 n) 0
def entry (l : IP) (j : ℕ) :=
  l.foldr (fun t a => (bif same j t.1 then t.2 else 0) + a) 0
def size (l : IP) :=
  (List.range (ceilingDeg l + 1)).foldr (fun j a => (entry l j).natAbs + a) 0
def bound (l : IP) := 2 ^ ceilingDeg l * size l

theorem deg_le (l : IP) : (outP l).natDegree ≤ ceilingDeg l := by
  induction l with
  | nil => simp [outP,ceilingDeg]
  | cons t l ih =>
    change (C t.2 * X ^ t.1 + outP l).natDegree ≤ max t.1 (ceilingDeg l)
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_X_pow_le _ _).trans (le_max_left _ _)
    · exact ih.trans (le_max_right _ _)

theorem entry_eq (l : IP) (j : ℕ) : entry l j = (outP l).coeff j := by
  induction l with
  | nil => simp [entry,outP]
  | cons t l ih =>
    change (bif same j t.1 then t.2 else 0) + entry l j =
      (C t.2 * X ^ t.1 + outP l).coeff j
    simp [ih,same]

theorem norm_eq (x : ℤ) : ‖(x : ℂ)‖ = (x.natAbs : ℝ) := by
  rw [Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem size_eq (l : IP) : (size l : ℝ) =
    ∑ j ∈ Finset.range (ceilingDeg l + 1),
      ‖((outP l).map (Int.castRingHom ℂ)).coeff j‖ := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  unfold size
  generalize List.range _ = r
  induction r with
  | nil => simp
  | cons a r ih =>
    rw [List.foldr_cons,Nat.cast_add,List.map_cons,List.sum_cons,ih]
    rw [entry_eq,coeff_map,Int.coe_castRingHom,norm_eq]

theorem factor_bound (l : IP) (hl : outP l ≠ 0) (p : ℤ[X]) (hp : p ∣ outP l)
    (j : ℕ) : (p.coeff j).natAbs ≤ bound l := by
  obtain ⟨q,hq⟩ := hp
  have hn : q ≠ 0 := fun h => hl (by rw [hq,h,mul_zero])
  let f := Int.castRingHom ℂ
  have hd := (natDegree_le_of_dvd (show p ∣ outP l from ⟨q,hq⟩) hl).trans (deg_le l)
  have hb : (p.map f).natDegree.choose j ≤ 2 ^ ceilingDeg l :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide)
      (natDegree_map_le.trans hd))
  have hM : ((outP l).map f).mahlerMeasure ≤ (size l : ℝ) := by
    rw [size_eq]
    apply (mahlerMeasure_le_sum_norm_coeff _).trans
    rw [Polynomial.sum_def]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => norm_nonneg _)
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp i hi).trans
      (natDegree_map_le.trans (deg_le l))))
  have h := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure j
    (p.map f) (q.map f) (one_le_mahlerMeasure_of_ne_zero hn)
  rw [← Polynomial.map_mul,← hq,coeff_map,show f (p.coeff j) = (p.coeff j : ℂ) from rfl,
    norm_eq] at h
  have he := h.trans (mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr hb) hM
    (mahlerMeasure_nonneg _) (Nat.cast_nonneg _))
  unfold bound
  exact_mod_cast he

theorem small_factor {z : ℂ} {l : IP}
    (hz : valP l z = 0) (hi : IsIntegral ℚ z) :
    ∃ p : ℤ[X], p ≠ 0 ∧ p ∣ outP l ∧ aeval z p = 0 ∧
      p.natDegree ≤ (minpoly ℚ z).natDegree := by
  let m := minpoly ℚ z
  let a := algebraMap ℤ ℚ
  let g := IsLocalization.integerNormalization (nonZeroDivisors ℤ) m
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) m
  have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have he' : g.map a = C (b : ℚ) * m := by
    rw [he,zsmul_eq_mul]
    simp
  have hg : g ≠ 0 := by
    intro h
    rw [h,Polynomial.map_zero] at he'
    exact mul_ne_zero (C_ne_zero.mpr hb') (minpoly.ne_zero hi) he'.symm
  have hg' : aeval z g = 0 := by
    rw [← aeval_map_algebraMap ℚ,he',map_mul,show aeval z m = 0 from minpoly.aeval _ _,mul_zero]
  have ha : (g.primPart.map a) ∣ m := by
    have h : (g.primPart.map a) ∣ g.map a := Polynomial.map_dvd a (primPart_dvd g)
    rw [he'] at h
    exact (IsUnit.dvd_mul_left (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb'))).mp h
  refine ⟨g.primPart,primPart_ne_zero _,?_,aeval_primPart_eq_zero hg hg',?_⟩
  · apply (isPrimitive_primPart g).dvd_of_fraction_map_dvd_fraction_map (K := ℚ)
    refine dvd_trans ha (minpoly.dvd ℚ z ?_)
    rw [aeval_map_algebraMap,← readP]
    exact hz
  · rw [← natDegree_map_eq_of_injective (show Function.Injective a from Int.cast_injective)]
    exact natDegree_le_of_dvd ha (minpoly.ne_zero hi)

def digits (b : ℕ) := (List.range (b+1)).flatMap fun (n : ℕ) => [Int.ofNat n,-Int.ofNat n]
def rows (b n : ℕ) : List (List ℤ) :=
  Nat.repeat (fun ls => (digits b).flatMap fun a => ls.map fun r => a :: r) n [[]]
def table (l : IP) :=
  (List.range (ceilingDeg l + 2)).flatMap fun n => rows (bound l) n
def dense (v : List ℤ) : IP :=
  (List.range v.length).map fun i => (i,v[i]?.getD 0)
def top (v : List ℤ) := v.getLast?.getD 0
def good (c : FieldCode) (v : List ℤ) := !same (top v) 0 && zeroTest c (dense v)
def shorter (u v : List ℤ) := bif v.isEmpty || below u.length v.length then u else v
def select (c : FieldCode) := ((table c.1).filter (good c)).foldr shorter []
def rationals (v : List ℤ) : Coeff :=
  v.map fun a => (a * top v,(top v * top v).natAbs)
def minimal (c : FieldCode) := rationals (select c)

theorem rows_mem (b : ℕ) (l : List ℤ) (h : ∀ x ∈ l, x.natAbs ≤ b) :
    l ∈ rows b l.length := by
  induction l with
  | nil => exact List.mem_cons_self
  | cons x l ih =>
    have hd : x ∈ digits b := by
      refine List.mem_flatMap.mpr ⟨x.natAbs,List.mem_range.mpr
        (Nat.lt_succ_of_le (h _ List.mem_cons_self)),?_⟩
      simpa using (Int.natAbs_eq_iff (a := x)).mp rfl
    change x::l ∈ (digits b).flatMap (fun a => (rows b l.length).map fun r => a::r)
    exact List.mem_flatMap.mpr ⟨x,hd,List.mem_map.mpr ⟨l,ih
      (fun a ha => h _ (List.mem_cons_of_mem _ ha)),rfl⟩⟩

theorem dense_coeff (v : List ℤ) (i : ℕ) :
    (outP (dense v)).coeff i = v[i]?.getD 0 := by
  rw [outP,dense,List.map_map,← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range,finsetSum_coeff]
  simp only [Function.comp_apply,coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  next h => simp [List.getElem?_eq_none (le_of_not_gt h)]

theorem top_eq (v : List ℤ) : (outP (dense v)).coeff (v.length-1) = top v := by
  rw [dense_coeff,top,List.getLast?_eq_getElem?]

theorem dense_degree (v : List ℤ) (h : top v ≠ 0) :
    (outP (dense v)).natDegree = v.length-1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rwa [top_eq])
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [dense_coeff,List.getElem?_eq_none (by omega)]
  rfl

theorem candidate {c : FieldCode} {z : ℂ} (hc : Isolates c z) :
    ∃ v ∈ (table c.1).filter (good c), v.length = (minpoly ℚ z).natDegree + 1 := by
  have hl : outP c.1 ≠ 0 := fun he => hc.1 (by rw [readP,he,map_zero])
  have hi := (acceptedField hc).1.isIntegral
  obtain ⟨p,hp,hd,hz,hle⟩ := small_factor hc.2.1.1 hi
  let v := (List.range (p.natDegree+1)).map p.coeff
  have hv : v.length = p.natDegree+1 := by simp [v]
  have he : outP (dense v) = p := by
    ext i
    rw [dense_coeff]
    by_cases h : i < p.natDegree + 1
    · simp [v,List.getElem?_range h]
    · rw [List.getElem?_eq_none (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
      rfl
  have ht : top v ≠ 0 := by
    rw [← top_eq,he,hv,Nat.add_sub_cancel]
    exact leadingCoeff_ne_zero.mpr hp
  have hge : (minpoly ℚ z).natDegree ≤ p.natDegree := by
    have hin : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
    rw [← natDegree_map_eq_of_injective hin p]
    exact natDegree_le_of_dvd (minpoly.dvd ℚ z (by rw [aeval_map_algebraMap,hz]))
      ((Polynomial.map_ne_zero_iff hin).mpr hp)
  refine ⟨v,List.mem_filter.mpr ⟨?_,?_⟩,by omega⟩
  · refine List.mem_flatMap.mpr ⟨v.length,List.mem_range.mpr ?_,rows_mem _ _ ?_⟩
    · have := (natDegree_le_of_dvd hd hl).trans (deg_le c.1)
      omega
    · intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact factor_bound c.1 hl p hd j
  · simp [good,same,ht,zero_iff hc,readP,he,hz]


theorem shortest (l : List (List ℤ)) (hn : ∀ v ∈ l, top v ≠ 0) (v : List ℤ) (hv : v ∈ l) :
    l.foldr shorter [] ∈ l ∧ (l.foldr shorter []).length ≤ v.length := by
  induction l generalizing v with
  | nil => simp at hv
  | cons u l ih =>
    have ht : ∀ w ∈ l, top w ≠ 0 := fun w hw => hn w (List.mem_cons_of_mem _ hw)
    rw [List.foldr_cons,shorter]
    cases he : l.foldr shorter [] with
    | nil =>
      rcases List.mem_cons.mp hv with rfl|h
      · exact ⟨List.mem_cons_self,le_rfl⟩
      · have hh := (ih ht _ h).1
        rw [he] at hh
        exact (ht _ hh rfl).elim
    | cons w t =>
      have hw : w::t ∈ l := by
        by_cases hem : l = []
        · simp [hem] at he
        obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ hem
        simpa only [he] using (ih ht _ hb).1
      have hh : min u.length (w::t).length ≤ v.length := by
        rcases List.mem_cons.mp hv with rfl|h
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (by simpa only [he] using (ih ht _ h).2)
      simp only [List.isEmpty_cons,Bool.false_or,below,Bool.cond_decide]
      split
      · exact ⟨List.mem_cons_self,by omega⟩
      · exact ⟨List.mem_cons_of_mem _ hw,by omega⟩

theorem chosen {c : FieldCode} {z : ℂ} (hc : Isolates c z) :
    top (select c) ≠ 0 ∧ aeval z (outP (dense (select c))) = 0 ∧
    (outP (dense (select c))).natDegree ≤ (minpoly ℚ z).natDegree := by
  obtain ⟨v,hv,hdeg⟩ := candidate hc
  have h := shortest _ (fun w hw => by
    have h := (List.mem_filter.mp hw).2
    simp only [good,same,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at h
    exact h.1) v hv
  have hx : good c (select c) = true := (List.mem_filter.mp h.1).2
  simp [good,same,zero_iff hc,readP] at hx
  have hs : (select c).length ≤ v.length := h.2
  exact ⟨hx.1,hx.2,by rw [dense_degree _ hx.1]; omega⟩

theorem rational_coeff (v : List ℤ) (a : ℤ) (j : ℕ) :
    (Coeff.val (v.map fun x => (x*a,(a*a).natAbs))).coeff j =
      (v[j]?.getD 0 : ℤ) * (a : ℚ)⁻¹ := by
  induction v generalizing j with
  | nil => simp [Coeff.val,OAI.NumberTheory.Transcendence.Effective.decodeCoeff]
  | cons x v ih =>
    change (C (((x*a : ℤ) : ℚ) / ((a*a).natAbs : ℚ)) +
      X * Coeff.val (v.map fun y => (y*a,(a*a).natAbs))).coeff j = _
    cases j with
    | zero =>
      have ha : ((a*a).natAbs : ℚ) = (a : ℚ) * a := by
        have h : ((a*a).natAbs : ℤ) = a*a := (Int.natCast_natAbs _).trans (abs_of_nonneg (mul_self_nonneg a))
        rw [← Int.cast_mul,← Int.cast_natCast,h]
      simp only [coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,List.getElem?_cons_zero,
        Option.getD_some,Int.cast_mul,ha]
      by_cases h : a = 0
      · simp [h]
      · have h' := Int.cast_ne_zero (α := ℚ) |>.mpr h
        field_simp
    | succ j => simp [coeff_X_mul,ih]

theorem rationals_eq (v : List ℤ) (h : top v ≠ 0) :
    (rationals v).val = (outP (dense v)).map (algebraMap ℤ ℚ) *
      C ((outP (dense v)).map (algebraMap ℤ ℚ)).leadingCoeff⁻¹ := by
  have hl : (outP (dense v)).leadingCoeff = top v := by
    rw [leadingCoeff,dense_degree v h,top_eq]
  rw [leadingCoeff_map_of_injective (show Function.Injective (algebraMap ℤ ℚ) from
    Int.cast_injective),hl]
  ext j
  rw [rationals,rational_coeff,coeff_mul_C,coeff_map,dense_coeff]
  rfl

theorem minimal_spec {c : FieldCode} {z : ℂ} (hc : Isolates c z) :
    (minimal c).val = minpoly ℚ z ∧ (∀ t ∈ minimal c, 0 < t.2) ∧
      (minimal c).length = (minpoly ℚ z).natDegree + 1 := by
  obtain ⟨ht,hz,hle⟩ := chosen hc
  let v := select c
  let p := outP (dense v)
  let a := algebraMap ℤ ℚ
  have hp : p ≠ 0 := by
    intro he
    apply ht
    rw [← top_eq]
    exact (congrArg (fun q : ℤ[X] => q.coeff (v.length-1)) he).trans (coeff_zero _)
  have ha : Function.Injective a := Int.cast_injective
  have hp' : p.map a ≠ 0 := (Polynomial.map_ne_zero_iff ha).mpr hp
  have hdeg : ((minimal c).val).natDegree = p.natDegree := by
    rw [minimal,rationals_eq _ ht,natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp')),
      natDegree_map_eq_of_injective ha]
  have eq : (minimal c).val = minpoly ℚ z := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (acceptedField hc).1.isIntegral)
    · rw [minimal,rationals_eq _ ht]
      exact monic_mul_leadingCoeff_inv hp'
    · apply minpoly.dvd
      rw [minimal,rationals_eq _ ht,map_mul,aeval_map_algebraMap,hz,zero_mul]
    · exact hdeg.le.trans hle
  refine ⟨eq,?_,?_⟩
  · intro t h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact Int.natAbs_pos.mpr (mul_ne_zero ht ht)
  · have hv : v ≠ [] := by
      intro he
      exact ht (show top v = 0 by rw [he]; rfl)
    rw [← eq,hdeg,show p.natDegree = v.length-1 from dense_degree v ht,
      minimal,rationals,List.length_map]
    exact (Nat.sub_add_cancel (List.length_pos_iff.mpr hv)).symm

theorem minimal_comp : Computable minimal := by
  have : Prog ((· ^ ·) : ℕ → ℕ → ℕ) := fromComp₂ Row31List.primrec_nat_pow.to_comp
  have : Prog ceilingDeg := by unfold ceilingDeg; code_proof
  have : Prog entry := by unfold entry; code_proof
  have : Prog size := by unfold size; code_proof
  have : Prog bound := by unfold bound; code_proof
  have : Prog digits := by unfold digits; code_proof
  have : Prog rows := by unfold rows; code_proof
  have : Prog table := by unfold table; code_proof
  have : Prog top := by unfold top; code_proof
  have : Prog dense := by unfold dense; code_proof
  have : Prog zeroTest := fromComp₂ zero_comp
  have : Prog good := by unfold good; code_proof
  have : Prog shorter := by unfold shorter; code_proof
  have : Prog select := by unfold select; code_proof
  have : Prog rationals := by unfold rationals; code_proof
  apply toComp
  unfold minimal
  code_proof

open IntermediateField

theorem field_interface {c : FieldCode} {z : ℂ} (hc : Isolates c z) :
    (minimal c).Represents (AdjoinSimple.gen ℚ z) ∧
    (∀ t ∈ minimal c, 0 < t.2) ∧
    (minimal c).length = Module.finrank ℚ ℚ⟮z⟯ + 1 := by
  obtain ⟨hm,hd,hl⟩ := minimal_spec hc
  have hi := (acceptedField hc).1.isIntegral
  refine ⟨⟨hm.trans (minpoly.algHom_eq ℚ⟮z⟯.val ℚ⟮z⟯.val.injective (AdjoinSimple.gen ℚ z)),?_⟩,
    hd,by rw [hl,adjoin.finrank hi]⟩
  rw [← adjoin.powerBasis_gen hi]
  apply top_unique
  intro x _
  have hx : x ∈ Algebra.adjoin ℚ {(adjoin.powerBasis hi).gen} := by
    rw [PowerBasis.adjoin_gen_eq_top]
    trivial
  exact IntermediateField.algebra_adjoin_le_adjoin _ _ hx

def fieldPacket (d : Datum) := bif live d then minimal (obtainTicket d).2.1 else []

theorem fieldPacket_comp : Computable fieldPacket := by
  have : Prog live := fromComp live_comp
  have : Prog obtainTicket := fromComp uniform.1
  have : Prog minimal := fromComp minimal_comp
  apply toComp
  unfold fieldPacket
  code_proof

theorem from_lists (d : Datum) :
    (live d = false → fieldPacket d = []) ∧
    (live d = true → ∃ (z : ℂ) (γ : Fin (obtainTicket d).1.length → ℂ)
      (Q : Fin (obtainTicket d).1.length → ℂ[X]),
      Represents d (obtainTicket d) z γ Q ∧ (fieldPacket d).Represents (AdjoinSimple.gen ℚ z) ∧
      (∀ t ∈ fieldPacket d, 0 < t.2) ∧
      (fieldPacket d).length = Module.finrank ℚ ℚ⟮z⟯ + 1) := by
  refine ⟨fun h => by rw [fieldPacket,h]; rfl,fun h => ?_⟩
  obtain ⟨z,γ,Q,hr⟩ := extracted h
  rw [fieldPacket,h,Bool.cond_true]
  exact ⟨z,γ,Q,hr,field_interface hr.2.2.1⟩

/- Sparse field arithmetic.  The invariant is Reads, including a nonzero
denominator at the selected embedding. -/
def timesP (p q : IP) : IP :=
  p.flatMap fun a => q.map fun b => (a.1+b.1,a.2*b.2)
def negP (p : IP) : IP := p.map fun a => (a.1,-a.2)
def intF (a : ℤ) : Fr := ([(0,a)],[(0,1)])
def addF (p q : Fr) : Fr :=
  (timesP p.1 q.2 ++ timesP q.1 p.2,timesP p.2 q.2)
def negF (p : Fr) : Fr := (negP p.1,p.2)
def mulF (p q : Fr) : Fr := (timesP p.1 q.1,timesP p.2 q.2)
def invF (c : FieldCode) (p : Fr) : Fr :=
  bif zeroTest c p.1 then intF 0 else (p.2,p.1)
def equalF (c : FieldCode) (p q : Fr) := zeroTest c (addF p (negF q)).1
def alphaF : Fr := ([(1,1)],[(0,1)])
def decodeF (c : FieldCode) (l : Coeff) :=
  l.foldr (fun r y => addF (mulF (intF r.1) (invF c (intF (Int.ofNat r.2))))
    (mulF alphaF y)) (intF 0)

variable {z x y : ℂ} {p q : Fr} {c : FieldCode}

theorem timesP_val (u v : IP) (z : ℂ) :
    valP (timesP u v) z = valP u z * valP v z := by
  induction u with
  | nil => simp [timesP,valP]
  | cons a u ih =>
    rw [timesP,List.flatMap_cons,valP,List.map_append,List.sum_append]
    change _ + valP (timesP u v) z = _
    rw [ih,show valP (a::u) z = a.2 * z^a.1 + valP u z from rfl,add_mul]
    congr 1
    rw [List.map_map,valP,← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply,Int.cast_mul,pow_add]
    ring

theorem readInt (a : ℤ) : Reads z (intF a) (a : ℂ) := by
  simp [Reads,intF,valP]

theorem readAdd (hp : Reads z p x) (hq : Reads z q y) : Reads z (addF p q) (x+y) := by
  have he (u v : IP) : valP (u++v) z = valP u z + valP v z := by simp [valP]
  simp only [Reads,addF,he,timesP_val,hp.2,hq.2]
  exact ⟨mul_ne_zero hp.1 hq.1,by ring⟩

theorem readNeg (hp : Reads z p x) : Reads z (negF p) (-x) := by
  have he (l : IP) : valP (negP l) z = -valP l z := by
    induction l with
    | nil => simp [negP,valP]
    | cons a l ih =>
      change ((-a.2 : ℤ) : ℂ) * z^a.1 + valP (negP l) z =
        -((a.2 : ℂ) * z^a.1 + valP l z)
      rw [ih,Int.cast_neg,neg_mul,neg_add]
  exact ⟨hp.1,by rw [negF]; simp only [he,hp.2,neg_mul]⟩

theorem readMul (hp : Reads z p x) (hq : Reads z q y) : Reads z (mulF p q) (x*y) := by
  simp only [Reads,mulF,timesP_val,hp.2,hq.2]
  exact ⟨mul_ne_zero hp.1 hq.1,by ring⟩

theorem readZero (hc : Isolates c z) (hp : Reads z p x) :
    zeroTest c p.1 = true ↔ x = 0 := by
  rw [zero_iff hc,hp.2,mul_eq_zero,or_iff_left hp.1]

theorem readInv (hc : Isolates c z) (hp : Reads z p x) : Reads z (invF c p) x⁻¹ := by
  by_cases h : x = 0
  · rw [invF,(readZero hc hp).mpr h,Bool.cond_true,h,inv_zero]
    simpa only [Int.cast_zero] using (readInt (z := z) 0)
  · rw [invF,Bool.eq_false_iff.mpr (mt (readZero hc hp).mp h),Bool.cond_false]
    exact ⟨by simpa only [hp.2] using mul_ne_zero h hp.1,
      by simp only [hp.2,inv_mul_cancel_left₀ h]⟩

theorem equalF_spec (hc : Isolates c z) (hp : Reads z p x) (hq : Reads z q y) :
    equalF c p q = true ↔ x = y := by
  rw [equalF,readZero hc (readAdd hp (readNeg hq)),← sub_eq_add_neg,sub_eq_zero]

theorem decodeF_spec (hc : Isolates c z) (l : Coeff) :
    Reads z (decodeF c l) (l.eval z) := by
  induction l with
  | nil => simpa [decodeF,Coeff.eval] using (readInt (z := z) 0)
  | cons a l ih =>
    have ha : Reads z alphaF z := by simp [Reads,alphaF,valP]
    have hb := readMul (readInt a.1) (readInv hc (readInt (Int.ofNat a.2)))
    simpa only [decodeF,Coeff.eval,List.foldr_cons,div_eq_mul_inv,Int.ofNat_eq_natCast,
      Int.cast_natCast] using readAdd hb (readMul ha ih)

theorem arithmetic_prog :
    Prog intF ∧ Prog addF ∧ Prog negF ∧ Prog mulF ∧ Prog invF ∧ Prog equalF ∧ Prog decodeF := by
  have : Prog timesP := by unfold timesP; code_proof
  have : Prog negP := by unfold negP; code_proof
  have : Prog zeroTest := fromComp₂ zero_comp
  have hi : Prog intF := by unfold intF; code_proof
  have ha : Prog addF := by unfold addF; code_proof
  have hn : Prog negF := by unfold negF; code_proof
  have hm : Prog mulF := by unfold mulF; code_proof
  have hv : Prog invF := by unfold invF; code_proof
  have he : Prog equalF := by unfold equalF; code_proof
  have : Prog alphaF := by unfold alphaF; code_proof
  exact ⟨hi,ha,hn,hm,hv,he,by unfold decodeF; code_proof⟩

/- Convert any valid coordinate to a polynomial on the very same generator.
Search tests equality in the isolated field.  Malformed fields and poles
terminate on the first trial. -/
def positive (l : Coeff) : Coeff := l.map fun t => (t.1,max 1 t.2)
def unpack (n : ℕ) := positive ((Encodable.decode (α := Coeff) n).getD [])
def wanted (s : FieldCode × Fr) :=
  zeroTest s.1 [] && !(zeroTest s.1 s.2.2)
def trial (s : FieldCode × Fr) (n : ℕ) :=
  bif wanted s then equalF s.1 (decodeF s.1 (unpack n)) s.2 else true

theorem coefficient (l : Coeff) (i : ℕ) :
    l.val.coeff i = (l[i]?.getD (0,1)).val := by
  induction l generalizing i with
  | nil => simp [Coeff.val,OAI.NumberTheory.Transcendence.Effective.decodeCoeff,
      RatCode.val,OAI.NumberTheory.Transcendence.Effective.decodeRat]
  | cons a l ih =>
    change (C a.val + X * Coeff.val l).coeff i = _
    cases i <;> simp [coeff_X_mul,ih]

theorem evaluate {K : Type} [Field K] [CharZero K] (l : Coeff) (a : K) :
    aeval a l.val = l.eval a := by
  induction l with
  | nil => simp [Coeff.val,OAI.NumberTheory.Transcendence.Effective.decodeCoeff,Coeff.eval]
  | cons r l ih =>
    change aeval a (C ((r.1 : ℚ)/(r.2 : ℚ)) + X * Coeff.val l) =
      (r.1 : K)/(r.2 : K) + a * Coeff.eval l a
    rw [map_add,map_mul,aeval_C,map_div₀,map_intCast,map_natCast,aeval_X,ih]

theorem can_write (hc : Isolates c z) (hp : Reads z p x) :
    ∃ n, (unpack n).eval z = x := by
  have hx : x ∈ ℚ⟮z⟯.toSubalgebra := fractionIn hp
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic (acceptedField hc).1,
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨g,hg⟩ := hx
  let l : Coeff := (List.range (g.natDegree+1)).map fun i => ((g.coeff i).num,(g.coeff i).den)
  have hl : positive l = l := by
    simp only [positive,l,List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,max_eq_right (show 1 ≤ (g.coeff i).den from (g.coeff i).den_pos)]
  have he : l.val = g := by
    ext i
    rw [coefficient]
    by_cases h : i < g.natDegree+1
    · simp [l,List.getElem?_range h,RatCode.val,OAI.NumberTheory.Transcendence.Effective.decodeRat,
        Rat.num_div_den]
    · rw [List.getElem?_eq_none (by simp [l]; omega),coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [RatCode.val,OAI.NumberTheory.Transcendence.Effective.decodeRat]
  refine ⟨Encodable.encode l,?_⟩
  rw [unpack,Encodable.encodek,Option.getD_some,hl,← evaluate,he]
  exact hg

theorem wanted_spec (s : FieldCode × Fr) :
    wanted s = true ↔ ∃ z x, Isolates s.1 z ∧ Reads z s.2 x := by
  rw [wanted,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨ha,hb⟩
    simp only [zeroTest,← Hermite.decide_formula Hermite.Sym.kernels_proved,Hermite.truth,
      Phase.Encode.bind_spec,Phase.Encode.both_spec,fieldTest_spec] at ha
    obtain ⟨u,_,hi,_⟩ := ha
    let z := Phase.Encode.decode u (Phase.Encode.pair 2)
    have hz : Isolates s.1 z := hi
    have hn : valP s.2.2 z ≠ 0 := mt (zero_iff hz _).mpr (Bool.eq_false_iff.mp hb)
    exact ⟨z,_,hz,hn,(div_mul_cancel₀ _ hn).symm⟩
  · rintro ⟨z,x,hc,hp⟩
    exact ⟨(zero_iff hc _).mpr (by simp [valP]),Bool.eq_false_iff.mpr
      (mt (zero_iff hc _).mp hp.1)⟩

theorem trial_total (s : FieldCode × Fr) : ∃ n, trial s n = true := by
  cases h : wanted s with
  | false => exact ⟨0,by simp [trial,h]⟩
  | true =>
    obtain ⟨z,x,hc,hp⟩ := (wanted_spec s).mp h
    obtain ⟨n,hn⟩ := can_write hc hp
    exact ⟨n,by rw [trial,h,Bool.cond_true,equalF_spec hc (decodeF_spec hc _) hp,hn]⟩

def emit (c : FieldCode) (p : Fr) := unpack (Nat.find (trial_total (c,p)))

theorem emit_comp : Computable₂ emit := by
  have hu : Computable unpack := by
    have hv : Prog positive := by unfold positive; code_proof
    exact (toComp hv).comp (Computable.option_getD Computable.decode (Computable.const []))
  have ht : Computable₂ trial := by
    have : Prog zeroTest := fromComp₂ zero_comp
    have : Prog wanted := by unfold wanted; code_proof
    have : Prog unpack := fromComp hu
    obtain ⟨_,_,_,_,_,he,hd⟩ := arithmetic_prog
    apply toComp₂
    unfold trial
    code_proof
  have hr : Computable (fun s => Nat.find (trial_total s)) := by
    apply (Partrec.rfind ht.partrec₂).of_eq_tot
    intro s
    exact Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (Nat.find_spec (trial_total s)).symm,
      fun hm => Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (trial_total s) hm)).symm⟩
  exact (hu.comp hr).to₂

theorem emit_spec (hc : Isolates c z) (hp : Reads z p x) :
    (emit c p).eval z = x ∧ (∀ t ∈ emit c p, 0 < t.2) ∧
      ((emit c p).eval (AdjoinSimple.gen ℚ z) : ℚ⟮z⟯) = ⟨x,fractionIn hp⟩ := by
  have ht := Nat.find_spec (trial_total (c,p))
  rw [trial,(wanted_spec (c,p)).mpr ⟨z,x,hc,hp⟩,Bool.cond_true] at ht
  have hx : (emit c p).eval z = x := (equalF_spec hc (decodeF_spec hc (emit c p)) hp).mp ht
  refine ⟨hx,?_,?_⟩
  · intro t h
    unfold emit unpack positive at h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact le_max_left (1 : ℕ) a.2
  · apply ℚ⟮z⟯.val.injective
    change ℚ⟮z⟯.val ((emit c p).eval (AdjoinSimple.gen ℚ z)) = x
    rw [← evaluate,← aeval_algHom_apply ℚ⟮z⟯.val,evaluate]
    exact hx

def columns (c : FieldCode) (t : Table56) (i k : ℕ) : Coeff × List Coeff :=
  (emit c (row t i).1, (List.range k).map fun j => emit c (R31Expand56.entry t i j))
def pack (d : Datum) : Coeff × List (Coeff × List Coeff) :=
  let t := obtainTicket d
  bif live d then (minimal t.2.1,(List.range t.1.length).map fun i =>
    columns t.2.1 t.2.2 i d.1.1.length) else ([],[])

theorem pack_comp : Computable pack := by
  have : Prog live := fromComp live_comp
  have : Prog obtainTicket := fromComp uniform.1
  have : Prog minimal := fromComp minimal_comp
  have : Prog emit := fromComp₂ emit_comp
  have : Prog row := by unfold row; code_proof
  have : Prog R31Expand56.entry := by unfold R31Expand56.entry; code_proof
  have : Prog columns := by unfold columns; code_proof
  apply toComp
  unfold pack
  code_proof

theorem normalized (d : Datum) :
    (live d = false → pack d = ([],[])) ∧
    (live d = true → ∃ (z : ℂ) (γ : Fin (obtainTicket d).1.length → ℂ)
      (Q : Fin (obtainTicket d).1.length → ℂ[X]),
      Represents d (obtainTicket d) z γ Q ∧ (pack d).1.Represents (AdjoinSimple.gen ℚ z) ∧
      (∀ t ∈ (pack d).1, 0 < t.2) ∧ (pack d).1.length = Module.finrank ℚ ℚ⟮z⟯ + 1 ∧
      (pack d).2.length = (obtainTicket d).1.length ∧
      ∀ i : Fin (obtainTicket d).1.length, ∃ r : Coeff × List Coeff, (pack d).2[i.val]? = some r ∧ r.1.eval z = γ i ∧
        (∀ t ∈ r.1, 0 < t.2) ∧ r.2.length = d.1.1.length ∧
        ∀ j < d.1.1.length, ∃ v : Coeff, r.2[j]? = some v ∧ v.eval z = (Q i).coeff j ∧
          ∀ t ∈ v, 0 < t.2) := by
  refine ⟨fun h => by simp [pack,h],fun h => ?_⟩
  obtain ⟨z,γ,Q,hr⟩ := extracted h
  obtain ⟨ha,hb,hd⟩ := field_interface hr.2.2.1
  simp only [pack,h,Bool.cond_true,List.length_map,List.length_range]
  refine ⟨z,γ,Q,hr,ha,hb,hd,True.intro,?_⟩
  intro i
  rw [List.getElem?_map,List.getElem?_range i.isLt,Option.map_some]
  obtain ⟨h1,h2,_⟩ := emit_spec hr.2.2.1 (hr.2.2.2 i).1
  refine ⟨_,rfl,h1,h2,by simp [columns],?_⟩
  intro j hj
  obtain ⟨h3,h4,_⟩ := emit_spec hr.2.2.1 ((hr.2.2.2 i).2 j hj)
  simp only [columns,List.getElem?_map,List.getElem?_range hj,Option.map_some]
  exact ⟨_,rfl,h3,h4⟩

/- Recover a strict maximal face from finite comparisons.  Independent of
the width of the incoming support.  The single rate / mass envelope below
may cover all separating places at once. -/
open R31Expand56.Ready

abbrev Tests := List (ℕ × ℕ × ℕ)
def ltAt (t : Tests) (w i j : ℕ) := t.any (fun a => same a (w,i,j))
def wins (t : Tests) (l : List ℕ) (w b : ℕ) :=
  (!(l.any fun i => ltAt t w b i)) && (l.any fun i => ltAt t w i b)
def options (x : Node) (l : List ℕ) (t : Tests) :=
  x.1.flatMap fun w => (l.filter (wins t l w)).map fun b => (w,b)
def oneFace (l : List ℕ) (t : Tests) (k : ℕ) (s : ℕ × ℕ) : Fac :=
  (s.1,l.filter (fun i => !(ltAt t s.1 i s.2)),k,s.2)
def picked (x : Node) (l : List ℕ) (t : Tests) (k : ℕ) :=
  ((options x l t).take 1).map (oneFace l t k)
def allowance (f : List Fac) (L d B k : ℕ) :=
  bif f.isEmpty then L else max 1 (tailPrice d (B,k))
def prepare (x : Node) (e : List ℤ) (l : List ℕ) (t : Tests) (k L d B D N Δ C₀ : ℕ) : Plan :=
  let fs := picked x l t k
  (false,0,x,e,(D,N,Δ,C₀,allowance fs L d B k),fs)

theorem prepare_prog : Prog prepare := by
  have : Prog ltAt := by unfold ltAt; code_proof
  have : Prog wins := by unfold wins; code_proof
  have : Prog options := by unfold options; code_proof
  have : Prog oneFace := by unfold oneFace; code_proof
  have : Prog picked := by unfold picked; code_proof
  have : Prog tailPrice := fromComp₂ price_comp
  have : Prog allowance := by unfold allowance; code_proof
  have hp : Prog (fun (x : Node) (e : List ℤ) (l : List ℕ) (t : Tests) (k L d B D N Δ C₀ : ℕ) =>
    (false,(0 : ℕ),x,e,(D,N,Δ,C₀,allowance (picked x l t k) L d B k),picked x l t k)) := by
      code_proof
  exact hp

variable {K : Type} [Field K] {V : ℕ → AbsoluteValue K ℝ} {u : ℕ → Kˣ}
  {G : Subgroup Kˣ} {n : Node} {l : List ℕ} {t : Tests}
def Accurate (V : ℕ → AbsoluteValue K ℝ) (u : ℕ → Kˣ) (n : Node) (l : List ℕ) (t : Tests) :=
  ∀ w ∈ n.1, ∀ i ∈ l, ∀ j ∈ l, ltAt t w i j = true ↔ V w (u i : K) < V w (u j : K)

theorem options_iff (h : Accurate V u n l t) (w b : ℕ) :
    (w,b) ∈ options n l t ↔ w ∈ n.1 ∧ b ∈ l ∧
      (∀ i ∈ l, V w (u i : K) ≤ V w (u b : K)) ∧
      ∃ i ∈ l, V w (u i : K) < V w (u b : K) := by
  simp only [options,List.mem_flatMap,List.mem_map,Prod.mk.injEq,List.mem_filter,
    wins,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true]
  constructor
  · rintro ⟨w',hw,b',⟨hb,hn,⟨i,hi,hs⟩⟩,rfl,rfl⟩
    refine ⟨hw,hb,?_,i,hi,(h _ hw i hi _ hb).mp hs⟩
    intro j hj
    exact le_of_not_gt fun hg => Bool.eq_false_iff.mp hn
      (List.any_eq_true.mpr ⟨j,hj,(h _ hw _ hb j hj).mpr hg⟩)
  · rintro ⟨hw,hb,hm,i,hi,hs⟩
    refine ⟨w,hw,b,⟨hb,?_,i,hi,(h w hw i hi b hb).mpr hs⟩,rfl,rfl⟩
    apply Bool.eq_false_iff.mpr
    intro h'
    obtain ⟨j,hj,hlt⟩ := List.any_eq_true.mp h'
    exact (hm j hj).not_gt ((h w hw b hb j hj).mp hlt)

theorem none_single (h : Accurate V u n l t) (det : Detect V n.1.toFinset G)
    (hu : ∀ i ∈ l.toFinset, u i ∈ G) (inj : Set.InjOn u ↑l.toFinset)
    (k : ℕ) (hn : picked n l t k = []) (i : ℕ) (hi : i ∈ l.toFinset) :
    l.toFinset = {i} := by
  have empty : options n l t = [] := by
    cases ho : options n l t with
    | nil => rfl
    | cons a r => simp [picked,ho] at hn
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨hi,?_⟩
  intro j hj
  apply inj hj hi
  apply div_eq_one.mp
  apply det _ (G.div_mem (hu j hj) (hu i hi))
  intro w hw
  obtain ⟨b,hb,hm⟩ := l.toFinset.exists_max_image (fun a => V w (u a : K)) ⟨i,hi⟩
  have he (a : ℕ) (ha : a ∈ l.toFinset) : V w (u a : K) = V w (u b : K) := by
    apply (hm a ha).eq_of_not_lt
    intro hl
    have hc := (options_iff h w b).mpr ⟨List.mem_toFinset.mp hw,List.mem_toFinset.mp hb,
      fun s hs => hm _ (List.mem_toFinset.mpr hs),a,List.mem_toFinset.mp ha,hl⟩
    simp [empty] at hc
  rw [Units.val_div_eq_div_val,map_div₀,he j hj,he i hi,div_self ((V w).pos (u b).ne_zero).ne']

theorem picked_sound (h : Accurate V u n l t) (det : Detect V n.1.toFinset G)
    (hu : ∀ i ∈ l.toFinset, u i ∈ G) {k : ℕ} {f : Fac} (hf : f ∈ picked n l t k) :
    SoundFace V n G l.toFinset u f ∧ f.2.2.1 = k ∧
      ∀ i ∈ l.toFinset \ f.2.1.toFinset, V f.1 (u i : K) < V f.1 (u f.2.2.2 : K) := by
  obtain ⟨⟨w,b⟩,ho,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hw,hb,hm,j,hj,hs⟩ := (options_iff h w b).mp (List.mem_of_mem_take ho)
  let f := oneFace l t k (w,b)
  have mem (i : ℕ) : i ∈ f.2.1.toFinset ↔ i ∈ l ∧ V w (u i : K) = V w (u b : K) := by
    simp only [f,oneFace,List.mem_toFinset,List.mem_filter,Bool.not_eq_true']
    apply and_congr_right
    intro hi
    rw [Bool.eq_false_iff, ne_eq, h w hw i hi b hb]
    exact ⟨fun h' => (hm i hi).eq_of_not_lt h',fun he => he.not_lt⟩
  have sub : f.2.1.toFinset ⊂ l.toFinset := by
    refine ⟨fun i hi => List.mem_toFinset.mpr ((mem i).mp hi).1,?_⟩
    intro bad
    exact hs.ne ((mem j).mp (bad (List.mem_toFinset.mpr hj))).2
  refine ⟨⟨hw,(mem b).mpr ⟨hb,rfl⟩,sub,?_,?_⟩,rfl,?_⟩
  · rw [Ready.erase]
    intro a ha ht
    apply det _ ha.1
    intro v hv
    by_cases he : v = w
    · subst v; exact ha.2
    exact ht _ (Finset.mem_erase.mpr ⟨he,hv⟩)
  · intro i hi
    obtain ⟨hi',he⟩ := (mem i).mp hi
    refine ⟨G.div_mem (hu _ (List.mem_toFinset.mpr hi')) (hu _ (List.mem_toFinset.mpr hb)),?_⟩
    change V w ((u i / u b : Kˣ) : K) = 1
    rw [Units.val_div_eq_div_val,map_div₀,he,div_self ((V w).pos (u b).ne_zero).ne']
  · intro i hi
    obtain ⟨hi',hn⟩ := Finset.mem_sdiff.mp hi
    have hl := List.mem_toFinset.mp hi'
    exact (hm i hl).lt_of_ne fun he => hn ((mem i).mpr ⟨hl,he⟩)

theorem picked_cover (h : Accurate V u n l t) (det : Detect V n.1.toFinset G)
    (hu : ∀ i ∈ l.toFinset, u i ∈ G) (inj : Set.InjOn u ↑l.toFinset)
    (ne : l.toFinset.Nonempty) (P : ℕ → K[X]) (k L d B : ℕ)
    (root : ∀ i ∈ l.toFinset, ∀ m : ℕ, L ≤ m → (P i).eval (m : K) ≠ 0)
    (hd : ∀ i ∈ l.toFinset, (P i).natDegree ≤ d)
    (hmass : ∀ w ∈ n.1, ∑ i ∈ l.toFinset, mass (V w) (P i) ≤ (B : ℝ))
    (gap : ∀ w ∈ n.1, ∀ i ∈ l.toFinset, ∀ j ∈ l.toFinset, V w (u i : K) < V w (u j : K) →
      V w (u i : K) * sep k ^ 2 ≤ V w (u j : K))
    (m : ℕ) (hm : allowance (picked n l t k) L d B k ≤ m)
    (hz : expSum l.toFinset P (fun i => (u i : K)) m = 0) :
    ∃ f ∈ picked n l t k, FaceEvent V n u P f m := by
  cases he : picked n l t k with
  | nil =>
    obtain ⟨i,hi⟩ := ne
    rw [none_single h det hu inj k he i hi] at hz
    rw [he] at hm
    exact (singleCut P u i L (root _ hi) m hm hz).elim
  | cons f r =>
    have hf : f ∈ picked n l t k := by rw [he]; exact List.mem_cons_self
    obtain ⟨hs,hk,hlt⟩ := picked_sound h det hu hf
    rw [he] at hm
    change max 1 (tailPrice d (B,k)) ≤ m at hm
    have hb := hs.2.2.1.1 hs.2.1
    have hface := face (V f.1) hs.2.2.1.1 P (fun i => (u i : K)) (u f.2.2.2).ne_zero
      (max_le_iff.mp hm).1 hz (max_le_iff.mp hm).2 hd (hmass _ hs.1)
      (fun i hi => gap _ hs.1 _ (Finset.mem_sdiff.mp hi).1 _ hb (hlt _ hi))
    refine ⟨f,List.mem_cons_self,?_⟩
    simpa only [FaceEvent,small,Ready.restrict,hk] using hface.le

abbrev Inputs := Node × List ℤ × List ℕ × Tests × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)
def assemble (w : Inputs) : Plan :=
  let a := w.2.2.2.2.1
  let b := w.2.2.2.2.2
  prepare w.1 w.2.1 w.2.2.1 w.2.2.2.1 a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2

theorem assemble_comp : Computable assemble := by
  have : Prog prepare := prepare_prog
  apply toComp
  unfold assemble
  code_proof

theorem run_prepared : Computable (fun w => Ready.run (assemble w)) :=
  run_comp.comp assemble_comp

theorem priced [CharZero K] (h : Accurate V u n l t) (det : Detect V n.1.toFinset G)
    (hu : ∀ i ∈ l.toFinset, u i ∈ G) (inj : Set.InjOn u ↑l.toFinset)
    (ne : l.toFinset.Nonempty) (P : ℕ → K[X]) (k L d B : ℕ)
    (root : ∀ i ∈ l.toFinset, ∀ m : ℕ, L ≤ m → (P i).eval (m : K) ≠ 0)
    (hd : ∀ i ∈ l.toFinset, (P i).natDegree ≤ d)
    (hmass : ∀ w ∈ n.1, ∑ i ∈ l.toFinset, mass (V w) (P i) ≤ (B : ℝ))
    (gap : ∀ w ∈ n.1, ∀ i ∈ l.toFinset, ∀ j ∈ l.toFinset, V w (u i : K) < V w (u j : K) →
      V w (u i : K) * sep k ^ 2 ≤ V w (u j : K))
    (v : AbsoluteValue K ℝ) (e : List ℤ) (p : ℕ → K[X]) (a : ℕ → K)
    {i j : ℕ} (hi : i ∈ n.2.1) (hj : j ∈ n.2.1)
    (hz : weight e i = 0) (hn : weight e j ≠ 0) (hp : ∀ s ∈ n.2.1.toFinset, p s ≠ 0)
    (D N Δ C₀ : ℕ) (hD : 0 < D) {A : Type} [CommRing A]
    (H : A[X]) (hH : H ≠ 0) (hN : H.natDegree+2 ≤ N) :
    let fs := picked n l t k
    let job := Ready.run (assemble (n,e,l,t,(k,L,d,B),(D,N,Δ,C₀)))
    (∀ f ∈ fs, SoundFace V n G l.toFinset u f) ∧
    (∀ i ∈ job.2, ∃ y, i = Encodable.encode y ∧ Drop (rank y) (rank n)) ∧
    (diff n e).2.1.toFinset.Nonempty ∧
    (∀ s ∈ (diff n e).2.1.toFinset, weighted e p s ≠ 0) ∧
    ∀ m : ℕ, job.1 ≤ m → ∀ σ : A →+* K,
      σ (H.coeff H.natDegree) = expSum l.toFinset P (fun r => (u r : K)) m →
      ∀ c : K, c ≠ 0 → v c * (4:ℝ)^m ≤ 1 →
      (∀ r : ℕ, 1 ≤ r → r ≤ N → (H.map σ).eval (c*r) ≠ 0 →
        expSum n.2.1.toFinset p a m+c*r ≠ 0 →
        LocalBill D (slow n.2.2.1) N Δ C₀ m (Real.log (v
          (euler n.2.1.toFinset (weight e) p a m / (expSum n.2.1.toFinset p a m+c*r))))) →
      small v n p a m →
      ∃ z ∈ job.2, (z = Encodable.encode (diff n e) ∧ small v (diff n e) (weighted e p) a m) ∨
        ∃ f ∈ fs, z = Encodable.encode (Ready.restrict n f) ∧ FaceEvent V n u P f m := by
  let fs := picked n l t k
  let b : Bill := (D,N,Δ,C₀,allowance fs L d B k)
  have hs : ∀ f ∈ fs, SoundFace V n G l.toFinset u f := fun _ hf => (picked_sound h det hu hf).1
  obtain ⟨hn',_,hp',_⟩ := eulerStep n e p a hi hj hz hn hp
  refine ⟨hs,down n e hi hz fs (fun f hf => (hs _ hf).1) b,hn',hp',?_⟩
  intro m hm σ he c hc ht geo hf
  rcases post v n e p a hi hj hz hn hp b hD fs H hH hN m hm σ c hc ht geo hf with h1|h2
  · exact ⟨_,h1.1,.inl ⟨rfl,h1.2⟩⟩
  have hL : allowance fs L d B k ≤ m := (le_max_left _ _).trans hm
  obtain ⟨f,hf',he'⟩ := picked_cover h det hu inj ne P k L d B root hd hmass gap m hL
    (he.symm.trans h2)
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem hf'),.inr ⟨f,hf',rfl,he'⟩⟩

/- Formal coordinates after clearing. The key is (power of t, label of
the Z multi-index, power of X). Equality at the isolated root decides
coefficient cancellation, independently of m. -/
abbrev Key := ℕ × ℕ × ℕ
abbrev Terms := List (Key × Coeff)
def gather (c : FieldCode) (s : Terms) (j : Key) : Fr :=
  s.foldr (fun a y => bif same j a.1 then addF (decodeF c a.2) y else y) (intF 0)
def sumAt (s : Terms) (z : ℂ) (j : Key) :=
  (s.map fun a => if j = a.1 then a.2.eval z else 0).sum
def present (c : FieldCode) (s : Terms) (j : Key) :=
  !(zeroTest c (gather c s j).1)
def survivors (c : FieldCode) (s : Terms) :=
  (s.map Prod.fst).filter (present c s)
def highest (c : FieldCode) (s : Terms) :=
  (survivors c s).foldr (fun a d => max a.1 d) 0
def labels (c : FieldCode) (s : Terms) :=
  ((survivors c s).filter (fun a => same a.1 (highest c s))).map (fun a => a.2.1)
def writeAt (c : FieldCode) (s : Terms) (j : Key) := emit c (gather c s j)
def powerRow (s : Terms) (z : ℂ) (r b : ℕ) : ℂ[X] :=
  (s.map fun a => if r = a.1.1 ∧ b = a.1.2.1 then
    C (a.2.eval z) * X ^ a.1.2.2 else 0).sum

theorem gather_spec (hc : Isolates c z) (s : Terms) (j : Key) :
    Reads z (gather c s j) (sumAt s z j) := by
  induction s with
  | nil => simpa [gather,sumAt] using (readInt (z := z) 0)
  | cons a s ih =>
    by_cases h : j = a.1
    · simpa only [gather,sumAt,List.map_cons,List.sum_cons,List.foldr_cons,same,
        ite_eq_left h,decide_eq_true h,Bool.cond_true] using readAdd (decodeF_spec hc a.2) ih
    · simpa only [gather,sumAt,List.map_cons,List.sum_cons,List.foldr_cons,same,
        ite_eq_right h,decide_eq_false h,Bool.cond_false,zero_add] using ih

theorem writeAt_spec (hc : Isolates c z) (s : Terms) (j : Key) :
    (writeAt c s j).eval z = sumAt s z j ∧ (∀ a ∈ writeAt c s j, 0 < a.2) :=
  ⟨(emit_spec hc (gather_spec hc s j)).1,(emit_spec hc (gather_spec hc s j)).2.1⟩

theorem survival (hc : Isolates c z) (s : Terms) (j : Key) :
    j ∈ survivors c s ↔ sumAt s z j ≠ 0 := by
  have hz := readZero hc (gather_spec hc s j)
  rw [survivors,List.mem_filter,present,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,hz]
  refine and_iff_right_of_imp ?_
  intro hn
  by_contra hem
  apply hn
  unfold sumAt
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  exact ite_eq_right (fun e => hem (List.mem_map.mpr ⟨a,ha,e.symm⟩))

theorem row_coeff (s : Terms) (z : ℂ) (r b i : ℕ) :
    (powerRow s z r b).coeff i = sumAt s z (r,b,i) := by
  induction s with
  | nil => simp [powerRow,sumAt]
  | cons a s ih =>
    obtain ⟨⟨q,j,k⟩,v⟩ := a
    simp only [powerRow,sumAt,List.map_cons,List.sum_cons,coeff_add,Prod.mk.injEq] at *
    rw [ih]
    by_cases h : r = q ∧ b = j
    · simp [h.1,h.2]
    · simp [h]
      exact fun hr hb _ => (h ⟨hr,hb⟩).elim

theorem support_exact (hc : Isolates c z) (s : Terms) (b : ℕ) :
    b ∈ (labels c s).toFinset ↔ powerRow s z (highest c s) b ≠ 0 := by
  rw [labels,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨r,b',j⟩,h,rfl⟩ he
    obtain ⟨h1,h2⟩ := List.mem_filter.mp h
    have eq : r = highest c s := of_decide_eq_true h2
    apply (survival hc _ _).mp h1
    rw [eq,← row_coeff,he,coeff_zero]
  · intro h
    by_contra hn
    apply h
    ext i
    rw [coeff_zero,row_coeff]
    by_contra hh
    exact hn ⟨(highest c s,b,i),List.mem_filter.mpr ⟨(survival hc _ _).mpr hh,
      decide_eq_true rfl⟩,rfl⟩

theorem max_rows (s : List Key) (a : Key) (ha : a ∈ s) :
    let d := s.foldr (fun u b => max u.1 b) 0
    a.1 ≤ d ∧ ∃ j ∈ s, j.1 = d := by
  induction s with
  | nil => simp at ha
  | cons x s ih =>
    let d := s.foldr (fun u b => max u.1 b) 0
    change a.1 ≤ max x.1 d ∧ ∃ j ∈ x::s, j.1 = max x.1 d
    constructor
    · rcases List.mem_cons.mp ha with he|he
      · exact he.symm ▸ le_max_left _ _
      · exact (ih he).1.trans (le_max_right _ _)
    · by_cases h : d ≤ x.1
      · exact ⟨x,List.mem_cons_self,(max_eq_left h).symm⟩
      have hn : s ≠ [] := by intro he; simp [d,he] at h
      obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ hn
      have aux (w : List Key) (hw : w ≠ []) : ∃ j ∈ w, j.1 = w.foldr (fun u b => max u.1 b) 0 := by
        induction w with
        | nil => contradiction
        | cons y w ih =>
          by_cases h' : w.foldr (fun u b => max u.1 b) 0 ≤ y.1
          · exact ⟨y,List.mem_cons_self,(max_eq_left h').symm⟩
          obtain ⟨j,hj,he⟩ := ih (by intro he; simp [he] at h')
          exact ⟨j,List.mem_cons_of_mem _ hj,he.trans (max_eq_right (le_of_not_ge h')).symm⟩
      obtain ⟨j,hj,he⟩ := aux s (List.ne_nil_of_mem hb)
      exact ⟨j,List.mem_cons_of_mem _ hj,he.trans (max_eq_right (le_of_not_ge h)).symm⟩

theorem formal (hc : Isolates c z) (s : Terms) (h : ∃ j, sumAt s z j ≠ 0) :
    (labels c s).toFinset.Nonempty ∧
    (∀ b ∈ (labels c s).toFinset, powerRow s z (highest c s) b ≠ 0) ∧
    (∀ r, highest c s < r → ∀ b, powerRow s z r b = 0) ∧
    ∀ (a : ℕ → ℂ) (m : ℕ), expSum (labels c s).toFinset (powerRow s z (highest c s)) a m =
      (s.map fun u => if highest c s = u.1.1 then
        u.2.eval z * (m : ℂ)^u.1.2.2 * a u.1.2.1 ^ m else 0).sum := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨⟨r,b,i⟩,hb,he⟩ := (max_rows _ _ ((survival hc s j).mpr hj)).2
  refine ⟨⟨b,?_⟩,fun b => (support_exact hc s b).mp,?_,?_⟩
  · exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨(r,b,i),List.mem_filter.mpr ⟨hb,decide_eq_true he⟩,rfl⟩)
  · intro q hq w
    ext v
    rw [row_coeff,coeff_zero]
    by_contra hh
    exact hq.not_ge (max_rows _ _ ((survival hc _ _).mpr hh)).1
  · intro a m
    let l' := s.map fun u => (u.1.2.1,if highest c s = u.1.1 then
      C (u.2.eval z) * X ^ u.1.2.2 else 0)
    have eq (b : ℕ) : R31Expand56.Cut.group l' b = powerRow s z (highest c s) b := by
      simp only [R31Expand56.Cut.group,l',List.map_map,powerRow]
      apply congrArg List.sum
      apply List.map_congr_left
      intro v _
      by_cases h1 : highest c s = v.1.1 <;> by_cases h2 : b = v.1.2.1 <;>
        simp [Function.comp_apply,h1,h2]
    have hs : (labels c s).toFinset = R31Expand56.Cut.active l' := by
      ext w
      rw [R31Expand56.Cut.active,Finset.mem_filter,eq]
      constructor
      · intro hw
        refine ⟨?_,(support_exact hc s w).mp hw⟩
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_filter.mp hu).1).1
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_map_of_mem hv,rfl⟩)
      · exact fun h' => (support_exact hc s w).mpr h'.2
    rw [hs,← funext eq,R31Expand56.Cut.collect]
    simp only [l',List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    by_cases h1 : highest c s = v.1.1 <;> simp [Function.comp_apply,h1]

theorem collect_prog :
    Prog gather ∧ Prog survivors ∧ Prog highest ∧ Prog labels ∧ Prog writeAt := by
  obtain ⟨hi,ha,_,_,_,_,hd⟩ := arithmetic_prog
  have : Prog zeroTest := fromComp₂ zero_comp
  have : Prog emit := fromComp₂ emit_comp
  have hg : Prog gather := by unfold gather; code_proof
  have : Prog present := by unfold present; code_proof
  have hs : Prog survivors := by unfold survivors; code_proof
  have hh : Prog highest := by unfold highest; code_proof
  have hl : Prog labels := by unfold labels; code_proof
  exact ⟨hg,hs,hh,hl,by unfold writeAt; code_proof⟩

/- Clear the inverse coordinate in the actual Poly word syntax. -/
def copies (w : List ℕ) (i : ℕ) := (w.filter (fun j => same j i)).length
def safeWord (n : ℕ) (w : List ℕ) := !(w.any fun i => below n i)
def raised (n M : ℕ) (w : List ℕ) (i : ℕ) := copies w i + (M - copies w n)
def rawKey (r M : ℕ) (w : List ℕ) : Key :=
  let a := raised (r+2) M w
  (a (r+1),Encodable.encode ((List.range r).map fun i => a (i+1)),a 0)
def cleared (r : ℕ) (p : Poly) : Terms :=
  p.map fun a => (rawKey r (R31Expand56.Cut.slots p) a.1,
    bif safeWord (r+2) a.1 then a.2 else [])
def mon (r : ℕ) (v : ℕ → ℂ) (j : Key) :=
  let e := (Encodable.decode (α := List ℕ) j.2.1).getD []
  v 0 ^ j.2.2 * (∏ i ∈ Finset.range r, v (i+1) ^ (e[i]?.getD 0)) * v (r+1) ^ j.1
def point (n : ℕ) (v : ℕ → ℂ) :=
  ((List.range n).map v) ++ [(∏ i ∈ Finset.range n, v i)⁻¹]

theorem copies_eq (w : List ℕ) (i : ℕ) : copies w i = w.count i := by
  have h : (fun j : ℕ => same j i) = (fun j => j == i) := by
    funext j; exact Bool.eq_iff_iff.mpr (by simp [same])
  rw [copies,List.count_eq_length_filter,h]

theorem safe_iff (n : ℕ) (w : List ℕ) : safeWord n w = true ↔ ∀ i ∈ w, i ≤ n := by
  simp [safeWord,below]

theorem powers (w : List ℕ) (n : ℕ) (v : ℕ → ℂ) (h : ∀ i ∈ w, i < n) :
    (w.map v).prod = ∏ i ∈ Finset.range n, v i ^ w.count i := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    have he (i : ℕ) : v i ^ (a::w).count i = v i ^ w.count i * (if a = i then v i else 1) := by
      by_cases ha : a = i <;> simp [ha,pow_succ]
    simp only [he,Finset.prod_mul_distrib,Finset.prod_ite_eq,
      Finset.mem_range,ite_eq_left (h a List.mem_cons_self)]
    exact mul_comm _ _

theorem rawKey_val (r M : ℕ) (w : List ℕ) (v : ℕ → ℂ) :
    mon r v (rawKey r M w) = ∏ i ∈ Finset.range (r+2), v i ^ raised (r+2) M w i := by
  simp only [mon,rawKey,Encodable.encodek,Option.getD_some]
  rw [Finset.prod_range_succ,Finset.prod_range_succ',mul_comm _ (v 0 ^ _)]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  rw [List.getElem?_map,List.getElem?_range (Finset.mem_range.mp hi)]
  rfl

theorem clear_word (n M : ℕ) (w : List ℕ) (v : ℕ → ℂ) (hM : w.length ≤ M)
    (hv : (∏ i ∈ Finset.range n, v i) ≠ 0) (hs : safeWord n w = true) :
    (w.map fun i => (point n v)[i]?.getD 0).prod * (∏ i ∈ Finset.range n, v i)^M =
      ∏ i ∈ Finset.range n, v i ^ raised n M w i := by
  let y := fun i : ℕ => (point n v)[i]?.getD (0 : ℂ)
  have he (i : ℕ) (hi : i ∈ Finset.range n) : y i = v i := by
    have h := Finset.mem_range.mp hi
    simp [y,point,List.getElem?_append,h]
  have hy : y n = (∏ i ∈ Finset.range n, v i)⁻¹ := by
    simp [y,point,List.getElem?_append]
  have hv' : w.count n ≤ M := List.count_le_length.trans hM
  rw [powers w (n+1) y (fun i hi => Nat.lt_succ_of_le ((safe_iff _ _).mp hs _ hi)),
    Finset.prod_range_succ,hy,Finset.prod_congr (s₂ := Finset.range n)
      (g := fun i => v i ^ w.count i) rfl (fun i h => by rw [he i h])]
  simp only [raised,copies_eq,pow_add,Finset.prod_mul_distrib,Finset.prod_pow]
  rw [mul_assoc,inv_pow,mul_comm ((_ ^ _)⁻¹),← pow_sub₀ _ hv hv']

theorem clear_eval (r : ℕ) (p : Poly) (z : ℂ) (v : ℕ → ℂ)
    (hv : (∏ i ∈ Finset.range (r+2), v i) ≠ 0) :
    ((cleared r p).map fun u => u.2.eval z * mon r v u.1).sum =
      p.eval z (point (r+2) v) * (∏ i ∈ Finset.range (r+2), v i)^R31Expand56.Cut.slots p := by
  rw [cleared,List.map_map,Poly.eval,← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  by_cases h : safeWord (r+2) a.1 = true
  · simp only [Function.comp_apply,h,Bool.cond_true,rawKey_val,mul_assoc,
      clear_word _ _ _ v (R31Expand56.Cut.enough p a ha) hv h]
  · rw [safe_iff] at h
    push Not at h
    obtain ⟨i,hi,hg⟩ := h
    have hi' : (point (r+2) v)[i]? = none := List.getElem?_eq_none (by simp [point]; omega)
    have hz : (a.1.map fun j => (point (r+2) v)[j]?.getD 0).prod = 0 := by
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨i,hi,by simp [hi']⟩
    have hn : safeWord (r+2) a.1 = false :=
      Bool.eq_false_iff.mpr fun he => hg.not_ge ((safe_iff _ _).mp he _ hi)
    simp [Function.comp_apply,hn,hz,Coeff.eval]

theorem key_sum (s : Terms) (z : ℂ) (g : Key → ℂ) (I : Finset Key)
    (h : ∀ a ∈ s, a.1 ∈ I) :
    (∑ j ∈ I, sumAt s z j * g j) = (s.map fun u => u.2.eval z * g u.1).sum := by
  induction s with
  | nil => simp [sumAt]
  | cons a s ih =>
    have ha := h a List.mem_cons_self
    rw [List.map_cons,List.sum_cons,← ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    have he (j : Key) : sumAt (a::s) z j =
        (if j = a.1 then a.2.eval z else 0) + sumAt s z j := rfl
    simp only [he,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem a.1 ha]
    · simp
    · intro i _ hi; simp [hi]

theorem proper_support (hc : Isolates c z) (r : ℕ) (p : Poly) (v : ℕ → ℂ)
    (hv : (∏ i ∈ Finset.range (r+2), v i) ≠ 0)
    (hp : p.eval z (point (r+2) v) ≠ 0) :
    (labels c (cleared r p)).toFinset.Nonempty ∧
    ∀ b ∈ (labels c (cleared r p)).toFinset,
      powerRow (cleared r p) z (highest c (cleared r p)) b ≠ 0 := by
  let s := cleared r p
  have hn : ∃ j, sumAt s z j ≠ 0 := by
    by_contra! hall
    have he := clear_eval r p z v hv
    rw [← key_sum s z (mon r v) (s.map Prod.fst).toFinset
      (fun _ h => List.mem_toFinset.mpr (List.mem_map_of_mem h))] at he
    simp only [hall,zero_mul,Finset.sum_const_zero] at he
    exact mul_ne_zero hp (pow_ne_zero _ hv) he.symm
  exact ⟨(formal hc s hn).1,(formal hc s hn).2.1⟩

def project (c : FieldCode) (r : ℕ) (p : Poly) :=
  let s := cleared r p
  (highest c s + 2,labels c s,(survivors c s).map fun j => (j,writeAt c s j))

theorem project_prog : Prog project := by
  have : Prog copies := by unfold copies; code_proof
  have : Prog safeWord := by unfold safeWord; code_proof
  have : Prog raised := by unfold raised; code_proof
  have : Prog (@Encodable.encode (List ℕ) _) := fromComp Computable.encode
  have : Prog rawKey := by unfold rawKey; code_proof
  have : Prog R31Expand56.Cut.slots := by
    have hh : Prog (fun p : Poly => p.foldr (fun a (n : ℕ) => a.1.length + n) (0 : ℕ)) := by code_proof
    apply hh.change
    funext p
    induction p <;> simp [R31Expand56.Cut.slots] at *
    assumption
  have : Prog cleared := by unfold cleared; code_proof
  obtain ⟨_,hs,hh,hl,hw⟩ := collect_prog
  have hp : Prog (fun (c : FieldCode) (r : ℕ) (p : Poly) =>
    (highest c (cleared r p) + 2,labels c (cleared r p),
      (survivors c (cleared r p)).map fun j => (j,writeAt c (cleared r p) j))) := by code_proof
  exact hp

/- Disjoint code tags.  The extra field calculation is performed within
one call.  No child is created solely to install a seed presentation. -/
abbrev Tag := Bool × ℕ
abbrev Packed := Coeff × List (Coeff × List Coeff)
abbrev Job := Bool × ℕ × Inputs
def seedTag (i : ℕ) := Encodable.encode (true,i)
def childTag (i : ℕ) := Encodable.encode (false,i)
def untag (i : ℕ) := (Encodable.decode (α := Tag) i).getD default
def first (d : Datum) := (R31Expand56.roots d).map seedTag
def payload (s : Tag) : Tag × Packed :=
  (s,bif s.1 then pack (readSeed s.2).1 else ([],[]))
def planOf (j : Job) : Plan := bif j.1 then (true,j.2.1,default) else assemble j.2.2
def finish (j : Job) : Work :=
  let w := Ready.run (planOf j)
  (w.1,w.2.map childTag)
def one (fill : Tag × Packed →. Job) : ℕ →. Work :=
  fun i => Part.map finish (fill (payload (untag i)))

theorem tags (i j : ℕ) : untag (seedTag i) = (true,i) ∧ untag (childTag j) = (false,j) ∧
    seedTag i ≠ childTag j := by
  simp [untag,seedTag,childTag]

theorem first_comp : Computable first := by
  have : Prog R31Expand56.roots := fromComp uniform.2.1
  have : Prog (@Encodable.encode Tag _) := fromComp Computable.encode
  have : Prog seedTag := by unfold seedTag; code_proof
  apply toComp
  unfold first
  code_proof

theorem one_partrec {fill : Tag × Packed →. Job} (hf : Partrec fill) : Partrec (one fill) := by
  have hu : Computable untag :=
    Computable.option_getD Computable.decode (Computable.const default)
  have hs : Computable readSeed :=
    Computable.option_getD Computable.decode (Computable.const default)
  have hp : Computable payload := by
    have : Prog readSeed := fromComp hs
    have : Prog pack := fromComp pack_comp
    apply toComp
    unfold payload
    code_proof
  have ho : Computable finish := by
    have : Prog (@Encodable.encode Tag _) := fromComp Computable.encode
    have : Prog childTag := by unfold childTag; code_proof
    have : Prog assemble := fromComp assemble_comp
    have : Prog Ready.run := fromComp run_comp
    have : Prog planOf := by unfold planOf; code_proof
    apply toComp
    unfold finish
    code_proof
  exact (hf.comp (hp.comp hu)).map (ho.comp Computable.snd).to₂

def admitsTag (goodChild : ℕ → Prop) (s : Tag) :=
  if s.1 then R31Expand56.valid s.2 else goodChild s.2
def event (nextHit : ℕ → ℕ → Prop) (s : Tag) (m : ℕ) :=
  if s.1 then R31Expand56.hit s.2 m else nextHit s.2 m

theorem splice {fill : Tag × Packed →. Job} (hf : Partrec fill)
    (goodChild : ℕ → Prop) (nextHit : ℕ → ℕ → Prop) (height : Tag → ℕ × ℕ)
    (ok : ∀ s, admitsTag goodChild s → ∃ j ∈ fill (payload s),
      let w := Ready.run (planOf j)
      (∀ y ∈ w.2, goodChild y ∧ Drop (height (false,y)) (height s)) ∧
      ∀ m, w.1 ≤ m → event nextHit s m → ∃ y ∈ w.2, nextHit y m) :
    ∃ B : Datum → ℕ, Computable B ∧
      (∀ d, B d ∈ PFun.fix (walkStep (one fill)) (beginWork first d)) ∧
      ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false := by
  apply cutoff (one_partrec hf) first_comp (fun i => admitsTag goodChild (untag i))
    (fun i => event nextHit (untag i)) (fun i => height (untag i))
  · intro d hd i hi
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
    rw [(tags r 0).1]
    exact roots_valid d hd r hr
  · intro d hd m hm ht
    obtain ⟨r,hr,h⟩ := R31Expand56.coverage d hd m hm ht
    refine ⟨seedTag r,List.mem_map_of_mem hr,?_⟩
    rw [(tags r 0).1]
    exact h
  · intro i hi
    obtain ⟨j,hj,guard,cover⟩ := ok _ hi
    refine ⟨finish j,Part.mem_map finish hj,?_,?_⟩
    · intro z hz
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
      rw [(tags 0 r).2.1]
      exact guard r hr
    · intro m hm he
      obtain ⟨r,hr,hh⟩ := cover m hm he
      refine ⟨childTag r,List.mem_map_of_mem hr,?_⟩
      rw [(tags 0 r).2.1]
      exact hh

end R31Producer57
