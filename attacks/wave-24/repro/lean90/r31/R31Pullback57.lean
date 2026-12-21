import R31Finite57

set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 3000
noncomputable section
namespace R31Pullback57
open Polynomial R31Effective R31Expand56 R31Producer57 R31Relations57 R31Places57
open R31Finite57 Row31 Row31.Machine OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {σ : K →+* ℂ} {α : K} {z : ℂ} {c : FieldCode}
  {l : List Fr} {r D : ℕ} {g : Fin r → Kˣ}

def fieldRow (s : Terms) (a : K) (n b : ℕ) : K[X] :=
  (s.map fun t => if n = t.1.1 ∧ b = t.1.2.1 then
    C (t.2.eval a) * X ^ t.1.2.2 else 0).sum

theorem map_scalar (hs : σ α = z) (a : Coeff) : σ (a.eval α) = a.eval z := by
  induction a with
  | nil => exact map_zero σ
  | cons x a ih =>
    simp only [Coeff.eval,List.foldr_cons,map_add,map_div₀,map_intCast,map_natCast,
      map_mul,hs] at *
    rw [ih]

theorem map_row (hs : σ α = z) (s : Terms) (n b : ℕ) :
    (fieldRow s α n b).map σ = powerRow s z n b := by
  induction s with
  | nil => simp [fieldRow,powerRow]
  | cons a s ih =>
    simp only [fieldRow,powerRow,List.map_cons,List.sum_cons,Polynomial.map_add] at *
    rw [ih]
    split <;> simp [map_scalar hs]

theorem row_test (hc : Isolates c z) (hs : σ α = z) (s : Terms) (n b i : ℕ) :
    (n,b,i) ∈ survivors c s ↔ (fieldRow s α n b).coeff i ≠ 0 := by
  rw [survival hc,← row_coeff,← map_row hs,coeff_map,map_ne_zero_iff _ σ.injective]

theorem in_top (hc : Isolates c z) (hs : σ α = z) (s : Terms) (b : ℕ) :
    b ∈ (labels c s).toFinset ↔ fieldRow s α (highest c s) b ≠ 0 := by
  rw [support_exact hc,← map_row hs]
  exact not_congr (Polynomial.map_eq_zero_iff σ.injective)

def width (s : Terms) := s.foldr (fun t n => max t.1.2.2 n) 0 + 1
def coefficients (c : FieldCode) (s : Terms) (b : ℕ) :=
  (List.range (width s)).map fun i => gather c s (highest c s,b,i)

theorem within (s : Terms) (t : Key × Coeff) (h : t ∈ s) : t.1.2.2 < width s := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    rw [width,List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|ht
    · exact Nat.lt_succ_of_le (le_max_left _ _)
    exact Nat.lt_succ_of_le ((Nat.le_of_lt_succ (ih ht)).trans (le_max_right _ _))

theorem describes (hc : Isolates c z) (hs : σ α = z) (s : Terms)
    (b : ℕ) (hb : b ∈ (labels c s).toFinset) :
    Describes σ z (coefficients c s b) (fieldRow s α (highest c s) b) := by
  have hn := (in_top hc hs s b).mp hb
  constructor
  · simp only [coefficients,List.length_map,List.length_range]
    have hm := (row_test hc hs s (highest c s) b (fieldRow s α (highest c s) b).natDegree).mpr (leadingCoeff_ne_zero.mpr hn)
    obtain ⟨t,ht,he⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
    exact (congrArg (fun k : Key => k.2.2) he).symm.trans_lt (within s t ht)
  · intro i
    have hi : i.val < width s := by simpa [coefficients] using i.isLt
    rw [← coeff_map, map_row hs,row_coeff]
    have aux (j : ℕ) (hj : j < width s) :
        (coefficients c s b)[j]? = some (gather c s (highest c s,b,j)) := by
      rw [coefficients,List.getElem?_map,List.getElem?_range hj]; rfl
    have he := aux _ hi
    rw [List.getElem?_eq_getElem i.isLt] at he
    rw [List.get_eq_getElem,Option.some.inj he]
    exact gather_spec hc s _

def powersOf (b : ℕ) := (Encodable.decode (α := List ℕ) b).getD []
def intsOf (b : ℕ) := (powersOf b).map Int.ofNat
def exps (r b : ℕ) (i : Fin r) := (intsOf b)[i.val]?.getD 0
def groupRow (g : Fin r → Kˣ) (b : ℕ) := word g (exps r b)
def baseCode (c : FieldCode) (l : List Fr) (b : ℕ) := wordCode c l (intsOf b)
def dataRows (c : FieldCode) (l : List Fr) (s : Terms) : R31Gaps57.Table :=
  (labels c s).map fun b => (b,baseCode c l b,coefficients c s b)
def entries (c : FieldCode) (l : List Fr) (s : Terms) : List Entry :=
  (labels c s).map fun b => (b,baseCode c l b,intsOf b)

theorem rows_prog : Prog dataRows ∧ Prog entries := by
  obtain ⟨hg,_,hh,hl,_⟩ := collect_prog
  have : Prog width := by unfold width; code_proof
  have : Prog coefficients := by unfold coefficients; code_proof
  have : Prog powersOf := fromComp (Computable.option_getD Computable.decode (Computable.const []))
  have : Prog intsOf := by unfold intsOf; code_proof
  have : Prog wordCode := decision_prog.1
  have : Prog baseCode := by unfold baseCode; code_proof
  exact ⟨by unfold dataRows; code_proof,by unfold entries; code_proof⟩

theorem aligned (hc : Isolates c z) (hs : σ α = z) (hg : Based z l σ g) (s : Terms) :
    R31Gaps57.Aligned σ z (dataRows c l s) (groupRow g) (fieldRow s α (highest c s)) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  have hh := List.mem_toFinset.mpr ha
  exact ⟨eval_row σ g hc hg _,describes hc hs s a hh,(in_top hc hs s a).mp hh⟩

theorem label_code {p : Poly} {b : ℕ} (hb : b ∈ labels c (cleared r p)) :
    Encodable.encode (powersOf b) = b ∧ (powersOf b).length = r := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_filter.mp ha).1).1
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  simp [powersOf,rawKey]

theorem exps_invert {p : Poly} {b : ℕ} (hb : b ∈ labels c (cleared r p)) :
    intsOf b = List.ofFn (exps r b) := by
  have h : (intsOf b).length = r := by simp [intsOf,(label_code hb).2]
  apply List.ext_getElem (by simp [h])
  intro i hi hj
  simp [exps,hi]

theorem correct (hc : Isolates c z) (hg : Based z l σ g) (p : Poly) :
    CorrectRows σ z g (groupRow g) (entries c l (cleared r p)) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact ⟨eval_row σ g hc hg _,exps r a,exps_invert ha,rfl⟩

theorem distinct (hf : FreeWords g) (c : FieldCode) (p : Poly) :
    Set.InjOn (groupRow g) ↑(labels c (cleared r p)).toFinset := by
  intro a ha b hb he
  have hz : word g (fun i => exps r a i - exps r b i) = 1 := by
    have h := div_eq_one.mpr he
    simpa only [groupRow,word,zpow_sub,Finset.prod_mul_distrib,Finset.prod_inv_distrib,
      div_eq_mul_inv] using h
  have hx : exps r a = exps r b := by
    funext i
    exact sub_eq_zero.mp (congrFun (hf _ hz) i)
  have ha' := List.mem_toFinset.mp ha
  have hb' := List.mem_toFinset.mp hb
  have hi : intsOf a = intsOf b := by rw [exps_invert ha',exps_invert hb',hx]
  have hn : powersOf a = powersOf b := by
    have := congrArg (List.map Int.toNat) hi
    simpa [intsOf,Function.comp_def] using this
  exact (label_code ha').1.symm.trans ((congrArg Encodable.encode hn).trans (label_code hb').1)

/- Use a linear form in independent monomial labels. The homomorphism
at m substitutes the actual m-th powers, with no injectivity assumption. -/
abbrev Linear (K : Type) [Field K] := MvPolynomial ℕ K[X]
def atom (b : ℕ) (p : K[X]) : Linear K := MvPolynomial.C p * MvPolynomial.X b

def clearedH (s : Terms) (α : K) : (Linear K)[X] :=
  (s.map fun a => C (atom a.1.2.1 (C (a.2.eval α) * X ^ a.1.2.2)) * X ^ a.1.1).sum

theorem linear_coeff (s : Terms) (α : K) (n : ℕ) (I : Finset ℕ)
    (hi : ∀ a ∈ s, a.1.2.1 ∈ I) :
    (clearedH s α).coeff n = ∑ b ∈ I, atom b (fieldRow s α n b) := by
  induction s with
  | nil => simp [clearedH,fieldRow,atom]
  | cons a s ih =>
    have he (b : ℕ) : fieldRow (a::s) α n b =
        (if n = a.1.1 ∧ b = a.1.2.1 then C (a.2.eval α) * X ^ a.1.2.2 else 0)
        + fieldRow s α n b := rfl
    change (C (atom a.1.2.1 (C (a.2.eval α) * X ^ a.1.2.2)) * X ^ a.1.1 +
      clearedH s α).coeff n = _
    rw [coeff_add,ih (fun x hx => hi x (List.mem_cons_of_mem _ hx))]
    simp only [he,atom,map_add,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem a.1.2.1 (hi a List.mem_cons_self)]
    · rw [coeff_C_mul_X_pow]
      by_cases h : n = a.1.1 <;> simp [h]
    · intro i _ h
      simp [h]

def indexSet (s : Terms) := (s.map fun a => a.1.2.1).toFinset

theorem mem_index (s : Terms) (a : Key × Coeff) (h : a ∈ s) : a.1.2.1 ∈ indexSet s :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,h,rfl⟩)

theorem leading (hc : Isolates c z) (hs : σ α = z) (s : Terms) :
    (clearedH s α).coeff (highest c s) =
      ∑ b ∈ (labels c s).toFinset, atom b (fieldRow s α (highest c s) b) := by
  rw [linear_coeff s α _ _ (mem_index s)]
  symm
  apply Finset.sum_subset
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_filter.mp ha).1).1
    exact mem_index s t ht
  · intro b _ hb
    rw [in_top hc hs] at hb
    simp [atom,not_not.mp hb]

theorem degree (hc : Isolates c z) (hs : σ α = z) (s : Terms)
    (hn : (labels c s).toFinset.Nonempty) :
    clearedH s α ≠ 0 ∧ (clearedH s α).natDegree = highest c s := by
  obtain ⟨b,hb⟩ := hn
  have ht : (clearedH s α).coeff (highest c s) ≠ 0 := by
    rw [leading hc hs]
    intro he
    have he' := congrArg (MvPolynomial.eval (fun j : ℕ => if j = b then (1 : K[X]) else 0)) he
    simp only [map_sum,atom,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,map_zero] at he'
    rw [Finset.sum_eq_single_of_mem b hb] at he'
    · exact (in_top hc hs s b).mp hb (by simpa using he')
    · intro j _ hj
      simp [hj]
  refine ⟨fun h => ht (by simp [h]),le_antisymm ?_ (le_natDegree_of_ne_zero ht)⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n h
  rw [linear_coeff s α _ _ (mem_index s)]
  apply Finset.sum_eq_zero
  intro j _
  have hz : fieldRow s α n j = 0 := by
    ext i
    rw [coeff_zero]
    by_contra hne
    exact h.not_ge (max_rows _ _ ((row_test hc hs s n j i).mpr hne)).1
  simp [atom,hz]

def specialize (g : Fin r → Kˣ) (m : ℕ) : Linear K →+* K :=
  (evalRingHom (m : K)).comp (MvPolynomial.eval (fun b => C ((groupRow g b : K) ^ m)))

theorem image_atom (g : Fin r → Kˣ) (m b : ℕ) (p : K[X]) :
    specialize g m (atom b p) = p.eval (m : K) * (groupRow g b : K) ^ m := by
  simp [specialize,atom]

theorem leading_image (hc : Isolates c z) (hs : σ α = z) (s : Terms)
    (hn : (labels c s).toFinset.Nonempty) (g : Fin r → Kˣ) (m : ℕ) :
    specialize g m ((clearedH s α).coeff (clearedH s α).natDegree) =
      expSum (labels c s).toFinset (fieldRow s α (highest c s)) (fun b => (groupRow g b : K)) m := by
  rw [(degree hc hs s hn).2,leading hc hs,map_sum]
  simp only [expSum,image_atom]

/- The only substitutions used by the transition send a whole decoded
word to its own m-th power. This recovers the original torus evaluation. -/
def tuple (σ : K →+* ℂ) (g : Fin r → Kˣ) (m : ℕ) (t : K) (j : ℕ) : ℂ :=
  if j = 0 then (m : ℂ) else
    if h : j-1 < r then σ (g ⟨j-1,h⟩ : K) ^ m else σ t

theorem tuple_zero (σ : K →+* ℂ) (g : Fin r → Kˣ) (m : ℕ) (t : K) :
    tuple σ g m t 0 = m := ite_eq_left rfl

theorem tuple_last (σ : K →+* ℂ) (g : Fin r → Kˣ) (m : ℕ) (t : K) :
    tuple σ g m t (r+1) = σ t := by simp [tuple]

theorem tuple_mid (σ : K →+* ℂ) (g : Fin r → Kˣ) (m : ℕ) (t : K) (i : Fin r) :
    tuple σ g m t (i.val+1) = σ (g i : K) ^ m := by simp [tuple,i.isLt]

theorem tuple_regular (σ : K →+* ℂ) (g : Fin r → Kˣ) [CharZero K]
    {m : ℕ} (hm : 0 < m) {t : K} (ht : t ≠ 0) :
    (∏ i ∈ Finset.range (r+2), tuple σ g m t i) ≠ 0 := by
  rw [Finset.prod_range_succ,Finset.prod_range_succ',tuple_last,tuple_zero]
  refine mul_ne_zero (mul_ne_zero ?_ (Nat.cast_ne_zero.mpr hm.ne')) ((map_ne_zero σ).mpr ht)
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  rw [tuple_mid σ g m t ⟨i,Finset.mem_range.mp hi⟩]
  exact pow_ne_zero _ ((map_ne_zero σ).mpr (Units.ne_zero _))

theorem at_word (σ : K →+* ℂ) (g : Fin r → Kˣ) (m : ℕ) (t : K) (b : ℕ) :
    (∏ i ∈ Finset.range r, tuple σ g m t (i+1) ^ (powersOf b)[i]?.getD 0) =
      σ (groupRow g b : K) ^ m := by
  rw [groupRow,map_word,← Finset.prod_pow,← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  rw [tuple_mid]
  have he : exps r b i = ((powersOf b)[i.val]?.getD 0 : ℕ) := by
    rw [exps,intsOf,List.getElem?_map]
    cases (powersOf b)[i.val]? <;> rfl
  rw [he,zpow_natCast,← pow_mul,← pow_mul,mul_comm]

theorem evaluate (hs : σ α = z) (s : Terms) (g : Fin r → Kˣ) (m : ℕ) (t : K) :
    σ (((clearedH s α).map (specialize g m)).eval t) =
      (s.map fun u => u.2.eval z * mon r (tuple σ g m t) u.1).sum := by
  induction s with
  | nil => simp [clearedH]
  | cons a s ih =>
    change σ (((C (atom a.1.2.1 (C (a.2.eval α) * X ^ a.1.2.2)) * X ^ a.1.1 +
      clearedH s α).map (specialize g m)).eval t) = _
    rw [Polynomial.map_add,eval_add,map_add,ih,List.map_cons,List.sum_cons]
    congr 1
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      eval_mul,eval_C,eval_pow,eval_X,image_atom,eval_mul,eval_C,eval_pow,eval_X,mon,
      tuple_zero,tuple_last,← powersOf,at_word σ g m t a.1.2.1]
    simp only [map_mul,map_pow,map_scalar hs,map_natCast,mul_assoc]

theorem direct (hs : σ α = z) (p : Poly) (g : Fin r → Kˣ) [CharZero K]
    {m : ℕ} (hm : 0 < m) {t : K} (ht : t ≠ 0) :
    ((clearedH (cleared r p) α).map (specialize g m)).eval t ≠ 0 ↔
      p.eval z (point (r+2) (tuple σ g m t)) ≠ 0 := by
  have h := tuple_regular σ g hm ht
  rw [← map_ne_zero_iff _ σ.injective,evaluate hs,clear_eval _ _ _ _ h]
  exact ⟨fun h' he => h' (by rw [he,zero_mul]),fun hp => mul_ne_zero hp (pow_ne_zero _ h)⟩

/- Keep the original list of places across changes of basis. The local free
basis is supplied by integer words in the original ambient basis. -/
abbrev Rows := List (List ℤ)
variable {n : ℕ} {ambient : Fin n → Kˣ} {origin : List Fr} {M : Rows}
def liftVector (n r : ℕ) (M : Rows) (v : List ℤ) :=
  (List.range n).map fun j =>
    (List.range r).foldr (fun i a => coord (matrixRow M i) j * coord v i + a) 0
def linked (c : FieldCode) (origin l : List Fr) (M : Rows) (s : Terms) : List Entry :=
  (entries c l s).map fun b => (b.1,b.2.1,liftVector origin.length l.length M b.2.2)

theorem lift_prog : Prog liftVector ∧ Prog linked := by
  have : Prog coord := by unfold coord; code_proof
  have : Prog matrixRow := by unfold matrixRow; code_proof
  have : Prog entries := rows_prog.2
  have hh : Prog liftVector := by unfold liftVector; code_proof
  exact ⟨hh,by unfold linked; code_proof⟩

theorem lifted_spec (n : ℕ) (M : Rows) (e : Fin r → ℤ) :
    liftVector n r M (List.ofFn e) = List.ofFn (fun j : Fin n => ∑ i, matrix M r n i j * e i) := by
  apply List.ext_getElem (by simp [liftVector])
  intro j _ hj
  let f := fun i => coord (matrixRow M i) j * coord (List.ofFn e) i
  have he : (List.range r).foldr (fun i a => f i + a) 0 = ((List.range r).map f).sum := by
    generalize List.range r = t
    induction t <;> simp_all only [List.map_nil,List.sum_nil,List.foldr_nil,List.map_cons,
      List.sum_cons,List.foldr_cons]
  simp only [liftVector,List.getElem_map,List.getElem_range,List.getElem_ofFn]
  rw [he,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [coord,matrix]

theorem transported (hc : Isolates c z) (hg : Based z l σ g) (ho : Based z origin σ ambient)
    (hm : ∀ i, g i = word ambient (matrix M r n i)) (cut : Poly) :
    CorrectRows σ z ambient (groupRow g) (linked c origin l M (cleared r cut)) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hv,e,he,hu⟩ := correct hc hg cut a ha
  refine ⟨hv,fun j => ∑ i, matrix M r n i j * e i,?_,?_⟩
  · dsimp only
    rw [ho.1,hg.1,he,lifted_spec]
  · change groupRow g a.1 = _
    rw [hu,funext hm,expand_words]

open R31Expand56.Ready

def answer (c : FieldCode) (origin l : List Fr) (M : Rows) (D : ℕ) (x : Node) (e : List ℤ)
    (p : Poly) (Δ C₀ : ℕ) :=
  let s := cleared l.length p
  R31Finite57.build c origin D (linked c origin l M s) (dataRows c l s) x e (highest c s + 2) Δ C₀

theorem clear_prog : Prog cleared := by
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
  have he : Prog cleared := by unfold cleared; code_proof
  exact he

theorem answer_prog : Prog answer := by
  obtain ⟨ht,he⟩ := rows_prog
  have : Prog linked := lift_prog.2
  have : Prog cleared := clear_prog
  have : Prog highest := collect_prog.2.2.1
  have : Prog R31Finite57.build := build_prog
  have ha : Prog answer := by unfold answer; dsimp only; code_proof
  exact ha

theorem lists (c : FieldCode) (origin l : List Fr) (M : Rows) (s : Terms) :
    (linked c origin l M s).map Prod.fst = R31Gaps57.ids (dataRows c l s) ∧
    R31Gaps57.ids (dataRows c l s) = labels c s := by
  simp [linked,entries,R31Gaps57.ids,dataRows,Function.comp_def]

theorem recover_shift (v : AbsoluteValue K ℝ) {y : K} (hy : y ≠ 0)
    (h : v y * 4 ≤ 1) (m : ℕ) :
    y^m ≠ 0 ∧ v (y^m) * (4:ℝ)^m ≤ 1 := by
  refine ⟨pow_ne_zero _ hy,?_⟩
  rw [map_pow,← mul_pow]
  exact pow_le_one₀ (mul_nonneg (v.nonneg _) (by norm_num)) h

variable [NumberField K] {V : ℕ → AbsoluteValue K ℝ} {x : Node} {G : Subgroup Kˣ}

theorem advance (hc : Isolates c z) (hs : σ α = z) (hD : D = Module.finrank ℚ K)
    (hg : Based z l σ g) (hf : FreeWords g)
    (ho : Based z origin σ ambient) (hM : ∀ i, g i = word ambient (matrix M r n i))
    (hV : ∀ j < (inventory c origin D).length,
      Models α (separator c origin) ambient (getDesc (inventory c origin D) j) (V j))
    (sub : ∀ w ∈ x.1, w < (inventory c origin D).length)
    (det : Detect V x.1.toFinset G) (mem : ∀ j, g j ∈ G)
    (v : AbsoluteValue K ℝ) (y : K) (hy : y ≠ 0) (ht : v y * 4 ≤ 1)
    (e : List ℤ) (p : ℕ → K[X]) (b : ℕ → K)
    {i j : ℕ} (hi : i ∈ x.2.1) (hj : j ∈ x.2.1)
    (hz : weight e i = 0) (hn : weight e j ≠ 0) (hp : ∀ a ∈ x.2.1.toFinset, p a ≠ 0)
    (cut : Poly) (Δ C₀ : ℕ)
    (proper : ∃ a : ℕ → ℂ, (∏ u ∈ Finset.range (r+2), a u) ≠ 0 ∧
      cut.eval z (point (r+2) a) ≠ 0) :
    let s := cleared r cut
    let N := highest c s + 2
    let P := fieldRow s α (highest c s)
    let t := linked c origin l M s
    let fs := picked x (labels c s) (comparisons (inventory c origin D) t)
      (R31Gaps57.rate c (R31Gaps57.vals (dataRows c l s)) D)
    let job := Ready.run (answer c origin l M D x e cut Δ C₀)
    (∀ f ∈ fs, SoundFace V x G (labels c s).toFinset (groupRow g) f) ∧
    (∀ a ∈ job.2, ∃ y, a = Encodable.encode y ∧ Drop (rank y) (rank x)) ∧
    (diff x e).2.1.toFinset.Nonempty ∧
    (∀ a ∈ (diff x e).2.1.toFinset, weighted e p a ≠ 0) ∧
    ∀ m : ℕ, job.1 ≤ m →
      (∀ u : ℕ, 1 ≤ u → u ≤ N →
        cut.eval z (point (r+2) (tuple σ g m (y^m*u))) ≠ 0 →
        expSum x.2.1.toFinset p b m+y^m*u ≠ 0 →
        LocalBill D (slow x.2.2.1) N Δ C₀ m (Real.log (v
          (euler x.2.1.toFinset (weight e) p b m / (expSum x.2.1.toFinset p b m+y^m*u))))) →
      small v x p b m →
      ∃ y ∈ job.2, (y = Encodable.encode (diff x e) ∧ small v (diff x e) (weighted e p) b m) ∨
        ∃ f ∈ fs, y = Encodable.encode (Ready.restrict x f) ∧ FaceEvent V x (groupRow g) P f m := by
  obtain ⟨a,ha,hp'⟩ := proper
  intro s N P t fs job
  have hsupp := (proper_support hc r cut a ha hp').1
  have hcard := (lists c origin l M s).2
  have hh := degree hc hs s hsupp
  have hx := concrete hc hs hD ho (aligned hc hs hg s) (transported hc hg ho hM cut)
    (lists c origin l M s).1 hV sub det
    (by rw [hcard]; exact fun i _ => word_mem g G mem (exps r i))
    (by rw [hcard]; exact distinct hf c cut) (by rw [hcard]; exact hsupp)
    v e p b hi hj hz hn hp N Δ C₀ (clearedH s α) hh.1 (by rw [hh.2])
  rw [hcard] at hx
  have he : job = Ready.run (R31Finite57.build c origin D t (dataRows c l s) x e N Δ C₀) := by
    unfold job answer
    rw [hg.1]
  rw [he]
  obtain ⟨h1,h2,h3,h4,h5⟩ := hx
  refine ⟨h1,h2,h3,h4,?_⟩
  intro m hm geo hit
  have hm' : 0 < m := (Nat.succ_pos _).trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans hm))
  obtain ⟨hc₀,hsmall⟩ := recover_shift v hy ht m
  apply h5 m hm (specialize g m) (leading_image hc hs s hsupp g m) (y^m) hc₀ hsmall _ hit
  intro u hu hu' hn'
  exact geo u hu hu' ((direct hs cut g hm'
    (mul_ne_zero hc₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu)))).mp hn')

end R31Pullback57
