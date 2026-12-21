import R31Recipes58
import R31Realize58

/-! Lifting a projected principal cover to the original coefficient verifier. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 5000
noncomputable section
namespace R31Atlas59
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open MvPolynomial

variable {K : Type} [Field K] {α : K} {σ : K →+* ℂ} {c : FieldCode}
  {q : Request} {s : Spec} {v : Pivot} {l : Site}

abbrev RingP (K : Type) [Field K] := MvPolynomial ℕ K

def expo (w : Words) : ℕ →₀ ℕ := (w.map fun i => Finsupp.single i (1 : ℕ)).sum

theorem expo_apply (w : Words) (j : ℕ) : expo w j = w.count j := by
  induction w with
  | nil => simp [expo]
  | cons i w ih =>
    change (Finsupp.single i 1 + expo w : ℕ →₀ ℕ) j = _
    simp [Finsupp.single_apply, ih, List.count_cons, add_comm]

theorem sorted (w : Words) : (ordered w).Pairwise (· ≤ ·) := by
  induction w with
  | nil => simp [ordered]
  | cons i w ih =>
    change (insertN i (ordered w)).Pairwise _
    rw [insertN,List.pairwise_append,List.pairwise_cons]
    refine ⟨ih.filter _,⟨?_,ih.filter _⟩,?_⟩
    · intro b hb
      have h := (List.mem_filter.mp hb).2
      simpa [below] using h
    · intro a ha b hb
      have h : a < i := of_decide_eq_true (List.mem_filter.mp ha).2
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h.le
      · have h' : i ≤ b := by simpa [below] using (List.mem_filter.mp hb).2
        exact h.le.trans h'

def label (w : Words) : Key := (0,Encodable.encode (ordered w),0)

theorem same_label (u w : Words) : label u = label w ↔ expo w = expo u := by
  have hp : expo w = expo u ↔ u.Perm w := by
    rw [List.perm_iff_count]
    constructor
    · intro h i
      rw [← expo_apply,← expo_apply,h]
    · intro h
      ext i
      rw [expo_apply,expo_apply,h]
  rw [hp]
  constructor
  · intro h
    have he : ordered u = ordered w :=
      Encodable.encode_injective (congrArg (fun j : Key => j.2.1) h)
    exact (ordered_perm u).symm.trans (he.symm ▸ ordered_perm w : (ordered u).Perm w)
  · intro h
    have he := List.Perm.eq_of_pairwise' (sorted u) (sorted w)
      ((ordered_perm u).trans (h.trans (ordered_perm w).symm))
    simp only [label,he]

def readP (α : K) (p : Poly) : RingP K :=
  (p.map fun t => monomial (expo t.1) (t.2.eval α)).sum

theorem read_append (α : K) (p r : Poly) :
    readP α (p ++ r) = readP α p + readP α r := by simp [readP]

theorem read_one (α : K) : readP α unitP = 1 := by
  simp [readP,unitP,expo,Coeff.eval,monomial_zero']

theorem read_atom (α : K) (i : ℕ) : readP α (atom i) = X i := by
  simp [readP,atom,expo,Coeff.eval,X]

theorem cast_coeff (σ : K →+* ℂ) (α : K) (b : Coeff) :
    σ (b.eval α) = b.eval (σ α) := by
  induction b with
  | nil => simp [Coeff.eval]
  | cons a b ih =>
    change σ ((a.1 : K) / a.2 + α * Coeff.eval b α) =
      (a.1 : ℂ) / a.2 + σ α * Coeff.eval b (σ α)
    rw [map_add,map_div₀,map_intCast,map_natCast,map_mul,ih]

theorem collect (σ : K →+* ℂ) (α : K) (p : Poly) (u : Words) :
    sumAt (keys p) (σ α) (label u) = σ ((readP α p).coeff (expo u)) := by
  induction p with
  | nil => simp [sumAt,keys,readP]
  | cons a p ih =>
    change (if label u = label a.1 then a.2.eval (σ α) else 0) +
      sumAt (keys p) (σ α) (label u) =
      σ ((monomial (expo a.1) (a.2.eval α) + readP α p : RingP K).coeff (expo u))
    simp [ih,same_label,coeff_monomial,apply_ite σ,cast_coeff]

theorem zero_keys (σ : K →+* ℂ) (hc : Isolates c (σ α)) {p : Poly}
    (h : readP α p = 0) (z : ℂ) (hz : Isolates c z) (j : Key) :
    sumAt (keys p) z j = 0 := by
  rw [hc.2.2 z hz.2.1]
  by_cases hj : ∃ w, j = label w
  · obtain ⟨w,rfl⟩ := hj
    simp [collect,h]
  · apply List.sum_eq_zero
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht
    exact ite_eq_right (fun e => hj ⟨b.1,e⟩)

theorem read_sub (α : K) (p r : Poly) :
    readP α (subP p r) = readP α p - readP α r := by
  have neg (b : Coeff) : Coeff.eval (b.map fun a => (-a.1,a.2)) α = -b.eval α := by
    induction b with
    | nil => simp [Coeff.eval]
    | cons a b ih =>
      simp only [Coeff.eval,List.map_cons,List.foldr_cons,Int.cast_neg,neg_div,neg_add] at *
      rw [ih,mul_neg]
  rw [subP,read_append,sub_eq_add_neg]
  congr 1
  induction r with
  | nil => simp [readP,minusP]
  | cons a r ih =>
    simp only [readP,minusP,List.map_cons,List.sum_cons,neg,map_neg,neg_add] at *
    rw [ih]

theorem read_mul (hc : Isolates c (σ α)) (p r : Poly) :
    readP α (mulP c p r) = readP α p * readP α r := by
  have hm (a b : Coeff) : (coeffMul c a b).eval α = a.eval α * b.eval α := by
    apply σ.injective
    rw [map_mul,cast_coeff,cast_coeff,cast_coeff]
    exact (emit_spec hc (readMul (decodeF_spec hc _) (decodeF_spec hc _))).1
  induction p with
  | nil => simp [mulP,readP]
  | cons a p ih =>
    rw [mulP,List.flatMap_cons,read_append]
    change _ + readP α (mulP c p r) = (monomial (expo a.1) (a.2.eval α) + readP α p) * _
    rw [ih,add_mul]
    congr 1
    rw [readP,readP,List.map_map,← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply,hm,monomial_mul_monomial,expo,List.map_append,List.sum_append]

theorem read_pow (hc : Isolates c (σ α)) (p : Poly) (k : ℕ) :
    readP α (power c p k) = readP α p ^ k := by
  induction k with
  | zero => exact (read_one α).trans (pow_zero _).symm
  | succ k ih =>
    change readP α (mulP c p (power c p k)) = _
    rw [read_mul hc,ih,pow_succ']

def Clear (p : Poly) : Prop := ∀ t ∈ p, ∀ d ∈ t.2, 0 < d.2

theorem clear_mul {z : ℂ} (hc : Isolates c z) (p r : Poly) : Clear (mulP c p r) := by
  intro t ht
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact (emit_spec hc (readMul (decodeF_spec hc a.2) (decodeF_spec hc b.2))).2.1

/- The primitive element is the one in the observation. No scalar extension. -/
theorem write_coeff [NumberField K] (hα : IntermediateField.adjoin ℚ {α} = ⊤) (x : K) :
    ∃ l : Coeff, (∀ d ∈ l, 0 < d.2) ∧ l.eval α = x := by
  have hx : x ∈ (IntermediateField.adjoin ℚ {α}).toSubalgebra := by
    rw [hα]
    exact IntermediateField.mem_top
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic α),Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨g,hg⟩ := hx
  let l : Coeff := (List.range (g.natDegree+1)).map fun i => ((g.coeff i).num,(g.coeff i).den)
  have he : l.val = g := by
    ext i
    rw [coefficient]
    by_cases h : i < g.natDegree+1
    · simp [l,List.getElem?_range h,RatCode.val,OAI.NumberTheory.Transcendence.Effective.decodeRat,
        Rat.num_div_den]
    · rw [List.getElem?_eq_none (by simp [l]; omega),Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [RatCode.val,OAI.NumberTheory.Transcendence.Effective.decodeRat]
  refine ⟨l,?_,by rw [← evaluate,he]; exact hg⟩
  intro d hd
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
  exact (g.coeff i).den_pos

theorem write_poly [NumberField K] (hc : Isolates c (σ α)) (hα : IntermediateField.adjoin ℚ {α} = ⊤)
    (x : RingP K) : ∃ p : Poly, Clear p ∧ readP α p = x := by
  induction x using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨l,hl,rfl⟩ := write_coeff hα a
    exact ⟨[([],l)],by simpa [Clear] using hl,by simp [readP,expo,monomial_zero']⟩
  | add x y hx hy =>
    obtain ⟨p,hp,rfl⟩ := hx
    obtain ⟨r,hr,rfl⟩ := hy
    refine ⟨p++r,?_,read_append _ _ _⟩
    exact fun t ht => (List.mem_append.mp ht).elim (hp t) (hr t)
  | mul_X x i hx =>
    obtain ⟨p,_,rfl⟩ := hx
    exact ⟨mulP c p (atom i),clear_mul hc _ _,by rw [read_mul hc,read_atom]⟩

def ideal (α : K) (ps : Polys) : Ideal (RingP K) :=
  Ideal.span {x | ∃ p ∈ ps, readP α p = x}

theorem cons_ideal (α : K) (p : Poly) (ps : Polys) (x : RingP K) :
    x ∈ ideal α (p::ps) ↔ ∃ a, ∃ b ∈ ideal α ps, x = a * readP α p + b := by
  have h : {x | ∃ t ∈ p::ps, readP α t = x} =
      insert (readP α p) {x | ∃ t ∈ ps, readP α t = x} := by
    ext y
    simp [or_and_right,exists_or,eq_comm]
  rw [ideal,h,Ideal.mem_span_insert]
  rfl

theorem dot_cons (hc : Isolates c (σ α)) (p r : Poly) (ps rs : Polys) :
    readP α (dotP c (p::ps) (r::rs)) =
      readP α p * readP α r + readP α (dotP c ps rs) := by
  have he : dotP c (p::ps) (r::rs) = mulP c p r ++ dotP c ps rs := by
    simp only [dotP,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,
      List.flatMap_map,getP,List.getElem?_cons_zero,Option.getD_some,
      List.getElem?_cons_succ]
  rw [he,read_append,read_mul hc]

theorem ordered_lift [NumberField K] (hc : Isolates c (σ α)) (hα : IntermediateField.adjoin ℚ {α} = ⊤)
    (ps : Polys) (x : RingP K) (hx : x ∈ ideal α ps) :
    ∃ w : Polys, ps.length = w.length ∧ (∀ p ∈ w, Clear p) ∧
      readP α (dotP c ps w) = x := by
  induction ps generalizing x with
  | nil =>
    have he : x = 0 := by simpa [ideal] using hx
    exact ⟨[],rfl,by simp,by simp [dotP,readP,he]⟩
  | cons p ps ih =>
    obtain ⟨a,b,hb,rfl⟩ := (cons_ideal _ _ _ _).mp hx
    obtain ⟨r,hr,rfl⟩ := write_poly hc hα a
    obtain ⟨rs,hl,hs,rfl⟩ := ih b hb
    exact ⟨r::rs,by simp [hl],by simpa using And.intro hr hs,by rw [dot_cons hc,mul_comm]⟩

def Holds (α : K) (t : Task) : Prop := readP α t.2 ∈ ideal α t.1

theorem tape [NumberField K] (hc : Isolates c (σ α)) (hα : IntermediateField.adjoin ℚ {α} = ⊤)
    (ts : List Task) (ht : ∀ t ∈ ts, Holds α t) :
    ∃ w : Tape, (∀ p ∈ w.flatMap id, Clear p) ∧ ts.length = w.length ∧
      ∀ i < ts.length, Combination c (ts[i]?.getD ([],[])) (w[i]?.getD []) := by
  induction ts with
  | nil => exact ⟨[],by simp, rfl, by simp⟩
  | cons t ts ih =>
    obtain ⟨r,hl,hr,he⟩ := ordered_lift hc hα t.1 (readP α t.2) (ht _ List.mem_cons_self)
    obtain ⟨w,hw,hlen,hcomb⟩ := ih (fun a ha => ht _ (List.mem_cons_of_mem t ha))
    refine ⟨r::w,?_,by simp [hlen],?_⟩
    · intro p hp
      exact (List.mem_append.mp hp).elim (hr p) (hw p)
    · rintro (_|i) hi
      · refine ⟨hl,hr,zero_keys σ hc ?_⟩
        change readP α (subP t.2 (dotP c t.1 r)) = 0
        rw [read_sub,he,sub_self]
      · exact hcomb i (Nat.lt_of_succ_lt_succ hi)

/- Work with the explicit presentations. Variable m is the site inverse.
   Variable m+1 independently inverts the column product. -/
theorem gen (α : K) {ps : Polys} {p : Poly} (hp : p ∈ ps) : readP α p ∈ ideal α ps :=
  Ideal.subset_span ⟨p,hp,rfl⟩

theorem below_ideal (α : K) (ps : Polys) (I : Ideal (RingP K)) :
    ideal α ps ≤ I ↔ ∀ p ∈ ps, readP α p ∈ I := by
  constructor
  · exact fun h p hp => h (gen α hp)
  · intro h
    apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact h p hp

theorem unit_of_avoid (I : Ideal (RingP K))
    (h : ∀ J : Ideal (RingP K), J.IsPrime → I ≤ J → False) : (1 : RingP K) ∈ I := by
  by_contra hn
  obtain ⟨J,hJ,hIJ⟩ := I.exists_le_maximal (fun he => hn (by rw [he]; trivial))
  exact h J hJ.isPrime hIJ

def Avoid (α : K) (base : Polys) (f : Site → Prop) :=
  ∀ J : Ideal (RingP K), J.IsPrime → ideal α base ≤ J →
    ∃ t, f t ∧ readP α t.1.1 ∉ J

def coverIdeal (α : K) (base : Polys) (ls : List Site) :=
  ideal α (ls.map (fun t => t.1.1) ++ base)

theorem cover_mono (α : K) (base : Polys) {ls rs : List Site}
    (h : ∀ t ∈ ls, t ∈ rs) : coverIdeal α base ls ≤ coverIdeal α base rs := by
  apply (below_ideal _ _ _).mpr
  intro p hp
  apply gen
  rcases List.mem_append.mp hp with hp|hp
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact List.mem_append_left _ (List.mem_map.mpr ⟨t,h _ ht,rfl⟩)
  · exact List.mem_append_right _ hp

/-- Extract a finite list from arbitrary principal neighborhoods, even for an empty pivot. -/
theorem finite_cover {base : Polys} {f : Site → Prop} (h : Avoid α base f) :
    ∃ ls : List Site, (∀ t ∈ ls, f t) ∧ (1 : RingP K) ∈ coverIdeal α base ls := by
  let I : Ideal (RingP K) := {
    carrier := {x | ∃ ls : List Site, (∀ t ∈ ls, f t) ∧ x ∈ coverIdeal α base ls}
    zero_mem' := ⟨[],by simp,zero_mem _⟩
    add_mem' := by
      rintro x y ⟨ls,hl,hx⟩ ⟨rs,hr,hy⟩
      refine ⟨ls++rs,fun t ht => (List.mem_append.mp ht).elim (hl t) (hr t),?_⟩
      exact add_mem (cover_mono α base (fun _ hh => List.mem_append_left rs hh) hx)
        (cover_mono α base (fun _ hh => List.mem_append_right ls hh) hy)
    smul_mem' := by
      rintro a x ⟨ls,hl,hx⟩
      exact ⟨ls,hl,Ideal.mul_mem_left _ a hx⟩ }
  apply unit_of_avoid I
  intro J hJ hIJ
  have hb : ideal α base ≤ J := by
    intro x hx
    exact hIJ (show x ∈ I from ⟨[],by simp,hx⟩)
  obtain ⟨t,ht,hn⟩ := h J hJ hb
  exact hn (hIJ (show readP α t.1.1 ∈ I from ⟨[t],by simpa,gen α (by simp)⟩))

theorem bounded {A : Type} (ls : List A) (P : A → ℕ → Prop)
    (h : ∀ a ∈ ls, ∃ k, ∀ n ≥ k, P a n) :
    ∃ k, ∀ n ≥ k, ∀ a ∈ ls, P a n := by
  induction ls with
  | nil => exact ⟨0,by simp⟩
  | cons a ls ih =>
    obtain ⟨k,hk⟩ := h a List.mem_cons_self
    obtain ⟨j,hj⟩ := ih fun b hb => h _ (List.mem_cons_of_mem _ hb)
    refine ⟨max k j,?_⟩
    intro n hn b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hk n (le_trans (le_max_left _ _) hn)
    · exact hj n (le_trans (le_max_right _ _) hn) b hb

def Vanish (α : K) (ps : Polys) (p : Poly) :=
  Ideal.Quotient.mk (ideal α ps) (readP α p) = 0

def AllZero (α : K) (ps rs : Polys) := ∀ p ∈ rs, Vanish α ps p

theorem tasks_in {ps rs : Polys} (h : AllZero α ps rs) :
    ∀ t ∈ inIdeal ps rs, Holds α t := by
  intro t ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h p hp)

def Generates (α : K) (ps rs : Polys) :=
  ∀ J : Ideal (RingP K), J.IsPrime → ideal α ps ≤ J → ∃ p ∈ rs, readP α p ∉ J

theorem units {ps rs : Polys} (h : Generates α ps rs) : Holds α (rs ++ ps,unitP) := by
  change readP α unitP ∈ ideal α (rs ++ ps)
  rw [read_one]
  apply unit_of_avoid
  intro J hJ hj
  have hle := (below_ideal _ _ _).mp hj
  obtain ⟨p,hp,hn⟩ := h J hJ ((below_ideal _ _ _).mpr
    fun r hr => hle r (List.mem_append_right _ hr))
  exact hn (hle p (List.mem_append_left _ hp))

/-- Shape conditions on an ambient polynomial in m variables. -/
def Fits (m : ℕ) (p : Poly) := ∀ t ∈ p, (∀ i ∈ t.1, i < m) ∧ ∀ d ∈ t.2, 0 < d.2

theorem fits_clean {m : ℕ} {p : Poly} (h : Fits m p) : clean m p = true := by
  simp only [clean,Bool.not_eq_true',List.any_eq_false,Bool.or_eq_true,not_or]
  intro t ht
  refine ⟨?_,by simp [positive_codes (h t ht).2]⟩
  simp only [List.any_eq_true,not_exists,not_and,Bool.not_eq_true',below]
  intro i hi
  simp [(h t ht).1 i hi]

theorem fits_neat {m : ℕ} {ps : Polys} (h : ∀ p ∈ ps, Fits m p) : neat m ps = true := by
  simp [neat]
  exact fun p hp => fits_clean (h p hp)

abbrev Small (K : Type) [Field K] (m : ℕ) := MvPolynomial (Fin m) K
def inc {m : ℕ} (x : Small K m) : RingP K := rename Fin.val x

theorem write_small [NumberField K] (hc : Isolates c (σ α)) (hα : IntermediateField.adjoin ℚ {α} = ⊤)
    {m : ℕ} (x : Small K m) : ∃ p : Poly, Fits m p ∧ readP α p = inc x := by
  induction x using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨b,hb,rfl⟩ := write_coeff hα a
    exact ⟨[([],b)],by simpa [Fits] using hb,by simp [readP,expo,monomial_zero',inc]⟩
  | add x y hx hy =>
    obtain ⟨p,hp,he⟩ := hx
    obtain ⟨r,hr,hf⟩ := hy
    refine ⟨p++r,?_,by rw [read_append,he,hf]; exact (map_add _ _ _).symm⟩
    exact fun t ht => (List.mem_append.mp ht).elim (hp t) (hr t)
  | mul_X x i hx =>
    obtain ⟨p,hp,he⟩ := hx
    refine ⟨mulP c p (atom i.val),?_,by rw [read_mul hc,he,read_atom]; simp [inc]⟩
    intro t ht
    refine ⟨?_,clear_mul hc _ _ _ ht⟩
    obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp ht
    obtain ⟨b,hmem,rfl⟩ := List.mem_map.mp hb
    have : b = ([i.val],[(1,1)]) := List.mem_singleton.mp hmem
    subst b
    intro j hj
    rcases List.mem_append.mp hj with hj|hj
    · exact (hp a ha).1 _ hj
    · exact (List.mem_singleton.mp hj).symm ▸ i.isLt


def paint (l : Site) (a : Polys) : Site := (l.1,l.2.1,a)
def both (q : Request) (s : Spec) (v : Pivot) (l : Site) :=
  inverseEq (fieldQ q) l.1.1 (widthQ q s) :: torusI q s v

/-- This is local geometry on one principal site, with no exponent or tape.
    Support is set-theoretic only in the direction which will be powered. -/
structure Frame (α : K) (q : Request) (s : Spec) (v : Pivot) (l : Site) : Prop where
  codim : l.1.2.length + dimQ q = widthQ q s
  params : (l.2.1.1 ++ l.2.1.2).length = dimQ q
  ambient : ∀ p ∈ l.1.1 :: (l.1.2 ++ (l.2.1.1 ++ l.2.1.2)), Fits (widthQ q s) p
  restrict : AllZero α (siteI q s v l) l.1.2
  defineChart : AllZero α (inverseEq (fieldQ q) l.1.1 (widthQ q s) :: l.1.2) (baseI q s v)
  etale : Generates α (siteI q s v l) [frameJ q s l]
  divides : Vanish α (reducedP q l :: siteI q s v l) (boundary q v)
  support : ∀ J : Ideal (RingP K), J.IsPrime →
    ideal α (boundary q v :: siteI q s v l) ≤ J → readP α (reducedP q l) ∈ J

/-- One regular coefficient per ordered section, expressed in the principal localization.
    Generation is required before restricting to the torus. -/
def Sections (α : K) (q : Request) (s : Spec) (v : Pivot) (l : Site) :=
  ∃ a : Fin (positives q s).length → Small K (widthQ q s+1),
    (∀ J : Ideal (RingP K), J.IsPrime → ideal α (siteI q s v l) ≤ J → ∃ i, inc (a i) ∉ J) ∧
    ∀ i, let π := Ideal.Quotient.mk (ideal α (both q s v l))
         π (readP α (factorLeft q s v l)) *
           π (readP α (substP (fieldQ q) (back q s v) (getP (positives q s) i.val))) =
         π (readP α (factorRight q s v l)) * π (inc (a i))

def Written (α : K) (q : Request) (s : Spec) (v : Pivot) (l : Site) :=
  Frame α q s v l ∧ siteOK q s l = true ∧ Generates α (siteI q s v l) l.2.2 ∧
    ∀ i < (positives q s).length, Vanish α (both q s v l) (divisionEq q s v l i)

theorem encode_site [NumberField K] (hc : Isolates (fieldQ q) (σ α))
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (hf : Frame α q s v l)
    (hs : Sections α q s v l) : ∃ w : Polys, Written α q s v (paint l w) := by
  obtain ⟨a,hg,ha⟩ := hs
  choose b hb he using fun i => write_small hc hα (a i)
  let w := List.ofFn b
  have at_i (i : Fin (positives q s).length) : getP w i.val = b i := by
    simp [getP,w]
  have hneat : neat (widthQ q s+1) w = true := by
    apply fits_neat
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact hb i
  refine ⟨w,?_,?_,?_,?_⟩
  · exact ⟨hf.codim,hf.params,hf.ambient,hf.restrict,hf.defineChart,hf.etale,hf.divides,hf.support⟩
  · have hl : w.length = (positives q s).length := List.length_ofFn
    simp only [siteOK,paint,Bool.and_eq_true]
    exact ⟨⟨⟨⟨decide_eq_true hf.codim,decide_eq_true hf.params⟩,decide_eq_true hl⟩,fits_neat hf.ambient⟩,hneat⟩
  · intro J hJ hsub
    obtain ⟨i,hi⟩ := hg J hJ hsub
    exact ⟨b i,List.mem_ofFn.mpr ⟨i,rfl⟩,by rw [he]; exact hi⟩
  · intro i hi
    let j : Fin (positives q s).length := ⟨i,hi⟩
    change Ideal.Quotient.mk (ideal α (both q s v l))
      (readP α (subP (mulP (fieldQ q) (factorLeft q s v l)
        (substP (fieldQ q) (back q s v) (getP (positives q s) i)))
        (mulP (fieldQ q) (factorRight q s v l) (getP w j.val)))) = 0
    rw [read_sub,read_mul hc,read_mul hc,at_i,he,map_sub,map_mul,map_mul,sub_eq_zero]
    exact ha j

theorem site_power (hc : Isolates (fieldQ q) (σ α)) (hf : Frame α q s v l) :
    ∃ k, ∀ n ≥ k, Holds α (boundary q v :: siteI q s v l, power (fieldQ q) (reducedP q l) (n+1)) := by
  let I := ideal α (boundary q v :: siteI q s v l)
  let e := readP α (reducedP q l)
  have hr : e ∈ I.radical := by
    rw [Ideal.radical_eq_sInf]
    exact Ideal.mem_sInf.mpr fun J hj => hf.support J hj.2 hj.1
  obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp hr
  refine ⟨k,?_⟩
  intro n hn
  change readP α (power (fieldQ q) (reducedP q l) (n+1)) ∈ I
  rw [read_pow hc]
  change e ^ (n+1) ∈ I
  rw [← Nat.sub_add_cancel (show k ≤ n+1 by omega),pow_add]
  exact I.mul_mem_left _ hk

theorem one_gen {p : Poly} {ps : Polys} (h : Generates α ps [p]) :
    Holds α (p :: ps,unitP) := by simpa only [List.cons_append,List.nil_append] using units h

theorem ideal_zero {p : Poly} {ps : Polys} (h : Vanish α ps p) :
    Holds α (ps,p) := Ideal.Quotient.eq_zero_iff_mem.mp h

theorem local_valid (hc : Isolates (fieldQ q) (σ α)) (hw : Written α q s v l) :
    ∃ k, ∀ n ≥ k, ∀ t ∈ localTasks q s v l n, Holds α t := by
  obtain ⟨hf,_,hg,hd⟩ := hw
  obtain ⟨k,hk⟩ := site_power hc hf
  refine ⟨k,?_⟩
  intro n hn t ht
  simp only [localTasks,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with ((h|h)|(rfl|rfl|rfl|rfl))|h
  · exact tasks_in hf.restrict t h
  · exact tasks_in hf.defineChart t h
  · exact one_gen hf.etale
  · exact ideal_zero hf.divides
  · exact hk n hn
  · exact units hg
  · refine tasks_in ?_ t h
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact hd i (List.mem_range.mp hi)

structure PivotData (α : K) (q : Request) (s : Spec) (v : Pivot) : Prop where
  segre : AllZero α (baseI q s v) (rankOne q s v)
  inverse : AllZero α (torusI q s v) (roundTrip q s v)
  around : Avoid α (baseI q s v) fun l => Frame α q s v l ∧ Sections α q s v l

theorem pivot_valid [NumberField K] (hc : Isolates (fieldQ q) (σ α))
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (hp : PivotData α q s v) :
    ∃ ls : List Site, (∀ l ∈ ls, siteOK q s l = true) ∧
      ∃ k, ∀ n ≥ k, ∀ t ∈ chartTasks q s v ls n, Holds α t := by
  have hh : Avoid α (baseI q s v) (Written α q s v) := by
    intro J hJ hsub
    obtain ⟨l,⟨hf,hs⟩,hl⟩ := hp.around J hJ hsub
    obtain ⟨w,hw⟩ := encode_site hc hα hf hs
    exact ⟨paint l w,hw,hl⟩
  obtain ⟨ls,hl,hcov⟩ := finite_cover hh
  obtain ⟨k,hk⟩ := bounded ls (fun l n => ∀ t ∈ localTasks q s v l n, Holds α t)
    (fun l hm => local_valid hc (hl l hm))
  refine ⟨ls,fun l hm => (hl l hm).2.1,k,?_⟩
  intro n hn t ht
  simp only [chartTasks,List.mem_append,List.mem_singleton] at ht
  rcases ht with ((rfl|h)|h)|h
  · change readP α unitP ∈ coverIdeal α (baseI q s v) ls
    rwa [read_one]
  · exact tasks_in hp.segre _ h
  · exact tasks_in hp.inverse _ h
  · obtain ⟨l,hm,ht⟩ := List.mem_flatMap.mp h
    exact hk n hn l hm t ht

structure Presentation (α : K) (q : Request) (s : Spec) : Prop where
  columns : s.1.1 ≠ []
  sections : ∀ p ∈ s.1.1 ++ s.2.1, Fits (dimQ q+1) p
  equations : ∀ p ∈ s.1.2, Fits (widthQ q s) p ∧ ∀ t ∈ p, t.1.length = degreeP p
  free : Generates α [torusEq q] (embedP q s)
  contact : Generates α [torusEq q,inverseEq (fieldQ q) (graphP q) (dimQ q+1)]
    ((forms q s).map (substP (fieldQ q) (embedP q s)))
  closed : AllZero α [torusEq q] (s.1.2.map (substP (fieldQ q) (embedP q s)))
  charts : ∀ v ∈ pivots q s, PivotData α q s v

theorem swap_unit (α : K) {ps rs : Polys} (h : Holds α (rs ++ ps,unitP)) :
    Holds α (ps ++ rs,unitP) := by
  apply (show ideal α (rs ++ ps) ≤ ideal α (ps ++ rs) from ?_) h
  apply (below_ideal _ _ _).mpr
  intro p hp
  exact gen α (List.mem_append.mpr (List.mem_append.mp hp).symm)

theorem prepend_one {p : Poly} {ps : Polys} (h : Generates α [p] ps) :
    Holds α (p :: ps,unitP) := by
  simpa only [List.cons_append,List.nil_append] using swap_unit α (units h)

theorem prepend_two {p r : Poly} {ps : Polys} (h : Generates α [p,r] ps) :
    Holds α (p :: r :: ps,unitP) := by
  simpa only [List.cons_append,List.nil_append] using swap_unit α (units h)

theorem torus_valid (hp : Presentation α q s) : ∀ t ∈ onTorus q s, Holds α t := by
  intro t ht
  simp only [onTorus,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with (rfl|rfl)|h
  · exact prepend_one hp.free
  · exact prepend_two hp.contact
  · exact tasks_in hp.closed _ h

theorem assemble [NumberField K] (hc : Isolates (fieldQ q) (σ α))
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (hp : Presentation α q s) :
    ∃ (a : Atlas) (k : ℕ), shaped q s a = true ∧ ∀ t ∈ obligations q s a k, Holds α t := by
  classical
  let vs := pivots q s
  choose ls hl hv using fun i : Fin vs.length =>
    pivot_valid hc hα (hp.charts (vs.get i) (List.get_mem vs i))
  let a := List.ofFn ls
  have hlen : a.length = vs.length := List.length_ofFn
  have hshape : shaped q s a = true := by
    simp only [shaped,Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨by simp [hp.columns],decide_eq_true hlen⟩,fits_neat hp.sections⟩,
      fits_neat fun p h => (hp.equations p h).1⟩,?_⟩,?_⟩
    · simp [homog,same]
      exact fun p h _ _ ht => (hp.equations p h).2 _ ht
    · simp only [Bool.not_eq_true',List.any_eq_false]
      intro r hr h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      obtain ⟨l,hm,he⟩ := List.any_eq_true.mp h
      rw [hl i l hm] at he
      contradiction
  obtain ⟨k,hk⟩ := bounded (List.finRange vs.length) (fun i n =>
    ∀ t ∈ chartTasks q s (vs.get i) (ls i) n, Holds α t) (fun i _ => hv i)
  refine ⟨a,k,hshape,?_⟩
  intro t ht
  rcases List.mem_append.mp ht with ht|ht
  · exact torus_valid hp t ht
  obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
  have hi' : i < vs.length := List.mem_range.mp hi
  let j : Fin vs.length := ⟨i,hi'⟩
  have he : atChart a i = ls j := by simp [atChart,a,hi',j]
  change t ∈ chartTasks q s (vs[i]?.getD (0,0)) (atChart a i) k at ht
  rw [he,List.getElem?_eq_getElem hi',Option.getD_some] at ht
  exact hk k le_rfl j (by simp) t ht


theorem denom_pos {a : Coeff} (h : ∀ d ∈ a, 0 < d.2) : 0 < denomC a := by
  induction a with
  | nil => exact Nat.zero_lt_one
  | cons d a ih =>
    exact Nat.mul_pos (h _ List.mem_cons_self) (ih fun t ht => h _ (List.mem_cons_of_mem d ht))

theorem poly_pos {p : Poly} (h : Clear p) : 0 < denomP p := by
  induction p with
  | nil => exact Nat.zero_lt_one
  | cons t p ih =>
    exact Nat.mul_pos (denom_pos (h _ List.mem_cons_self)) (ih fun b hb => h _ (List.mem_cons_of_mem t hb))

theorem list_pos (ps : Polys) (h : ∀ p ∈ ps, Clear p) :
    0 < ps.foldr (fun a k => denomP a * k) 1 := by
  induction ps with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    exact Nat.mul_pos (poly_pos (h _ List.mem_cons_self)) (ih fun b hb => h _ (List.mem_cons_of_mem p hb))

def original (q : Request) := separator (fieldQ q) q.1.2.2.1
def current (q : Request) := separator (fieldQ q) q.1.2.2.2.2.1

structure Guards (q : Request) : Prop where
  den : ∀ t ∈ q.2.1, 0 < t.2
  orig : 0 < original q
  cur : 0 < current q
  graph : Clear (graphP q)
  euler : Clear q.2.2.2.1.2

theorem guard_pos (hc : Isolates (fieldQ q) (σ α)) (hg : Guards q)
    (hp : Presentation α q s) {w : Tape} (hw : ∀ p ∈ w.flatMap id, Clear p) :
    0 < primeGuard q s w := by
  apply Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hg.orig)
    hg.cur) (denom_pos hg.den))
  apply list_pos
  intro p h
  simp only [List.mem_append] at h
  rcases h with (((h|h)|h)|h)|h
  · simp only [basics,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact hg.graph
    · simp [Clear,shiftP,atom]
    · exact hg.euler
  · exact fun t ht => (hp.sections p (List.mem_append_left _ h) t ht).2
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact hg.graph r hr
  · obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact clear_mul hc a b
  · exact hw p h

theorem guard_divisors (q : Request) (s : Spec) (w : Tape) :
    2 * original q * current q * denomC q.2.1 ∣ primeGuard q s w ∧
    ∀ p ∈ basics q ++ s.1.1 ++ forms q s ++ embedP q s ++ w.flatMap id,
      ∀ t ∈ p, ∀ d ∈ t.2, d.2 ∣ primeGuard q s w := by
  have aux {A : Type} (f : A → ℕ) (xs : List A) (x : A) (h : x ∈ xs) :
      f x ∣ xs.foldr (fun a k => f a * k) 1 := by
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      rcases List.mem_cons.mp h with rfl|ha
      · exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (ih ha) _
  refine ⟨dvd_mul_right _ _,?_⟩
  intro p hp t ht d hd
  have h1 : d.2 ∣ denomC t.2 := aux Prod.snd _ _ hd
  have h2 : denomC t.2 ∣ denomP p := aux (fun b : Words × Coeff => denomC b.2) _ _ ht
  exact dvd_mul_of_dvd_right ((h1.trans h2).trans (aux denomP _ _ hp)) _

theorem from_presentation [NumberField K] (hc : Isolates (fieldQ q) (σ α))
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (hg : Guards q)
    (hp : Presentation α q s) : Algebraic q := by
  obtain ⟨a,k,hs,ht⟩ := assemble hc hα hp
  obtain ⟨w,hw,hl,he⟩ := tape hc hα _ ht
  exact ⟨s,a,k,w,hs,guard_pos hc hg hp hw,hl,he⟩


/- Both torus unit tests from the sole hypothesis that H has no base point. -/
def productX (K : Type) [Field K] (n : ℕ) : RingP K :=
  ((List.range n).map X).prod

theorem read_prod (hc : Isolates c (σ α)) (ps : Polys) :
    readP α (prodP c ps) = (ps.map (readP α)).prod := by
  induction ps with
  | nil => exact read_one α
  | cons p ps ih =>
    change readP α (mulP c p (prodP c ps)) = _
    rw [read_mul hc,ih,List.map_cons,List.prod_cons]

theorem word_eval (w : Words) (a : K) :
    monomial (expo w) a = C a * (w.map X).prod := by
  induction w with
  | nil => simp [expo,monomial_zero']
  | cons i w ih =>
    have he : expo (i::w) = expo w + Finsupp.single i 1 := by
      simp [expo,add_comm]
    rw [he,monomial_add_single,ih,List.map_cons,List.prod_cons,pow_one]
    ring

theorem read_subst (hc : Isolates c (σ α)) (ps : Polys) (p : Poly) :
    readP α (substP c ps p) =
      (p.map fun t => C (t.2.eval α) * (t.1.map fun i => readP α (getP ps i)).prod).sum := by
  induction p with
  | nil => simp [substP,readP]
  | cons a p ih =>
    rw [substP,List.flatMap_cons,read_append,read_mul hc,read_prod hc]
    change _ + readP α (substP c ps p) = _
    have he : readP α [([],a.2)] = C (a.2.eval α) := by simp [readP,expo,monomial_zero']
    rw [he,ih,List.map_cons,List.sum_cons,List.map_map]
    rfl

def coordP (K : Type) [Field K] : ℕ → RingP K
  | 0 => 1
  | i+1 => X i

theorem cross_get {j b : ℕ} (c : FieldCode) {hs ys : Polys}
    (hb : b < hs.length) (hj : j < ys.length) :
    getP (crossP c hs ys) (b * ys.length + j) = mulP c (getP hs b) (getP ys j) := by
  induction hs generalizing b with
  | nil => simp at hb
  | cons a hs ih =>
    cases b with
    | zero =>
      have h : j < (ys.map (mulP c a)).length := by simpa using hj
      simp [crossP,getP,List.getElem?_append_left h,List.getElem?_eq_getElem hj]
    | succ b =>
      rw [Nat.succ_mul,add_right_comm]
      have h : (ys.map (mulP c a)).length ≤ b * ys.length + j + ys.length := by simp
      simp only [getP,crossP,List.flatMap_cons,List.getElem?_append_right h,List.length_map,
        Nat.add_sub_cancel,List.getElem?_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hb)

theorem column (hc : Isolates (fieldQ q) (σ α)) {j b : ℕ}
    (hb : b < s.1.1.length) (hj : j < dimQ q + 1) :
    readP α (getP (embedP q s) (slot q (b,j))) = readP α (getP s.1.1 b) * coordP K j := by
  have hn : (errorPlus q).length = dimQ q + 1 := by simp [errorPlus]
  rw [embedP,slot,← hn,cross_get _ hb (hn.symm ▸ hj),read_mul hc]
  congr 1
  cases j with
  | zero => exact read_one α
  | succ i =>
    have hi : i < dimQ q := Nat.lt_of_succ_lt_succ hj
    simp [errorPlus,getP,List.getElem?_range hi,read_atom,coordP]

theorem degree_ge {t : Words × Coeff} {p : Poly} (ht : t ∈ p) : t.1.length ≤ degreeP p := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    rcases List.mem_cons.mp ht with rfl|ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

def block (q : Request) (b : ℕ) (p : Poly) : Poly :=
  p.map fun t => ((List.range (dimQ q+1) ++ List.replicate (degreeP (graphP q) - t.1.length) 0 ++
    t.1.map (fun i => i+1)).map (fun j => slot q (b,j)),t.2)

theorem homogeneous_value (hc : Isolates (fieldQ q) (σ α)) {b : ℕ}
    (hb : b < s.1.1.length) (fit : Fits (dimQ q) (graphP q)) :
    readP α (substP (fieldQ q) (embedP q s) (block q b (graphP q))) =
      readP α (getP s.1.1 b) ^ (dimQ q + 1 + degreeP (graphP q)) *
        productX K (dimQ q) * readP α (graphP q) := by
  let H := readP α (getP s.1.1 b)
  let Y := fun j => readP α (getP (embedP q s) (slot q (b,j)))
  have hY (j) (hj : j < dimQ q + 1) : Y j = H * coordP K j := column hc hb hj
  have hz : Y 0 = H := by rw [hY 0 (by omega),coordP,mul_one]
  have hl (w : Words) (h : ∀ j ∈ w, j < dimQ q) :
      (w.map fun i => Y (i+1)).prod = H ^ w.length * (w.map X).prod := by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons,List.prod_cons,hY _ (Nat.succ_lt_succ (h i List.mem_cons_self)),
        coordP,ih (fun j hj => h _ (List.mem_cons_of_mem _ hj)),List.length_cons,
        pow_succ,List.map_cons,List.prod_cons]
      ring
  have hprod : ((List.range (dimQ q + 1)).map Y).prod =
      H ^ (dimQ q+1) * productX K (dimQ q) := by
    rw [List.range_succ_eq_map,List.map_cons,List.prod_cons,hz,List.map_map]
    change H * ((List.range (dimQ q)).map fun i => Y (i+1)).prod = _
    rw [hl _ (fun _ hj => List.mem_range.mp hj),List.length_range,pow_succ',mul_assoc]
    rfl
  rw [read_subst hc,block,List.map_map,show readP α (graphP q) =
    ((graphP q).map fun t => monomial (expo t.1) (t.2.eval α)).sum from rfl,
    ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  change C (t.2.eval α) * ((((List.range (dimQ q+1) ++
    List.replicate (degreeP (graphP q) - t.1.length) 0) ++
    t.1.map (fun i => i+1)).map fun j => slot q (b,j)).map
    (fun i => readP α (getP (embedP q s) i))).prod =
    H ^ (dimQ q + 1 + degreeP (graphP q)) * productX K (dimQ q) * monomial (expo t.1) (t.2.eval α)
  rw [List.map_map]
  change C (t.2.eval α) * ((_ : List ℕ).map Y).prod = _
  rw [List.map_append,List.prod_append,List.map_append,List.prod_append,hprod,List.map_replicate,
    List.prod_replicate,hz,List.map_map,word_eval]
  have htail : (t.1.map (Y ∘ fun i => i+1)).prod =
      H ^ t.1.length * (t.1.map X).prod := hl _ (fit t ht).1
  rw [htail,pow_add H (dimQ q+1) (degreeP (graphP q))]
  have hp := (pow_add H (degreeP (graphP q) - t.1.length) t.1.length).symm
  rw [Nat.sub_add_cancel (degree_ge ht)] at hp
  rw [← hp]
  ring

theorem avoid_factor {J : Ideal (RingP K)} (hJ : J.IsPrime) {x y : RingP K}
    (h : x*y-1 ∈ J) : x ∉ J := by
  intro hx
  exact (Ideal.ne_top_iff_one J).mp hJ.ne_top (by
    simpa using J.sub_mem (J.mul_mem_right y hx) h)

theorem torus_contact (hc : Isolates (fieldQ q) (σ α))
    (fit : Fits (dimQ q) (graphP q)) (free : Generates α [torusEq q] s.1.1) :
    Generates α [torusEq q] (embedP q s) ∧
    Generates α [torusEq q,inverseEq (fieldQ q) (graphP q) (dimQ q+1)]
      ((forms q s).map (substP (fieldQ q) (embedP q s))) := by
  constructor
  · intro J hJ hsub
    obtain ⟨p,hp,hx⟩ := free J hJ hsub
    refine ⟨mulP (fieldQ q) p unitP,List.mem_flatMap.mpr ⟨p,hp,
      List.mem_map.mpr ⟨unitP,List.mem_cons_self,rfl⟩⟩,?_⟩
    rwa [read_mul hc,read_one,mul_one]
  intro J hJ hsub
  have h1 := hsub (gen α List.mem_cons_self)
  have h2 := hsub (gen α (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨p,hp,hx⟩ := free J hJ ((below_ideal _ _ _).mpr (by simpa using h1))
  obtain ⟨b,hb,he⟩ := List.getElem_of_mem hp
  have hh : readP α (getP s.1.1 b) ∉ J := by simp [getP,hb,he,hx]
  have hX : productX K (dimQ q) ∉ J := by
    rw [torusEq,read_sub,read_prod hc,read_one,List.map_map,List.range_succ,
      List.map_append,List.prod_append,List.map_singleton,List.prod_singleton] at h1
    simp only [Function.comp_def,read_atom] at h1
    exact avoid_factor hJ h1
  rw [inverseEq,read_sub,read_mul hc,read_one] at h2
  have hg := avoid_factor hJ h2
  refine ⟨_,List.mem_map.mpr ⟨block q b (graphP q),
    List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩,rfl⟩,?_⟩
  rw [homogeneous_value hc hb fit]
  intro ht
  exact hh (hJ.mem_of_pow_mem _ ((hJ.mem_or_mem ((hJ.mem_or_mem ht).resolve_right hg)).resolve_right hX))


open R31Expand56.Ready R31Roots57
open R31Successors57 hiding Request
variable {r : ℕ} {g : Fin r → Kˣ} {x : Node} {t : Grid} {p : ℕ → Polynomial K} {b : ℕ → K}

theorem count_letters (t : Grid) (i j r : ℕ) :
    (letters t r i).count (j+1) = if j < r then (atAxis t i j).natAbs else 0 := by
  induction r with
  | zero => simp [letters]
  | succ r ih =>
    rw [letters,List.range_succ,List.flatMap_append,List.count_append]
    rw [letters] at ih
    rw [ih]
    by_cases h : r = j
    · subst r
      simp [times_eq]
    · have he : (times (atAxis t i r).natAbs (r+1)).count (j+1) = 0 := by
        rw [List.count_eq_zero]
        simp [times_eq,Ne.symm h]
      rw [List.flatMap_singleton,he,add_zero]
      simp only [show j < r+1 ↔ j < r by omega]

theorem read_grid (α : K) (c : FieldCode) (s : List ℕ) (t : Grid) (r : ℕ) :
    readP α (encodeGrid c s t r) = ∑ i ∈ s.toFinset, readP α (termsAt c t r i) := by
  rw [encodeGrid,readP,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,
    List.map_map,← List.sum_toFinset _ (indices_spec _).1,(indices_spec _).2]
  rfl

theorem euler_row (α : K) (c : FieldCode) (t : Grid) (i : ℕ) {j : ℕ} (hj : j < r) :
    X (j+1) * pderiv (j+1) (readP α (termsAt c t r i)) =
    (atAxis t i j).natAbs • readP α (termsAt c t r i) := by
  rw [termsAt,readP,List.map_map,map_list_sum,← List.sum_map_mul_left,nsmul_eq_mul,← List.sum_map_mul_left]
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  have h (k : ℕ) : (List.replicate k 0).count (j+1) = 0 := by
    rw [List.count_eq_zero]
    simp
  simp only [Function.comp_apply,X_mul_pderiv_monomial,expo_apply,List.count_append,
    count_letters,hj,↓reduceIte,times_eq,nsmul_eq_mul,h,zero_add]

theorem scaled_emit (hc : Isolates c (σ α)) {L : List Fr} {P : Polynomial K}
    (hd : Describes σ (σ α) L P) (a : ℤ) (k : ℕ) (hk : k < L.length) :
    (emit c (dataAt (L.map (mulF (intF a))) k)).eval α =
      (a : K) * (emit c (dataAt L k)).eval α := by
  have hr := hd.2 ⟨k,hk⟩
  have hr' := readMul (readInt a) hr
  apply σ.injective
  rw [map_mul,map_intCast,cast_coeff,cast_coeff]
  simpa [dataAt,hk] using
    (show (emit c (mulF (intF a) (L.get ⟨k,hk⟩))).eval (σ α) =
      (a : ℂ) * (emit c (L.get ⟨k,hk⟩)).eval (σ α) by
        rw [(emit_spec hc hr').1,(emit_spec hc hr).1])

theorem row_scaled (hc : Isolates c (σ α)) (h : Carries σ (σ α) g x t p b)
    {i : ℕ} (hi : i ∈ x.2.1) (e : List ℤ) :
    readP α (termsAt c (multiply x.2.1 t e) r i) =
      C (weight e i : K) * readP α (termsAt c t r i) := by
  have hl : line (multiply x.2.1 t e) i =
      ((line t i).1,(line t i).2.map (mulF (intF (weight e i)))) := line_spec hi _
  have he : letters (multiply x.2.1 t e) r i = letters t r i := by
    simp only [letters,atAxis,hl]
  have hd := (h.2.2 i (List.mem_toFinset.mpr hi)).2.2
  simp only [termsAt,readP,List.map_map,hl,he,List.length_map]
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp_apply,C_mul_monomial,scaled_emit hc hd _ k (List.mem_range.mp hk)]

theorem euler_identity (hc : Isolates c (σ α)) (h : Carries σ (σ α) g x t p b)
    (hm : 1 < x.2.1.toFinset.card) :
    let j := pivotAxis x.2.1 t r
    let w := pair c x t r
    j < r ∧ readP α w.2 = X (j+1) * pderiv (j+1) (readP α w.1) := by
  intro j w
  let e := weights x.2.1 t r
  let u := translate x.2.1 t r
  obtain ⟨hj,hw,_⟩ := weights_spec h hm
  have ht := (translation h).1
  refine ⟨hj,?_⟩
  change readP α (encodeGrid c (diff x e).2.1 (multiply x.2.1 u e) r) =
    X (j+1) * pderiv (j+1) (readP α (encodeGrid c x.2.1 u r))
  rw [read_grid,read_grid,map_sum,Finset.mul_sum]
  have hrow (i : ℕ) (hi : i ∈ x.2.1.toFinset) :
      X (j+1) * pderiv (j+1) (readP α (termsAt c u r i)) =
        C (weight e i : K) * readP α (termsAt c u r i) := by
    have hi' := List.mem_toFinset.mp hi
    have hax : atAxis u i j = weight e i := by
      rw [atAxis,show line u i = ((List.range r).map (shifted x.2.1 t i),(line t i).2) from
        line_spec hi' _,show weight e i = shifted x.2.1 t i j from hw i hi']
      simp [R31Finite57.coord,show j < r from hj]
    have pos : 0 ≤ weight e i := (hw i hi').symm ▸ (lowest _ _ j h.1).1 i hi'
    rw [euler_row α c u i hj,hax,nsmul_eq_mul]
    have eq : (weight e i : K) = ((weight e i).natAbs : K) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg pos]
    rw [eq,map_natCast]
  rw [Finset.sum_congr rfl hrow]
  have hsub : (diff x e).2.1.toFinset ⊆ x.2.1.toFinset :=
    fun _ hi => List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
  refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
  · exact Finset.sum_congr rfl fun i hi => row_scaled hc ht (List.mem_toFinset.mp (hsub hi)) e
  · intro i hi hn
    have hz : weight e i = 0 := by
      by_contra hne
      exact hn (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hi,by simp [keep,hne]⟩))
    simp [hz]

theorem transverse (α : K) (r : ℕ) {p : Poly} (h : Good r p) :
    pderiv (r+1) (readP α (R31Realize58.graphWord r p)) = 1 := by
  have hh : pderiv (r+1) (readP α p) = 0 := by
    rw [readP,map_list_sum]
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    have hn : r+1 ∉ t.1 := fun he => (Nat.not_succ_le_self r) ((h t ht).1 _ he)
    rw [pderiv_monomial,expo_apply,List.count_eq_zero.mpr hn,Nat.cast_zero,mul_zero,monomial_zero]
  change pderiv (r+1) (readP α (p ++ atom (r+1))) = 1
  rw [read_append,read_atom,map_add,hh,pderiv_X_self,zero_add]


/-- Input to the remaining geometric construction. No reference to a returned recipe. -/
structure InputData (σ : K →+* ℂ) (α : K) (q : Request) [NumberField K] : Prop where
  admiss : admissible q = true
  isolated : Isolates (fieldQ q) (σ α)
  primitive : q.2.1.Represents α
  guards : Guards q
  boundedGraph : Fits (dimQ q) (graphP q)
  basis : ∃ (n r : ℕ) (u : Fin n → Kˣ) (g : Fin r → Kˣ),
    FreeWords u ∧ Based (σ α) q.1.2.2.1 σ u ∧ FreeWords g ∧ Based (σ α) q.1.2.2.2.2.1 σ g ∧
    0 < r ∧ dimQ q = r+2 ∧ Good r q.2.2.2.1.1 ∧ Good r q.2.2.2.1.2 ∧
    graphP q = R31Realize58.graphWord r q.2.2.2.1.1 ∧
    (∀ (z : Fin (r+1) → K) (t : K), (graphP q).eval α (R31Realize58.grid z t) =
      q.2.2.2.1.1.eval α (List.ofFn z) + t) ∧
    pderiv (r+1) (readP α (graphP q)) = 1 ∧
    ∃ j < r, readP α q.2.2.2.1.2 = X (j+1) * pderiv (j+1) (readP α q.2.2.2.1.1)

theorem graph_fits {q : Request} (hd : dimQ q = r+2) (hf : Good r q.2.2.2.1.1) :
    Fits (dimQ q) (graphP q) := by
  intro a ha
  rw [graphP,shiftP,atom] at ha
  rcases List.mem_append.mp ha with ha|ha
  · exact ⟨fun i hi => by have := (hf a ha).1 i hi; omega,(hf a ha).2⟩
  · have he : a = ([dimQ q - 1],[(1,1)]) := List.mem_singleton.mp ha
    simp [he,hd]

theorem request_input {f : Solver} {a : State} (req : Required f a) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K),
      InputData σ α (ask a) := by
  have had := (preconditions req).1
  obtain ⟨_,hn,K,hK,hN,σ,α,z,c,o,n,u,V,v,p,b,G,r,g,hf,hx,_⟩ := req
  have hσ := hf.1.2.1
  subst z
  obtain ⟨hm,hd,h1,h2,_⟩ := ask_spec hf.1 hx hn
  change (ask a).2.1 = minimal c at hm
  change dimQ (ask a) = r+2 at hd
  change Good r (ask a).2.2.2.1.1 at h1
  change Good r (ask a).2.2.2.1.2 at h2
  have hc : fieldQ (ask a) = c := hx.1
  have ho : (ask a).1.2.2.1 = o := hx.2.1
  have hu := hf.1.2.2.2.1
  have hamb := hf.2.2.2.2.2
  have hg := hx.2.2.2.2.1
  have hb := hx.2.2.2.2.2.1
  have hfit := graph_fits hd h1
  have ht : graphP (ask a) = R31Realize58.graphWord r (ask a).2.2.2.1.1 := by
    rw [graphP,shiftP,hd]
    rfl
  refine ⟨K,hK,hN,σ,α,had,hc.symm ▸ hf.1.1,hm.symm ▸ hf.2.2.2.2.1,?_,hfit,?_⟩
  · refine ⟨hm.symm ▸ (minimal_spec hf.1.1).2.1,?_,?_,fun t h => (hfit t h).2,
      fun t h => (h2 t h).2⟩
    · rw [original,hc,ho]
      exact hf.2.1
    · rw [current,hc]
      exact (separated σ g hg hf.1.1 hb).1
  refine ⟨n,r,u,g,hamb,ho.symm ▸ hu,hg,hb,R31Realize58.rank_positive hx hn,hd,h1,h2,ht,
    ?_,?_,?_⟩
  · rw [ht]
    exact R31Realize58.graph_eval h1 α
  · rw [ht]
    exact transverse _ _ h1
  have hh := hx.2.2.2.2.2.2.2.1
  obtain ⟨hj,hE⟩ := euler_identity hf.1.1 hh (many hh.1 hn)
  refine ⟨_,hj,?_⟩
  change readP α (pair a.2.1 a.1 a.2.2.2.2.2.2 a.2.2.2.2.1.length).2 =
    _ * pderiv _ (readP α (pair a.2.1 a.1 a.2.2.2.2.2.2 a.2.2.2.2.1.length).1)
  rw [hx.1,hb.1]
  exact hE

/-- A common twist and a projective graph with principal neighborhoods.
    Neither unit identity for the Segre columns is an input. -/
structure Projected (α : K) (q : Request) (s : Spec) : Prop where
  columns : s.1.1 ≠ []
  sections : ∀ p ∈ s.1.1 ++ s.2.1, Fits (dimQ q+1) p
  equations : ∀ p ∈ s.1.2, Fits (widthQ q s) p ∧ ∀ t ∈ p, t.1.length = degreeP p
  free : Generates α [torusEq q] s.1.1
  closed : AllZero α [torusEq q] (s.1.2.map (substP (fieldQ q) (embedP q s)))
  charts : ∀ v ∈ pivots q s, PivotData α q s v

theorem compile [NumberField K] (hi : InputData σ α q) (hp : Projected α q s) :
    Algebraic q := by
  obtain ⟨h1,h2⟩ := torus_contact hi.isolated hi.boundedGraph (s := s) hp.free
  exact from_presentation hi.isolated hi.primitive.2 hi.guards
    (s := s) ⟨hp.columns,hp.sections,hp.equations,h1,h2,hp.closed,hp.charts⟩

/-- It suffices to resolve one primitive interpretation, selected before any search. -/
def Realizable (q : Request) :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K),
    InputData σ α q ∧ ∃ s, Projected α q s

def Resolution := ∀ f : Solver, Partrec f → Positive f → ∀ a, Required f a → Realizable (ask a)

theorem hc (resolve : Resolution) :
    ∀ f : Solver, Partrec f → Positive f → ∀ a, Required f a → Algebraic (ask a) := by
  intro f hf hs a req
  obtain ⟨_,_,_,_,_,hi,s,hp⟩ := resolve f hf hs a req
  exact compile hi hp

theorem accepted (resolve : Resolution) (f : Solver) (hf : Partrec f) (hs : Positive f)
    (a : State) (req : Required f a) :
    ∃ h ∈ service (ask a), Equations (ask a) h :=
  terminates ((certification_iff req).mpr (hc resolve f hf hs a req))

theorem selected_data (resolve : Resolution) (f : Solver) (hf : Partrec f) (hs : Positive f)
    (a : State) (req : Required f a) :
    let q := ask a
    ∃ h ∈ service q, Equations q h ∧ ∃ u : Cert, verify q u = true ∧ h = extract q u ∧
      fill q h = R31Graph57.Request.data (minimal a.2.1) (dimQ q)
        (positives q u.1.1) (negatives q u.1.1) (embedP q u.1.1) (forms q u.1.1)
        (primeGuard q u.1.1 u.2.1) (dim a.2.1) a.1.2.2.1
        (R31Query57.allowance a.2.1 a.2.2.1 a.2.2.2.2.1) := by
  obtain ⟨h,hh,he⟩ := accepted resolve f hf hs a req
  obtain ⟨u,hu,rfl⟩ := he
  exact ⟨_,hh,⟨u,hu,rfl⟩,u,hu,rfl,actual_data a u⟩

theorem moving_input (f : Solver) (M : ℕ) :
    Required f (seedState (Moving.datum M) 0) ∧
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K),
      InputData σ α (ask (seedState (Moving.datum M) 0)) :=
  ⟨live_request f M,request_input (live_request f M)⟩

theorem moving_result (resolve : Resolution) (f : Solver) (hf : Partrec f)
    (hs : Positive f) (M : ℕ) :
    ∃ h ∈ service (ask (seedState (Moving.datum M) 0)),
      Equations (ask (seedState (Moving.datum M) 0)) h :=
  accepted resolve f hf hs _ (live_request f M)

theorem solver_interface : solveSpec ↔ ∃ f : Solver, Partrec f ∧ Positive f := positive_iff


/- A boundary obstruction on actual roots. At M>0 an unmodified toric model
   leaves a collision of the two smooth components t=0 and g=0. -/
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity

def mon (w : Words) : RingP ℂ := (w.map X).prod

theorem actual_row {z : ℂ} (hc : Isolates c z) (t : Grid) (i r : ℕ)
    (Q : Polynomial ℂ) (hd : Q.natDegree < (line t i).2.length)
    (hw : ∀ k < (line t i).2.length, ∃ a, (line t i).2[k]? = some a ∧ Reads z a (Q.coeff k)) :
    readP z (termsAt c t r i) =
      Polynomial.eval₂RingHom C (X 0) Q * mon (letters t r i) := by
  rw [readP,termsAt,List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    Q.as_sum_range_C_mul_X_pow' hd,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨a,ha,hr⟩ := hw k (Finset.mem_range.mp hk)
  have he : (emit c (dataAt (line t i).2 k)).eval z = Q.coeff k := by
    rw [dataAt,ha]
    exact (emit_spec hc hr).1
  have e1 : Polynomial.eval₂RingHom (C : ℂ →+* RingP ℂ) (X 0) (Polynomial.C (Q.coeff k)) =
      C (Q.coeff k) := Polynomial.eval₂_C _ _
  have e2 : Polynomial.eval₂RingHom (C : ℂ →+* RingP ℂ) (X 0) Polynomial.X =
      X 0 := Polynomial.eval₂_X _ _
  simp only [Function.comp_apply,word_eval,List.map_append,List.prod_append,times_eq,
    List.map_replicate,List.prod_replicate,he,map_mul,map_pow,e1,e2,mon,mul_assoc]

def movingQ (M : ℕ) := ask (seedState (Moving.datum M) 0)

theorem line_translate (S : List ℕ) (t : Grid) (r i : ℕ) (hi : i ∈ S) :
    (line (translate S t r) i).2 = (line t i).2 := by rw [R31Successors57.translate,line_spec hi]

theorem line_get {t : Grid} {i : ℕ} {row : List ℤ × List Fr} (h : t[i]? = some row) :
    line t i = row := by rw [line,h]; rfl

theorem moving_rows (M : ℕ) (d : Datum) (hl : live d = true)
    (hm : Presented d (Example.bases Moving.P) (Moving.polys Moving.P M)) :
    let I := (Encode.dom (obtainTicket d).1).toFinset
    let t := (chart d 0).2
    ∃ z, Isolates (obtainTicket d).2.1 z ∧ I.card ≤ 2 ∧
      ∀ i ∈ I, ∀ r, readP z (termsAt (obtainTicket d).2.1
        (translate (Encode.dom (obtainTicket d).1) t r) r i) =
          C (Moving.P : ℂ) * (X 0 - C (M : ℂ)) *
            mon (letters (translate (Encode.dom (obtainTicket d).1) t r) r i) := by
  intro I t
  obtain ⟨z,β,Q,hr⟩ := extracted hl
  obtain ⟨e,he⟩ := same_form hm hr.1
  obtain ⟨u,hu,hpu⟩ := live_pivot hl hr
  obtain ⟨_,_,_,_,_,ht,_⟩ := chart_spec hl hr u hu hpu 0
  have hs : I = (dominantIndices β).image Fin.val := selected_indices hr
  have hsize : Fintype.card (Fin (obtainTicket d).1.length) = 2 :=
    (Fintype.card_congr e).symm.trans (Fintype.card_fin 2)
  refine ⟨z,hr.2.2.1,?_,?_⟩
  · rw [hs]
    exact Finset.card_image_le.trans (Finset.card_le_univ _ |>.trans hsize.le)
  intro i hi r
  have hi' := List.mem_toFinset.mp hi
  rw [hs] at hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨row,hrw,_,hlen,hcode⟩ := ht j
  let grid := translate (Encode.dom (obtainTicket d).1) t r
  have hline : (line grid j.val).2 = row.2 := by
    exact (line_translate _ t r _ hi').trans (congrArg Prod.snd (line_get hrw))
  have hd : (Q j).natDegree < (line grid j.val).2.length := by
    rw [hline,hlen]
    exact (Finset.single_le_sum (f := fun i => (Q i).natDegree+1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (sampled hr.1).2.2.2.2.1
  have hw : ∀ k < (line grid j.val).2.length, ∃ a, (line grid j.val).2[k]? = some a ∧
      Reads z a ((Q j).coeff k) := by
    rw [hline,hlen]
    simpa only [pow_zero,map_one,one_mul] using hcode
  rw [actual_row hr.2.2.1 _ _ _ (Q j) hd hw]
  congr 1
  have hQ := (he (e.symm j)).2.symm
  rw [e.apply_symm_apply] at hQ
  rw [hQ,Moving.polys,map_sub,map_mul]
  change Polynomial.eval₂ C (X 0) (Polynomial.C (Moving.P : ℂ)) *
      Polynomial.eval₂ C (X 0) Polynomial.X -
      Polynomial.eval₂ C (X 0) (Polynomial.C ((Moving.P*M : ℕ) : ℂ)) = _
  rw [Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_C,Nat.cast_mul,map_mul,mul_sub]

theorem factor_at (f : Solver) (M : ℕ) (a : State) (req : Required f a)
    (rows : ∃ z, Isolates (fieldQ (ask a)) z ∧ a.1.2.1.toFinset.card ≤ 2 ∧
      ∀ i ∈ a.1.2.1.toFinset, ∀ r, readP z (termsAt (fieldQ (ask a))
        (translate a.1.2.1 a.2.2.2.2.2.2 r) r i) =
          C (Moving.P : ℂ) * (X 0 - C (M : ℂ)) *
            mon (letters (translate a.1.2.1 a.2.2.2.2.2.2 r) r i)) :
    ∃ (z : ℂ) (j : ℕ) (u w : Words), Isolates (fieldQ (ask a)) z ∧
      j+1 < dimQ (ask a)-1 ∧
      (∀ k ∈ u ++ w, 0 < k ∧ k < dimQ (ask a)-1) ∧
      u.count (j+1) = 0 ∧ 0 < w.count (j+1) ∧
      readP z (ask a).2.2.2.1.1 =
        C (Moving.P : ℂ) * (X 0 - C (M : ℂ)) * (mon u + mon w) := by
  obtain ⟨_,hn,K,hK,hN,σ,α,z,c,o,n,u,V,v,p,b,G,r,g,_hf,hx,_⟩ := req
  have h := hx.2.2.2.2.2.2.2.1
  let t := a.2.2.2.2.2.2
  let S := a.1.2.1
  let j := pivotAxis S t r
  obtain ⟨hj,hw,⟨i,hi,h0⟩,k,hk,h1⟩ := weights_spec h (many h.1 hn)
  have hne : i ≠ k := by rintro rfl; contradiction
  obtain ⟨z',hc,hcard,hrow⟩ := rows
  have hs : S.toFinset = {i,k} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (List.mem_toFinset.mpr hi)
        (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hk))
    · rw [Finset.card_pair hne]
      exact hcard
  let L := fun i => letters (translate S t r) r i
  have hj' : j < r := hj
  have hlen : a.2.2.2.2.1.length = r := hx.2.2.2.2.2.1.1
  have hd : dimQ (ask a) = r + 2 := congrArg (· + 2) hlen
  have count (i : ℕ) (hi : i ∈ S) : (L i).count (j+1) = (weight (weights S t r) i).natAbs := by
    rw [show L i = letters (translate S t r) r i from rfl,count_letters,ite_eq_left hj',
      atAxis,R31Successors57.translate,line_spec hi,show weight (weights S t r) i = shifted S t i j from hw i hi]
    simp [R31Finite57.coord,hj']
  refine ⟨z',j,L i,L k,hc,by omega,?_,?_,?_,?_⟩
  · have bound (d m : ℕ) (hm : m ∈ L d) : 0 < m ∧ m < dimQ (ask a)-1 := by
      obtain ⟨l,hl,hh⟩ := List.mem_flatMap.mp hm
      rw [times_eq] at hh
      have he := (List.mem_replicate.mp hh).2
      have hl' := List.mem_range.mp hl
      omega
    exact fun m hm => (List.mem_append.mp hm).elim (bound i m) (bound k m)
  · rw [count _ hi,show weight (weights S t r) i = 0 from h0]
    rfl
  · rw [count _ hk]
    exact Int.natAbs_pos.mpr h1
  · change readP z' (encodeGrid (fieldQ (ask a)) S (translate S t a.2.2.2.2.1.length)
      a.2.2.2.2.1.length) = _
    have eq (d) (hd : d ∈ S) : readP z' (termsAt (fieldQ (ask a)) (translate S t r) r d) =
        C (Moving.P : ℂ) * (X 0 - C (M : ℂ)) * mon (L d) :=
      hrow d (List.mem_toFinset.mpr hd) r
    rw [hlen,read_grid,hs,Finset.sum_pair hne,eq i hi,eq k hk,mul_add]


theorem move_ident (d : Datum) :
    (fieldQ (ask (seedState d 0))) = (obtainTicket d).2.1 ∧
    (seedState d 0).1.2.1 = Encode.dom (obtainTicket d).1 ∧
    (seedState d 0).2.2.2.2.2.2 = (chart d 0).2 := ⟨rfl,rfl,rfl⟩

theorem moving_factor (f : Solver) (M : ℕ) :
    ∃ (z : ℂ) (j : ℕ) (u w : Words), Isolates (fieldQ (movingQ M)) z ∧
      j+1 < dimQ (movingQ M)-1 ∧
      (∀ k ∈ u ++ w, 0 < k ∧ k < dimQ (movingQ M)-1) ∧
      u.count (j+1) = 0 ∧ 0 < w.count (j+1) ∧
      readP z (movingQ M).2.2.2.1.1 =
        C (Moving.P : ℂ) * (X 0 - C (M : ℂ)) * (mon u + mon w) :=
  by
    refine factor_at f M (seedState (Moving.datum M) 0) (live_request f M) ?_
    obtain ⟨hc,hS,ht⟩ := move_ident (Moving.datum M)
    rw [hc,hS,ht]
    exact moving_rows M _ (Moving.witness M).1 (Moving.presentation M)

theorem specialized (a : ℕ → ℂ) (j : ℕ) (z : ℂ) (u : Words)
    (h : ∀ k ∈ u, a k = if k = j then z else 1) :
    MvPolynomial.eval a (mon u) = z ^ u.count j := by
  induction u with
  | nil => simp [mon]
  | cons k u ih =>
    have hk := h k List.mem_cons_self
    change MvPolynomial.eval a (X k * mon u) = _
    rw [map_mul,eval_X,hk,ih (fun i hi => h i (List.mem_cons_of_mem _ hi)),List.count_cons]
    by_cases he : k = j
    · simp [he,pow_succ']
    · simp [he]

theorem moving_tangent (f : Solver) (M : ℕ) (hM : 0 < M) :
    let q := movingQ M
    let d := dimQ q - 1
    Required f q.1 ∧ ∃ (z : ℂ) (a : ℕ → ℂ), Isolates (fieldQ q) z ∧
      (∀ i < d, a i ≠ 0) ∧ a d = 0 ∧ MvPolynomial.eval a (readP z (graphP q)) = 0 ∧
      ∀ i, MvPolynomial.eval a (pderiv i (readP z (graphP q))) =
        MvPolynomial.eval a (pderiv i (X d)) := by
  intro q d
  obtain ⟨z,j,u,w,hc,hj,huv,hu,hw,he⟩ := moving_factor f M
  obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hw
  have hn : ζ ≠ 0 := by
    intro h
    rw [h,zero_pow hw.ne'] at hζ
    exact (neg_ne_zero.mpr one_ne_zero) hζ.symm
  let a := fun i : ℕ => if i = d then (0 : ℂ) else if i = 0 then (M : ℂ)
    else if i = j+1 then ζ else 1
  have hj' : j+1 < d := hj
  have hz : a 0 = (M : ℂ) := by simp [a,show 0 ≠ d by omega]
  have hd : a d = 0 := by simp [a]
  have hv (k) (hk : k ∈ u ++ w) : a k = if k = j+1 then ζ else 1 := by
    have hh := huv k hk
    simp only [a,ite_eq_right (show k ≠ d from hh.2.ne),ite_eq_right hh.1.ne']
  have hb : MvPolynomial.eval a (mon u + mon w) = 0 := by
    rw [map_add,specialized a (j+1) ζ u (fun _ h => hv _ (List.mem_append_left _ h)),
      specialized a (j+1) ζ w (fun _ h => hv _ (List.mem_append_right _ h)),hu,pow_zero,hζ,
      add_neg_cancel]
  have hX : MvPolynomial.eval a (X 0 - C (M : ℂ)) = 0 := by simp [hz]
  have hg : readP z (graphP q) =
      C (Moving.P : ℂ) * (X 0 - C (M : ℂ)) * (mon u + mon w) + X d := by
    rw [graphP,shiftP,read_append,read_atom]
    exact congrArg (· + X d) he
  refine ⟨live_request f M,z,a,hc,?_,hd,?_,?_⟩
  · intro i hi
    have hp : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    simp only [a,ite_eq_right hi.ne]
    split
    · exact hp
    · split
      · exact hn
      · exact one_ne_zero
  · rw [hg,map_add,map_mul,hb,mul_zero,eval_X,hd,zero_add]
  · intro i
    rw [hg,map_add,Derivation.leibniz]
    simp only [smul_eq_mul,map_add,map_mul,hb,hX,mul_zero,zero_mul,zero_add]

/-- Even the first powered test cannot be dropped on a vertical component. -/
theorem vertical (hc : Isolates (fieldQ q) (σ α)) (J : Ideal (RingP K)) (hJ : J.IsPrime)
    (h : ideal α (boundary q v :: siteI q s v l) ≤ J)
    (he : readP α (reducedP q l) ∉ J) (n : ℕ) :
    ¬ Holds α (boundary q v :: siteI q s v l,power (fieldQ q) (reducedP q l) (n+1)) := by
  intro hh
  have hp : readP α (power (fieldQ q) (reducedP q l) (n+1)) ∈ J := h hh
  rw [read_pow hc] at hp
  exact he (hJ.mem_of_pow_mem _ hp)

/-- X is in the radical of (X²) but the first power fails. -/
theorem short_power :
    let I := Ideal.span ({(X 0 : RingP ℚ)^2} : Set (RingP ℚ))
    (X 0 : RingP ℚ) ^ 2 ∈ I ∧ (X 0 : RingP ℚ) ∉ I := by
  intro I
  refine ⟨Ideal.subset_span (Set.mem_singleton _),?_⟩
  intro h
  obtain ⟨p,hp⟩ := Ideal.mem_span_singleton.mp h
  have hX : (X 0 : RingP ℚ) ≠ 0 := X_ne_zero _
  rw [pow_two,mul_assoc] at hp
  have he : (1 : RingP ℚ) = X 0 * p := mul_left_cancel₀ hX ((mul_one _).trans hp)
  have hz := congrArg (MvPolynomial.eval (fun _ : ℕ => (0 : ℚ))) he
  simp at hz

theorem missing_pivot (f : Solver) (M : ℕ) (u : Cert)
    (h : u.1.2.length + 1 = (pivots (movingQ M) u.1.1).length) :
    Required f (movingQ M).1 ∧ verify (movingQ M) u = false :=
  ⟨live_request f M,reject_omission (by omega)⟩

/-- A legal pair of ordered tests on every actual request. The target contains
    a repeated letter, an arbitrary variable, and the coefficient 1/2. -/
theorem legal_tape {f : Solver} {a : State} (req : Required f a) (m : ℕ) :
    let ts : List R31Recipes58.Task := [([atom 0,atom 0],[([0,0,m],[(1,2)])]),
      ([unitP],unitP)]
    ∃ w : Tape, (∀ p ∈ w.flatMap id, Clear p) ∧ ts.length = w.length ∧
      ∀ i < ts.length, Combination (fieldQ (ask a)) (ts[i]?.getD ([],[])) (w[i]?.getD []) := by
  obtain ⟨K,hK,hN,σ,α,hi⟩ := request_input req
  intro ts
  apply tape hi.isolated hi.primitive.2
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · apply (cons_ideal α (atom 0) [atom 0] _).mpr
    refine ⟨C ((1:K)/2) * X 0 * X m,0,zero_mem _,?_⟩
    change readP α [([0,0,m],[(1,2)])] = _ * readP α (atom 0) + 0
    rw [read_atom]
    simp only [readP,List.sum_singleton,word_eval,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,Coeff.eval,List.foldr_cons,List.foldr_nil]
    norm_num
    ring
  · obtain rfl := List.mem_singleton.mp ht
    exact gen α List.mem_cons_self

/-- The two local blowup charts of t(t+AB), with the scalar included in B.
    Each tuple is (equation, reduced product, reverse multiplier). -/
theorem blowup_charts {R : Type} [CommRing R] (A B t s a : R) :
    let E := A * s * (s+B)
    let E' := t * (1+a*B)
    (A*s)*(A*s+A*B) = A * E ∧ E^2 = (A*s)*(A*s+A*B) * (s*(s+B)) ∧
    t*(t+(t*a)*B) = t * E' ∧ E'^2 = t*(t+(t*a)*B) * (1+a*B) ∧
    (1+a*B) - a*B = 1 := by
  dsimp only
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem empty_pivot {base : Polys} (h : (1 : RingP K) ∈ ideal α base) :
    (1 : RingP K) ∈ coverIdeal α base [] := h

end R31Atlas59
