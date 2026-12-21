import R31Atlas59

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Resolve60
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 MvPolynomial

variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v : Pivot} {l : Site}

/- Work in a common generic field. Only the specified subrings are allowed
   as rings of regular functions. -/
def away (R : Subring F) (h : F) := Subring.closure (insert h⁻¹ (R : Set F))

theorem remove_pole {R : Subring F} {h x : F} (hh : h ∈ R) (hne : h ≠ 0)
    (hx : x ∈ away R h) : ∃ k : ℕ, ∀ n ≥ k, h ^ n * x ∈ R := by
  let S : Subring F := {
    carrier := {y | ∃ k : ℕ, ∀ n ≥ k, h ^ n * y ∈ R}
    one_mem' := ⟨0,fun n _ => by simpa using R.pow_mem hh n⟩
    zero_mem' := ⟨0,fun n _ => by simp⟩
    neg_mem' := by
      rintro a ⟨i,hi⟩
      exact ⟨i,fun n hn => by rw [mul_neg]; exact R.neg_mem (hi n hn)⟩
    add_mem' := by
      rintro a b ⟨i,hi⟩ ⟨j,hj⟩
      refine ⟨max i j,fun n hn => ?_⟩
      rw [mul_add]
      exact R.add_mem (hi n (le_trans (le_max_left _ _) hn)) (hj n (le_trans (le_max_right _ _) hn))
    mul_mem' := by
      rintro a b ⟨i,hi⟩ ⟨j,hj⟩
      refine ⟨i+j,fun n hn => ?_⟩
      rw [show h^n * (a*b) = h^i * a * (h^(n-i) * b) by
        rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (by omega : i ≤ n)]]
      exact R.mul_mem (hi i le_rfl) (hj _ (by omega)) }
  suffices away R h ≤ S from this hx
  apply Subring.closure_le.mpr
  rintro y (rfl|hy)
  · refine ⟨1,fun n hn => ?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [pow_succ,mul_assoc,mul_inv_cancel₀ hne,mul_one]
    exact R.pow_mem hh m
  · exact ⟨0,fun n _ => R.mul_mem (R.pow_mem hh n) hy⟩

/-- A local frame and a homogeneous principal neighborhood. The frame
    multiplier is measured relative to the common torus frame. -/
structure Patch (F : Type) [Field F] where
  R : Subring F
  u : F
  δ : F
  h : F
  d : ℕ
  hu : u ≠ 0
  hδ : δ ≠ 0
  hh : h ≠ 0

def tag (i j : Patch F) := i.h / j.u ^ i.d
def valueAt (j : Patch F) (n : ℕ) (x : F) := j.δ * x / j.u ^ n

structure Compatible (T : Subring F) (L : List (Patch F)) : Prop where
  tu : ∀ i ∈ L, i.u ∈ T
  th : ∀ i ∈ L, i.h ∈ T
  tor : ∀ i ∈ L, i.δ⁻¹ ∈ away T i.h
  coord : ∀ i ∈ L, ∀ j ∈ L, i.u / j.u ∈ j.R
  reg : ∀ i ∈ L, ∀ j ∈ L, tag i j ∈ j.R
  overlap : ∀ i ∈ L, ∀ j ∈ L, j.δ / i.δ ∈ away j.R (tag i j)

/-- Globalize each local frame and then pad with its own pivot to one
    degree. Even a disconnected list of charts gets a single twist. -/
theorem twist {T : Subring F} {L : List (Patch F)} (c : Compatible T L) :
    ∃ n : ℕ, ∀ i ∈ L, ∃ x ∈ T, (∀ j ∈ L, valueAt j n x ∈ j.R) ∧
      ∃ k : ℕ, valueAt i n x = tag i i ^ k := by
  let P := fun (i : Patch F) (n : ℕ) => ∃ x ∈ T,
    (∀ j ∈ L, valueAt j n x ∈ j.R) ∧ ∃ k : ℕ, valueAt i n x = tag i i ^ k
  suffices ∃ k, ∀ n ≥ k, ∀ i ∈ L, P i n by
    obtain ⟨n,hn⟩ := this
    exact ⟨n,hn n le_rfl⟩
  apply bounded L P
  intro i hi
  obtain ⟨a,ha⟩ := remove_pole (c.th i hi) i.hh (c.tor i hi)
  obtain ⟨b,hb⟩ := bounded L (fun j r => tag i j ^ r * (j.δ / i.δ) ∈ j.R)
    (fun j hj => remove_pole (c.reg i hi j hj) (div_ne_zero i.hh (pow_ne_zero _ j.hu))
      (c.overlap i hi j hj))
  let k := max a b
  refine ⟨i.d*k,fun n hn => ?_⟩
  let x := i.h^k * i.δ⁻¹ * i.u^(n-i.d*k)
  have eq (j : Patch F) :
      valueAt j n x = tag i j ^ k * (j.δ / i.δ) * (i.u / j.u)^(n-i.d*k) := by
    unfold valueAt tag x
    rw [div_pow,div_pow,← pow_mul]
    conv_lhs => rhs; rw [show j.u^n = j.u^(i.d*k) * j.u^(n-i.d*k) by
      rw [← pow_add,Nat.add_sub_of_le hn]]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  refine ⟨x,T.mul_mem (ha k (le_max_left _ _)) (T.pow_mem (c.tu i hi) _),?_,k,?_⟩
  · intro j hj
    rw [eq]
    exact j.R.mul_mem (hb k (le_max_right _ _) j hj) (j.R.pow_mem (c.coord i hi j hj) _)
  · rw [eq,div_self i.hδ,div_self i.hu,one_pow,mul_one,mul_one]

def finiteMap (τ : RingP K →+* F) (m : ℕ) : Small K m →+* F :=
  τ.comp (rename (Fin.val : Fin m → ℕ)).toRingHom

def reg (τ : RingP K →+* F) (m : ℕ) := (finiteMap τ m).range

theorem in_reg (τ : RingP K →+* F) {m i : ℕ} (hi : i < m) :
    τ (X i) ∈ reg τ m :=
  ⟨X (⟨i,hi⟩ : Fin m),by simp [finiteMap]⟩

theorem reg_prod {R : Subring F} {A : Type} {f : A → F} {a : List A}
    (ha : ∀ i ∈ a, f i ∈ R) : (a.map f).prod ∈ R := by
  induction a with
  | nil => simp
  | cons b a ih =>
    exact R.mul_mem (ha _ List.mem_cons_self) (ih (fun _ h => ha _ (List.mem_cons_of_mem _ h)))

theorem on_width {m : ℕ} {p : Poly} (hp : Fits m p) :
    ∃ x : Small K m, inc x = readP α p := by
  induction p with
  | nil => exact ⟨0,by simp [inc,R31Atlas59.readP]⟩
  | cons a p ih =>
    obtain ⟨x,hx⟩ := ih (fun _ h => hp _ (List.mem_cons_of_mem _ h))
    have hw (w : Words) (h : ∀ i ∈ w, i < m) :
        ∃ y : Small K m, inc y = (w.map X).prod := by
      induction w with
      | nil => exact ⟨1,by simp [inc]⟩
      | cons i w ih =>
        obtain ⟨y,hy⟩ := ih (fun _ ht => h _ (List.mem_cons_of_mem _ ht))
        exact ⟨X ⟨i,h i List.mem_cons_self⟩ * y,by simp [inc] at hy ⊢; exact hy⟩
    obtain ⟨y,hy⟩ := hw a.1 (hp a List.mem_cons_self).1
    refine ⟨C (a.2.eval α) * y + x,?_⟩
    change inc _ = monomial (expo a.1) _ + readP α p
    rw [word_eval,← hx,← hy]
    simp [inc]

def atT (τ : RingP K →+* F) (α : K) (p : Poly) := τ (readP α p)
def U (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec) (i : ℕ) :=
  atT τ α (getP (embedP q s) i)

def changeTwist (s : Spec) (extras : Polys) (n : ℕ) : Spec := (s.1,extras,n)

def relation (α : K) (q : Request) (s : Spec) (p : Poly) : Prop :=
  (Fits (widthQ q s) p ∧ ∀ t ∈ p, t.1.length = degreeP p) ∧
    Vanish α [torusEq q] (substP (fieldQ q) (embedP q s) p)

def Closure (α : K) (q : Request) (s : Spec) : Prop :=
  (∀ p ∈ s.1.2, relation α q s p) ∧
    ∀ p, relation α q s p → readP α p ∈ ideal α s.1.2

theorem scaled_words (τ : RingP K →+* F) (hc : Isolates (fieldQ q) (σ α))
    (n : ℕ) (w : Words) (hn : w.length = n) (Y : F) (R : Subring F)
    (hy : ∀ i ∈ w, U τ α q s i / Y ∈ R) :
    atT τ α (prodP (fieldQ q) (w.map (getP (embedP q s)))) / Y ^ n ∈
      R := by
  subst n
  unfold atT
  rw [read_prod hc,map_list_prod,List.map_map,List.map_map]
  change (w.map (U τ α q s)).prod / Y ^ w.length ∈ _
  suffices ∀ a : Words, (a.map (U τ α q s)).prod / Y ^ a.length =
      (a.map (fun i => U τ α q s i / Y)).prod by
    rw [this w]
    exact reg_prod hy
  intro a
  induction a with
  | nil => simp
  | cons b a ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ',← ih,mul_div_mul_comm]

theorem words_shape (m n : ℕ) (w : Words) (hw : w ∈ Nat.repeat (nextWords m) n [[]]) :
    w.length = n ∧ ∀ j ∈ w, j < m := by
  induction n generalizing w with
  | zero =>
    have : w = [] := List.mem_singleton.mp hw
    simp [this]
  | succ n ih =>
    change w ∈ nextWords m (Nat.repeat (nextWords m) n [[]]) at hw
    obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    obtain ⟨he,hj⟩ := ih _ ha
    simp [he,List.mem_range.mp (List.mem_filter.mp hi).1]
    exact hj

theorem embed_len (q : Request) (s : Spec) : (embedP q s).length = widthQ q s := by
  unfold widthQ embedP crossP
  induction s.1.1 with
  | nil => simp
  | cons b bs ih => simp [errorPlus,Nat.succ_mul,Nat.add_comm,Nat.add_assoc]

theorem prod_fits {m : ℕ} {p t : Poly} (hc : Isolates (fieldQ q) (σ α))
    (hp : Fits m p) (ht : Fits m t) : Fits m (mulP (fieldQ q) p t) := by
  intro a ha
  refine ⟨?_,clear_mul hc _ _ _ ha⟩
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  exact fun i hi => (List.mem_append.mp hi).elim ((hp u hu).1 i) ((ht b hb).1 i)

theorem embed_fit (hc : Isolates (fieldQ q) (σ α))
    (h : ∀ p ∈ s.1.1, Fits (dimQ q+1) p) :
    ∀ p ∈ embedP q s, Fits (dimQ q+1) p := by
  intro p hp
  obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hp
  obtain ⟨b,hb0,rfl⟩ := List.mem_map.mp hb
  apply prod_fits hc (h a ha)
  rcases List.mem_cons.mp hb0 with rfl|hb1
  · simp [Fits,unitP]
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb1
    simp [Fits,atom,(List.mem_range.mp hi).le]

theorem basic_fit [NumberField K] (hi : InputData σ α q) :
    ∀ p ∈ basics q, Fits (dimQ q+1) p := by
  obtain ⟨_,r,_,_,_,_,_,_,_,hd,_,hg,_⟩ := hi.basis
  intro p hp t ht
  simp only [basics,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact ⟨fun i h => Nat.lt_succ_of_lt ((hi.boundedGraph t ht).1 i h),(hi.boundedGraph t ht).2⟩
  · have he := List.mem_singleton.mp ht
    simp [he,hd]
  · exact ⟨fun i h => by have := (hg t ht).1 i h; omega,(hg t ht).2⟩

theorem neg_fit (hc : Isolates (fieldQ q) (σ α))
    (h : ∀ p ∈ s.1.1, Fits (dimQ q+1) p) :
    ∀ p ∈ negatives q s, Fits (dimQ q+1) p := by
  intro p hp
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
  have hlt := (words_shape _ _ _ hw).2
  clear hw hp
  induction w with
  | nil => change Fits _ unitP; simp [Fits,unitP]
  | cons i w ih =>
    have hi := hlt i List.mem_cons_self
    rw [← embed_len] at hi
    apply prod_fits hc _ (ih (fun _ hh => hlt _ (List.mem_cons_of_mem _ hh)))
    apply embed_fit hc h
    simp [getP,hi]

theorem read_back {τ ρ : RingP K →+* F}
    (hc : Isolates (fieldQ q) (σ α)) {p : Poly} (hp : Fits (dimQ q+1) p)
    (co : ∀ k : K, ρ (C k) = τ (C k))
    (bk : ∀ i < dimQ q + 1, ρ (readP α (getP (back q s v) i)) = τ (X i)) :
    ρ (readP α (substP (fieldQ q) (back q s v) p)) = atT τ α p := by
  rw [read_subst hc,atT,R31Atlas59.readP,map_list_sum,map_list_sum,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_apply,word_eval,map_mul,co,map_list_prod,List.map_map]
  congr 2
  exact List.map_congr_left (fun i hi => bk i ((hp t ht).1 i hi))

theorem pivot_bound (hv : v ∈ pivots q s) :
    v.1 < s.1.1.length ∧ v.2 < dimQ q+1 := by
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ⟨List.mem_range.mp hb,List.mem_range.mp hi⟩

theorem slot_lt {b i : ℕ} (hb : b < s.1.1.length) (hi : i < dimQ q+1) :
    slot q (b,i) < widthQ q s := by
  have := Nat.mul_le_mul_right (dimQ q+1) hb
  rw [Nat.succ_mul] at this
  unfold slot widthQ
  dsimp only
  omega

theorem at_slot (hv : v ∈ pivots q s) : slot q v < (embedP q s).length := by
  rw [embed_len]
  exact slot_lt (pivot_bound hv).1 (pivot_bound hv).2

structure Point (τ ρ : RingP K →+* F) (α : K) (q : Request) (s : Spec) (v : Pivot) : Prop where
  co : ∀ k : K, ρ (C k) = τ (C k)
  norm : ∀ i < widthQ q s, ρ (X i) * U τ α q s (slot q v) = U τ α q s i
  valid : v ∈ pivots q s
  hu : U τ α q s (slot q v) ≠ 0
  tor : τ (readP α (torusEq q)) = 0
  prod : ρ (readP α (inverseEq (fieldQ q) (divisorP q v) (widthQ q s+1))) = 0

/-- The inverse variable is for the full product, not for a graph form.
    Recover all n coordinates and the Laurent inverse using exactly that product. -/
theorem Point.backEq {τ ρ : RingP K →+* F} (pt : Point τ ρ α q s v)
    (hc : Isolates (fieldQ q) (σ α)) :
    ∀ i < dimQ q+1, ρ (readP α (getP (back q s v) i)) = τ (X i) := by
  let Y := ρ (readP α (y0 q v))
  let T := ρ (readP α (prodP (fieldQ q) (tailY q v)))
  let W := ρ (X (widthQ q s+1))
  have hp : Y * T * W = 1 := by
    have h := pt.prod
    rw [inverseEq,read_sub,read_mul hc,read_one,read_atom,map_sub,map_one,sub_eq_zero,
        divisorP,read_prod hc,List.map_cons,List.prod_cons,map_mul,map_mul] at h
    unfold T Y W
    rw [read_prod hc]
    exact h
  have ht : τ (productX K (dimQ q)) * τ (X (dimQ q)) = 1 := by
    have h := pt.tor
    rw [torusEq,read_sub,read_prod hc,read_one,List.map_map,List.range_succ,
      List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      map_sub,map_mul,map_one,sub_eq_zero] at h
    simp only [Function.comp_def,read_atom] at h
    exact h
  have hb := (pivot_bound pt.valid).1
  have hz : 0 < dimQ q + 1 := by omega
  have hY (j : ℕ) (hj : j < dimQ q) :
      ρ (X (slot q (v.1,j+1))) = Y * τ (X j) := by
    apply mul_right_cancel₀ pt.hu
    have a := pt.norm _ (slot_lt hb hz)
    have b := pt.norm _ (slot_lt hb (Nat.succ_lt_succ hj))
    unfold U at a b
    unfold atT at a b
    rw [column hc hb hz,coordP,mul_one] at a
    rw [column hc hb (Nat.succ_lt_succ hj),coordP,map_mul] at b
    unfold Y U atT
    rw [y0,read_atom,b,← a]
    ring
  have hT : T = Y ^ dimQ q * τ (productX K (dimQ q)) := by
    unfold T productX
    rw [read_prod hc,tailY,map_list_prod,map_list_prod,List.map_map,List.map_map,List.map_map]
    simp only [Function.comp_def,read_atom]
    have h := List.map_congr_left (l := List.range (dimQ q))
      (fun j hj => hY j (List.mem_range.mp hj))
    rw [h,List.prod_map_mul,List.map_const',List.prod_replicate,List.length_range]
  intro i hi
  have hlen : (tailY q v).length = dimQ q := by simp [tailY]
  by_cases hj : i < dimQ q
  · have hj' : i < (tailY q v).length := by rwa [hlen]
    rw [back,getP,List.getElem?_append_left (by simpa only [List.length_map] using hj'),
      List.getElem?_map,List.getElem?_eq_getElem hj']
    simp only [Option.map_some,Option.getD_some,read_mul hc,read_atom,map_mul]
    have ha : (tailY q v)[i] = atom (slot q (v.1,i+1)) := by simp [tailY]
    rw [ha,read_atom,hY i hj]
    change T * W * (Y * τ (X i)) = _
    linear_combination τ (X i) * hp
  · have he : i = dimQ q := by omega
    subst i
    rw [back,getP,List.getElem?_append_right (by rw [List.length_map,hlen])]
    simp only [List.length_map,hlen,tsub_self,List.getElem?_cons_zero,Option.getD_some,
      read_mul hc,read_pow hc,read_atom,map_mul,map_pow]
    change Y ^ (dimQ q+1) * W = _
    rw [hT] at hp
    rw [pow_succ']
    calc
      _ = Y * (Y ^ dimQ q * τ (productX K (dimQ q))) * W * τ (X (dimQ q)) := by
        rw [show ∀ a b c d : F, a * (b * c) * d * τ (X (dimQ q)) =
            a * b * d * (c * τ (X (dimQ q))) by intros; ring,ht,mul_one]
      _ = _ := by rw [hp,one_mul]

theorem forward_eval {τ ρ : RingP K →+* F} (pt : Point τ ρ α q s v)
    (hc : Isolates (fieldQ q) (σ α)) (h : ∀ p ∈ s.1.1, Fits (dimQ q+1) p)
    {i : ℕ} (hi : i < widthQ q s) :
    ρ (readP α (getP (forward q s v) i)) = U τ α q s i := by
  rw [← embed_len] at hi
  have hm := embed_fit hc h _ (List.getElem_mem hi)
  simpa [forward,getP,hi,U] using read_back hc hm pt.co (pt.backEq hc)

theorem inverse_from_point {τ ρ : RingP K →+* F} (pt : Point τ ρ α q s v)
    (hc : Isolates (fieldQ q) (σ α)) (h : ∀ p ∈ s.1.1, Fits (dimQ q+1) p)
    (hv : v ∈ pivots q s) (hk : RingHom.ker ρ ≤ ideal α (torusI q s v)) :
    AllZero α (torusI q s v) (roundTrip q s v) := by
  intro p hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply hk
  have hv' := at_slot hv
  rw [embed_len] at hv'
  rw [RingHom.mem_ker,read_sub,read_mul hc,read_atom,map_sub,map_mul,
      forward_eval pt hc h hv',forward_eval pt hc h (List.mem_range.mp hj),
      pt.norm _ (List.mem_range.mp hj),sub_self]

theorem segre_closed (hc : Isolates (fieldQ q) (σ α)) (cl : Closure α q s)
    (hv : v ∈ pivots q s) : AllZero α (baseI q s v) (rankOne q s v) := by
  intro p hp
  obtain ⟨⟨b,j⟩,hw,rfl⟩ := List.mem_map.mp hp
  obtain ⟨ha,hi⟩ := pivot_bound hv
  obtain ⟨hb,hj⟩ := pivot_bound hw
  let A := slot q (b,j)
  let B := slot q v
  let D := slot q (v.1,j)
  let E := slot q (b,v.2)
  let r : Poly := [([A,B],[(1,1)]),([D,E],[(-1,1)])]
  have h1 : A < widthQ q s := slot_lt hb hj
  have h2 : B < widthQ q s := slot_lt ha hi
  have h3 : D < widthQ q s := slot_lt ha hj
  have h4 : E < widthQ q s := slot_lt hb hi
  have hr : relation α q s r := by
    constructor
    · simp [r,Fits,degreeP,h1,h2,h3,h4]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [read_subst hc]
    have vpair : slot q v = slot q (v.1,v.2) := rfl
    have hr0 : (r.map fun t => C (t.2.eval α) * (t.1.map
        fun i => readP α (getP (embedP q s) i)).prod).sum = 0 := by
      simp only [r,A,B,D,E,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        List.prod_cons,List.prod_nil,Coeff.eval,List.foldr_cons,List.foldr_nil]
      rw [column hc hb hj,vpair,column hc ha hi,column hc ha hj,column hc hb hi]
      norm_num
      ring
    rw [hr0]
    exact zero_mem _
  have hr' : readP α r = X A * X B - X D * X E := by
    simp [R31Atlas59.readP,r,word_eval,Coeff.eval,sub_eq_add_neg]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (cons_ideal _ _ _ _).mpr
  refine ⟨-X A,readP α r,cl.2 _ hr,?_⟩
  rw [read_sub,read_sub,read_mul hc,read_atom,read_atom,read_atom,read_atom,read_one,hr']
  change X A - X D * X E = -X A * (X B - 1) + (X A * X B - X D * X E : RingP K)
  ring

def denom (q : Request) (s : Spec) (v : Pivot) (l : Site) :=
  prodP (fieldQ q) [frameJ q s l,power (fieldQ q) (y0 q v) (dimQ q),
    prodP (fieldQ q) (tailY q v),graphHom q v]

structure LocalFrame (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec)
    (v : Pivot) (l : Site) (i : Patch F) where
  ρ : RingP K →+* F
  point : Point τ ρ α q s v
  ker : RingHom.ker ρ ≤ ideal α (both q s v l)
  frame : Frame α q s v l
  coord : i.u = U τ α q s (slot q v)
  ringEq : i.R = reg ρ (widthQ q s + 1)
  principal : tag i i = ρ (readP α l.1.1)
  jacobian : ρ (readP α (factorLeft q s v l)) = ρ (readP α (denom q s v l)) * i.δ
  logRegular : ∀ p ∈ basics q, i.δ * atT τ α p ∈ i.R

variable {τ : RingP K →+* F} {i : Patch F}

theorem value_regular [NumberField K] (hi : InputData σ α q) (a : LocalFrame τ α q s v l i)
    (p : Poly) (hp : p ∈ crossP (fieldQ q) (basics q) (negatives q s)) :
    valueAt i s.2.2 (atT τ α p) ∈ i.R := by
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  have hr' : atT τ α r / i.u ^ s.2.2 ∈ i.R := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    obtain ⟨he,hh⟩ := words_shape _ _ _ hw
    apply scaled_words τ hi.isolated _ w he
    intro j hj
    rw [← a.point.norm j (hh _ hj),← a.coord,mul_div_cancel_right₀ _ i.hu,a.ringEq]
    exact in_reg _ (Nat.lt_succ_of_lt (hh _ hj))
  change i.δ * τ (readP α (mulP (fieldQ q) b r)) / _ ∈ _
  rw [read_mul hi.isolated,map_mul,← mul_assoc,mul_div_assoc]
  exact i.R.mul_mem (a.logRegular b hb) hr'

theorem right_eval (hc : Isolates (fieldQ q) (σ α)) (a : LocalFrame τ α q s v l i)
    (h : ∀ p ∈ s.1.1, Fits (dimQ q+1) p) (hv : v ∈ pivots q s) :
    a.ρ (readP α (factorRight q s v l)) = a.ρ (readP α (denom q s v l)) * i.u ^ s.2.2 := by
  have hv' := at_slot hv
  rw [embed_len] at hv'
  rw [factorRight,denom,read_prod hc,read_prod hc]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,map_mul,
    read_pow hc,map_pow,forward_eval a.point hc h hv',a.coord,mul_assoc]

theorem local_sections [NumberField K] (hi : InputData σ α q)
    (a : LocalFrame τ α q s v l i) (hv : v ∈ pivots q s)
    (h : ∀ p ∈ s.1.1, Fits (dimQ q+1) p)
    (hex : ∀ p ∈ s.2.1, Fits (dimQ q+1) p ∧ valueAt i s.2.2 (atT τ α p) ∈ i.R)
    (genx : ∃ p ∈ s.2.1, ∃ k : ℕ, valueAt i s.2.2 (atT τ α p) = tag i i ^ k) :
    Sections α q s v l := by
  let p := fun j : Fin (positives q s).length => getP (positives q s) j.val
  have hpos (j : Fin (positives q s).length) :
      Fits (dimQ q+1) (p j) ∧ valueAt i s.2.2 (atT τ α (p j)) ∈ i.R := by
    have hm : p j ∈ positives q s := by simp [p,getP]
    rcases List.mem_append.mp hm with h1|h1
    · refine ⟨?_,value_regular hi a _ h1⟩
      obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp h1
      obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
      exact he ▸ prod_fits hi.isolated (basic_fit hi b hb) (neg_fit hi.isolated h r hr)
    · exact hex _ h1
  obtain ⟨w,hw,k,hk⟩ := genx
  have lift (j : Fin (positives q s).length) :
      ∃ z : Small K (widthQ q s+1), a.ρ (inc z) = valueAt i s.2.2 (atT τ α (p j)) ∧
        (p j = w → inc z = readP α l.1.1 ^ k) := by
    by_cases hh : p j = w
    · obtain ⟨x,hx⟩ := on_width (K := K) (α := α) (m := widthQ q s + 1)
        (fun t ht => ⟨fun _ hm => Nat.lt_succ_of_lt
          ((a.frame.ambient _ List.mem_cons_self t ht).1 _ hm),(a.frame.ambient _ List.mem_cons_self t ht).2⟩ :
          Fits (widthQ q s+1) l.1.1)
      have he : inc (x ^ k) = readP α l.1.1 ^ k := by rw [← hx]; simp [inc]
      exact ⟨x^k,by rw [he,map_pow,hh,hk,a.principal],fun _ => he⟩
    · have hr := (hpos j).2
      rw [a.ringEq] at hr
      obtain ⟨x,hx⟩ := hr
      exact ⟨x,hx,fun h' => (hh h').elim⟩
  choose z hz hzw using lift
  refine ⟨z,?_,?_⟩
  · intro J hJ hsub
    obtain ⟨j,hj,he⟩ := List.getElem_of_mem (show w ∈ positives q s from List.mem_append_right _ hw)
    refine ⟨⟨j,hj⟩,?_⟩
    rw [hzw _ (by simp [p,getP,he])]
    have hG := hsub (gen α List.mem_cons_self)
    rw [inverseEq,read_sub,read_mul hi.isolated,read_one] at hG
    exact fun hmem => avoid_factor hJ hG (hJ.mem_of_pow_mem _ hmem)
  · intro j
    dsimp only
    rw [← map_mul,← map_mul,← sub_eq_zero,← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply a.ker
    rw [RingHom.mem_ker,map_sub,map_mul,map_mul,a.jacobian,right_eval hi.isolated a h hv,
        read_back hi.isolated (hpos j).1 a.point.co (a.point.backEq hi.isolated),hz]
    change _ * atT τ α (p j) - _ * valueAt i s.2.2 (atT τ α (p j)) = 0
    rw [valueAt,mul_assoc _ (i.u ^ _),mul_div_cancel₀ _ (pow_ne_zero _ i.hu),mul_assoc,sub_self]

/-- Use the Noetherian ring in finite width first. Taking a finite spanning
    subset upstairs in the countably generated polynomial ring is unjustified. -/
theorem finite_closure (α : K) (q : Request) (H : Polys) :
    ∃ e : Polys, Closure α q ((H,e),[],0) := by
  classical
  let s : Spec := ((H,[]),[],0)
  let m := widthQ q s
  let S : Set (Small K m) := {x | ∃ p, relation α q s p ∧ inc x = readP α p}
  have fg : (Ideal.span S).FG := IsNoetherian.noetherian _
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp fg
  have hw (x : {x // x ∈ t}) : ∃ p, relation α q s p ∧ inc x.val = readP α p := ht x.property
  choose p hp hval using hw
  let E := t.attach.toList.map p
  refine ⟨E,?_,?_⟩
  · intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact hp x
  · intro a ha
    obtain ⟨x,hx⟩ := on_width (α := α) ha.1.1
    have hm : x ∈ Ideal.span S := Ideal.subset_span ⟨a,ha,hx⟩
    change Ideal.span S = Ideal.span (t : Set (Small K m)) at he
    rw [he] at hm
    let φ := (rename (Fin.val : Fin m → ℕ) (R := K)).toRingHom
    have hle : Ideal.span (t : Set (Small K m)) ≤ (ideal α E).comap φ := by
      apply Ideal.span_le.mpr
      intro y hy
      change inc y ∈ ideal α E
      rw [hval ⟨y,hy⟩]
      exact gen α (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr (Finset.mem_attach _ _),rfl⟩)
    rw [← hx]
    exact hle hm

/-- Only finitely many patch indices need to be retained. Empty charts
    need no patch. No common twist has yet been chosen. -/
def Covers (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec)
    (P : Patch F → Prop) (v : Pivot) :=
  Avoid α (baseI q s v) fun l => ∃ i, P i ∧ Nonempty (LocalFrame τ α q s v l i)

theorem select_one {P : Patch F → Prop} (h : Covers τ α q s P v) :
    ∃ L : List (Patch F), (∀ i ∈ L, P i) ∧ Covers τ α q s (· ∈ L) v := by
  obtain ⟨ls,hl,hc⟩ := finite_cover h
  have hs (x : {x // x ∈ ls}) := hl _ x.property
  choose i hi ha using hs
  refine ⟨ls.attach.map i,?_,?_⟩
  · intro j hj
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
    exact hi x
  intro J hJ hsub
  by_contra hn
  apply (Ideal.ne_top_iff_one J).mp hJ.ne_top
  suffices coverIdeal α (baseI q s v) ls ≤ J from this hc
  apply (below_ideal _ _ _).mpr
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    by_contra hx'
    exact hn ⟨x,⟨i ⟨x,hx⟩,List.mem_map.mpr ⟨_,List.mem_attach _ _,rfl⟩,ha ⟨x,hx⟩⟩,hx'⟩
  · exact hsub (gen α hp)

theorem select_all {P : Patch F → Prop} (h : ∀ v ∈ pivots q s, Covers τ α q s P v) :
    ∃ L : List (Patch F), (∀ i ∈ L, P i) ∧
      ∀ v ∈ pivots q s, Covers τ α q s (· ∈ L) v := by
  let V := pivots q s
  choose L hP hC using fun v : {x // x ∈ V} => select_one (h _ v.property)
  refine ⟨V.attach.flatMap L,?_,?_⟩
  · intro i hi
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hi
    exact hP v i hv
  intro v hv J hJ hsub
  obtain ⟨l,⟨i,hi,hf⟩,hl⟩ := hC ⟨v,hv⟩ J hJ hsub
  exact ⟨l,⟨i,List.mem_flatMap.mpr ⟨_,List.mem_attach _ _,hi⟩,hf⟩,hl⟩

theorem extra_sections [NumberField K] (hi : InputData σ α q)
    {L : List (Patch F)} (c : Compatible (reg τ (dimQ q+1)) L) :
    ∃ (e : Polys) (n : ℕ), (∀ p ∈ e, Fits (dimQ q+1) p) ∧
      (∀ i ∈ L, ∀ p ∈ e, valueAt i n (atT τ α p) ∈ i.R) ∧
      (∀ i ∈ L, ∃ p ∈ e, ∃ k : ℕ, valueAt i n (atT τ α p) = tag i i ^ k) := by
  obtain ⟨n,hn⟩ := twist c
  have hw (i : {i // i ∈ L}) : ∃ p, Fits (dimQ q+1) p ∧
      (∀ j ∈ L, valueAt j n (atT τ α p) ∈ j.R) ∧
      ∃ k : ℕ, valueAt i.val n (atT τ α p) = tag i.val i.val ^ k := by
    obtain ⟨x,⟨z,rfl⟩,hx,hk⟩ := hn _ i.property
    obtain ⟨p,hp,he⟩ := write_small hi.isolated hi.primitive.2 z
    exact ⟨p,hp,by rw [atT,he]; exact hx,by rw [atT,he]; exact hk⟩
  choose w hf hr hk using hw
  refine ⟨L.attach.map w,n,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact hf i
  · intro i hi' p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact hr j i hi'
  · intro i hi'
    exact ⟨w ⟨i,hi'⟩,List.mem_map.mpr ⟨_,List.mem_attach _ _,rfl⟩,hk ⟨i,hi'⟩⟩

structure Geometry (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec) where
  patches : Patch F → Prop
  cover : ∀ v ∈ pivots q s, Covers τ α q s patches v
  transition : ∀ L : List (Patch F), (∀ i ∈ L, patches i) → Compatible (reg τ (dimQ q+1)) L
  generic : ∀ v ∈ pivots q s, (1 : RingP K) ∈ ideal α (baseI q s v) ∨
    ∃ ρ, Point τ ρ α q s v ∧ RingHom.ker ρ ≤ ideal α (torusI q s v)

theorem build_projected [NumberField K] (hi : InputData σ α q)
    (hn : s.1.1 ≠ []) (h : ∀ p ∈ s.1.1, Fits (dimQ q+1) p)
    (free : Generates α [torusEq q] s.1.1) (cl : Closure α q s) (g : Geometry τ α q s) :
    ∃ s' : Spec, s'.1 = s.1 ∧ Projected α q s' := by
  obtain ⟨L,hl,hcover⟩ := select_all g.cover
  obtain ⟨e,n,he,hr,hk⟩ := extra_sections hi (g.transition L hl)
  let t := changeTwist s e n
  refine ⟨t,rfl,hn,?_,fun p hp => (cl.1 p hp).1,free,?_,?_⟩
  · exact fun p hp => (List.mem_append.mp hp).elim (h p) (he p)
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact (cl.1 x hx).2
  intro v hv
  refine ⟨segre_closed hi.isolated cl hv,?_,?_⟩
  · rcases g.generic _ hv with hm|⟨ρ,pt,hρ⟩
    · intro p _
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact (Ideal.eq_top_iff_one _ |>.mpr (show (1 : RingP K) ∈ ideal α (torusI q t v) from
        (cons_ideal _ _ _ _).mpr ⟨0,1,hm,by simp⟩)) ▸ (show readP α p ∈ (⊤ : Ideal (RingP K)) by trivial)
    · exact inverse_from_point (s := s) pt hi.isolated h hv hρ
  intro J hJ hsub
  obtain ⟨l,⟨i,hi',⟨a⟩⟩,ha⟩ := hcover v hv J hJ hsub
  have a' : LocalFrame τ α q t v l i :=
    ⟨a.ρ,⟨a.point.co,a.point.norm,a.point.valid,a.point.hu,a.point.tor,a.point.prod⟩,a.ker,
      ⟨a.frame.codim,a.frame.params,a.frame.ambient,a.frame.restrict,a.frame.defineChart,
        a.frame.etale,a.frame.divides,a.frame.support⟩,a.coord,a.ringEq,a.principal,
      a.jacobian,a.logRegular⟩
  exact ⟨l,⟨a'.frame,local_sections hi a' hv h (fun p hp => ⟨he p hp,hr i hi' p hp⟩)
    (hk _ hi')⟩,ha⟩

/-- The remaining geometric input is expressed over the given K. H consists
    of Laurent representatives. Only its *values* and the homogeneous ideal
    matter, so any encoding and finite generating list may be used. -/
def Relative (α : K) (q : Request) :=
  ∃ (F : Type) (_ : Field F) (τ : RingP K →+* F) (H : List (Small K (dimQ q+1))),
    RingHom.ker τ = ideal α [torusEq q] ∧ H ≠ [] ∧
    (1 : RingP K) ∈ Ideal.span (insert (readP α (torusEq q)) (Set.range
      (fun j : Fin H.length => inc (H.get j)))) ∧
    ∀ h : Polys, (∀ p ∈ h, Fits (dimQ q+1) p) → h.map (readP α) = H.map inc →
      ∀ e : Polys, Closure α q ((h,e),[],0) → Nonempty (Geometry τ α q ((h,e),[],0))

theorem to_projected [NumberField K] (hi : InputData σ α q) (g : Relative α q) :
    ∃ s, Projected α q s := by
  obtain ⟨F,hF,τ,H,_,hn,h1,geom⟩ := g
  choose p hp he using fun x : Small K (dimQ q+1) => write_small hi.isolated hi.primitive.2 x
  let h := H.map p
  have fit : ∀ r ∈ h, Fits (dimQ q+1) r := by
    intro r hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    exact hp x
  have eq : h.map (readP α) = H.map inc := by
    rw [show h = H.map p from rfl,List.map_map]
    exact List.map_congr_left (fun x _ => he x)
  have free : Generates α [torusEq q] h := by
    intro J hJ hsub
    by_contra! hJ'
    apply (Ideal.ne_top_iff_one J).mp hJ.ne_top
    refine (show Ideal.span (insert (readP α (torusEq q)) (Set.range
      (fun j : Fin H.length => inc (H.get j)))) ≤ J from ?_) h1
    apply Ideal.span_le.mpr
    rintro y (rfl|⟨j,rfl⟩)
    · exact hsub (gen α List.mem_cons_self)
    · change inc (H.get j) ∈ J
      rw [← he]
      exact hJ' _ (List.mem_map.mpr ⟨_,List.get_mem H j,rfl⟩)
  obtain ⟨e,hcl⟩ := finite_closure α q h
  obtain ⟨g'⟩ := geom h fit eq e hcl
  have hne : h ≠ [] := by simp [h,hn]
  obtain ⟨t,_,ht⟩ := build_projected hi hne fit free hcl g'
  exact ⟨t,ht⟩

/-- Select once, by the original proof of request_input, without an
    additional universal quantifier over interpretations. -/
structure Reading (q : Request) where
  K : Type
  fld : Field K
  nf : @NumberField K fld
  σ : K →+* ℂ
  α : K
  input : @InputData K fld σ α q nf

def observed {f : Solver} {a : State} (req : Required f a) : Reading (ask a) :=
  Classical.choice (show Nonempty (Reading (ask a)) from by
    obtain ⟨K,k,N,σ,α,hi⟩ := request_input req
    exact ⟨K,k,N,σ,α,hi⟩)

def Construct := ∀ f : Solver, Partrec f → Positive f → ∀ a, ∀ req : Required f a,
    @Relative (observed req).K (observed req).fld (observed req).α (ask a)

theorem resolve (g : Construct) : Resolution := by
  intro f hf hs a req
  let r := observed req
  let := r.fld
  let := r.nf
  exact ⟨r.K,r.fld,r.nf,r.σ,r.α,r.input,to_projected r.input (g f hf hs a req)⟩

theorem application (g : Construct) :
    Partrec service ∧ ∀ f : Solver, Partrec f → Positive f → ∀ a, Required f a →
      let q := ask a
      Algebraic q ∧ ∃ h ∈ service q, Equations q h ∧ ∃ u : Cert, verify q u = true ∧
        h = extract q u ∧ fill q h = R31Graph57.Request.data (minimal a.2.1) (dimQ q)
          (positives q u.1.1) (negatives q u.1.1) (embedP q u.1.1) (forms q u.1.1)
          (primeGuard q u.1.1 u.2.1) (dim a.2.1) a.1.2.2.1
          (R31Query57.allowance a.2.1 a.2.2.1 a.2.2.2.2.1) :=
  ⟨service_partrec,fun f hf hs a req =>
    ⟨R31Atlas59.hc (resolve g) f hf hs a req,selected_data (resolve g) f hf hs a req⟩⟩

theorem at_solver (g : Construct) (h : solveSpec) :
    ∃ f : Solver, Partrec f ∧ Positive f ∧ ∀ a, Required f a →
      ∃ r ∈ service (ask a), Equations (ask a) r := by
  obtain ⟨f,hf,hs⟩ := positive_iff.mp h
  exact ⟨f,hf,hs,fun a req => accepted (resolve g) f hf hs a req⟩

open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
theorem cast_read (σ : K →+* ℂ) (α : K) (p : Poly) :
    MvPolynomial.map σ (readP α p) = readP (σ α) p := by
  simp [R31Atlas59.readP,map_list_sum,List.map_map,Function.comp_def,map_monomial,cast_coeff]

def wordK (K : Type) [Field K] (w : Words) : RingP K := (w.map X).prod

theorem moving_descent [NumberField K] (f : Solver) (M : ℕ)
    (hi : InputData σ α (movingQ M)) :
    let d := dimQ (movingQ M)-1
    ∃ (j : ℕ) (u w : Words), j+1 < d ∧ (∀ k ∈ u ++ w, 0 < k ∧ k < d) ∧
      u.count (j+1) = 0 ∧ 0 < w.count (j+1) ∧
      readP α (graphP (movingQ M)) =
        (X 0 - C (M : K)) * (C (Moving.P : K) * (wordK K u + wordK K w)) + X d := by
  intro d
  obtain ⟨z,j,u,w,hz,hj,hw,hu,hw',he⟩ := moving_factor f M
  have heq := hi.isolated.2.2 z hz.2.1
  subst z
  refine ⟨j,u,w,hj,hw,hu,hw',?_⟩
  rw [graphP,shiftP,read_append,read_atom]
  apply MvPolynomial.map_injective σ σ.injective
  rw [map_add,cast_read,he]
  simp only [wordK,R31Atlas59.mon,map_mul,map_add,map_sub,map_X,map_natCast,map_list_prod,
    List.map_map,Function.comp_def]
  unfold d
  ring

/- Homogenization after collecting equal exponent vectors in K. -/
def liftIndex (q : Request) (v : Pivot) (k : ℕ) := slot q (v.1,k+1)
def homAt (q : Request) (v : Pivot) (d : ℕ) (x : RingP K) : RingP K :=
  x.coeff.sum fun e a => X (slot q (v.1,0)) ^ (d - Finsupp.degree e) *
    rename (liftIndex q v) (monomial e a)

theorem hom_add (q : Request) (v : Pivot) (d : ℕ) (x y : RingP K) :
    homAt q v d (x+y) = homAt q v d x + homAt q v d y := by
  have he : (x+y).coeff = x.coeff + y.coeff := by ext; simp
  unfold homAt
  rw [he,Finsupp.sum_add_index' (by simp) (by intros; simp [mul_add])]

theorem expo_len (u : Words) : Finsupp.degree (expo u) = u.length := by
  simp [expo,map_list_sum,List.map_map,Function.comp_def,List.map_const']

theorem true_degree (α : K) (p : Poly) : (readP α p).totalDegree ≤ degreeP p := by
  induction p with
  | nil => simp [R31Atlas59.readP,degreeP]
  | cons t p ih =>
    change (monomial (expo t.1) (t.2.eval α) + readP α p).totalDegree ≤ max t.1.length (degreeP p)
    apply (totalDegree_add _ _).trans
    apply max_le_max _ ih
    apply (totalDegree_monomial_le _ _).trans
    exact (expo_len _).le

theorem padded (q : Request) (v : Pivot) (α : K) (d : ℕ) (p : Poly) :
    readP α (p.map fun t => ((List.replicate (d - t.1.length) 0 ++
      t.1.map (fun i => i+1)).map (fun j => slot q (v.1,j)),t.2)) =
    homAt q v d (readP α p) := by
  induction p with
  | nil => simp [R31Atlas59.readP,homAt]
  | cons t p ih =>
    rw [List.map_cons]
    change monomial _ _ + readP α _ =
      homAt q v d (monomial (expo t.1) (t.2.eval α) + readP α p)
    rw [hom_add,ih]
    congr 1
    have he : (monomial (expo t.1) (t.2.eval α)).coeff =
        Finsupp.single (expo t.1) (t.2.eval α) := by
      ext i
      simp [coeff_monomial,Finsupp.single_apply]
    unfold homAt
    rw [he,Finsupp.sum_single_index (by simp),expo_len,word_eval,word_eval]
    simp only [List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,
      List.map_map,map_mul,rename_C,map_list_prod,Function.comp_def,rename_X,liftIndex]
    ring

def actualHom (α : K) (q : Request) (v : Pivot) :=
  homAt q v (readP α (graphP q)).totalDegree (readP α (graphP q))

theorem padding_factor (q : Request) (v : Pivot) (α : K) :
    readP α (graphHom q v) =
      X (slot q (v.1,0)) ^ (degreeP (graphP q) - (readP α (graphP q)).totalDegree) *
      actualHom α q v := by
  rw [graphHom,padded,actualHom,homAt,homAt,sum_def,sum_def,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have he' : Finsupp.degree e ≤ (readP α (graphP q)).totalDegree := le_totalDegree he
  have := true_degree α (graphP q)
  rw [← mul_assoc,← pow_add,show degreeP (graphP q) - (readP α (graphP q)).totalDegree +
      ((readP α (graphP q)).totalDegree - Finsupp.degree e) =
        degreeP (graphP q) - Finsupp.degree e by omega]

theorem true_support (hc : Isolates (fieldQ q) (σ α)) (v : Pivot)
    (J : Ideal (RingP K)) (hJ : J.IsPrime) :
    readP α (boundary q v) ∈ J ↔
      readP α (divisorP q v) ∈ J ∨ actualHom α q v ∈ J := by
  rw [boundary,read_mul hc,padding_factor]
  constructor
  · intro h
    rcases hJ.mem_or_mem h with h|h
    · exact Or.inl h
    rcases hJ.mem_or_mem h with h|h
    · left
      rw [divisorP,read_prod hc,List.map_cons,List.prod_cons,y0,read_atom]
      exact J.mul_mem_right _ (hJ.mem_of_pow_mem _ h)
    · exact Or.inr h
  · rintro (h|h)
    · exact J.mul_mem_right _ h
    · exact J.mul_mem_left _ (J.mul_mem_left _ h)

def trial : Spec := (([unitP],[]),[],0)
def testSite : Site := ((unitP,[]),([],[]),[])

theorem trial_vertical [NumberField K] (hi : InputData σ α q) :
    (0,1) ∈ pivots q trial ∧ ∃ J : Ideal (RingP K), J.IsPrime ∧
      ideal α (boundary q (0,1) :: siteI q trial (0,1) testSite) ≤ J ∧
      readP α (reducedP q testSite) ∉ J ∧
      ∀ n, ¬ Holds α (boundary q (0,1) :: siteI q trial (0,1) testSite,
        power (fieldQ q) (reducedP q testSite) (n+1)) := by
  obtain ⟨_,r,_,_,_,_,_,_,_,hd,_⟩ := hi.basis
  let ev := MvPolynomial.eval (fun j : ℕ => if j = 0 then (0 : K) else 1)
  let J := RingHom.ker ev
  have hj := RingHom.ker_isPrime ev
  have hD : readP α (divisorP q (0,1)) ∈ J := by
    rw [divisorP,read_prod hi.isolated,List.map_cons,List.prod_cons,y0,read_atom]
    apply J.mul_mem_right
    simp [J,ev,RingHom.mem_ker,slot]
  have hs : ideal α (boundary q (0,1) :: siteI q trial (0,1) testSite) ≤ J := by
    apply (below_ideal _ _ _).mpr
    intro p hp
    simp only [siteI,baseI,trial,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with e|e|e <;> rw [e]
    · exact (true_support hi.isolated _ _ hj).mpr (Or.inl hD)
    · rw [inverseEq,read_sub,read_mul hi.isolated,read_one,read_atom]
      change readP α unitP * X _ - 1 ∈ J
      simp [read_one,J,RingHom.mem_ker,ev,widthQ,hd]
    · rw [read_sub,read_atom,read_one]
      simp [J,RingHom.mem_ker,ev,slot]
  have he : readP α (reducedP q testSite) ∉ J := by
    change readP α unitP ∉ J
    rw [read_one]
    exact (Ideal.ne_top_iff_one _).mp hj.ne_top
  refine ⟨?_,J,hj,hs,he,vertical hi.isolated J hj hs he⟩
  simp [pivots,trial,hd]

theorem moving_vertical (f : Solver) (M : ℕ) :
    let q := movingQ M
    Required f q.1 ∧ (0,1) ∈ pivots q trial ∧
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K),
      InputData σ α q ∧ ∃ J : Ideal (RingP K), J.IsPrime ∧
      ideal α (boundary q (0,1) :: siteI q trial (0,1) testSite) ≤ J ∧
      readP α (reducedP q testSite) ∉ J ∧
      ∀ n, ¬ Holds α (boundary q (0,1) :: siteI q trial (0,1) testSite,
        power (fieldQ q) (reducedP q testSite) (n+1)) := by
  intro q
  have req : Required f q.1 := live_request f M
  obtain ⟨K,k,nf,σ,α,hi⟩ := (moving_input f M).2
  obtain ⟨hv,hj⟩ := trial_vertical hi
  exact ⟨req,hv,K,k,nf,σ,α,hi,hj⟩

/- The affine blowup, on actual spectra of polynomial rings. Coordinates
   may be translated by a scalar before taking the two ratios. -/
namespace Tower
open CategoryTheory
variable {ι : Type} [DecidableEq ι]
abbrev A (ι K : Type) [Field K] := MvPolynomial ι K
def param (a : ι) (c : K) : A ι K := X a - C c
def chart (a z : ι) (c e : K) : A ι K →+* A ι K :=
  (bind₁ (fun j => if j = a then C c + param z e * param a c else X j)).toRingHom
def projection (a z : ι) (c e : K) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom (chart a z c e))

variable {a z : ι} {c e : K}

theorem coord (a z : ι) (c e : K) :
    chart a z c e (param a c) = param z e * param a c := by
  simp [chart,param]

theorem fixed (haz : a ≠ z) (c e : K) :
    chart a z c e (param z e) = param z e := by
  simp [chart,param,haz.symm]

theorem lift_chart {B : Type} [CommRing B] (haz : a ≠ z) (g : A ι K →+* B) (r : B) :
    g (param a c) = g (param z e) * r ↔
    ∃! k : A ι K →+* B, k.comp (chart a z c e) = g ∧ k (param a c) = r := by
  constructor
  · intro h
    let k := eval₂Hom (g.comp C) (fun j => if j = a then g (C c) + r else g (X j))
    have hk : k (param a c) = r := by simp [k,param]
    have hz : k (param z e) = g (param z e) := by simp [k,param,haz.symm]
    have hcomp : k.comp (chart a z c e) = g := by
      apply MvPolynomial.ringHom_ext
      · intro b
        simp [k,chart]
      intro j
      by_cases hj : j = a
      · subst j
        have h1 : (k.comp (chart a z c e)) (param a c) = g (param a c) := by
          rw [RingHom.comp_apply,coord,map_mul,hz,hk,h]
        rw [param,map_sub,map_sub] at h1
        have h2 : (k.comp (chart a z c e)) (C c) = g (C c) := by
          simp [k,chart]
        rw [h2] at h1
        exact sub_left_inj.mp h1
      · simp [chart,hj,k]
    refine ⟨k,⟨hcomp,hk⟩,?_⟩
    rintro u ⟨hu,hr⟩
    have eq (x : A ι K) : u (chart a z c e x) = k (chart a z c e x) :=
      DFunLike.congr_fun (hu.trans hcomp.symm) x
    have ceq (x : K) : u (C x) = k (C x) := by simpa [chart] using eq (C x)
    apply MvPolynomial.ringHom_ext ceq
    intro j
    by_cases hj : j = a
    · subst j
      have h1 := hr.trans hk.symm
      rw [param,map_sub,map_sub,ceq] at h1
      exact sub_left_inj.mp h1
    · simpa [chart,hj] using eq (X j)
  · rintro ⟨k,⟨rfl,rfl⟩,_⟩
    rw [RingHom.comp_apply,RingHom.comp_apply,coord,fixed haz,map_mul]

theorem on_open {B : Type} [CommRing B] (haz : a ≠ z) (g : A ι K →+* B)
    (hu : IsUnit (g (param z e))) (c : K) :
    ∃! k : A ι K →+* B, k.comp (chart a z c e) = g := by
  obtain ⟨u,hu⟩ := hu
  let r := (↑u⁻¹ : B) * g (param a c)
  have eq : g (param a c) = g (param z e) * r := by
    simp [r,← hu,← mul_assoc]
  obtain ⟨k,⟨hk,_⟩,uniq⟩ := (lift_chart haz g r).mp eq
  refine ⟨k,hk,fun j hj => uniq j ⟨hj,?_⟩⟩
  have h1 : j (param z e) = g (param z e) := by
    simpa only [RingHom.comp_apply,fixed haz] using DFunLike.congr_fun hj (param z e)
  have h2 := DFunLike.congr_fun hj (param a c)
  rw [RingHom.comp_apply,coord,map_mul,h1,eq,← hu] at h2
  exact u.isUnit.mul_left_cancel h2

theorem spec_square {R S : Type} [CommRing R] [CommRing S] (φ : R →+* R) (j : R →+* S)
    (u w : S →+* S) (uj : u.comp j = j.comp φ)
    (uw : u.comp w = RingHom.id S) (wu : w.comp u = RingHom.id S) :
    ∃ f : AlgebraicGeometry.Spec (CommRingCat.of S) ≅ AlgebraicGeometry.Spec (CommRingCat.of S),
      f.hom ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom j) =
        AlgebraicGeometry.Spec.map (CommRingCat.ofHom j) ≫
          AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ) := by
  have comp (b d : S →+* S) (h : d.comp b = RingHom.id S) :
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom d) ≫
        AlgebraicGeometry.Spec.map (CommRingCat.ofHom b) = 𝟙 _ := by
    rw [← AlgebraicGeometry.Spec.map_comp]
    change AlgebraicGeometry.Spec.map (CommRingCat.ofHom (d.comp b)) = _
    rw [h]
    exact AlgebraicGeometry.Spec.map_id _
  refine ⟨⟨AlgebraicGeometry.Spec.map (CommRingCat.ofHom u),
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom w),comp w u uw,comp u w wu⟩,?_⟩
  change AlgebraicGeometry.Spec.map (CommRingCat.ofHom u) ≫
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom j) = _
  rw [← AlgebraicGeometry.Spec.map_comp,← AlgebraicGeometry.Spec.map_comp]
  exact congrArg (fun t : R →+* S => AlgebraicGeometry.Spec.map (CommRingCat.ofHom t)) uj

theorem extend {R : Type} [CommRing R] (φ : R →+* R) (r : R) (he : φ r = r)
    (S : Type) [CommRing S] [Algebra R S] [IsLocalization.Away r S]
    (onOpen : ∀ g : R →+* S, IsUnit (g r) → ∃! k : R →+* S, k.comp φ = g) :
    let j := algebraMap R S
    ∃ u w : S →+* S, u.comp j = j.comp φ ∧
      u.comp w = RingHom.id S ∧ w.comp u = RingHom.id S := by
  intro j
  have hu : IsUnit (j r) := IsLocalization.Away.algebraMap_isUnit r
  have hu' : IsUnit ((j.comp φ) r) := by rw [RingHom.comp_apply,he]; exact hu
  let u : S →+* S := IsLocalization.Away.lift r hu'
  have uj : u.comp j = j.comp φ := RingHom.ext (IsLocalization.Away.lift_eq (S := S) r hu')
  obtain ⟨k,hk,_⟩ := onOpen j hu
  have hv : IsUnit (k r) := by
    have h := DFunLike.congr_fun hk r
    change k (φ r) = j r at h
    rw [he] at h
    rwa [h]
  let w : S →+* S := IsLocalization.Away.lift r hv
  have wj : w.comp j = k := RingHom.ext (IsLocalization.Away.lift_eq (S := S) r hv)
  have wu : w.comp u = RingHom.id S := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    change w.comp (u.comp j) = j
    rw [uj,← RingHom.comp_assoc,wj]
    exact hk
  have uw : u.comp w = RingHom.id S := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    change u.comp (w.comp j) = j
    rw [wj]
    apply (onOpen (j.comp φ) hu').unique
    · rw [RingHom.comp_assoc,hk,uj]
    · rfl
  exact ⟨u,w,uj,uw,wu⟩

/-- The isomorphism on D(z) includes the commuting square with the
    original projection. The same proof applies to the other chart. -/
theorem open_iso (haz : a ≠ z) (c e : K) (S : Type) [CommRing S] [Algebra (A ι K) S]
    [IsLocalization.Away (param z e) S] :
    let ι₀ := CommRingCat.ofHom (algebraMap (A ι K) S)
    ∃ f : AlgebraicGeometry.Spec (CommRingCat.of S) ≅ AlgebraicGeometry.Spec (CommRingCat.of S),
      f.hom ≫ AlgebraicGeometry.Spec.map ι₀ =
        AlgebraicGeometry.Spec.map ι₀ ≫ projection a z c e := by
  obtain ⟨u,w,uj,uw,wu⟩ := extend (chart a z c e) (param z e) (fixed haz c e) S
    (fun g hu => on_open haz g hu c)
  exact spec_square (chart a z c e) (algebraMap (A ι K) S) u w uj uw wu

/-- The coordinate blowups preserve the logarithmic determinant.
    The extra Jacobian factor cancels one copy of the exceptional parameter. -/
theorem log_coordinate (haz : a ≠ z) :
    let φ := chart a z (0 : K) 0
    let D := pderiv a (φ (X a)) * pderiv z (φ (X z)) -
      pderiv z (φ (X a)) * pderiv a (φ (X z))
    D = X z ∧ φ (X a * X z) = D * (X a * X z) := by
  intro φ D
  have h1 : φ (X a) = X z * X a := by simp [φ,chart,param]
  have h2 : φ (X z) = X z := by simp [φ,chart,haz.symm]
  have hd : D = X z := by
    simp [D,h1,h2,pderiv_X_of_ne haz.symm]
  exact ⟨hd,by rw [map_mul,h1,h2,hd,mul_assoc]⟩

def residual (a z : ι) (c e : K) (B V : A ι K) (d : ℕ) :=
  param a c * B + param z e ^ d * V

theorem step (haz : a ≠ z) (B V : A ι K) (n : ℕ) (c e : K)
    (hb : chart a z c e B = B) (hv : chart a z c e V = V)
    (hb' : chart z a e c B = B) (hv' : chart z a e c V = V) :
    chart a z c e (residual a z c e B V (n+1)) =
        param z e * residual a z c e B V n ∧
    chart z a e c (residual a z c e B V (n+1)) =
        param a c * (B + param a c ^ n * param z e ^ (n+1) * V) := by
  simp only [residual,map_add,map_mul,map_pow,coord,fixed haz,fixed haz.symm,hb,hb',hv,hv',mul_pow]
  constructor <;> ring

def tower (a z : ι) (c e : K) (k : ℕ) :=
  (chart a z c e)^[k]

theorem tower_pull (haz : a ≠ z) (B V : A ι K) (c e : K)
    (hb : chart a z c e B = B) (hv : chart a z c e V = V) (k n : ℕ) :
    tower a z c e k (residual a z c e B V (n+k)) =
      param z e ^ k * residual a z c e B V n := by
  induction k generalizing n with
  | zero => simp [tower]
  | succ k ih =>
    unfold tower at *
    rw [show n + (k+1) = (n+1)+k by omega,Function.iterate_succ_apply',ih]
    simp only [residual,map_add,map_mul,map_pow,coord,fixed haz,hb,hv]
    ring

def cut (a : ι) (c : K) : A ι K →+* A ι K :=
  (bind₁ (fun j => if j = a then C c else X j)).toRingHom

omit [DecidableEq ι] in
theorem param_ne (z : ι) (e : K) : param z e ≠ 0 := by
  intro h
  have h' := congrArg (MvPolynomial.eval (fun _ => e + 1)) h
  simp [param] at h'

/-- On the strict first divisor the residual has order exactly n, witnessed
    by ideal membership AND failure at the next power. -/
theorem order_on_strict (haz : a ≠ z) (B V : A ι K) (c e : K)
    (hv : cut z e (cut a c V) ≠ 0) (n : ℕ) :
    let f := cut a c (residual a z c e B V n)
    f ∈ Ideal.span ({param z e ^ n} : Set (A ι K)) ∧
      f ∉ Ideal.span ({param z e ^ (n+1)} : Set (A ι K)) := by
  intro f
  have hf : f = param z e ^ n * cut a c V := by simp [f,residual,cut,param,haz.symm]
  rw [hf,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  refine ⟨dvd_mul_right _ _,?_⟩
  rintro ⟨p,hp⟩
  rw [pow_succ,mul_assoc] at hp
  have he := mul_left_cancel₀ (pow_ne_zero n (param_ne z e)) hp
  apply hv
  rw [he,map_mul,show cut z e (param z e) = 0 by simp [cut,param],zero_mul]

theorem exact_exceptional (haz : a ≠ z) (B V : A ι K) (c e : K)
    (hb : cut a c (cut z e B) ≠ 0) (n : ℕ) :
    ¬ param a c ∣ B + param a c ^ n * param z e ^ (n+1) * V := by
  rintro ⟨p,hp⟩
  have h := congrArg (cut z e) hp
  rw [map_add,map_mul,map_mul,map_pow,map_pow,show cut z e (param z e) = 0 by simp [param,cut],
    zero_pow (by omega : n+1 ≠ 0),mul_zero,zero_mul,add_zero,map_mul,
    show cut z e (param a c) = param a c by simp [param,cut,haz]] at h
  apply hb
  rw [h,map_mul,show cut a c (param a c) = 0 by simp [param,cut],zero_mul]

omit [DecidableEq ι] in
/-- A singular second factor can defeat the stopping test even though
    the same order decrement holds. At every point on A=B=Z=0, all
    first derivatives of the residual along the stratum Z=0 vanish. -/
theorem repeated_failure (a z b : ι) (c e u : K) (t : ι → K)
    (hb : t b = u) (hz : t z = e) (n : ℕ) (hn : 2 ≤ n) :
    let f := residual a z c e (param b u ^ 2) 1 n
    MvPolynomial.eval t f = 0 ∧ ∀ j, MvPolynomial.eval t (pderiv j f) = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  intro f
  have h1 : MvPolynomial.eval t (param b u) = 0 := by simp [param,hb]
  have h2 : MvPolynomial.eval t (param z e) = 0 := by simp [param,hz]
  simp only [f,residual,pow_add,pow_two,mul_one,map_add,map_mul,h1,h2,mul_zero,zero_mul,
    add_zero, true_and]
  intro j
  simp only [pderiv_mul,map_add,map_mul,h1,h2,mul_zero,zero_mul,add_zero]

end Tower

open Tower

def restrictIndex (d : ℕ) (j : ℕ) : Fin (d+1) := ⟨min j d,by omega⟩

theorem keepWord (d : ℕ) (w : Words) (hw : ∀ j ∈ w, 0 < j ∧ j < d)
    (φ : A (Fin (d+1)) K →+* A (Fin (d+1)) K)
    (h : ∀ j : Fin (d+1), j ≠ 0 → j ≠ Fin.last d → φ (X j) = X j) :
    φ (rename (restrictIndex d) (wordK K w)) = rename (restrictIndex d) (wordK K w) := by
  simp only [wordK,map_list_prod,List.map_map,Function.comp_def,rename_X]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  apply h
  · intro he
    have := congrArg Fin.val he
    have := hw j hj
    simp only [restrictIndex,Fin.val_zero] at *
    omega
  · intro he
    have := congrArg Fin.val he
    have := hw j hj
    simp only [restrictIndex,Fin.val_last] at *
    omega

theorem affine_chart [NumberField K] (M d P : ℕ) (hd : 0 < d) (hP : 0 < P)
    (u w : Words) (hw : ∀ j ∈ u ++ w, 0 < j ∧ j < d) (G : RingP K)
    (he : G = (X 0 - C (M : K)) * (C (P : K) * (wordK K u + wordK K w)) + X d) :
    let a : Fin (d+1) := 0
    let z := Fin.last d
    let c := (M : K)
    let t := param z (0 : K)
    let y := param a c
    let g := rename (restrictIndex d) G
    let L := Tower.chart a z c 0
    let R := Tower.chart z a 0 c
    a ≠ z ∧ ∃ B : A (Fin (d+1)) K,
      g = y*B + t ∧ L B = B ∧ R B = B ∧
      L (t*g) = t * (t*(1+y*B)) ∧ (t*(1+y*B))^2 = L (t*g) * (1+y*B) ∧
      R (t*g) = y * (y*t*(t+B)) ∧ (y*t*(t+B))^2 = R (t*g) * (t*(t+B)) ∧
      Tower.cut a c (Tower.cut z 0 B) ≠ 0 := by
  intro a z c t y g L R
  have haz : a ≠ z := by
    intro h
    have h' := congrArg Fin.val h
    change 0 = d at h'
    omega
  let B := C (P : K) *
    (rename (restrictIndex d) (wordK K u) + rename (restrictIndex d) (wordK K w))
  have hg : g = y*B + t := by
    have ha : restrictIndex d 0 = a := by ext; simp [a,restrictIndex]
    have hz : restrictIndex d d = z := by ext; simp [z,restrictIndex]
    unfold g
    rw [he,map_add,map_mul,map_sub,map_mul,map_add,rename_C,rename_C,rename_X,rename_X,ha]
    rw [hz]
    simp only [y,t,param,B,c,map_zero,sub_zero]
  have keep (φ : A (Fin (d+1)) K →+* A (Fin (d+1)) K)
      (h : ∀ b : Fin (d+1), b ≠ a → b ≠ z → φ (X b) = X b) :
      φ B = B := by
    unfold B
    rw [map_mul,map_add,keepWord d u (fun x hx => hw x (List.mem_append_left _ hx)) φ h,
      keepWord d w (fun x hx => hw x (List.mem_append_right _ hx)) φ h]
    simp only [map_natCast]
  have hl := keep L (fun b hb _ => by simp [L,Tower.chart,hb])
  have hr := keep R (fun b _ hb => by simp [R,Tower.chart,hb])
  have ht : L t = t := fixed haz _ _
  have hy : L y = t*y := coord _ _ _ _
  have ht' : R t = y*t := coord _ _ _ _
  have hy' : R y = y := fixed haz.symm _ _
  refine ⟨haz,B,hg,hl,hr,?_,?_,?_,?_,?_⟩
  · rw [hg,map_mul,map_add,map_mul,ht,hy,hl]; ring
  · rw [hg,map_mul,map_add,map_mul,ht,hy,hl]; ring
  · rw [hg,map_mul,map_add,map_mul,ht',hy',hr]; ring
  · rw [hg,map_mul,map_add,map_mul,ht',hy',hr]; ring
  · rw [keep (Tower.cut z 0) (fun b _ hb => by simp [Tower.cut,hb]),
      keep (Tower.cut a c) (fun b hb _ => by simp [Tower.cut,hb])]
    intro h
    have h1 := congrArg (MvPolynomial.eval (fun _ => (1 : K))) h
    have he' : (P : K) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    simp [B,wordK,map_list_prod,List.map_map,Function.comp_def,List.map_const',he'] at h1

/-- Original affine coordinates in finite dimension. No auxiliary field,
    no specialization to complex coordinates, no change to the shift. -/
theorem moving_affine [NumberField K] (f : Solver) (M : ℕ)
    (hi : InputData σ α (movingQ M)) :
    let d := dimQ (movingQ M) - 1
    let a : Fin (d+1) := 0
    let z := Fin.last d
    let c := (M : K)
    let t := param z (0 : K)
    let y := param a c
    let g := rename (restrictIndex d) (readP α (graphP (movingQ M)))
    let L := Tower.chart a z c 0
    let R := Tower.chart z a 0 c
    a ≠ z ∧ ∃ B : A (Fin (d+1)) K,
      g = y*B + t ∧ L B = B ∧ R B = B ∧
      L (t*g) = t * (t*(1+y*B)) ∧ (t*(1+y*B))^2 = L (t*g) * (1+y*B) ∧
      R (t*g) = y * (y*t*(t+B)) ∧ (y*t*(t+B))^2 = R (t*g) * (t*(t+B)) ∧
      Tower.cut a c (Tower.cut z 0 B) ≠ 0 := by
  obtain ⟨j,u,w,hj,hw,_,_,he⟩ := moving_descent f M hi
  exact affine_chart M _ _ (by omega) Moving.pos u w hw _ he

/-- Prime-by-prime support for both affine morphisms, over an arbitrary
    base field, whenever the two displayed chart identities hold. -/
theorem supports {ι : Type} [DecidableEq ι] (a z : ι) (c : K)
    (g B : A ι K) (h1 : Tower.chart a z c 0 (param z 0*g) =
      param z 0 * (param z 0*(1+param a c*B)))
    (h2 : Tower.chart z a 0 c (param z 0*g) =
      param a c * (param a c * param z 0 * (param z 0+B))) :
    let t := param z (0 : K)
    let y := param a c
    ∀ P : PrimeSpectrum (A ι K),
      ((t*g) ∈ (PrimeSpectrum.asIdeal (R := A ι K) (Tower.projection a z c 0 P)) ↔
        t ∈ P.asIdeal ∨ (1+y*B) ∈ P.asIdeal) ∧
      ((t*g) ∈ (PrimeSpectrum.asIdeal (R := A ι K) (Tower.projection z a 0 c P)) ↔
        y ∈ P.asIdeal ∨ t ∈ P.asIdeal ∨ t+B ∈ P.asIdeal) := by
  intro t y P
  change (Tower.chart a z c 0 (param z 0*g) ∈ P.asIdeal ↔ _) ∧
    (Tower.chart z a 0 c (param z 0*g) ∈ P.asIdeal ↔ _)
  rw [h1,h2]
  simp only [P.isPrime.mul_mem_iff_mem_or_mem,t,y]
  tauto

/-- Both incidence charts of the original required nonleaf, at all primes. -/
theorem moving_schemes (f : Solver) (M : ℕ) :
    Required f (movingQ M).1 ∧
    let d := dimQ (movingQ M)-1
    let a : Fin (d+1) := 0
    let z := Fin.last d
    ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K),
      InputData σ α (movingQ M) →
      let g := rename (restrictIndex d) (readP α (graphP (movingQ M)))
      let t := param z (0 : K)
      let y := param a (M : K)
      ∃ B : A (Fin (d+1)) K, g = y*B + t ∧
        ∀ P : PrimeSpectrum (A (Fin (d+1)) K),
          ((t*g) ∈ PrimeSpectrum.asIdeal (R := A (Fin (d+1)) K) (Tower.projection a z (M : K) 0 P) ↔
            t ∈ P.asIdeal ∨ (1+y*B) ∈ P.asIdeal) ∧
          ((t*g) ∈ PrimeSpectrum.asIdeal (R := A (Fin (d+1)) K) (Tower.projection z a 0 (M : K) P) ↔
            y ∈ P.asIdeal ∨ t ∈ P.asIdeal ∨ t+B ∈ P.asIdeal) := by
  refine ⟨live_request f M,?_⟩
  intro d a z K k nf σ α hi g t y
  obtain ⟨_,B,hg,_,_,h1,_,h2,_⟩ := moving_affine f M hi
  exact ⟨B,hg,supports a z (M : K) g B h1 h2⟩


namespace Tower
variable {ι : Type} [DecidableEq ι]

/-- Finite local blowup tree for two monomial factors with a
    common factor. Each node keeps the actual map on the original pair.
    A leaf means divisibility. No smoothness assertion is built in. -/
inductive OrderedTree (a z : ι) (c e : K) : A ι K → A ι K → Prop
  | leaf {x y} (ordered : x ∣ y ∨ y ∣ x) : OrderedTree a z c e x y
  | split {x y}
      (left : OrderedTree a z c e (chart a z c e x) (chart a z c e y))
      (right : OrderedTree a z c e (chart z a e c x) (chart z a e c y)) :
      OrderedTree a z c e x y

theorem order_powers {a z : ι} (haz : a ≠ z) (c e : K) (m n : ℕ)
    (D : A ι K) : OrderedTree a z c e (D * param a c ^ m) (D * param z e ^ n) := by
  by_cases hm : m = 0
  · subst m
    exact .leaf (.inl ⟨param z e ^ n,by rw [pow_zero,mul_one]⟩)
  by_cases hn : n = 0
  · subst n
    exact .leaf (.inr ⟨param a c ^ m,by rw [pow_zero,mul_one]⟩)
  apply OrderedTree.split
  · rw [map_mul,map_mul,map_pow,map_pow,coord,fixed haz,mul_pow]
    by_cases h : m ≤ n
    · have he : param z e ^ n = param z e ^ m * param z e ^ (n-m) := by
        rw [← pow_add,Nat.add_sub_of_le h]
      rw [he,← mul_assoc,← mul_assoc]
      exact order_powers haz c e m (n-m) _
    · have h' : n ≤ m := by omega
      apply OrderedTree.leaf
      right
      refine ⟨param z e ^ (m-n) * param a c ^ m,?_⟩
      rw [mul_assoc,← mul_assoc (param z e ^ n),← pow_add,Nat.add_sub_of_le h']
  · rw [map_mul,map_mul,map_pow,map_pow,fixed haz.symm,coord,mul_pow]
    by_cases h : n ≤ m
    · have he : param a c ^ m = param a c ^ n * param a c ^ (m-n) := by
        rw [← pow_add,Nat.add_sub_of_le h]
      rw [he,← mul_assoc,← mul_assoc]
      exact order_powers haz c e (m-n) n _
    · have h' : m ≤ n := by omega
      apply OrderedTree.leaf
      left
      refine ⟨param a c ^ (n-m) * param z e ^ n,?_⟩
      rw [mul_assoc,← mul_assoc (param a c ^ m),← pow_add,Nat.add_sub_of_le h']
termination_by m+n
decreasing_by all_goals omega

/-- Repeated factors give an exceptional deficit when both orders exceed
    one. Even after removing their common power the log Jacobian supplies
    just one copy. -/
theorem repeated_step {a z : ι} (haz : a ≠ z) (c e : K) (m n : ℕ) (h : m ≤ n)
    (B V : A ι K) :
    let φ := chart a z c e
    φ (param a c ^ m * B + param z e ^ n * V) =
      param z e ^ m * (param a c ^ m * φ B + param z e ^ (n-m) * φ V) := by
  intro φ
  unfold φ
  rw [map_add,map_mul,map_mul,map_pow,map_pow,coord,fixed haz,mul_pow,
    mul_add,← mul_assoc,← mul_assoc (param z e ^ m) (param z e ^ (n-m)),← pow_add,
    Nat.add_sub_of_le h]

end Tower
end R31Resolve60
