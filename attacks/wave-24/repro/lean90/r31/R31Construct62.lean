import R31Resolve60
import R31Lines60

/-! Exact projective pivot rings over one common generic field. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Construct62
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial

variable {K F L : Type} [Field K] [Field F] [Field L]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {m : ℕ} {τ : RingP K →+* F}

/-- Replace just slot z. We will always supply a denominator independent of z. -/
def ins (r : RingP K →+* F) (z : ℕ) (D : RingP K) :=
  eval₂Hom (r.comp C) (fun i => if i = z then (r D)⁻¹ else r (X i))

@[simp] theorem ins_C (r : RingP K →+* F) (z : ℕ) (D : RingP K) (c : K) :
    ins r z D (C c) = r (C c) := by simp [ins]

theorem ins_X (r : RingP K →+* F) (z : ℕ) (D : RingP K) (i : ℕ) :
    ins r z D (X i) = if i = z then (r D)⁻¹ else r (X i) := by simp [ins]

/-- A common numerator upstairs works for the evaluation and for the quotient.
This includes nonreduced quotients and arbitrarily many unused variables. -/
theorem inverse_kernel (r : RingP K →+* F) (z : ℕ) (D : RingP K)
    (hn : r D ≠ 0) (J : Ideal (RingP K)) (hk : RingHom.ker r ≤ J)
    (he : D * X z - 1 ∈ J) : RingHom.ker (ins r z D) ≤ J := by
  let π := Ideal.Quotient.mk J
  have hu : π D * π (X z) = 1 := by
    have h : π (D * X z - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
    rwa [map_sub,map_mul,map_one,sub_eq_zero] at h
  have lift (p : RingP K) : ∃ (n : ℕ) (a : RingP K),
      r a = ins r z D p * r D ^ n ∧ π a = π p * π D ^ n := by
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨0,C c,by simp⟩
    | add p q hp hq =>
      obtain ⟨i,a,ha,hb⟩ := hp
      obtain ⟨j,b,hc,hd⟩ := hq
      exact ⟨i+j,a*D^j + b*D^i, by
        simp only [map_add,map_mul,map_pow,ha,hb,hc,hd,pow_add]
        constructor <;> ring⟩
    | mul_X p j hp =>
      obtain ⟨i,a,ha,hb⟩ := hp
      by_cases hj : j = z
      · subst j
        refine ⟨i+1,a,?_,?_⟩
        · rw [ha,map_mul,ins_X,ite_eq_left rfl,pow_succ',mul_assoc,← mul_assoc _ (r D),
            inv_mul_cancel₀ hn,one_mul]
        · rw [hb,map_mul,pow_succ',mul_assoc,← mul_assoc _ (π D),mul_comm (π (X z)),hu,one_mul]
      · refine ⟨i,a * X j,?_,?_⟩
        · rw [map_mul,ha,map_mul,ins_X,ite_eq_right hj,mul_right_comm]
        · rw [map_mul,hb,map_mul,mul_right_comm]
  intro p hp
  obtain ⟨n,a,ha,hb⟩ := lift p
  rw [RingHom.mem_ker] at hp
  rw [hp,zero_mul] at ha
  have h : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hk (RingHom.mem_ker.mpr ha))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π p = 0
  calc
    _ = π p * (π D * π (X z)) ^ n := by rw [hu,one_pow,mul_one]
    _ = 0 := by rw [mul_pow,← mul_assoc,← hb,h,zero_mul]

theorem torus_read (hc : Isolates (fieldQ q) (σ α)) :
    readP α (torusEq q) = productX K (dimQ q) * X (dimQ q) - 1 := by
  rw [torusEq,read_sub,read_prod hc,read_one,List.map_map,List.range_succ,
      List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
  simp only [Function.comp_def,read_atom,productX]

theorem torus_field (hc : Isolates (fieldQ q) (σ α)) :
    ∃ (F : Type) (_ : Field F) (τ : RingP K →+* F),
      RingHom.ker τ = ideal α [torusEq q] := by
  let n := dimQ q
  let D := productX K n
  let F := FractionRing (RingP K)
  let j := algebraMap (RingP K) F
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hd : D ≠ 0 := by
    intro he
    have h := congrArg (MvPolynomial.eval (fun _ : ℕ => (1:K))) he
    simp [D,productX,map_list_prod,List.map_map,Function.comp_def,List.map_const'] at h
  have hn := (map_ne_zero_iff j hj).mpr hd
  have hf : ins j n D D = j D := by
    unfold D productX
    rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
    apply congrArg List.prod
    exact List.map_congr_left (fun i hi => by
      simp only [Function.comp_apply,ins_X,ite_eq_right (List.mem_range.mp hi).ne])
  refine ⟨F, inferInstance, ins j n D, le_antisymm ?_ ?_⟩
  · apply inverse_kernel j n D hn
    · intro x hx
      rw [RingHom.mem_ker,map_eq_zero_iff _ hj] at hx
      rw [hx]
      exact zero_mem _
    · rw [show D * X n - 1 = readP α (torusEq q) from (torus_read hc).symm]
      exact gen α List.mem_cons_self
  · apply (below_ideal _ _ _).mpr
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [RingHom.mem_ker,torus_read hc]
    change ins j n D (D * X n - 1) = 0
    rw [map_sub,map_mul,map_one,hf,ins_X,ite_eq_left rfl,mul_inv_cancel₀ hn,sub_self]

/-- Split the free tail as a polynomial family with finite head coefficients. -/
def splitHead (K : Type) [Field K] (m : ℕ) : RingP K →+* MvPolynomial ℕ (Small K m) :=
  eval₂Hom (C.comp C) (fun i => if h : i < m then C (X (⟨i,h⟩ : Fin m)) else X i)

theorem tail_kernel (f : Small K m →+* F) (I : Ideal (RingP K))
    (h : ∀ a, f a = 0 → inc a ∈ I) :
    RingHom.ker ((MvPolynomial.map f (σ := ℕ)).comp (splitHead K m)) ≤ I := by
  let π := Ideal.Quotient.mk I
  let g := π.comp (rename (Fin.val : Fin m → ℕ)).toRingHom
  have back : (MvPolynomial.eval (fun i : ℕ => π (X i))).comp
      ((MvPolynomial.map g).comp (splitHead K m)) = π := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [splitHead,g]
    intro i
    by_cases hi : i < m <;> simp [splitHead,hi,g]
  intro p hp
  rw [RingHom.mem_ker,RingHom.comp_apply] at hp
  have he : MvPolynomial.map g (splitHead K m p) = 0 := by
    ext d
    rw [coeff_map]
    simp only [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply h
    rw [← coeff_map,hp]
    simp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π p = 0
  rw [← back]
  exact (congrArg (MvPolynomial.eval (fun i : ℕ => π (X i))) he).trans (map_zero _)

theorem read_congr {A : Type} [CommRing A] (r t : RingP K →+* A)
    (hC : ∀ a, r (C a) = t (C a)) (hX : ∀ i < m, r (X i) = t (X i))
    {p : Poly} (hp : Fits m p) (α : K) :
    r (readP α p) = t (readP α p) := by
  obtain ⟨x,hx⟩ := on_width (K := K) (α := α) hp
  have he : r.comp (rename (Fin.val : Fin m → ℕ)).toRingHom =
      t.comp (rename (Fin.val : Fin m → ℕ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [hC]
    intro i
    simp [hX _ i.isLt]
  rw [← hx]
  exact DFunLike.congr_fun he x

def padAt (k : ℕ) (p : Poly) : Poly :=
  p.map fun t => (List.replicate (degreeP p - t.1.length) k ++ t.1,t.2)

theorem pad_shape {k : ℕ} (hk : k < m) {p : Poly} (hp : Fits m p) :
    Fits m (padAt k p) ∧ ∀ t ∈ padAt k p, t.1.length = degreeP (padAt k p) := by
  have hlen (t) (ht : t ∈ padAt k p) : t.1.length = degreeP p := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    simp only [List.length_append,List.length_replicate,Nat.sub_add_cancel (degree_ge hx)]
  constructor
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    refine ⟨?_,(hp x hx).2⟩
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (List.mem_replicate.mp hi).2.symm ▸ hk
    · exact (hp x hx).1 i hi
  · intro t ht
    apply le_antisymm (degree_ge ht)
    rw [hlen _ ht]
    suffices ∀ a : Poly, (∀ x ∈ a, x.1.length = degreeP p) → degreeP a ≤ degreeP p from
      this _ hlen
    intro a ha
    induction a with
    | nil => exact Nat.zero_le _
    | cons b a ih =>
      exact max_le (ha b List.mem_cons_self).le (ih (fun x hx => ha x (List.mem_cons_of_mem b hx)))

theorem pad_value {A : Type} [CommRing A] (φ : RingP K →+* A)
    {k : ℕ} (hk : φ (X k) = 1) (p : Poly) :
    φ (readP α (padAt k p)) = φ (readP α p) := by
  simp only [R31Atlas59.readP,padAt,List.map_map,Function.comp_def,word_eval,List.map_append,
    List.map_replicate,List.prod_append,List.prod_replicate,map_list_sum,map_mul,map_pow,hk,
    one_pow,one_mul]

theorem homogeneous_subst (hc : Isolates (fieldQ q) (σ α))
    {r : RingP K →+* F} (hC : ∀ a, r (C a) = τ (C a))
    (hX : ∀ i < widthQ q s, r (X i) * U τ α q s (slot q v) = U τ α q s i)
    {p : Poly} (hp : Fits (widthQ q s) p) (hh : ∀ t ∈ p, t.1.length = degreeP p) :
    τ (readP α (substP (fieldQ q) (embedP q s) p)) =
      r (readP α p) * U τ α q s (slot q v) ^ degreeP p := by
  rw [read_subst hc,show readP α p = (p.map fun t => monomial (expo t.1) (t.2.eval α)).sum from rfl,map_list_sum,map_list_sum,← List.sum_map_mul_right]
  apply congrArg List.sum
  simp only [List.map_map]
  apply List.map_congr_left
  intro t ht
  let y := U τ α q s (slot q v)
  have hw : (t.1.map (U τ α q s)).prod = r (t.1.map X).prod * y ^ degreeP p := by
    rw [map_list_prod,List.map_map,← hh t ht]
    have eq : t.1.map (U τ α q s) = t.1.map (fun i => r (X i) * y) :=
      List.map_congr_left (fun i hi => (hX _ ((hp _ ht).1 i hi)).symm)
    rw [eq,List.prod_map_mul,List.map_const',List.prod_replicate]
    rfl
  simp only [Function.comp_apply,word_eval,map_mul,hC,map_list_prod τ,List.map_map]
  exact (congrArg (τ (C (t.2.eval α)) * ·) hw).trans (mul_assoc _ _ _).symm

theorem saturated [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (hv : v ∈ pivots q s) (hu : U τ α q s (slot q v) ≠ 0)
    {r : RingP K →+* F} (hC : ∀ a, r (C a) = τ (C a))
    (hX : ∀ i < widthQ q s, r (X i) * U τ α q s (slot q v) = U τ α q s i) :
    ideal α (baseI q s v) ≤ RingHom.ker r ∧
      ∀ x : Small K (widthQ q s), finiteMap r _ x = 0 → inc x ∈ ideal α (baseI q s v) := by
  have hk := at_slot hv
  rw [embed_len] at hk
  have hone : r (X (slot q v)) = 1 := mul_right_cancel₀ hu
    ((hX _ hk).trans (one_mul _).symm)
  constructor
  · apply (below_ideal _ _ _).mpr
    intro p hp
    rw [RingHom.mem_ker]
    rcases List.mem_cons.mp hp with rfl|he
    · rw [read_sub,read_atom,read_one,map_sub,map_one,hone,sub_self]
    obtain ⟨⟨hf,hh⟩,hz⟩ := cl.1 _ he
    have hz' := Ideal.Quotient.eq_zero_iff_mem.mp hz
    rw [← ht,RingHom.mem_ker,homogeneous_subst hi.isolated hC hX hf hh] at hz'
    exact (mul_eq_zero.mp hz').resolve_right (pow_ne_zero _ hu)
  · intro x hx
    obtain ⟨p,hp,he⟩ := write_small hi.isolated hi.primitive.2 x
    obtain ⟨hf,hh⟩ := pad_shape hk hp
    have rel : relation α q s (padAt (slot q v) p) := by
      refine ⟨⟨hf,hh⟩,Ideal.Quotient.eq_zero_iff_mem.mpr ?_⟩
      rw [← ht,RingHom.mem_ker,homogeneous_subst hi.isolated hC hX hf hh,
        pad_value r hone,he,show r (inc x) = 0 from hx,zero_mul]
    let I := ideal α (baseI q s v)
    let π := Ideal.Quotient.mk I
    have hπ : π (X (slot q v)) = 1 := by
      have h : π (readP α (subP (atom (slot q v)) unitP)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (gen α List.mem_cons_self)
      rwa [read_sub,read_atom,read_one,map_sub,map_one,sub_eq_zero] at h
    have hmem : π (readP α (padAt (slot q v) p)) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply (cons_ideal _ _ _ _).mpr
      exact ⟨0,_,cl.2 _ rel,by simp⟩
    rw [pad_value π hπ,he] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmem

theorem empty_pivot (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (hv : v ∈ pivots q s) (hu : U τ α q s (slot q v) = 0) :
    (1 : RingP K) ∈ ideal α (baseI q s v) ∧
    ∀ r, ¬ Point τ r α q s v := by
  have hk := at_slot hv
  rw [embed_len] at hk
  have h : relation α q s (atom (slot q v)) := by
    refine ⟨by simp [Fits,atom,degreeP,hk],Ideal.Quotient.eq_zero_iff_mem.mpr ?_⟩
    rw [← ht,RingHom.mem_ker,read_subst hc]
    simpa [atom,Coeff.eval] using (show τ (readP α (getP (embedP q s) (slot q v))) = 0 from hu)
  refine ⟨(cons_ideal _ _ _ _).mpr ⟨-1,_,cl.2 _ h,?_⟩,fun _ p => p.hu hu⟩
  rw [read_sub,read_one]
  ring

/-- A single enlarged field houses the independent tails of *all* pivots. -/
theorem independent_base [NumberField K] (hi : InputData σ α q) :
    ∃ (L : Type) (_ : Field L) (t : RingP K →+* L),
      RingHom.ker t = ideal α [torusEq q] ∧
      ∀ (s : Spec), Closure α q s → ∀ v ∈ pivots q s,
      (1 : RingP K) ∈ ideal α (baseI q s v) ∨
      ∃ r : RingP K →+* L, (∀ a, r (C a) = t (C a)) ∧
        (∀ i < widthQ q s, r (X i) * U t α q s (slot q v) = U t α q s i) ∧
        U t α q s (slot q v) ≠ 0 ∧ RingHom.ker r = ideal α (baseI q s v) := by
  obtain ⟨F,f,τ,ht⟩ := torus_field hi.isolated
  let L := FractionRing (RingP F)
  let j := algebraMap (RingP F) L
  let b : F →+* L := j.comp C
  let t := b.comp τ
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have kt : RingHom.ker t = ideal α [torusEq q] := by
    rw [← ht]
    ext x
    rw [RingHom.mem_ker,RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff _ b.injective]
  refine ⟨L,inferInstance,t,kt,?_⟩
  intro s cl v hv
  by_cases hu : U τ α q s (slot q v) = 0
  · exact Or.inl (empty_pivot hi.isolated ht cl hv hu).1
  right
  let m := widthQ q s
  let a := eval₂Hom (τ.comp C) (fun i => U τ α q s i / U τ α q s (slot q v))
  have ac (x : K) : a (C x) = τ (C x) := by simp [a]
  have ax (i : ℕ) (_ : i < m) :
      a (X i) * U τ α q s (slot q v) = U τ α q s i := by
    simp [a,div_mul_cancel₀ _ hu]
  let g := finiteMap a m
  let r := j.comp ((MvPolynomial.map g).comp (splitHead K m))
  have rc (x : K) : r (C x) = t (C x) := by
    simp [r,g,finiteMap,splitHead,ac,t,b]
  have rx (i : ℕ) (h : i < m) :
      r (X i) * U t α q s (slot q v) = U t α q s i := by
    have hr : r (X i) = b (a (X i)) := by simp [r,g,finiteMap,splitHead,h,b]
    rw [hr]
    exact (map_mul b _ _).symm.trans (congrArg b (ax _ h))
  have ht' : U t α q s (slot q v) ≠ 0 := (map_ne_zero_iff _ b.injective).mpr hu
  refine ⟨r,rc,rx,ht',le_antisymm ?_ (saturated hi kt cl hv ht' rc rx).1⟩
  intro x hx
  rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff _ hj] at hx
  exact tail_kernel g _ (saturated hi ht cl hv hu ac ax).2 (RingHom.mem_ker.mpr hx)

theorem ins_read (r : RingP K →+* F) {z : ℕ} {p : Poly}
    (D : RingP K) (hz : m ≤ z) (hp : Fits m p) :
    ins r z D (readP α p) = r (readP α p) :=
  read_congr _ _ (ins_C _ _ _) (fun i hi => by rw [ins_X,ite_eq_right (hi.trans_le hz).ne]) hp _

theorem ins_ideal (hc : Isolates (fieldQ q) (σ α)) {r : RingP K →+* F}
    {ps : Polys} (hk : RingHom.ker r = ideal α ps)
    {d : Poly} (hd : Fits m d) (hn : r (readP α d) ≠ 0) {z : ℕ} (hz : m ≤ z)
    (hp : ∀ p ∈ ps, ins r z (readP α d) (readP α p) = r (readP α p)) :
    RingHom.ker (ins r z (readP α d)) =
      ideal α (inverseEq (fieldQ q) d z :: ps) := by
  apply le_antisymm
  · apply inverse_kernel _ _ _ hn
    · rw [hk]
      intro x hx
      exact (cons_ideal _ _ _ _).mpr ⟨0,x,hx,by simp⟩
    · have h := gen α (ps := inverseEq (fieldQ q) d z :: ps) List.mem_cons_self
      rwa [inverseEq,read_sub,read_mul hc,read_atom,read_one] at h
  · apply (below_ideal _ _ _).mpr
    intro p h
    rw [RingHom.mem_ker]
    rcases List.mem_cons.mp h with rfl|h
    · rw [inverseEq,read_sub,read_mul hc,read_atom,read_one,map_sub,map_mul,map_one,
        ins_read _ _ hz hd,ins_X,ite_eq_left rfl,mul_inv_cancel₀ hn,sub_self]
    rw [hp p h,← RingHom.mem_ker,hk]
    exact gen α h

theorem divisor_cols (hc : Isolates (fieldQ q) (σ α)) (_hv : v ∈ pivots q s)
    (r : RingP K →+* F) :
    r (readP α (divisorP q v)) =
      ((List.range (dimQ q+1)).map fun j => r (X (slot q (v.1,j)))).prod := by
  rw [divisorP,read_prod hc,List.range_succ_eq_map]
  simp only [y0,tailY,List.map_cons,List.prod_cons,List.map_map,Function.comp_def,
    read_atom,map_mul,map_list_prod]

theorem divisor_fit (hc : Isolates (fieldQ q) (σ α)) (hv : v ∈ pivots q s) :
    Fits (widthQ q s) (divisorP q v) := by
  have h : ∀ p ∈ y0 q v :: tailY q v, Fits (widthQ q s) p := by
    intro p hp
    have aux (j) (hj : j < dimQ q+1) : Fits (widthQ q s) (atom (slot q (v.1,j))) := by
      simp [Fits,atom,slot_lt (pivot_bound hv).1 hj]
    rcases List.mem_cons.mp hp with rfl|h
    · exact aux 0 (Nat.zero_lt_succ _)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact aux _ (Nat.succ_lt_succ (List.mem_range.mp hi))
  suffices ∀ a : Polys, (∀ p ∈ a, Fits (widthQ q s) p) →
      Fits (widthQ q s) (prodP (fieldQ q) a) from this _ h
  intro a ha
  induction a with
  | nil => simp [prodP,Fits,unitP]
  | cons b a ih =>
    exact prod_fits hc (ha b List.mem_cons_self)
      (ih (fun p hp => ha _ (List.mem_cons_of_mem b hp)))

theorem tor_nonzero (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (i : ℕ) (hi : i < dimQ q) :
    τ (X i) ≠ 0 := by
  intro hz
  have h : τ (readP α (torusEq q)) = 0 :=
    RingHom.mem_ker.mp (ht.symm ▸ gen α List.mem_cons_self : readP α (torusEq q) ∈ RingHom.ker τ)
  rw [torus_read hc,map_sub,map_mul,map_one,sub_eq_zero] at h
  have h0 : τ (productX K (dimQ q)) = 0 := by
    rw [productX,map_list_prod,List.map_map]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,hz⟩)
  rw [h0,zero_mul] at h
  exact zero_ne_one h

theorem divisor_ne (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (hv : v ∈ pivots q s)
    (hu : U τ α q s (slot q v) ≠ 0) {r : RingP K →+* F}
    (hx : ∀ i < widthQ q s, r (X i) * U τ α q s (slot q v) = U τ α q s i) :
    r (readP α (divisorP q v)) ≠ 0 := by
  obtain ⟨hb,hv'⟩ := pivot_bound hv
  have hh : τ (readP α (getP s.1.1 v.1)) ≠ 0 := by
    intro h
    apply hu
    unfold U atT
    rw [show slot q v = slot q (v.1,v.2) from rfl,column hc hb hv',map_mul,h,zero_mul]
  rw [divisor_cols hc hv]
  apply List.prod_ne_zero
  intro h
  obtain ⟨j,hj,h0⟩ := List.mem_map.mp h
  have hj' := List.mem_range.mp hj
  have he := hx _ (slot_lt hb hj')
  rw [h0,zero_mul,U,atT,column hc hb hj',map_mul] at he
  refine mul_ne_zero hh ?_ he.symm
  cases j with
  | zero => simp [coordP]
  | succ j => exact tor_nonzero hc ht j (Nat.lt_of_succ_lt_succ hj')

theorem base_fits (cl : Closure α q s) (hv : v ∈ pivots q s) :
    ∀ p ∈ baseI q s v, Fits (widthQ q s) p := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · have h := at_slot hv
    rw [embed_len] at h
    simp [Fits,subP,atom,minusP,unitP,h]
  exact (cl.1 p h).1.1

theorem pivot_fields [NumberField K] (hi : InputData σ α q) :
    ∃ (F : Type) (_ : Field F) (τ : RingP K →+* F), RingHom.ker τ = ideal α [torusEq q] ∧
      ∀ (s : Spec), (∀ p ∈ s.1.1, Fits (dimQ q+1) p) → Closure α q s →
      ∀ v ∈ pivots q s, (1 : RingP K) ∈ ideal α (baseI q s v) ∨
      ∃ ρ, Point τ ρ α q s v ∧ RingHom.ker ρ = ideal α (torusI q s v) ∧
      ∀ l : Site, Fits (widthQ q s) l.1.1 → ρ (readP α l.1.1) ≠ 0 →
      ∃ ψ, Point τ ψ α q s v ∧ RingHom.ker ψ = ideal α (both q s v l) ∧
      (∀ j < widthQ q s, ψ (X j) = ρ (X j)) ∧ ψ (X (widthQ q s)) * ψ (readP α l.1.1) = 1 := by
  obtain ⟨F,f,t,ht,hb⟩ := independent_base hi
  refine ⟨F,f,t,ht,?_⟩
  intro s _ cl v hv
  rcases hb s cl v hv with h|⟨r,rc,rx,hu,hk⟩
  · exact Or.inl h
  right
  let m := widthQ q s
  let D := readP α (divisorP q v)
  let ρ := ins r (m+1) D
  have hf := divisor_fit hi.isolated hv
  have hn := divisor_ne hi.isolated ht hv hu rx
  have kρ : RingHom.ker ρ = ideal α (torusI q s v) :=
    ins_ideal hi.isolated hk hf hn (Nat.le_succ m)
      (fun p hp => ins_read _ _ (Nat.le_succ m) (base_fits cl hv p hp))
  have tor : t (readP α (torusEq q)) = 0 := by
    rw [← RingHom.mem_ker,ht]
    exact gen α List.mem_cons_self
  have pt : Point t ρ α q s v := by
    refine ⟨fun c => (ins_C _ _ _ _).trans (rc c),?_,hv,hu,tor,?_⟩
    · intro i h
      rw [show ρ (X i) = r (X i) by rw [show ρ = _ from rfl,ins_X,ite_eq_right (Nat.lt_succ_of_lt h).ne]]
      exact rx _ h
    · rw [← RingHom.mem_ker,kρ]
      exact gen α List.mem_cons_self
  refine ⟨ρ,pt,kρ,?_⟩
  intro l hl hh
  let B := readP α l.1.1
  let ψ := ins ρ m B
  have fixed (j) (hj : j < m) : ψ (X j) = ρ (X j) := by
    rw [show ψ = _ from rfl,ins_X,ite_eq_right hj.ne]
  have fixD : ψ D = ρ D := ins_read _ _ le_rfl hf
  have kp : RingHom.ker ψ = ideal α (both q s v l) := by
    apply ins_ideal hi.isolated kρ hl hh le_rfl
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · change ψ (readP α (inverseEq _ _ _)) = _
      rw [inverseEq,read_sub,read_mul hi.isolated,read_atom,read_one,map_sub,map_mul,map_one,
        map_sub,map_mul,map_one,show ψ (readP α (divisorP q v)) = _ from fixD]
      rw [show ψ = _ from rfl,ins_X,ite_eq_right (Nat.succ_ne_self m)]
    exact ins_read _ _ le_rfl (base_fits cl hv p hp)
  refine ⟨ψ,⟨fun c => (ins_C _ _ _ _).trans (pt.co c),?_,hv,hu,tor,?_⟩,kp,fixed,?_⟩
  · intro j hj
    rw [fixed j hj]
    exact pt.norm _ hj
  · rw [← RingHom.mem_ker,kp]
    exact gen α (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [show ψ = _ from rfl,ins_X,ite_eq_left rfl,ins_read _ _ le_rfl hl]
    exact inv_mul_cancel₀ hh

open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity

theorem cyclic_rank {r : ℕ} (a : Fin r → Kˣ) (g : Kˣ) (n : Fin r → ℤ)
    (ha : FreeWords a) (he : ∀ i, a i = g ^ n i) : r ≤ 1 := by
  by_contra! hr
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,hr⟩
  have hne : i ≠ j := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  have nz : n j ≠ 0 := by
    intro hz
    have h := ha (axisRow j) (by rw [axis_word,he,hz,zpow_zero])
    have := congrFun h j
    simp [axisRow] at this
  let e : Fin r → ℤ := fun k => (if k = i then n j else 0) + (if k = j then -n i else 0)
  have h : word a e = 1 := by
    simp only [word,e,zpow_add,Finset.prod_mul_distrib]
    have h1 (k : Fin r) (u : ℤ) :
        (∏ l, a l ^ (if l = k then u else 0)) = a k ^ u := by
      rw [Finset.prod_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    rw [h1,h1,he,he,zpow_neg,← zpow_mul,← zpow_mul,mul_comm (n j),mul_inv_cancel]
  have hh := congrFun (ha e h) i
  exact nz (by simpa [e,hne] using hh)

theorem two_phases {s : ℕ} (h : s = 2) (g : Fin s → Kˣ)
    (b : Fin s) (hb : g b = 1) (u : Witness) (hf : FreeWords (lifted g u)) : u.1 ≤ 1 := by
  have he : (Finset.univ.erase b).card = 1 := by simp [Finset.card_erase_of_mem,h]
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp he
  apply cyclic_rank (lifted g u) (g j) (fun i => matrix u.2.1 u.1 s i j) hf
  intro i
  unfold lifted word
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b),hb,one_zpow,one_mul,hj,Finset.prod_singleton]

theorem rank_bound (d : Datum) (hl : live d = true)
    (hm : ∃ M, Presented d (Example.bases Moving.P) (Moving.polys Moving.P M)) :
    (chart d 0).1.length ≤ 1 := by
  obtain ⟨M,hm⟩ := hm
  obtain ⟨z,β,Q,hr⟩ := extracted hl
  obtain ⟨e,_⟩ := same_form hm hr.1
  obtain ⟨b,hb,hp⟩ := live_pivot hl hr
  obtain ⟨hf,ha,_⟩ := chart_spec hl hr b hb hp 0
  have hs : (obtainTicket d).1.length = 2 := by
    simpa using (Fintype.card_congr e).symm
  have h1 : phaseUnit hr b hb b = 1 := by
    apply Units.ext
    apply (place z).injective
    change phases β b b = place z 1
    rw [phases,ite_eq_left hb,div_self ((sampled hr.1).2.2.1 b),map_one]
  rw [ha.1]
  exact two_phases hs _ b h1 _ hf

theorem rank_one [NumberField K] (hi : InputData σ α q) (hd' : dimQ q ≤ 1+2) :
    dimQ q = 3 ∧ Good 1 q.2.2.2.1.1 ∧ Good 1 q.2.2.2.1.2 ∧
    graphP q = R31Realize58.graphWord 1 q.2.2.2.1.1 := by
  obtain ⟨_,r,_,_,_,_,_,_,hr,hd,hf,hg,he,_⟩ := hi.basis
  have : r = 1 := by omega
  subst r
  exact ⟨hd,hf,hg,he⟩

theorem seed_rank (d : Datum) (h : (chart d 0).1.length ≤ 1) :
    dimQ (ask (R31Roots57.seedState d 0)) ≤ 1+2 := Nat.add_le_add_right h 2

theorem moving_rank [NumberField K] {M : ℕ} (hi : InputData σ α (movingQ M)) :
    dimQ (movingQ M) = 3 ∧ Good 1 (movingQ M).2.2.2.1.1 ∧
    Good 1 (movingQ M).2.2.2.1.2 ∧
    graphP (movingQ M) = R31Realize58.graphWord 1 (movingQ M).2.2.2.1.1 := by
  exact rank_one hi (seed_rank (Moving.datum M)
    (rank_bound _ (Moving.witness M).1 ⟨M,Moving.presentation M⟩))

/-- The original twelve multipliers, with the shift first. -/
def aux12 {A : Type} [CommRing A] (x y t : A) : List A :=
  [t,x-1,(x-1)*y,y*t,y*(x-1),y*((x-1)*y),
   x*t,x*(x-1),x*((x-1)*y),x*y*t,x*y*(x-1),x*y*((x-1)*y)]

def movingH (K : Type) [Field K] (q : Request) : List (Small K (dimQ q+1)) :=
  aux12 (X 0) (X ⟨min 1 (dimQ q),by omega⟩) (X ⟨dimQ q-1,by omega⟩)

theorem moving_span (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3) :
    let H := movingH K q
    H.length = 12 ∧ H.map inc = aux12 (X 0) (X 1) (X 2) ∧
    (1 : RingP K) ∈ Ideal.span (insert (readP α (torusEq q)) (Set.range
      (fun j : Fin H.length => inc (H.get j)))) := by
  intro H
  have he : H.map inc = aux12 (X 0) (X 1) (X 2) := by
    simp [H,movingH,aux12,inc,hd]
  refine ⟨rfl,he,?_⟩
  let I : Ideal (RingP K) := Ideal.span (insert (readP α (torusEq q)) (Set.range
      (fun j : Fin H.length => inc (H.get j))))
  have h : readP α (torusEq q) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have ht : (X 2 : RingP K) ∈ I := by
    apply Ideal.subset_span
    right
    refine ⟨⟨0,by change 0 < 12; decide⟩,?_⟩
    change inc (X (⟨dimQ q-1,by omega⟩ : Fin (dimQ q+1)) : Small K (dimQ q+1)) = _
    simp [inc,hd]
  rw [torus_read hc,hd,show productX K 3 = productX K 2 * X 2 from by
    rw [productX,List.range_succ,List.map_append,List.prod_append]; simp [productX]] at h
  change (1 : RingP K) ∈ I
  simpa only [sub_sub_cancel] using I.sub_mem (I.mul_mem_right (X 3) (I.mul_mem_left (productX K 2) ht)) h

section Transport
variable {s' : Spec}

/-- Equality of ordered evaluations passes through the entire Segre list. -/
theorem same_embed (hc : Isolates (fieldQ q) (σ α))
    (h : s.1.1.map (readP α) = s'.1.1.map (readP α)) :
    (embedP q s).map (readP α) = (embedP q s').map (readP α) := by
  let f := fun a : RingP K => (errorPlus q).map (fun b => a * readP α b)
  have this (a : Polys) : (crossP (fieldQ q) a (errorPlus q)).map (readP α) =
      (a.map (readP α)).flatMap f := by
    simp [crossP,List.map_flatMap,List.flatMap_map,Function.comp_def,read_mul hc,f]
  rw [embedP,embedP,this,this,h]

theorem at_get (a b : Polys) (h : a.map (readP α) = b.map (readP α)) (i : ℕ) :
    readP α (getP a i) = readP α (getP b i) := by
  have he := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map] at he
  unfold getP
  cases ha : a[i]? <;> cases hb : b[i]? <;> simp [ha,hb] at he ⊢
  exact he

theorem same_rel (hc : Isolates (fieldQ q) (σ α))
    (h : s.1.1.map (readP α) = s'.1.1.map (readP α)) (p : Poly) :
    relation α q s p → relation α q s' p := by
  have len : s.1.1.length = s'.1.1.length := by simpa using congrArg List.length h
  have he := fun i => at_get _ _ (same_embed hc h) i
  rintro ⟨hf,hv⟩
  refine ⟨by simpa only [widthQ,len] using hf,?_⟩
  unfold Vanish at hv ⊢
  simp only [read_subst hc,he] at hv ⊢
  exact hv

theorem same_ideal (hc : Isolates (fieldQ q) (σ α))
    (h : s.1.1.map (readP α) = s'.1.1.map (readP α))
    (cl : Closure α q s) (cl' : Closure α q s') :
    ideal α s.1.2 = ideal α s'.1.2 :=
  le_antisymm
    ((below_ideal _ _ _).mpr fun p hp => cl'.2 p (same_rel hc h p (cl.1 p hp)))
    ((below_ideal _ _ _).mpr fun p hp => cl.2 p (same_rel hc h.symm p (cl'.1 p hp)))

theorem same_cons {a b : Polys} (h : ideal α a = ideal α b) (p : Poly) :
    ideal α (p::a) = ideal α (p::b) := by
  ext x
  rw [cons_ideal,cons_ideal,h]

theorem zero_iff {a b c : Polys} (h : ideal α a = ideal α b) :
    AllZero α a c ↔ AllZero α b c := by
  simp only [AllZero,Vanish,Ideal.Quotient.eq_zero_iff_mem,h]

theorem target_iff {a b c : Polys} (h : ideal α a = ideal α b) :
    AllZero α c a ↔ AllZero α c b := by
  have aux (d : Polys) : AllZero α c d ↔ ideal α d ≤ ideal α c := by
    simp only [AllZero,Vanish,below_ideal,Ideal.Quotient.eq_zero_iff_mem]
  rw [aux,aux,h]

theorem transport_frame (hw : widthQ q s = widthQ q s')
    (hb : ideal α (baseI q s v) = ideal α (baseI q s' v)) {l : Site}
    (a : Frame α q s v l) : Frame α q s' v l := by
  have hs : ideal α (siteI q s v l) = ideal α (siteI q s' v l) := by
    rw [siteI,siteI,hw]
    exact same_cons hb _
  refine ⟨a.codim.trans hw,a.params,by rw [← hw]; exact a.ambient,(zero_iff hs).mp a.restrict,
    ?_,?_,?_,?_⟩
  · apply (target_iff hb).mp
    rw [← hw]
    exact a.defineChart
  · simp only [Generates,frameJ,← hs,← hw]
    exact a.etale
  · apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← same_cons hs]
    exact Ideal.Quotient.eq_zero_iff_mem.mp a.divides
  · intro J hj h
    rw [← same_cons hs] at h
    exact a.support J hj h

theorem transport_geometry (hc : Isolates (fieldQ q) (σ α))
    (h : s.1.1.map (readP α) = s'.1.1.map (readP α))
    (cl : Closure α q s) (cl' : Closure α q s')
    (a : Geometry τ α q s) : Nonempty (Geometry τ α q s') := by
  have len : s.1.1.length = s'.1.1.length := by simpa using congrArg List.length h
  have hw : widthQ q s = widthQ q s' := by rw [widthQ,widthQ,len]
  have pv : pivots q s = pivots q s' := by rw [pivots,pivots,len]
  have eq (i) : U τ α q s i = U τ α q s' i := congrArg τ (at_get _ _ (same_embed hc h) i)
  have hb (v) : ideal α (baseI q s v) = ideal α (baseI q s' v) :=
    same_cons (same_ideal hc h cl cl') _
  have ht (v) : ideal α (torusI q s v) = ideal α (torusI q s' v) := by
    rw [torusI,torusI,hw]
    exact same_cons (hb v) _
  have pt {v} {r : RingP K →+* F} (p : Point τ r α q s v) : Point τ r α q s' v := by
    refine ⟨p.co,?_,pv ▸ p.valid,by rw [← eq]; exact p.hu,p.tor,?_⟩
    · simp only [← hw,← eq]; exact p.norm
    · rw [← hw]; exact p.prod
  refine ⟨a.patches,?_,a.transition,?_⟩
  · intro v hv J hj hsub
    rw [← hb] at hsub
    obtain ⟨l,⟨i,hi,⟨f⟩⟩,hl⟩ := a.cover v (pv.symm ▸ hv) J hj hsub
    refine ⟨l,⟨i,hi,⟨f.ρ,pt f.point,?_,transport_frame hw (hb v) f.frame,
      f.coord.trans (eq _),?_,f.principal,?_,f.logRegular⟩⟩,hl⟩
    · rw [both,← hw,← same_cons (ht v)]
      exact f.ker
    · rw [← hw]; exact f.ringEq
    · simp only [factorLeft,pullJ,denom,frameJ,← hw]
      exact f.jacobian
  · intro v hv
    rcases a.generic v (pv.symm ▸ hv) with e|⟨r,p,hk⟩
    · exact Or.inl (hb v ▸ e)
    exact Or.inr ⟨r,pt p,by rw [← ht];exact hk⟩
end Transport


section Negative
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta R31Lines60
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] {π : Y ⟶ Sp K} {W : Y.Opens}
  {n : ℕ}

theorem minus_cover (T : R31Graph57.Torus π W n) (α : K) :
    Frames.Covered (Ordered.generic T α [unitP]) := by
  have one (j : Fin [unitP].length) : Ordered.entries T α [unitP] j = 1 := by
    have he : [unitP].get j = unitP := List.mem_singleton.mp (List.get_mem _ j)
    rw [Ordered.entries,he]
    simp [unitP,Poly.val,OAI.NumberTheory.Transcendence.Effective.decodePoly,Coeff.eval]
  let A : Frames.Chart (Ordered.generic T α [unitP]) ⟨0,by decide⟩ :=
    ⟨⊤,trivial,fun _ => 1,isUnit_one,1,fun j => by
      rw [Ordered.generic,one,Units.val_one,one_mul]
      exact (map_one _).trans (map_one _).symm⟩
  intro x
  exact ⟨_,Frames.inside A (show x ∈ A.U from trivial)⟩

theorem minus_data (T : R31Graph57.Torus π W n) (α : K) :
    R31Model59.SectionData T α (Ordered.line (minus_cover T α)) [unitP] := by
  apply Ordered.sections
  intro x hx
  refine ⟨⟨0,by decide⟩,?_⟩
  simp [Ordered.entries,unitP,Poly.val,OAI.NumberTheory.Transcendence.Effective.decodePoly,Coeff.eval]
end Negative

/-- The fifth row is independent of the first four on this legal projective pivot. -/
theorem fifth_row (K : Type) [Field K] :
    ∃ (a b c d l m n z₀ z₁ z₂ z₃ : K),
      a = 1 ∧ d = 1 ∧ n = 1 ∧ z₂ = 1 ∧
      b*z₀-a*z₁ = 0 ∧ d*z₀-c*z₂ = 0 ∧ d*m-c*n = 0 ∧ l*(z₁-z₀)-m*z₃ = 0 ∧
      l*(b-a)*z₂-a*n*z₃ ≠ 0 := by
  exact ⟨1,2,0,1,0,0,1,0,0,1,1,by simp⟩

theorem collision (K : Type) [Field K] (p : K) :
    let g : RingP K := X 2 + C p * (X 0 - 1) * (1 + X 1)
    let e := MvPolynomial.eval (fun i : ℕ => if i = 0 then (1:K) else if i = 1 then -1 else 0)
    e g = 0 ∧ e (X 2) = 0 ∧ ∀ j, e (pderiv j g) = e (pderiv j (X 2)) := by
  intro g e
  simp [g,e]

section ExactGraph
open R31Successors57 R31Finite57 IntermediateField

theorem free_axis {r : ℕ} {a : Fin r → Kˣ} (ha : FreeWords a) (k : Fin r)
    (n : ℤ) (he : a k ^ n = 1) : n = 0 := by
  have eq : word a (fun j => if j = k then n else 0) = 1 := by
    rw [word,Finset.prod_eq_single k]
    · simpa using he
    · intro j _ hj
      simp [hj]
    · simp
  simpa using congrFun (ha _ eq) k

/-- Reconstruction is over the integers. A nonprimitive exponent is ruled out
by the same period on both sides and independence of the lifted generator. -/
theorem primitive_pair {s : ℕ} (h : s = 2) (g : Fin s → Kˣ)
    (b : Fin s) (hb : g b = 1) (u : Witness) (hf : FreeWords (lifted g u))
    (hr : u.1 = 1) {T : ℕ} (hp : 0 < T) (he : ∀ i, g i ^ T = rebuilt g u i ^ T) :
    ∃ j : Fin s, j ≠ b ∧ (∀ i : Fin s, i = b ∨ i = j) ∧
    ∀ k : Fin u.1, matrix u.2.2 s u.1 b k = 0 ∧
      (matrix u.2.2 s u.1 j k).natAbs = 1 := by
  have hc : (Finset.univ.erase b).card = 1 := by simp [Finset.card_erase_of_mem,h]
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
  have hjb : j ≠ b := (Finset.mem_erase.mp (hj.symm ▸ Finset.mem_singleton_self j :
    j ∈ Finset.univ.erase b)).1
  refine ⟨j,hjb,fun i => or_iff_not_imp_left.mpr (fun hn =>
    Finset.mem_singleton.mp (hj ▸ Finset.mem_erase.mpr ⟨hn,Finset.mem_univ i⟩ :
      i ∈ ({j} : Finset (Fin s)))),?_⟩
  intro k
  let a := lifted g u k
  let n := matrix u.2.1 u.1 s k j
  let w := fun i => matrix u.2.2 s u.1 i k
  have ha : a = g j ^ n := by
    unfold a lifted word
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b),hb,one_zpow,one_mul,hj,Finset.prod_singleton]
  have hw (i) : rebuilt g u i = a ^ w i := by
    unfold rebuilt word
    rw [Finset.prod_eq_single k]
    · intro l _ hl
      exact (hl (Fin.ext (by omega))).elim
    · simp
  have ht : (T : ℤ) ≠ 0 := by omega
  have h0 : w b = 0 := by
    have e := he b
    rw [hb,one_pow,hw,← zpow_natCast,← zpow_mul] at e
    exact (mul_eq_zero.mp (free_axis hf k _ e.symm)).resolve_right ht
  have h1 : n * w j = 1 := by
    have e := congrArg (fun x : Kˣ => x ^ n) (he j)
    change (g j ^ T) ^ n = (rebuilt g u j ^ T) ^ n at e
    rw [hw,← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,
      mul_comm (T : ℤ) n,zpow_mul,← ha,← zpow_mul] at e
    have hz : a ^ ((T : ℤ) - w j * (T : ℤ) * n) = 1 := by
      rw [zpow_sub,e,show w j * (n * (T:ℤ)) = w j * T * n by ring,mul_inv_cancel]
    have hc' := free_axis hf k _ hz
    apply mul_right_cancel₀ ht
    linear_combination -hc'
  refine ⟨h0,?_⟩
  have hm := congrArg Int.natAbs h1
  rw [Int.natAbs_mul] at hm
  exact Nat.eq_one_of_dvd_one ⟨n.natAbs,by rw [mul_comm,hm];rfl⟩

theorem chart_pair (d : Datum) (hl : live d = true) (h1 : (chart d 0).1.length = 1)
    (hm : ∃ M, Presented d (Example.bases Moving.P) (Moving.polys Moving.P M)) :
    let S := Encode.dom (obtainTicket d).1
    let t := (chart d 0).2
    ∃ b j : ℕ, b ≠ j ∧ S.toFinset = {b,j} ∧ atAxis t b 0 = 0 ∧
      (atAxis t j 0).natAbs = 1 ∧
      (line t b).2.length = d.1.1.length ∧ (line t j).2.length = d.1.1.length := by
  intro S t
  obtain ⟨M,hm⟩ := hm
  obtain ⟨z,β,Q,hr⟩ := extracted hl
  obtain ⟨e,he⟩ := same_form hm hr.1
  obtain ⟨b,hb,hp⟩ := live_pivot hl hr
  obtain ⟨hf,ha,_,_,_,ht,_⟩ := chart_spec hl hr b hb hp 0
  have hs : (obtainTicket d).1.length = 2 := by simpa using (Fintype.card_congr e).symm
  have hu : phaseUnit hr b hb b = 1 := by
    apply Units.ext
    apply (place z).injective
    change phases β b b = place z 1
    rw [phases,ite_eq_left hb,div_self ((sampled hr.1).2.2.1 b),map_one]
  let _ : FiniteDimensional ℚ ℚ⟮z⟯ := (acceptedField hr.2.2.1).2
  let _ : NumberField ℚ⟮z⟯ := NumberField.mk
  have hc := findBasis_cert hl
  rw [← hp] at hc
  have hx := (cert_iff (place z) _ hr.2.2.1 (ratio_based hr b hb)
    (field_interface hr.2.2.1).2.2 (period56 d) (findBasis d)).mp hc
  have hu1 := ha.1.symm.trans h1
  obtain ⟨j,hjb,hh,hpair⟩ := primitive_pair hs _ b hu _ hf hu1 (period_pos d) hx.2
  let k : Fin (findBasis d).1 := ⟨0,by omega⟩
  have row (i : Fin (obtainTicket d).1.length) :
      atAxis t i.val 0 = matrix (findBasis d).2.2 (obtainTicket d).1.length (findBasis d).1 i k ∧
      (line t i.val).2.length = d.1.1.length := by
    obtain ⟨r,hr',hw,hlen,_⟩ := ht i
    rw [atAxis,show line t i.val = r from line_get hr',hw]
    exact ⟨by simp [R31Finite57.coord,show 0 < (findBasis d).1 by omega,k],hlen⟩
  refine ⟨b.val,j.val,fun h => hjb (Fin.ext h.symm),?_,(row b).1.trans (hpair k).1,
    by rw [(row j).1,(hpair k).2],(row b).2,(row j).2⟩
  have hdom (i : Fin (obtainTicket d).1.length) : i ∈ dominantIndices β := by
    obtain ⟨a,rfl⟩ := e.surjective i
    have hh' : a ∈ dominantIndices (Example.bases Moving.P) := by rw [Example.shape];simp
    simpa only [dominantIndices,Finset.mem_filter,Finset.mem_univ,(he a).1,
      same_radius hm hr.1] using hh'
  rw [show S.toFinset = _ from R31Roots57.selected_indices hr]
  ext i
  simp only [Finset.mem_image,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨a,_,rfl⟩
    rcases hh a with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rintro (rfl|rfl)
  · exact ⟨_,hdom b,rfl⟩
  · exact ⟨_,hdom j,rfl⟩

theorem translated_pair (S : List ℕ) (t : Grid)
    (hh : ∃ b j : ℕ, b ≠ j ∧ S.toFinset = {b,j} ∧ atAxis t b 0 = 0 ∧
      (atAxis t j 0).natAbs = 1 ∧ (line t b).2.length = 4 ∧ (line t j).2.length = 4) :
    let t' := translate S t 1
    ∃ i j : ℕ, i ≠ j ∧ S.toFinset = {i,j} ∧ letters t' 1 i = [] ∧
      letters t' 1 j = [1] ∧ (line t' i).2.length = 4 ∧ (line t' j).2.length = 4 := by
  intro t'
  obtain ⟨b,j,hne,hs,hb,hj,hl,hr⟩ := hh
  have bs : b ∈ S := List.mem_toFinset.mp (by rw [hs];simp)
  have js : j ∈ S := List.mem_toFinset.mp (by rw [hs];simp)
  obtain ⟨hn,k,hk,h0⟩ := lowest S t 0 ⟨b,List.mem_toFinset.mpr bs⟩
  have hbj : k = b ∨ k = j := by
    have := List.mem_toFinset.mpr hk
    simpa [hs] using this
  have le (i : ℕ) (hi : i ∈ S) :
      letters t' 1 i = List.replicate (shifted S t i 0).natAbs 1 := by
    simp [letters,t',atAxis,R31Successors57.translate,line_spec hi,coord,times_eq]
  have hb' := (line_translate S t 1 b bs).trans rfl
  have lj : (line t' j).2.length = 4 := by rw [show t' = _ from rfl,line_translate _ _ _ _ js,hr]
  have lb : (line t' b).2.length = 4 := by rw [show t' = _ from rfl,hb',hl]
  have hbn := hn _ bs
  have hjn := hn _ js
  unfold shifted at h0 hbn hjn
  rcases hbj with rfl|rfl
  · refine ⟨k,j,hne,hs,?_,?_,lb,lj⟩
    · rw [le _ bs,show shifted S t k 0 = 0 from h0];rfl
    · rw [le _ js,show (shifted S t j 0).natAbs = 1 by unfold shifted;omega];rfl
  · refine ⟨k,b,hne.symm,hs.trans (Finset.pair_comm _ _),?_,?_,lj,lb⟩
    · rw [le _ js,show shifted S t k 0 = 0 from h0];rfl
    · rw [le _ bs,show (shifted S t b 0).natAbs = 1 by unfold shifted;omega];rfl

theorem coded_degree (S : List ℕ) (t : Grid) (c : FieldCode)
    {i j : ℕ} (hs : S.toFinset = {i,j}) (hi : letters t 1 i = []) (hj : letters t 1 j = [1])
    (hli : (line t i).2.length = 4) (hlj : (line t j).2.length = 4) :
    degreeP (encodeGrid c S t 1 ++ atom 2) = 4 := by
  have h (k : ℕ) : k ∈ indices S ↔ k = i ∨ k = j := by
    rw [← List.mem_toFinset,(indices_spec S).2,hs,Finset.mem_insert,Finset.mem_singleton]
  have terms (k : ℕ) (hk : k ∈ indices S) :
      (line t k).2.length = 4 ∧ (letters t 1 k).length ≤ 1 := by
    rcases (h k).mp hk with rfl|rfl
    · exact ⟨hli,by simp [hi]⟩
    · exact ⟨hlj,by simp [hj]⟩
  have bd (p : Poly) (hp : ∀ a ∈ p, a.1.length ≤ 4) : degreeP p ≤ 4 := by
    induction p with
    | nil => exact Nat.zero_le _
    | cons a p ih =>
      exact max_le (hp _ List.mem_cons_self) (ih (fun b hb => hp b (List.mem_cons_of_mem _ hb)))
  apply le_antisymm
  · apply bd
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨k,hk,h'⟩ := List.mem_flatMap.mp ha
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h'
      obtain ⟨he,hl⟩ := terms k hk
      have := List.mem_range.mp hn
      simp only [List.length_append,times_eq,List.length_replicate]
      omega
    · obtain rfl := List.mem_singleton.mp ha
      decide
  let a : Words × Coeff := (times 3 0 ++ letters t 1 j,emit c (dataAt (line t j).2 3))
  have ha : a ∈ encodeGrid c S t 1 ++ atom 2 := List.mem_append_left _
    (List.mem_flatMap.mpr ⟨j,(h j).mpr (Or.inr rfl),List.mem_map.mpr ⟨3,by simp [hlj],rfl⟩⟩)
  have h4 : a.1.length = 4 := by simp [a,times_eq,hj]
  exact h4 ▸ degree_ge ha

theorem seed_graph (d : Datum) (M : ℕ) (hl : live d = true)
    (hh : d.1.1.length = 4)
    (hm : Presented d (Example.bases Moving.P) (Moving.polys Moving.P M))
    (hr : (chart d 0).1.length = 1) :
    let q := ask (R31Roots57.seedState d 0)
    degreeP (graphP q) = 4 ∧
    ∃ z, Isolates (fieldQ q) z ∧ readP z q.2.2.2.1.1 =
      C (Moving.P : ℂ) * (X 0 - C (M : ℂ)) * (1 + X 1) := by
  intro q
  let S := Encode.dom (obtainTicket d).1
  let t := (chart d 0).2
  let c := (obtainTicket d).2.1
  have hp := chart_pair d hl hr ⟨M,hm⟩
  dsimp only at hp
  rw [hh] at hp
  obtain ⟨i,j,hne,hs,hi,hj,hli,hlj⟩ := translated_pair S t hp
  obtain ⟨z,hz,_,hw⟩ := moving_rows M d hl hm
  have hf : q.2.2.2.1.1 = encodeGrid c S (translate S t 1) 1 := by
    change encodeGrid c S (translate S t (chart d 0).1.length) (chart d 0).1.length = _
    rw [hr]
  have hd : dimQ q = 3 := congrArg (· + 2) hr
  refine ⟨?_,z,hz,?_⟩
  · rw [graphP,shiftP,hf,hd]
    exact coded_degree S _ c hs hi hj hli hlj
  · have his : i ∈ S.toFinset := by rw [hs];simp
    have hjs : j ∈ S.toFinset := by rw [hs];simp
    rw [hf,read_grid,hs,Finset.sum_pair hne]
    have ee (k) (hk : k ∈ S.toFinset) : readP z (termsAt c (translate S t 1) 1 k) =
        C (Moving.P : ℂ) * (X 0 - C (M : ℂ)) * mon (letters (translate S t 1) 1 k) := hw k hk 1
    rw [ee i his,ee j hjs,hi,hj,mul_add]
    simp only [R31Atlas59.mon,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]

theorem chart_length (d : Datum) (h : dimQ (ask (R31Roots57.seedState d 0)) = 3) :
    (chart d 0).1.length = 1 := Nat.add_right_cancel (m := 2) h

theorem graph_descent {q : R31Query57.Request} [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (M : ℕ) (h : ∃ z, Isolates (fieldQ q) z ∧ readP z q.2.2.2.1.1 =
      C (Moving.P : ℂ) * (X 0 - C (M : ℂ)) * (1 + X 1)) :
    readP α (graphP q) = C (Moving.P : K) * (X 0 - C (M : K)) * (1 + X 1) + X 2 ∧
    readP α q.2.2.2.1.2 = C (Moving.P : K) * (X 0 - C (M : K)) * X 1 := by
  obtain ⟨z,hz,he⟩ := h
  have hζ := hi.isolated.2.2 z hz.2.1
  rw [hζ] at he
  have hf : R31Atlas59.readP α q.2.2.2.1.1 = C (Moving.P : K) * (X 0 - C (M : K)) * (1 + X 1) := by
    apply MvPolynomial.map_injective σ σ.injective
    rw [cast_read,he]
    simp only [map_mul,map_sub,map_add,map_one,map_X,map_natCast]
  constructor
  · rw [graphP,shiftP,read_append,hf,read_atom,hd]
  obtain ⟨_,r,_,_,_,_,_,_,_,he,_,_,_,_,_,j,hj,hh⟩ := hi.basis
  have : j = 0 := by omega
  subst j
  rw [hh,hf]
  simp only [pderiv_mul,map_sub,map_add,pderiv_C,pderiv_X_self,
    pderiv_X_of_ne (show (0:ℕ) ≠ 0 + 1 by decide),show pderiv (0+1:ℕ) (1:RingP K) = 0 by simp,mul_zero,zero_mul,
    sub_zero,zero_add,add_zero,mul_one]
  ring

theorem moving_graph [NumberField K] {M : ℕ} (hi : InputData σ α (movingQ M)) :
    degreeP (graphP (movingQ M)) = 4 ∧
    readP α (graphP (movingQ M)) = C (Moving.P : K) * (X 0 - C (M : K)) * (1 + X 1) + X 2 ∧
    readP α (movingQ M).2.2.2.1.2 = C (Moving.P : K) * (X 0 - C (M : K)) * X 1 := by
  have hd := (moving_rank hi).1
  have h := seed_graph (Moving.datum M) M (Moving.witness M).1
    (by simp only [Moving.datum,dataOf,List.length_ofFn]) (Moving.presentation M)
    (chart_length _ hd)
  exact ⟨h.1,graph_descent hi hd M h.2⟩
end ExactGraph

section Contact
def contact8 {A : Type} [CommRing A] (p h x y t : A) :=
  h^3*x*y*t*(h*t+p*(x-h)*(h+y))

theorem hom_word (q : Request) (v : Pivot) (d : ℕ) (w : Words) (a : K) :
    homAt q v d (C a * (w.map X).prod) =
      X (slot q (v.1,0)) ^ (d-w.length) * (C a * (w.map (fun i => X (liftIndex q v i))).prod) := by
  rw [← word_eval]
  have he : (monomial (expo w) a).coeff = Finsupp.single (expo w) a := by
    ext i
    simp [coeff_monomial,Finsupp.single_apply]
  rw [homAt,he,Finsupp.sum_single_index (by simp),expo_len,word_eval]
  simp only [map_mul,rename_C,map_list_prod,List.map_map,Function.comp_def,rename_X]

theorem exact_contact (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (hl : degreeP (graphP q) = 4) (p : K)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2) (v : Pivot) :
    let Z := fun j => (X (slot q (v.1,j)) : RingP K)
    readP α (boundary q v) = contact8 (C p) (Z 0) (Z 1) (Z 2) (Z 3) := by
  intro Z
  have div : readP α (divisorP q v) = Z 0 * (Z 1 * (Z 2 * Z 3)) := by
    rw [divisorP,read_prod hc,tailY,y0,hd,show List.range 3 = [0,1,2] from rfl]
    simp only [List.map_cons,List.map_nil,read_atom,List.prod_cons,List.prod_nil,mul_one]
    rfl
  let W : Words → RingP K := fun w => (w.map X).prod
  have h : readP α (graphP q) =
      C p * W [0] + C (-p) * W [] + C p * W [0,1] + C (-p) * W [1] + C 1 * W [2] := by
    rw [hg]
    simp [W]
    ring
  rw [boundary,read_mul hc,div,graphHom,padded,hl,h,hom_add,hom_add,hom_add,hom_add]
  unfold W
  rw [hom_word,hom_word,hom_word,hom_word,hom_word]
  simp only [contact8,Z,List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,liftIndex,map_neg,map_one]
  ring

/-- Exact substitutions in a common frame. The exponent of the auxiliary
multiplier is eight. The three corner pivots are already normalized. -/
theorem boundary_table {A : Type} [CommRing A] (p i j k : A) :
    let x := 1+i*j
    let y := 1+i
    let a := 1+p*j*(1+k)
    let b := j+p*(1+k)
    contact8 p 1 x k i = i^2*x*k*a ∧
    contact8 p k (x*k) 1 i = i^2*x*k^5*a ∧
    contact8 p 1 y k (i*j) = i^2*y*k*j*b ∧
    contact8 p k (y*k) 1 (i*j) = i^2*y*k^5*j*b ∧
    contact8 p i 1 (i*j) k = i^5*j*k*(k+p*(1-i)*(1+j)) ∧
    contact8 p (i*j) j 1 k = i^3*j^5*k*(i*k+p*(1-i)*(1+i*j)) ∧
    contact8 p (i*j) 1 j k = i^3*j^5*k*(i*k+p*(1-i*j)*(1+i)) ∧
    contact8 p (i*j*k) k j 1 = i^3*j^5*k^5*(i+p*(1-i*j)*(1+i*k)) ∧
    contact8 p k (k*i) (k*j) 1 = i*j*k^6*(1+k*p*(i-1)*(1+j)) ∧
    contact8 p (k*j) (k*i*j) k 1 = i*j^5*k^6*(1+k*p*(i-1)*(1+j)) ∧
    contact8 p (k*i) k (k*i*j) 1 = i^5*j*k^6*(1+k*p*(1-i)*(1+j)) ∧
    contact8 p (k*i*j) (k*j) (k*i) 1 = i^5*j^5*k^6*(1+k*p*(1-i)*(1+j)) := by
  simp only [contact8]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem common_scalar {A : Type} [CommRing A] (p c h x y t : A) :
    contact8 p (c*h) (c*x) (c*y) (c*t) = c^8 * contact8 p h x y t := by
  unfold contact8
  ring

/-- Both containments with one exponent even in a nonreduced chart algebra.
A missing factor may be replaced by a unit in either product. -/
theorem sixth_power {A : Type} [CommRing A] (xs : List (A × ℕ))
    (he : ∀ x ∈ xs, 1 ≤ x.2 ∧ x.2 ≤ 6) :
    let E := (xs.map Prod.fst).prod
    let B := (xs.map fun x => x.1 ^ x.2).prod
    E ∣ B ∧ B ∣ E^6 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨h1,h2⟩ := he a List.mem_cons_self
    obtain ⟨hp,hq⟩ := ih (fun x hx => he _ (List.mem_cons_of_mem a hx))
    simp only [List.map_cons,List.prod_cons,mul_pow]
    exact ⟨mul_dvd_mul (dvd_pow_self _ (show 0 < a.2 from h1).ne') hp,mul_dvd_mul (pow_dvd_pow _ h2) hq⟩

theorem six_sharp (K : Type) [Field K] :
    let k := (X 0 : RingP K)
    contact8 1 k k k 1 = k^6 ∧ ¬k^6 ∣ (k^1)^5 := by
  intro k
  constructor
  · unfold contact8
    ring
  rw [pow_one,show k^6 = k^5 * k from pow_succ _ 5]
  rintro ⟨t,ht⟩
  have h : 1 = k * t := mul_left_cancel₀ (pow_ne_zero 5 (X_ne_zero 0 : k ≠ 0))
    (by rw [mul_one,← mul_assoc];exact ht)
  have he := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:K))) h
  simp [k] at he
end Contact

/-- The support and divisibility fields of the inherited Frame from
chart factorizations. All comparisons are in the site quotient. -/
theorem frame_contact {l : Site}
    (xs : List ((RingP K ⧸ ideal α (siteI q s v l)) × ℕ))
    (he : ∀ x ∈ xs, 1 ≤ x.2 ∧ x.2 ≤ 6)
    (hE : Associated (Ideal.Quotient.mk (ideal α (siteI q s v l)) (readP α (reducedP q l)))
      (xs.map Prod.fst).prod)
    (hB : Associated (Ideal.Quotient.mk (ideal α (siteI q s v l)) (readP α (boundary q v)))
      (xs.map fun x => x.1 ^ x.2).prod) :
    Vanish α (reducedP q l :: siteI q s v l) (boundary q v) ∧
    (readP α (reducedP q l)) ^ 6 ∈ ideal α (boundary q v :: siteI q s v l) ∧
    ∀ J : Ideal (RingP K), J.IsPrime →
      ideal α (boundary q v :: siteI q s v l) ≤ J → readP α (reducedP q l) ∈ J := by
  let π := Ideal.Quotient.mk (ideal α (siteI q s v l))
  have lift (p : Poly) (a : RingP K) (h : π (readP α p) ∣ π a) :
      a ∈ ideal α (p :: siteI q s v l) := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine (cons_ideal _ _ _ _).mpr ⟨b,a - b * readP α p,?_,by ring⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (a - b * readP α p) = 0
    rw [map_sub,map_mul,hx,mul_comm,sub_self]
  obtain ⟨hd,hp⟩ := sixth_power xs he
  have h : readP α (reducedP q l) ^ 6 ∈ ideal α (boundary q v :: siteI q s v l) := by
    apply lift
    rw [map_pow]
    exact hB.dvd.trans (hp.trans (pow_dvd_pow_of_dvd hE.symm.dvd 6))
  exact ⟨Ideal.Quotient.eq_zero_iff_mem.mpr (lift _ _ (hE.dvd.trans (hd.trans hB.symm.dvd))),
    h,fun _ hj hs => hj.mem_of_pow_mem 6 (hs h)⟩

theorem observed_pivots {f : Solver} {a : State} (req : Required f a) :
    let r := observed req
    letI := r.fld
    let q := ask a
    ∃ (F : Type) (_ : Field F) (τ : RingP r.K →+* F), RingHom.ker τ = ideal r.α [torusEq q] ∧
      ∀ s : Spec, (∀ p ∈ s.1.1, Fits (dimQ q+1) p) → Closure r.α q s →
      ∀ v ∈ pivots q s, AllZero r.α (baseI q s v) (rankOne q s v) ∧
        AllZero r.α (torusI q s v) (roundTrip q s v) ∧
        ((1 : RingP r.K) ∈ ideal r.α (baseI q s v) ∨
          ∃ ρ, Point τ ρ r.α q s v ∧ RingHom.ker ρ = ideal r.α (torusI q s v) ∧
          ∀ l : Site, Fits (widthQ q s) l.1.1 → ρ (readP r.α l.1.1) ≠ 0 →
          ∃ ψ, Point τ ψ r.α q s v ∧ RingHom.ker ψ = ideal r.α (both q s v l) ∧
          (∀ j < widthQ q s, ψ (X j) = ρ (X j)) ∧
          ψ (X (widthQ q s)) * ψ (readP r.α l.1.1) = 1) := by
  let r := observed req
  let := r.fld
  let := r.nf
  obtain ⟨F,k,τ,ht,h⟩ := pivot_fields r.input
  refine ⟨F,k,τ,ht,?_⟩
  intro s fit cl v hv
  have hg := h s fit cl v hv
  refine ⟨segre_closed r.input.isolated cl hv,?_,hg⟩
  rcases hg with hm | ⟨ρ,pt,hk,_⟩
  · intro p _
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (cons_ideal _ _ _ _).mpr ⟨0,_,(ideal r.α (baseI (ask a) s v)).mul_mem_left
      (readP r.α p) hm,by simp [r]⟩
  exact inverse_from_point pt r.input.isolated fit hv hk.le

theorem one_encoding [NumberField K] (hi : InputData σ α q) (H : List (Small K (dimQ q+1))) :
    ∃ h : Polys, (∀ p ∈ h, Fits (dimQ q+1) p) ∧ h.map (readP α) = H.map inc ∧
      ∃ e : Polys, Closure α q ((h,e),[],0) := by
  choose p hp he using fun x : Small K (dimQ q+1) => write_small hi.isolated hi.primitive.2 x
  refine ⟨H.map p,?_,?_,finite_closure _ _ _⟩
  · intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact hp x
  rw [List.map_map]
  exact List.map_congr_left (fun x _ => he x)

theorem relative_of_one (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) {H : List (Small K (dimQ q+1))}
    (hn : H ≠ []) (h1 : (1 : RingP K) ∈ Ideal.span (insert (readP α (torusEq q))
      (Set.range (fun j : Fin H.length => inc (H.get j)))))
    (hv : s.1.1.map (readP α) = H.map inc) (cl : Closure α q s)
    (a : Geometry τ α q s) : Relative α q :=
  ⟨F,inferInstance,τ,H,ht,hn,h1,fun _ _ eq _ cl' =>
    transport_geometry hc (hv.trans eq.symm) cl cl' a⟩

theorem observed_moving (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    let q := movingQ 1
    let H := movingH r.K q
    dimQ q = 3 ∧ Good 1 q.2.2.2.1.1 ∧ degreeP (graphP q) = 4 ∧
    readP r.α (graphP q) = C (Moving.P : r.K) * (X 0 - 1) * (1 + X 1) + X 2 ∧
    readP r.α q.2.2.2.1.2 = C (Moving.P : r.K) * (X 0 - 1) * X 1 ∧
    (∀ v : Pivot, let Z := fun j => (X (slot q (v.1,j)) : RingP r.K)
      readP r.α (boundary q v) = contact8 (C (Moving.P : r.K)) (Z 0) (Z 1) (Z 2) (Z 3)) ∧
    H.length = 12 ∧ H.map inc = aux12 (X 0) (X 1) (X 2) ∧
    (1 : RingP r.K) ∈ Ideal.span (insert (readP r.α (torusEq q)) (Set.range
      (fun j : Fin H.length => inc (H.get j)))) ∧
    (∃ h : Polys, (∀ p ∈ h, Fits (dimQ q+1) p) ∧ h.map (readP r.α) = H.map inc ∧
      ∃ e : Polys, Closure r.α q ((h,e),[],0)) ∧
    ∃ (F : Type) (_ : Field F) (τ : RingP r.K →+* F),
      RingHom.ker τ = ideal r.α [torusEq q] ∧
      ∀ h : Polys, (∀ p ∈ h, Fits (dimQ q+1) p) → h.map (readP r.α) = H.map inc →
      ∀ e : Polys, Closure r.α q ((h,e),[],0) →
      let s : Spec := ((h,e),[],0)
      widthQ q s = 48 ∧ (∀ v ∈ pivots q s, (1 : RingP r.K) ∈ ideal r.α (baseI q s v) ∨
        ∃ ρ, Point τ ρ r.α q s v ∧ RingHom.ker ρ ≤ ideal r.α (torusI q s v)) := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ 1) := r.input
  have hd := (moving_rank hi).1
  obtain ⟨hl,hg,hj⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hg hj
  obtain ⟨hn,he,h1⟩ := moving_span hi.isolated hd
  obtain ⟨F,k,t,ht,hp⟩ := pivot_fields hi
  refine ⟨hd,(moving_rank hi).2.1,hl,hg,hj,exact_contact hi.isolated hd hl _ hg,
    hn,he,h1,one_encoding hi _,F,k,t,ht,?_⟩
  intro h fit eq e cl s
  have len : h.length = 12 := (by simpa only [List.length_map] using congrArg List.length eq :
    h.length = (movingH r.K (movingQ 1)).length).trans hn
  refine ⟨?_,?_⟩
  · change h.length * (dimQ (movingQ 1)+1) = 48
    rw [len,hd]
  intro v hv
  rcases hp s fit cl v hv with hm|⟨ρ,pt,hk,_⟩
  · exact Or.inl hm
  exact Or.inr ⟨ρ,pt,hk.le⟩

namespace Ar
def row12 {A : Type} [CommRing A] (x y l : A) : List A :=
  [l,1,y,y*l,y,y*y,x*l,x,x*y,x*y*l,x*y,x*y*y]

def z4 {A : Type} [CommRing A] (x y t : A) := [1,x,y,t]

def entry {A : Type} [CommRing A] (x y l : A) (i : ℕ) :=
  ((row12 x y l)[i/4]?.getD 0) * ((z4 x y ((x-1)*l))[i%4]?.getD 0)

def retract (K : Type) [Field K] : RingP K →+* RingP K :=
  eval₂Hom C (fun i => if i < 48 then entry (X 5) (X 6) (X 0) i else X i)

theorem on_head {i : ℕ} (h : i < 48) :
    retract K (X i) = entry (X 5) (X 6) (X 0) i := by simp [retract,h]

theorem fixes (K : Type) [Field K] :
    retract K (X 5) = X 5 ∧ retract K (X 6) = X 6 ∧ retract K (X 0) = X 0 ∧
    ∀ i ≥ 48, retract K (X i) = X i := by
  refine ⟨?_,?_,?_,fun i hi => by simp [retract,Nat.not_lt.mpr hi]⟩ <;>
    simp [retract,entry,row12,z4]

theorem coordinates (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) :
    widthQ q s = 48 ∧ (1,0) ∈ pivots q s ∧ slot q (1,0) = 4 ∧
    ∀ i < 48, readP α (getP (embedP q s) i) =
      ((aux12 (X 0) (X 1) (X 2))[i/4]?.getD 0) * ((z4 (X 0) (X 1) (X 2))[i%4]?.getD 0) := by
  have len : s.1.1.length = 12 := by simpa [aux12] using congrArg List.length ha
  refine ⟨by rw [widthQ,len,hd],?_,by simp [slot,hd],?_⟩
  · exact List.mem_flatMap.mpr ⟨1,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩⟩
  intro i hi
  have hb : i/4 < s.1.1.length := by omega
  have hj : i%4 < dimQ q+1 := by omega
  have he : slot q (i/4,i%4) = i := by simp only [slot,hd];omega
  have hh := column (s := s) hc hb hj
  rw [he] at hh
  rw [hh]
  congr 1
  · rw [← ha,List.getElem?_map,List.getElem?_eq_getElem hb]
    simp [getP,hb]
  · generalize hn : i%4 = j
    have : j < 4 := by omega
    interval_cases j <;> rfl

theorem map_entry (r : RingP K →+* F) (i : ℕ) :
    r (entry (X 5) (X 6) (X 0) i) = entry (r (X 5)) (r (X 6)) (r (X 0)) i := by
  have aux (l : List (RingP K)) (k : ℕ) : r (l[k]?.getD 0) = (l.map r)[k]?.getD 0 := by
    rw [List.getElem?_map]
    cases l[k]? <;> simp
  rw [entry,map_mul,aux,aux]
  simp only [entry,row12,z4,List.map_cons,List.map_nil,map_mul,map_sub,map_one]

theorem chart_coord (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (t : RingP K →+* F) (l : F) (he : t (X 2) = (t (X 0)-1)*l) (i : ℕ) (hi : i < 48) :
    entry (t (X 0)) (t (X 1)) l i * (t (X 0)-1) = U t α q s i := by
  have aux (a : List (RingP K)) (k : ℕ) : t (a[k]?.getD 0) = (a.map t)[k]?.getD 0 := by
    rw [List.getElem?_map]
    cases a[k]? <;> simp
  have scale : (aux12 (X 0) (X 1) (X 2)).map t =
      (row12 (t (X 0)) (t (X 1)) l).map (fun x => x*(t (X 0)-1)) := by
    simp only [aux12,row12,List.map_cons,List.map_nil,map_mul,map_sub,map_one,he]
    simp only [List.cons.injEq]
    repeat' apply And.intro
    all_goals first | trivial | ring
  rw [U,atT,(coordinates hc hd ha).2.2.2 _ hi,map_mul,aux,aux,scale,List.getElem?_map]
  have he' : (z4 (X 0) (X 1) (X 2)).map t = z4 (t (X 0)) (t (X 1)) ((t (X 0)-1)*l) := by
    simp [z4,he]
  rw [he',entry]
  cases (row12 (t (X 0)) (t (X 1)) l)[i/4]? <;>
    simp only [Option.map_some,Option.map_none,Option.getD_some,Option.getD_none] <;> ring

theorem pivot_values (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (t : RingP K →+* F) :
    U t α q s (slot q (1,0)) = t (X 0)-1 ∧ U t α q s 0 = t (X 2) ∧
    U t α q s 5 = (t (X 0)-1)*t (X 0) ∧ U t α q s 6 = (t (X 0)-1)*t (X 1) := by
  obtain ⟨_,_,hh,h⟩ := coordinates hc hd ha
  simp only [hh,U,atT,h 4 (by decide),h 0 (by decide),h 5 (by decide),h 6 (by decide)]
  norm_num [aux12,z4]

theorem ar_point (K : Type) [Field K] :
    ∃ (F : Type) (_ : Field F) (j t : RingP K →+* F), Function.Injective j ∧
      t (X 0) = j (X 5) ∧ t (X 1) = j (X 6) ∧ t (X 2) = (j (X 5)-1)*j (X 0) ∧
      (∀ a, t (C a) = j (C a)) ∧ t (X 0) - 1 ≠ 0 ∧ t (productX K 3 * X 3 - 1) = 0 := by
  let F := FractionRing (RingP K)
  let j := algebraMap (RingP K) F
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hn : j (X 5)-1 ≠ 0 := by
    rw [← map_one j,← map_sub,map_ne_zero_iff _ hj]
    intro h
    have he := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:K))) h
    simp at he
  let w := (j (X 5)-1)*j (X 0)
  let D := j (X 5)*j (X 6)*w
  have hz (i : ℕ) : j (X i) ≠ 0 := (map_ne_zero_iff _ hj).mpr (X_ne_zero _)
  have hd : D ≠ 0 := mul_ne_zero (mul_ne_zero (hz _) (hz _)) (mul_ne_zero hn (hz _))
  let t := eval₂Hom (j.comp C) (fun i : ℕ =>
    if i = 0 then j (X 5) else if i = 1 then j (X 6) else if i = 2 then w else D⁻¹)
  refine ⟨F,inferInstance,j,t,hj,by simp [t],by simp [t],by simp [t,w],by simp [t],
    by simpa only [t,eval₂Hom_X',ite_true] using hn,?_⟩
  have h : t (productX K 3) = D := by
    simp [productX,show List.range 3 = [0,1,2] from rfl,t,D,mul_assoc]
  rw [map_sub,map_mul,map_one,h,show t (X 3) = D⁻¹ by simp [t],mul_inv_cancel₀ hd,sub_self]

/-- Normalized closure on Ar0 is a split polynomial chart. The first equality
includes every relation, not just its zero set over fields. -/
theorem chart_kernel [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s) :
    let I := ideal α (baseI q s (1,0))
    let π := Ideal.Quotient.mk I
    I = RingHom.ker (retract K) ∧ π.comp (retract K) = π ∧
      (retract K).comp (retract K) = retract K := by
  intro I π
  obtain ⟨hm,hv,hslot,_⟩ := coordinates hi.isolated hd ha
  obtain ⟨L,k,j,t,hj,hx,hy,hz,hC,hne,hD⟩ := ar_point K
  have tor : ideal α [torusEq q] ≤ RingHom.ker t := by
    apply (below_ideal _ _ _).mpr
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [RingHom.mem_ker,torus_read hi.isolated,hd]
    exact hD
  have left : I ≤ RingHom.ker (retract K) := by
    let r := j.comp (retract K)
    have ht := (pivot_values hi.isolated hd ha t).1
    have hnorm (i) (hi' : i < widthQ q s) :
        r (X i) * U t α q s (slot q (1,0)) = U t α q s i := by
      rw [hm] at hi'
      have he : t (X 2) = (t (X 0)-1)*j (X 0) := by rw [hx,hz]
      rw [RingHom.comp_apply,on_head hi',map_entry,← hx,← hy,ht]
      exact chart_coord hi.isolated hd ha t _ he i hi'
    have hco (c : K) : r (C c) = t (C c) := by simp [r,retract,hC]
    apply (below_ideal _ _ _).mpr
    intro p hp
    rw [RingHom.mem_ker,← map_eq_zero_iff j hj]
    change r (readP α p) = 0
    rcases List.mem_cons.mp hp with rfl|h
    · rw [read_sub,read_atom,read_one,map_sub,map_one,sub_eq_zero]
      exact mul_right_cancel₀ (ht.symm ▸ hne : U t α q s (slot q (1,0)) ≠ 0)
        ((hnorm _ (by omega)).trans (one_mul _).symm)
    obtain ⟨⟨hf,hh⟩,h0⟩ := cl.1 _ h
    have he := RingHom.mem_ker.mp (tor (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    rw [homogeneous_subst hi.isolated hco hnorm hf hh,ht] at he
    exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hne)
  obtain ⟨F,f,τ,hτ⟩ := torus_field hi.isolated
  have hn : τ (X 0)-1 ≠ 0 := by
    intro h
    have h' : X 0 - 1 ∈ RingHom.ker τ := by rw [RingHom.mem_ker,map_sub,map_one,h]
    rw [hτ] at h'
    have hh := RingHom.mem_ker.mp (tor h')
    rw [map_sub,map_one] at hh
    exact hne hh
  let l := τ (X 2) / (τ (X 0)-1)
  have he : τ (X 2) = (τ (X 0)-1)*l := (mul_div_cancel₀ _ hn).symm
  let r := eval₂Hom (τ.comp C) (entry (τ (X 0)) (τ (X 1)) l)
  have hco (a : K) : r (C a) = τ (C a) := by simp [r]
  have ht := (pivot_values hi.isolated hd ha τ).1
  have hnorm (i) (hi' : i < widthQ q s) :
      r (X i) * U τ α q s (slot q (1,0)) = U τ α q s i := by
    rw [hm] at hi'
    rw [show r (X i) = entry (τ (X 0)) (τ (X 1)) l i by simp [r],ht]
    exact chart_coord hi.isolated hd ha τ _ he i hi'
  have lift := (saturated hi hτ cl hv (ht.symm ▸ hn) hco hnorm).2
  have hr : π.comp (retract K) = π := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [retract]
    intro i
    by_cases hi' : i < 48
    · rw [RingHom.comp_apply,on_head hi',← sub_eq_zero,← map_sub]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      let a := fun (j : ℕ) (h : j < 48) => (X (⟨j,hm.symm ▸ h⟩ : Fin (widthQ q s)) :
        Small K (widthQ q s))
      let b := entry (a 5 (by decide)) (a 6 (by decide)) (a 0 (by decide)) i - a i hi'
      have hb : inc b = entry (X 5) (X 6) (X 0) i - X i := by
        let u := rename (Fin.val : Fin (widthQ q s) → ℕ) (R := K)
        have aux (w : List (Small K (widthQ q s))) (j : ℕ) :
            u (w[j]?.getD 0) = (w.map u)[j]?.getD 0 := by
          rw [List.getElem?_map]
          cases w[j]? <;> simp
        change u b = _
        unfold b entry
        rw [map_sub,map_mul,aux,aux]
        simp [a,u,row12,z4]
      rw [← hb]
      apply lift
      change r (inc b) = 0
      rw [hb,map_sub,map_entry]
      have h0 : r (X 0) = l := by simp [r,entry,row12,z4]
      have h5 : r (X 5) = τ (X 0) := by simp [r,entry,row12,z4]
      have h6 : r (X 6) = τ (X 1) := by simp [r,entry,row12,z4]
      rw [h0,h5,h6,sub_eq_zero]
      simp [r]
    · rw [RingHom.comp_apply,(fixes K).2.2.2 i (le_of_not_gt hi')]
  have right : RingHom.ker (retract K) ≤ I := by
    intro x h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π x = 0
    rw [← hr,RingHom.comp_apply,RingHom.mem_ker.mp h,map_zero]
  refine ⟨le_antisymm left right,hr,?_⟩
  apply DFunLike.ext
  intro x
  rw [RingHom.comp_apply,← sub_eq_zero,← map_sub]
  apply RingHom.mem_ker.mp
  apply left
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (retract K x - x) = 0
  rw [map_sub,← RingHom.comp_apply,hr,sub_self]

theorem reduced_det (p : K) :
    Matrix.det (!![1,0,0;0,1,0;0,1,p] : Matrix (Fin 3) (Fin 3) K) = p ∧
    Matrix.det (!![1,0,0;0,0,1;0,p,1] : Matrix (Fin 3) (Fin 3) K) = -p := by
  simp [Matrix.det_fin_three]

def dep := (List.range 48).filter fun i => decide (i ≠ 0 ∧ i ≠ 5 ∧ i ≠ 6)
theorem dep_mem (i : ℕ) : i ∈ dep ↔ i < 48 ∧ i ≠ 0 ∧ i ≠ 5 ∧ i ≠ 6 := by simp [dep]

def idx (i : ℕ) : Fin 48 := ⟨min i 47,by omega⟩
def smallRow (K : Type) [Field K] (i : ℕ) : Small K 48 :=
  X (idx i) - entry (X 5) (X 6) (X 0) i

theorem inc_row (i : ℕ) (hi : i < 48) :
    inc (smallRow K i) = X i - retract K (X i) := by
  let u := rename (Fin.val : Fin 48 → ℕ) (R := K)
  have aux (w : List (Small K 48)) (j : ℕ) :
      u (w[j]?.getD 0) = (w.map u)[j]?.getD 0 := by
    rw [List.getElem?_map]
    cases w[j]? <;> simp
  rw [on_head hi]
  change u (smallRow K i) = _
  unfold smallRow entry
  rw [map_sub,map_mul,aux,aux]
  simp [u,row12,z4,idx,min_eq_left (by omega : i ≤ 47)]

theorem rows_ideal {a : ℕ → Poly}
    (ha : ∀ i < 48, readP α (a i) = X i - retract K (X i)) :
    ideal α (dep.map a) = RingHom.ker (retract K) := by
  let J := ideal α (dep.map a)
  let π := Ideal.Quotient.mk J
  have hr : π.comp (retract K) = π := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [retract]
    intro i
    rw [RingHom.comp_apply]
    by_cases h : i ∈ dep
    · have he := gen α (ps := dep.map a) (List.mem_map.mpr ⟨i,h,rfl⟩)
      rw [ha _ ((dep_mem i).mp h).1] at he
      have he' : π (X i - retract K (X i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
      rw [map_sub,sub_eq_zero] at he'
      exact he'.symm
    rw [dep_mem] at h
    obtain ⟨h5,h6,h0,ht⟩ := fixes K
    rcases (show i = 0 ∨ i = 5 ∨ i = 6 ∨ 48 ≤ i by omega) with rfl|rfl|rfl|hi
    · rw [h0]
    · rw [h5]
    · rw [h6]
    · rw [ht _ hi]
  apply le_antisymm
  · apply (below_ideal _ _ _).mpr
    intro p hp
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hp
    have hi := ((dep_mem i).mp h).1
    rw [ha i hi,RingHom.mem_ker,map_sub,sub_eq_zero]
    obtain ⟨h5,h6,h0,_⟩ := fixes K
    have aux (w : List (RingP K)) (j : ℕ) :
        retract K (w[j]?.getD 0) = (w.map (retract K))[j]?.getD 0 := by
      rw [List.getElem?_map]
      cases w[j]? <;> simp
    rw [on_head hi,entry,map_mul,aux,aux]
    simp only [row12,z4,List.map_cons,List.map_nil,map_mul,map_sub,map_one,h5,h6,h0]
  · intro x h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π x = 0
    rw [← hr,RingHom.comp_apply,RingHom.mem_ker.mp h,map_zero]

open R31Model59 TrivSqZeroExt

theorem word_map {A : Type} [CommRing A] [Algebra K A] (x : ℕ → A) (p : Poly) :
    aeval x (readP α p) = ev α x p := by
  simp [R31Atlas59.readP,ev,word_eval,map_list_sum,map_list_prod,Function.comp_def]

theorem jac_zero {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
    (hc : Isolates (fieldQ q) (σ α)) (x : ℕ → A) (rs : Polys)
    (hr : rs.length = m)
    (hz : ev α x (detP (fieldQ q) (rs.map (jac m))) = 0) :
    ∃ y : ℕ → A, (∃ i < m, y i ≠ 0) ∧
      ∀ p ∈ rs, aeval (tangent x y) (readP α p) = aeval (tangent x (fun _ => 0)) (readP α p) := by
  rw [eval_det hc _ _ m (by rw [List.length_map,hr])] at hz
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let y := fun i => if h : i < m then v ⟨i,h⟩ else 0
  refine ⟨y,?_,?_⟩
  · by_contra! hn
    exact hv (funext fun i => by simpa [y,i.isLt] using hn i i.isLt)
  intro p hp
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
  have him : i < m := hr ▸ (List.getElem?_eq_some_iff.mp hi).choose
  have h := congrFun he ⟨i,him⟩
  rw [word_map,word_map]
  apply TrivSqZeroExt.ext
  · rw [tangent_base,tangent_base]
  rw [differential α x y (m := m) (fun j hj => by simp [y,Nat.not_lt.mpr hj]),
    differential α x (fun _ => 0) (m := m) (fun _ _ => rfl)]
  simp only [mul_zero,Finset.sum_const_zero]
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,List.getElem?_map,hi,Option.map_some,
    Option.getD_some,R31Model59.row,jac,getP,Pi.zero_apply] at h
  simpa [y] using h

theorem ar_etale (hc : Isolates (fieldQ q) (σ α))
    (p : K) (hn : p ≠ 0) (rs : Polys) (hr : rs.length = 48)
    (hb : X 5 - 1 ∈ rs.map (readP α))
    (hl : X 0 ∈ rs.map (readP α))
    (hg : X 0 + C p * (1 + X 6) ∈ rs.map (readP α))
    (hd : ∀ i ∈ dep, X i - retract K (X i) ∈ rs.map (readP α))
    (J : Ideal (RingP K)) (hJ : J.IsPrime) :
    readP α (detP (fieldQ q) (rs.map (jac 48))) ∉ J := by
  intro hj
  let A := RingP K ⧸ J
  let π := Ideal.Quotient.mkₐ K J
  let x := fun i : ℕ => π (X i)
  have hπ : aeval x = π := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
  have hz : ev α x (detP (fieldQ q) (rs.map (jac 48))) = 0 := by
    rw [← word_map,hπ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hj
  obtain ⟨y,⟨i,hi,hne⟩,he⟩ := jac_zero hc x rs hr hz
  let f : RingP K →ₐ[K] DualNumber A := aeval (tangent x y)
  let g : RingP K →ₐ[K] DualNumber A := aeval (tangent x (fun _ => 0))
  have eq (b) (h : b ∈ rs.map (readP α)) : f b = g b := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact he w hw
  have e0 := eq _ hl
  have e5 := eq _ hb
  rw [map_sub,map_one,map_sub,map_one,sub_left_inj] at e5
  have e6 := eq _ hg
  have cf (c : K) : f (C c) = g (C c) := by simp [f,g]
  rw [map_add,map_mul,map_add,map_one,map_add g,map_mul g,map_add g,map_one g,e0,
    add_right_inj,cf] at e6
  have u : IsUnit (g (C p)) := (isUnit_iff_ne_zero.mpr hn).map (g.toRingHom.comp C)
  have e6' := add_left_cancel (u.mul_left_cancel e6)
  have eqi : f (X i) = g (X i) := by
    by_cases h : i ∈ dep
    · have e := eq _ (hd i h)
      have aux (r : RingP K →ₐ[K] DualNumber A) (w : List (RingP K)) (j : ℕ) :
          r (w[j]?.getD 0) = (w.map r)[j]?.getD 0 := by
        rw [List.getElem?_map]
        cases w[j]? <;> simp
      rw [on_head hi,entry,map_sub,map_mul,aux,aux,map_sub g,map_mul g,aux,aux] at e
      simp only [row12,z4,List.map_cons,List.map_nil,map_mul,map_sub,map_one,e0,e5,e6',
        sub_left_inj] at e
      exact e
    rw [dep_mem] at h
    rcases (show i = 0 ∨ i = 5 ∨ i = 6 by omega) with rfl|rfl|rfl
    · exact e0
    · exact e5
    · exact e6'
  apply hne
  simpa [f,g] using congrArg TrivSqZeroExt.snd eqi

theorem contact_at [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    (p : K) (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2) :
    let E : RingP K := (X 5-1)*X 0*(X 0+C p*(1+X 6))
    readP α (boundary q (1,0)) - E * ((X 5-1)*(X 5*X 6)) ∈ ideal α (baseI q s (1,0)) := by
  intro E
  rw [(chart_kernel hi hd ha cl).1,RingHom.mem_ker,exact_contact hi.isolated hd hl p hg]
  have hs (i : ℕ) : slot q ((1,0).1,i) = 4+i := by simp [slot,hd]
  obtain ⟨h5,h6,h0,_⟩ := fixes K
  have h4 : retract K (X 4) = 1 := by simp [retract,entry,row12,z4]
  have h7 : retract K (X 7) = (X 5-1)*X 0 := by simp [retract,entry,row12,z4]
  have hu : retract K (C p) = C p := by simp [retract]
  simp only [E,contact8,hs,show 4+0=4 from rfl,show 4+1=5 from rfl,show 4+2=6 from rfl,
    show 4+3=7 from rfl,map_sub,map_mul,map_add,map_one,map_pow,h5,h6,h0,h4,h7,hu]
  ring

theorem chart_frame [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    (p : K) (hp : p ≠ 0) (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2) :
    ∃ l : Site, Frame α q s (1,0) l ∧ readP α l.1.1 = X 5*X 6 ∧
      l.2.1.1.map (readP α) = [X 5-1,X 0,X 0+C p*(1+X 6)] ∧
      ideal α l.1.2 = ideal α (baseI q s (1,0)) ∧ l.2.1.2 = [] ∧
      (l.1.2.map (readP α))[3]? = some (X 4-1) ∧
      (l.1.2.map (readP α))[4]? = some (X 7 - (X 5-1)*X 0) := by
  have hw := (coordinates hi.isolated hd ha).1
  choose a hfit he using fun i => write_small hi.isolated hi.primitive.2 (smallRow K i)
  have he' (i) (h : i < 48) : readP α (a i) = X i - retract K (X i) :=
    (he _).trans (inc_row _ h)
  obtain ⟨b,hb,eb⟩ := write_small hi.isolated hi.primitive.2 (X 5-1 : Small K 48)
  obtain ⟨w,hw',ew⟩ := write_small hi.isolated hi.primitive.2 (X 0 : Small K 48)
  obtain ⟨g,hg',eg⟩ := write_small hi.isolated hi.primitive.2 (X 0+C p*(1+X 6) : Small K 48)
  obtain ⟨d,hd',ed⟩ := write_small hi.isolated hi.primitive.2 (X 5*X 6 : Small K 48)
  simp [inc] at eb ew eg ed
  let l : Site := ((d,dep.map a),([b,w,g],[]),[])
  have hI : ideal α l.1.2 = ideal α (baseI q s (1,0)) :=
    (rows_ideal he').trans (chart_kernel hi hd ha cl).1.symm
  have hlen : l.1.2.length = 45 := by
    change (dep.map a).length = 45
    rw [List.length_map]
    decide
  let D := (X 5*X 6 : RingP K)
  let E : RingP K := (X 5-1)*X 0*(X 0+C p*(1+X 6))
  have er : readP α (reducedP q l) = E := by
    rw [reducedP,read_prod hi.isolated]
    simp [l,E,eb,ew,eg,mul_assoc]
  have hB := contact_at hi hd ha cl p hl hg
  have hs : ideal α (baseI q s (1,0)) ≤ ideal α (siteI q s (1,0) l) := by
    intro x hx
    exact (cons_ideal _ _ _ _).mpr ⟨0,x,hx,by simp⟩
  refine ⟨l,⟨?_,hd.symm,?_,?_,?_,?_,?_,?_⟩,ed,?_,hI,rfl,?_,?_⟩
  · rw [hlen,hd,hw]
  · rw [hw]
    intro c h
    simp only [l,List.append_nil,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
    rcases h with rfl|h|rfl|rfl|rfl
    · exact hd'
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact hfit i
    · exact hb
    · exact hw'
    · exact hg'
  · intro c h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hs (hI ▸ gen α h))
  · intro c h
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (cons_ideal _ _ _ _).mpr
    exact ⟨0,_,hI.symm ▸ gen α h,by simp⟩
  · intro J hj _
    refine ⟨_,List.mem_cons_self,?_⟩
    rw [frameJ,hw]
    let rs := l.1.2 ++ l.2.1.1 ++ l.2.1.2
    have hr : rs.length = 48 := by rw [show rs = _ from rfl,List.length_append,List.length_append,hlen];rfl
    apply ar_etale hi.isolated p hp _ hr _ _ _ _ J hj
    · exact List.mem_map.mpr ⟨b,by simp [rs,l],eb⟩
    · exact List.mem_map.mpr ⟨w,by simp [rs,l],ew⟩
    · exact List.mem_map.mpr ⟨g,by simp [rs,l],eg⟩
    · intro i hi'
      exact List.mem_map.mpr ⟨a i,List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨_,hi',rfl⟩)),he' _ ((dep_mem i).mp hi').1⟩
  · apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (cons_ideal _ _ _ _).mpr
    refine ⟨(X 5-1)*D,_,hs hB,?_⟩
    rw [er]
    unfold E D
    ring
  · intro J hJ hin
    have hsite : ideal α (siteI q s (1,0) l) ≤ J := by
      intro x hx
      exact hin ((cons_ideal _ _ _ _).mpr ⟨0,x,hx,by simp⟩)
    have nd : D ∉ J := by
      have hu := hsite (gen α List.mem_cons_self)
      rw [inverseEq,read_sub,read_mul hi.isolated,read_one,show l.1.1 = d from rfl,ed] at hu
      exact avoid_factor hJ hu
    have hmem : E * ((X 5-1)*D) ∈ J := by
      have htot := hin (gen α List.mem_cons_self)
      simpa only [sub_sub_cancel] using J.sub_mem htot (hsite (hs hB))
    rw [er]
    rcases hJ.mem_or_mem hmem with h|h
    · exact h
    have h5 := (hJ.mem_or_mem h).resolve_right nd
    exact J.mul_mem_right _ (J.mul_mem_right _ h5)
  · simp [l,eb,ew,eg]
  · change some (readP α (a 4)) = _
    rw [he' 4 (by decide)]
    simp [retract,entry,row12,z4]
  · change some (readP α (a 7)) = _
    rw [he' 7 (by decide)]
    simp [retract,entry,row12,z4]

theorem collision_prime [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    {l : Site} (he : readP α l.1.1 = X 5 * X 6) :
    ∃ J : Ideal (RingP K), J.IsPrime ∧ ideal α (siteI q s (1,0) l) ≤ J ∧
      readP α l.1.1 ∉ J ∧ X 5 - 1 ∈ J ∧ X 6 + 1 ∈ J ∧ X 0 ∈ J ∧ X 7 ∈ J := by
  let x := fun i : ℕ => if i = 5 then (1 : K) else if i = 6 ∨ i = 48 then -1 else 0
  let r := (MvPolynomial.eval x).comp (retract K)
  have h5 : r (X 5) = 1 := by rw [RingHom.comp_apply,(fixes K).1,eval_X];rfl
  have h6 : r (X 6) = -1 := by rw [RingHom.comp_apply,(fixes K).2.1,eval_X];rfl
  have h0 : r (X 0) = 0 := by rw [RingHom.comp_apply,(fixes K).2.2.1,eval_X];rfl
  have hw : r (X (widthQ q s)) = -1 := by
    rw [(coordinates hi.isolated hd ha).1,RingHom.comp_apply,(fixes K).2.2.2 48 le_rfl,eval_X]
    rfl
  have h7 : r (X 7) = 0 := by
    simp [r,retract,entry,row12,z4,x]
  refine ⟨RingHom.ker r,RingHom.ker_isPrime r,?_,?_,?_,?_,?_,?_⟩
  · apply (below_ideal _ _ _).mpr
    intro p h
    rcases List.mem_cons.mp h with rfl|h
    · rw [RingHom.mem_ker,inverseEq,read_sub,read_mul hi.isolated,read_atom,read_one,he]
      simp [hw,h5,h6]
    have hm := gen α (ps := baseI q s (1,0)) h
    rw [(chart_kernel hi hd ha cl).1,RingHom.mem_ker] at hm
    rw [RingHom.mem_ker,RingHom.comp_apply,hm,map_zero]
  all_goals simp [RingHom.mem_ker,he,h5,h6,h0,h7]

theorem selected_site (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    letI := r.nf
    let q := movingQ 1
    let H := movingH r.K q
    ∀ h : Polys, h.map (readP r.α) = H.map inc → ∀ e : Polys, Closure r.α q ((h,e),[],0) →
      let s : Spec := ((h,e),[],0)
      (1,0) ∈ pivots q s ∧ slot q (1,0) = 4 ∧
      ideal r.α (baseI q s (1,0)) = RingHom.ker (retract r.K) ∧
      ∃ l : Site, Frame r.α q s (1,0) l ∧ readP r.α l.1.1 = X 5*X 6 ∧
        l.2.1.1.map (readP r.α) = [X 5-1,X 0,X 0+C (Moving.P : r.K)*(1+X 6)] ∧
        ∃ J : Ideal (RingP r.K), J.IsPrime ∧ ideal r.α (siteI q s (1,0) l) ≤ J ∧
          readP r.α l.1.1 ∉ J ∧ X 5 - 1 ∈ J ∧ X 6 + 1 ∈ J ∧ X 0 ∈ J ∧ X 7 ∈ J := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ 1) := r.input
  intro _ _ _ h eq e cl s
  have hd := (moving_rank hi).1
  have ha : s.1.1.map (readP r.α) = aux12 (X 0) (X 1) (X 2) :=
    eq.trans (moving_span hi.isolated hd).2.1
  obtain ⟨_,hv,hs,_⟩ := coordinates hi.isolated hd ha
  obtain ⟨hl,hg,_⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hg
  have hn : (Moving.P : r.K) ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
  obtain ⟨l,hl',hD,hE,_⟩ := chart_frame hi hd ha cl _ hn hl hg
  exact ⟨hv,hs,(chart_kernel hi hd ha cl).1,l,hl',hD,hE,collision_prime hi hd ha cl hD⟩

/-! The signed determinant and local logarithmic frame on Ar0. -/
open Matrix
abbrev I48 := Fin 48
abbrev Sq (A : Type) := Matrix I48 I48 A

theorem scaleRow (A : Sq F) (r : I48) (c : F) :
    (A.updateRow r (c • A r)).det = c * A.det := by
  rw [det_updateRow_smul]
  have h : A.updateRow r (A r) = A := by
    ext i j
    by_cases hi : i = r <;> simp [updateRow_apply,hi]
  rw [h]

theorem addRow (A : Sq F) (i j : I48) (h : i ≠ j) (c : F) (w : I48 → F)
    (eq : w = A i + c • A j) : (A.updateRow i w).det = A.det := by
  rw [eq,det_updateRow_add_smul_self _ h]

theorem signs (N M : Sq F) (p b d t l : F) (e : ℕ → I48 → F)
    (ht : ∀ i : I48, i.val < 45 → N i = M i)
    (h4 : N 3 = e 4)
    (h7 : N 4 = e 7 - ((b-1) • e 0 + l • e 5))
    (n1 : N 45 = e 5 - b • e 4)
    (n2 : N 46 = e 6 - d • e 4)
    (n3 : N 47 = e 7 - t • e 4)
    (m1 : M 45 = e 5) (m2 : M 46 = e 0) (m3 : M 47 = e 0 + p • e 6) :
    p * N.det = -(b-1) * M.det := by
  let A := N.updateRow 45 (e 5)
  have ha : A.det = N.det := addRow _ 45 3 (by decide) b _ (by rw [n1,h4,sub_add_cancel])
  let B := A.updateRow 46 (e 6)
  have hb : B.det = A.det := addRow _ 46 3 (by decide) d _ (by
    simp [A,n2,h4,show (46:I48) ≠ 45 by decide,show (3:I48) ≠ 45 by decide])
  let D := B.updateRow 47 (e 7)
  have hd : D.det = B.det := addRow _ 47 3 (by decide) t _ (by
    simp [B,A,updateRow_ne,n3,h4])
  let E := D.updateRow 47 ((b-1) • e 0 + l • e 5)
  have he : E.det = D.det := addRow _ 47 4 (by decide) (-1) _ (by
    simp [D,B,A,updateRow_ne,h7])
  let G := E.updateRow 47 ((b-1) • e 0)
  have hg : G.det = E.det := addRow _ 47 45 (by decide) (-l) _ (by
    simp [E,D,B,A,updateRow_ne])
  let U := G.updateRow 46 (p • G 46)
  have hu : U.det = p * N.det := by rw [show U = _ from rfl,scaleRow,hg,he,hd,hb,ha]
  let V := M.updateRow 47 (p • e 6)
  have hv : V.det = M.det := addRow _ 47 46 (by decide) (-1) _ (by rw [m3,m2];module)
  let W := V.updateRow 46 ((b-1) • V 46)
  have hw : W.det = (b-1) * M.det := by rw [show W = _ from rfl,scaleRow,hv]
  have hs : U = W.submatrix (Equiv.swap 46 47) id := by
    ext i j
    by_cases h : i = 46
    · subst i
      simp [U,G,E,D,B,A,W,V,updateRow_apply]
    by_cases k : i = 47
    · subst i
      simp [U,G,E,D,B,A,W,V,updateRow_apply,m2]
    rw [submatrix_apply,Equiv.swap_apply_of_ne_of_ne h k]
    by_cases z : i = 45
    · subst i
      simp [U,G,E,D,B,A,W,V,updateRow_apply,m1]
    have hl : i.val < 45 := by
      have i1 : i.val ≠ 46 := fun h' => h (Fin.ext h')
      have i2 : i.val ≠ 47 := fun h' => k (Fin.ext h')
      have i3 : i.val ≠ 45 := fun h' => z (Fin.ext h')
      omega
    simp [U,G,E,D,B,A,W,V,updateRow_apply,h,k,z,ht i hl]
  rw [← hu,hs,det_permute,Equiv.Perm.sign_swap (by decide : (46:I48) ≠ 47),hw]
  simp
  ring

def dir (i : ℕ) (j : I48) : F := if i = j.val then 1 else 0
section
variable [Algebra K F]
def derivAt (x : ℕ → F) (w : RingP K) (j : I48) :=
  (aeval (tangent x (fun i => dir i j)) w).snd

theorem partial_dir (x : ℕ → F) (p : Poly) (j : I48) :
    ev α x (partialP j.val p) = derivAt x (readP α p) j := by
  have hy (i : ℕ) (h : 48 ≤ i) : (dir i j : F) = 0 := by
    simp [dir,show i ≠ j.val by omega]
  rw [derivAt,word_map,differential α x _ hy]
  simp [dir,Fin.val_inj]

theorem dir_atom (x : ℕ → F) (i : ℕ) (j : I48) :
    ev α x (partialP j.val (atom i)) = dir i j := by
  rw [partial_dir,read_atom,derivAt,aeval_X,tangent_snd]

def full (α : K) (x : ℕ → F) (rs : List Polys) : Sq F :=
  Matrix.of fun i j : I48 => R31Model59.row α x (rs[i.val]?.getD []) j.val

theorem jac_entry (x : ℕ → F) (rs : List Polys) (i : I48) (p : Poly)
    (h : rs[i.val]? = some (jac 48 p)) :
    full α x rs i = derivAt x (readP α p) := by
  funext j
  simp [full,h,R31Model59.row,getP,jac,j.isLt,partial_dir]

theorem log_entry (hc : Isolates (fieldQ q) (σ α)) (x : ℕ → F) (hh : x 4 = 1)
    (rs : List Polys) (i : I48) (k : ℕ)
    (h : rs[i.val]? = some (logRow (fieldQ q) 48 (atom 4) (atom k))) :
    full α x rs i = dir k - x k • dir 4 := by
  funext j
  simp [full,h,R31Model59.row,getP,logRow,j.isLt,ev_sub,ev_mul hc,dir_atom,hh]

theorem drows (x : ℕ → F) (p : K) :
    derivAt x (X 4 - 1 : RingP K) = dir 4 ∧
    derivAt x (X 7 - (X 5-1)*X 0 : RingP K) = dir 7 - ((x 5-1) • dir 0 + x 0 • dir 5) ∧
    derivAt x (X 5 - 1 : RingP K) = dir 5 ∧
    derivAt x (X 0 : RingP K) = dir 0 ∧
    derivAt x (X 0 + C p*(1 + X 6) : RingP K) = dir 0 + algebraMap K F p • dir 6 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> funext j <;>
    simp [derivAt,snd_mul,Algebra.smul_def]

  · exact mul_comm _ _
  · rw [IsScalarTower.algebraMap_apply K F (DualNumber F) p,TrivSqZeroExt.algebraMap_eq_inl]
    simp

theorem jac_mapped (x : ℕ → F) (rs : Polys) (i : I48) (w : RingP K)
    (h : (rs.map (readP α))[i.val]? = some w) :
    full α x (rs.map (jac 48)) i = derivAt x w := by
  rw [List.getElem?_map] at h
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  exact jac_entry x _ _ _ (by rw [List.getElem?_map,ha];rfl)

theorem signed_eval (hc : Isolates (fieldQ q) (σ α)) (x : ℕ → F) (hh : x 4 = 1)
    (p : K) (rs us : Polys)
    (h : rs.length = 45)
    (hr : (rs.map (readP α))[3]? = some (X 4-1))
    (ht : (rs.map (readP α))[4]? = some (X 7 - (X 5-1)*X 0))
    (hu : us.map (readP α) = [X 5-1,X 0,X 0+C p*(1+X 6)]) :
    let pull := rs.map (jac 48) ++ [atom 5,atom 6,atom 7].map (logRow (fieldQ q) 48 (atom 4))
    let frame := (rs ++ us).map (jac 48)
    algebraMap K F p * ev α x (detP (fieldQ q) pull) =
      -(x 5-1) * ev α x (detP (fieldQ q) frame) := by
  intro pull frame
  have len : (rs.map (jac 48)).length = 45 := by rw [List.length_map,h]
  have hlen : us.length = 3 := by simpa using congrArg List.length hu
  rw [eval_det hc x pull 48 (by simp [pull,h]),eval_det hc x frame 48 (by simp [frame,h,hlen])]
  have htop (i : I48) (hi : i.val < 45) :
      full α x pull i = full α x frame i := by
    have h' : i.val < (rs.map (jac 48)).length := by omega
    funext j
    simp only [full,Matrix.of_apply,pull,frame,List.map_append,List.getElem?_append_left h']
  obtain ⟨h4,h7,h5,h0,h6⟩ := drows x p
  have hv (i : I48) (hi : i.val < 45) (w : RingP K)
      (he : (rs.map (readP α))[i.val]? = some w) : full α x pull i = derivAt x w := by
    rw [htop i hi]
    apply jac_mapped
    rw [List.map_append,List.getElem?_append_left (by rw [List.length_map,h];exact hi),he]
  apply signs (full α x pull) (full α x frame) _ _ (x 6) (x 7) (x 0) dir htop
  · exact (hv 3 (by decide) _ hr).trans h4
  · exact (hv 4 (by decide) _ ht).trans h7
  · apply log_entry hc _ hh
    rw [List.getElem?_append_right (by rw [len];decide),len]
    rfl
  · apply log_entry hc _ hh
    rw [List.getElem?_append_right (by rw [len];decide),len]
    rfl
  · apply log_entry hc _ hh
    rw [List.getElem?_append_right (by rw [len];decide),len]
    rfl
  · refine Eq.trans (jac_mapped _ _ _ _ ?_) h5
    rw [List.map_append,List.getElem?_append_right (by rw [List.length_map,h];decide),
        List.length_map,h,hu]
    rfl
  · refine Eq.trans (jac_mapped _ _ _ _ ?_) h0
    rw [List.map_append,List.getElem?_append_right (by rw [List.length_map,h];decide),
        List.length_map,h,hu]
    rfl
  · refine Eq.trans (jac_mapped _ _ _ _ ?_) h6
    rw [List.map_append,List.getElem?_append_right (by rw [List.length_map,h];decide),
        List.length_map,h,hu]
    rfl


end

theorem signed_pull (hc : Isolates (fieldQ q) (σ α)) (r : RingP K →+* F)
    (hd : dimQ q = 3) (hm : widthQ q s = 48) (hh : r (X 4) = 1)
    (l : Site) (p : K) (h : l.1.2.length = 45)
    (hr : (l.1.2.map (readP α))[3]? = some (X 4-1))
    (ht : (l.1.2.map (readP α))[4]? = some (X 7 - (X 5-1)*X 0))
    (hu : l.2.1.1.map (readP α) = [X 5-1,X 0,X 0+C p*(1+X 6)]) (hv : l.2.1.2 = []) :
    r (C p) * r (readP α (pullJ q s (1,0) l)) =
      -(r (X 5)-1) * r (readP α (frameJ q s l)) := by
  let : Algebra K F := (r.comp C).toAlgebra
  let x : ℕ → F := fun i => r (X i)
  have hx : (aeval x : RingP K →ₐ[K] F).toRingHom = r := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change aeval x (C c) = _
      rw [aeval_C]
      rfl
    intro i
    change aeval x (X i) = _
    rw [aeval_X]
  have he (a : Poly) : r (readP α a) = ev α x a := (DFunLike.congr_fun hx _).symm.trans
    (word_map x a)
  have hy : tailY q (1,0) = [atom 5,atom 6,atom 7] := by
    simp [tailY,slot,hd,show List.range 3 = [0,1,2] from rfl]
  have hz : y0 q (1,0) = atom 4 := by simp [y0,slot,hd]
  rw [he,he,pullJ,frameJ,hm,hv,List.append_nil,hy,hz]
  exact signed_eval hc x hh p l.1.2 l.2.1.1 h hr ht hu

theorem chart_values (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (hk : RingHom.ker τ = ideal α [torusEq q])
    {r : RingP K →+* F} (a : Point τ r α q s (1,0)) :
    r (X 4) = 1 ∧ r (X 5) = τ (X 0) ∧ r (X 6) = τ (X 1) ∧
      (r (X 5)-1)*r (X 0) = τ (X 2) ∧ r (X 5) * r (X 6) ≠ 0 := by
  obtain ⟨hm,_,hs,_⟩ := coordinates hc hd ha
  obtain ⟨hu,ht,h5,h6⟩ := pivot_values hc hd ha τ
  have aux (i) (hi : i < 48) := a.norm i (hm.symm ▸ hi)
  have h4 : r (X 4) = 1 := by
    apply mul_right_cancel₀ a.hu
    rw [aux 4 (by decide),one_mul,hs]
  have e5 : r (X 5) = τ (X 0) := by
    apply mul_right_cancel₀ a.hu
    rw [aux 5 (by decide),h5,hu,mul_comm]
  have e6 : r (X 6) = τ (X 1) := by
    apply mul_right_cancel₀ a.hu
    rw [aux 6 (by decide),h6,hu,mul_comm]
  refine ⟨h4,e5,e6,?_,?_⟩
  · rw [e5,← hu,mul_comm,aux 0 (by decide),ht]
  rw [e5,e6]
  exact mul_ne_zero (tor_nonzero hc hk 0 (by omega)) (tor_nonzero hc hk 1 (by omega))


def delta (r : RingP K →+* F) (p : K) := -(r (C p) * (r (X 5) * r (X 6)))⁻¹

theorem c_reg (r : RingP K →+* F) (k : K) (n : ℕ) : r (C k) ∈ reg r n :=
  ⟨C k,by simp [finiteMap]⟩

theorem power_reg {r : RingP K →+* F} (p : K) (hd : dimQ q = 3)
    (hh : widthQ q s = 48) (l : Site) (a : Point τ r α q s (1,0))
    (hf : r (X 5) = τ (X 0)) (hg : r (X 6) = τ (X 1))
    (ht : (r (X 5)-1)*r (X 0) = τ (X 2))
    (hb : readP α l.1.1 = X 5*X 6)
    (hinv : r (X (widthQ q s)) * r (readP α l.1.1) = 1)
    (hc : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1) :
    delta r p ∈ reg r 49 ∧ ∀ z ∈ basics q, delta r p * atT τ α z ∈ reg r 49 := by
  let R := reg r 49
  have hd' : delta r p ∈ R := by
    rw [hh,hb,map_mul] at hinv
    have hδ : delta r p = -(r (X 48) * r (C p⁻¹)) := by
      have hi : (r (X 5)*r (X 6))⁻¹ = r (X 48) := (eq_inv_of_mul_eq_one_left hinv).symm
      rw [delta,_root_.mul_inv_rev,hi,show r (C p⁻¹) = (r (C p))⁻¹ from map_inv₀ (r.comp C) p]
    rw [hδ]
    exact R.neg_mem (R.mul_mem (in_reg r (by decide : 48 < 49)) (c_reg r _ _))
  refine ⟨hd',?_⟩
  have xb : r (X 5) ∈ R := in_reg r (by decide : 5 < 49)
  have xd : r (X 6) ∈ R := in_reg r (by decide : 6 < 49)
  have xt : τ (X 2) ∈ R := ht ▸ R.mul_mem (R.sub_mem xb R.one_mem) (in_reg r (by decide : 0 < 49))
  have u := R.mul_mem (c_reg r p 49) (R.sub_mem xb R.one_mem)
  intro z hz
  apply R.mul_mem hd'
  simp only [basics,List.mem_cons,List.not_mem_nil,or_false] at hz
  unfold atT
  rcases hz with rfl|rfl|rfl
  · rw [hc,map_add,map_mul,map_mul,map_sub,map_one,map_add,map_one,← a.co,← hf,← hg]
    exact R.add_mem (R.mul_mem u (R.add_mem R.one_mem xd)) xt
  · rw [shiftP,hd,read_atom]
    exact xt
  · rw [hj,map_mul,map_mul,map_sub,map_one,← a.co,← hf,← hg]
    exact R.mul_mem u xd

theorem jacobian_eq [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    (p : K) (hp : p ≠ 0) (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (l : Site) (r : RingP K →+* F) (h4 : r (X 4) = 1)
    (hn : r (X 5)*r (X 6) ≠ 0)
    (hu : l.2.1.1.map (readP α) = [X 5-1,X 0,X 0+C p*(1+X 6)])
    (hker : RingHom.ker r = ideal α (both q s (1,0) l))
    (hs : r (C p) * r (readP α (pullJ q s (1,0) l)) =
      -(r (X 5)-1) * r (readP α (frameJ q s l))) :
    r (readP α (factorLeft q s (1,0) l)) =
    r (readP α (denom q s (1,0) l)) * delta r p := by
  have hy : r (readP α (y0 q (1,0))) = 1 := by simp [y0,slot,hd,read_atom,h4]
  have hd' : r (readP α (denom q s (1,0) l)) =
      r (readP α (frameJ q s l)) * r (readP α (boundary q (1,0))) := by
    rw [denom,boundary,divisorP,read_mul hi.isolated,read_prod hi.isolated,read_prod hi.isolated]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,read_pow hi.isolated,
      read_prod hi.isolated,map_mul,map_pow,hy,one_pow,one_mul,mul_one,mul_assoc]
  have hB := contact_at hi hd ha cl p hl hg
  have sub : ideal α (baseI q s (1,0)) ≤ RingHom.ker r := by
    rw [hker]
    apply (below_ideal _ _ _).mpr
    exact fun _ he => gen α (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
  have hb := RingHom.mem_ker.mp (sub hB)
  rw [map_sub,sub_eq_zero] at hb
  have hnp : r (C p) ≠ 0 := (map_ne_zero_iff (r.comp C) (r.comp C).injective).mpr hp
  rw [hd',hb,factorLeft,read_prod hi.isolated,reducedP]
  simp only [read_prod hi.isolated,hu,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,read_pow hi.isolated,
    map_mul,map_pow,hy,one_pow,mul_one,map_sub,map_add,map_one]
  unfold delta
  rw [← inv_neg,← div_eq_mul_inv,eq_div_iff (neg_ne_zero.mpr (mul_ne_zero hnp hn))]
  linear_combination -(r (X 5)-1)*r (X 0)*(r (X 0)+r (C p)*(1+r (X 6))) *
    (r (X 5)*r (X 6)) * hs


def here (τ : RingP K →+* F) (p : K) (i : Patch F) : Prop :=
  i.u = τ (X 0)-1 ∧ i.h = τ (X 0)*τ (X 1)*i.u^2 ∧ i.d = 2 ∧
  i.δ = -(τ (C p)*(τ (X 0)*τ (X 1)))⁻¹ ∧ τ (X 0)*τ (X 1) ∈ i.R

theorem same_chart (p : K) (L : List (Patch F)) (h : ∀ i ∈ L, here τ p i) :
    Compatible (reg τ 4) L := by
  let T := reg τ 4
  have b : τ (X 0) ∈ T := in_reg τ (by decide : 0 < 4)
  have d : τ (X 1) ∈ T := in_reg τ (by decide : 1 < 4)
  have u (i) (hi : i ∈ L) : i.u ∈ T := (h i hi).1.symm ▸ T.sub_mem b T.one_mem
  refine ⟨u,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [(h i hi).2.1]
    exact T.mul_mem (T.mul_mem b d) (T.pow_mem (u i hi) 2)
  · intro i hi
    rw [(h i hi).2.2.2.1,inv_neg,inv_inv]
    exact Subring.subset_closure (Set.mem_insert_of_mem _ (T.neg_mem
      (T.mul_mem (c_reg τ _ _) (T.mul_mem b d))))
  · intro i hi j hj
    rw [(h i hi).1,← (h j hj).1,div_self j.hu]
    exact j.R.one_mem
  · intro i hi j hj
    rw [R31Resolve60.tag,(h i hi).2.1,(h i hi).2.2.1,(h i hi).1,← (h j hj).1,
      mul_div_cancel_right₀ _ (pow_ne_zero _ j.hu)]
    exact (h j hj).2.2.2.2
  · intro i hi j hj
    rw [(h j hj).2.2.2.1,← (h i hi).2.2.2.1,div_self i.hδ]
    exact Subring.one_mem _

def available (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec) (v : Pivot) :=
  (1 : RingP K) ∈ ideal α (baseI q s v) ∨
  ∃ ρ, Point τ ρ α q s v ∧ RingHom.ker ρ = ideal α (torusI q s v) ∧
      ∀ l : Site, Fits (widthQ q s) l.1.1 → ρ (readP α l.1.1) ≠ 0 →
      ∃ ψ, Point τ ψ α q s v ∧ RingHom.ker ψ = ideal α (both q s v l) ∧
      (∀ j < widthQ q s, ψ (X j) = ρ (X j)) ∧ ψ (X (widthQ q s)) * ψ (readP α l.1.1) = 1

theorem local_site [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    (p : K) (hp : p ≠ 0) (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (hk : RingHom.ker τ = ideal α [torusEq q])
    (havePt : available τ α q s (1,0)) :
    ∃ l : Site, readP α l.1.1 = X 5*X 6 ∧
      l.2.1.1.map (readP α) = [X 5-1,X 0,X 0+C p*(1+X 6)] ∧
      (∃ i : Patch F, here τ p i ∧ ∃ a : LocalFrame τ α q s (1,0) l i,
        RingHom.ker a.ρ = ideal α (both q s (1,0) l)) ∧
      ∃ J : Ideal (RingP K), J.IsPrime ∧ ideal α (siteI q s (1,0) l) ≤ J ∧
        readP α l.1.1 ∉ J ∧ X 5 - 1 ∈ J ∧ X 6 + 1 ∈ J ∧ X 0 ∈ J ∧ X 7 ∈ J := by
  obtain ⟨l,hf,hD,hE,_,he,h3,h7⟩ := chart_frame hi hd ha cl p hp hl hg
  refine ⟨l,hD,hE,?_,collision_prime hi hd ha cl hD⟩
  have hw := (coordinates hi.isolated hd ha).1
  rcases havePt with h | ⟨ρ,a,_,pick⟩
  · rw [(chart_kernel hi hd ha cl).1,RingHom.mem_ker,map_one] at h
    exact (one_ne_zero h).elim
  have nd : ρ (readP α l.1.1) ≠ 0 := by
    rw [hD,map_mul]
    exact (chart_values hi.isolated hd ha hk a).2.2.2.2
  obtain ⟨r,pt,ker,_,inv⟩ := pick l (hf.ambient _ List.mem_cons_self) nd
  obtain ⟨h4,h5,h6,ht,hn⟩ := chart_values hi.isolated hd ha hk pt
  have hu := (pivot_values hi.isolated hd ha τ).1
  have nu : τ (X 0)-1 ≠ 0 := hu ▸ pt.hu
  have np : r (C p) ≠ 0 := (map_ne_zero_iff (r.comp C) (r.comp C).injective).mpr hp
  have nbd : τ (X 0)*τ (X 1) ≠ 0 := by rw [← h5,← h6]; exact hn
  let i : Patch F := ⟨reg r 49,τ (X 0)-1,delta r p,τ (X 0)*τ (X 1)*(τ (X 0)-1)^2,
    2,nu,neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero np hn)),mul_ne_zero nbd (pow_ne_zero _ nu)⟩
  have len : l.1.2.length = 45 := by have := hf.codim; omega
  have hs := signed_pull hi.isolated r hd hw h4 l p len h3 h7 hE he
  have hh : here τ p i := by
    refine ⟨rfl,rfl,rfl,?_,?_⟩
    · change delta r p = _
      rw [delta,pt.co,h5,h6]
    · rw [← h5,← h6]
      exact (reg r 49).mul_mem (in_reg r (by decide : 5 < 49)) (in_reg r (by decide : 6 < 49))
  refine ⟨i,hh,⟨r,pt,ker.le,hf,hu.symm,?_,?_,jacobian_eq hi hd ha cl p hp hl hg l r h4 hn hE ker hs,
    (power_reg p hd hw l pt h5 h6 ht hD inv hg hj).2⟩,ker⟩
  · rw [hw]
  rw [R31Resolve60.tag,hh.2.1,hh.2.2.1,mul_div_cancel_right₀ _ (pow_ne_zero _ i.hu),hD,map_mul,h5,h6]


theorem outside [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s) :
    ∃ J : Ideal (RingP K), J.IsPrime ∧ ideal α (baseI q s (1,0)) ≤ J ∧ X 5 * X 6 ∈ J := by
  let r := (MvPolynomial.eval (fun _ : ℕ => (0:K))).comp (retract K)
  refine ⟨RingHom.ker r,RingHom.ker_isPrime r,?_,?_⟩
  · rw [(chart_kernel hi hd ha cl).1]
    intro x hx
    rw [RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]
  rw [RingHom.mem_ker,RingHom.comp_apply,map_mul,(fixes K).1,map_mul,eval_X,zero_mul]

theorem observed_local (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    let q := movingQ 1
    let H := movingH r.K q
    let p := (Moving.P : r.K)
    ∃ (F : Type) (_ : Field F) (τ : RingP r.K →+* F),
      RingHom.ker τ = ideal r.α [torusEq q] ∧ H ≠ [] ∧
      (1 : RingP r.K) ∈ Ideal.span (insert (readP r.α (torusEq q)) (Set.range
        (fun j : Fin H.length => inc (H.get j)))) ∧
      (∀ L : List (Patch F), (∀ i ∈ L, here τ p i) → Compatible (reg τ (dimQ q+1)) L) ∧
      ∀ h : Polys, (∀ z ∈ h, Fits (dimQ q+1) z) → h.map (readP r.α) = H.map inc →
      ∀ e : Polys, Closure r.α q ((h,e),[],0) →
      let s : Spec := ((h,e),[],0)
      (∀ v ∈ pivots q s, available τ r.α q s v) ∧ (1,0) ∈ pivots q s ∧
      (∃ l : Site, readP r.α l.1.1 = X 5*X 6 ∧
       l.2.1.1.map (readP r.α) = [X 5-1,X 0,X 0+C p*(1+X 6)] ∧
       (∃ i : Patch F, here τ p i ∧ ∃ a : LocalFrame τ r.α q s (1,0) l i,
         RingHom.ker a.ρ = ideal r.α (both q s (1,0) l)) ∧
       ∃ J : Ideal (RingP r.K), J.IsPrime ∧ ideal r.α (siteI q s (1,0) l) ≤ J ∧
         readP r.α l.1.1 ∉ J ∧ X 5 - 1 ∈ J ∧ X 6 + 1 ∈ J ∧ X 0 ∈ J ∧ X 7 ∈ J) ∧
      ∃ J : Ideal (RingP r.K), J.IsPrime ∧ ideal r.α (baseI q s (1,0)) ≤ J ∧ X 5 * X 6 ∈ J := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ 1) := r.input
  have hd := (moving_rank hi).1
  obtain ⟨hn,he,h1⟩ := moving_span hi.isolated hd
  obtain ⟨F,k,τ,hk,hg⟩ := pivot_fields hi
  refine ⟨F,k,τ,hk,fun h => (by decide : (12:ℕ) ≠ 0) (hn.symm.trans (congrArg List.length h)),h1,?_,?_⟩
  · rw [hd]
    exact same_chart _
  intro h fit eq e cl s
  have ha : s.1.1.map (readP r.α) = aux12 (X 0) (X 1) (X 2) := eq.trans he
  have hv := (coordinates hi.isolated hd ha).2.1
  obtain ⟨hl,hG,hJ⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hG hJ
  exact ⟨hg s fit cl,hv,local_site hi hd ha cl _ (Nat.cast_ne_zero.mpr Moving.pos.ne')
    hl hG hJ hk (hg s fit cl _ hv),outside hi hd ha cl⟩

end Ar

theorem zero_near_miss {r : RingP K →+* F} (α : K) :
    r (readP α unitP) ≠ 0 ∧ r (readP α []) = 0 ∧
      ∀ l : Site, l.1.1 = [] →
        ∀ J : Ideal (RingP K), ¬ (readP α l.1.1 ∉ J) := by
  simp [read_one α,show readP α [] = 0 from rfl]

end R31Construct62
end
