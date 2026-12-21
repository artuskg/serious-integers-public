import R31Boundary80Freeze

/-! Ordered denominator ideals and regular charts for the actual graded history.
All uses of the R31Apart76 modules are conditional on those technical inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Boundary80
open R31Expand56 (Isolates)
open R31Query57 R31Target57 R31Recipes58 R31Atlas59 R31Resolve60 R31Construct62
open R31Centres67 R31Arrangement68 R31Tail69 R31Bridge71 MvPolynomial
open R31Refine70 (valRow InRows colVal Ray Cell Cover arrangement ends)
open R31Frames72.Descent (principal clearPower)
open R31Frames72.Edge (Chart openChart)
open R31Histories70 (affineParameters independentChart)
open R31Apart76.Retained (Lost Regular Seeded RowsTest)
open scoped Classical
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ}
    {q : Request} {t : RingP K →+* F} {A U : Subring F} {L : List (RingP K)}
    {M N : Ray → Label K q} {E : Cover} {B : List (Rows K q)}
    {d : ℕ} {x : Fin d → F} {b : RingP K}

/-- Denominator ideal of an ordered equality, even for zero columns. -/
def den (A : Subring F) (u v : F) : Ideal A where
  carrier := {a | ∃ z : A, u*(a:F) = v*(z:F)}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a c ⟨z,h⟩ ⟨w,g⟩
    exact ⟨z+w,by rw [Subring.coe_add,Subring.coe_add,mul_add,mul_add,h,g]⟩
  smul_mem' := by
    rintro c a ⟨z,h⟩
    refine ⟨c*z,?_⟩
    change u*((c*a:A):F) = _
    rw [Subring.coe_mul,Subring.coe_mul,mul_left_comm,h,mul_left_comm]

theorem denMap (s : A) (ns : (s:F) ≠ 0) (u v : F) :
    let W := principal A (s:F)
    let f := Subring.inclusion (show A ≤ W from le_sup_left)
    Ideal.map f (den A u v) = den W u v := by
  intro W f
  have incl : A ≤ W := le_sup_left
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    rintro a ⟨z,h⟩
    exact ⟨f z,h⟩
  rintro a ⟨z,h⟩
  obtain ⟨m,ma⟩ := clearPower A s.property ns a a.property
  obtain ⟨n,mz⟩ := clearPower A s.property ns z z.property
  let a' : A := ⟨_,A.mul_mem ma (A.pow_mem s.property n)⟩
  let z' : A := ⟨_,A.mul_mem mz (A.pow_mem s.property m)⟩
  have ok : a' ∈ den A u v := by
    refine ⟨z',?_⟩
    change u*((a:F)*(s:F)^m*(s:F)^n) = v*((z:F)*(s:F)^n*(s:F)^m)
    rw [← mul_assoc,← mul_assoc,h];ring
  have inv : (s:F)⁻¹ ∈ W := (show Subring.closure {(s:F)⁻¹} ≤ W from le_sup_right)
    (Subring.subset_closure (Set.mem_singleton _))
  let r : W := ⟨_,inv⟩
  have e : a = f a' * r^(m+n) := by
    apply Subtype.ext
    rw [Subring.coe_mul,Subring.coe_pow]
    change (a:F) = (a:F)*(s:F)^m*(s:F)^n*((s:F)⁻¹)^(m+n)
    rw [mul_assoc (a:F) ((s:F)^m),← pow_add,inv_pow,mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ ns),mul_one]
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f ok)

abbrev Orders (q : Request) := Fin (dimQ q+1) × Fin (dimQ q+1)
def joint (q : Request) (t : RingP K →+* F) (A : Subring F) :=
  ∏ ij : Orders q, den A (colVal t ij.1.val) (colVal t ij.2.val)

theorem jointTest (P : Ideal A) [pr : P.IsPrime] : joint q t A ≤ P ↔ Lost q t A P := by
  let I := fun ij : Orders q => den A (colVal t ij.1.val) (colVal t ij.2.val)
  have law (S : Finset (Orders q)) : (∏ ij ∈ S, I ij) ≤ P ↔ ∃ ij ∈ S, I ij ≤ P := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact iff_of_false (fun h => pr.one_notMem (h (by simp))) (by simp)
    | @insert j S m ih => rw [Finset.prod_insert m,pr.mul_le,ih];simp
  rw [show joint q t A = ∏ ij, I ij from rfl,law]
  constructor
  · rintro ⟨⟨i,j⟩,_,h⟩
    exact ⟨i,i.isLt,j,j.isLt,fun ⟨a,z,n,e⟩ => n (h (show a ∈ I (i,j) from ⟨z,e⟩))⟩
  rintro ⟨i,hi,j,hj,h⟩
  refine ⟨(⟨i,hi⟩,⟨j,hj⟩),Finset.mem_univ _,?_⟩
  rintro a ⟨z,e⟩
  exact Classical.byContradiction fun n => h ⟨a,z,n,e⟩

/-- The same element clears every ordered ratio on the complement. -/
theorem simultaneous (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (P : Ideal A) [P.IsPrime]
    (out : ¬ joint q t A ≤ P) :
    ∃ s : A, s ∉ P ∧ ∀ i < dimQ q+1, ∀ j < dimQ q+1,
      colVal t i / colVal t j ∈ principal A (s:F) :=
  R31Apart76.Retained.allColumns hc ker P (mt (jointTest P).mpr out)

def rawX (q : Request) (t : RingP K →+* F) (i : Fin (dimQ q)) := t (X i.val)

def toric (x : Fin d → F) (A : Subring F) := ∀ i, x i ∈ A ∧ (x i)⁻¹ ∈ A

theorem invLocal (P : Ideal A) [P.IsPrime] (a : A) (na : (a:F) ≠ 0) :
    (a:F)⁻¹ ∈ atContraction A P ↔ a ∉ P := by
  constructor
  · rintro ⟨u,_,nu,m⟩ h
    let z : A := ⟨_,m⟩
    have eq : a*z = u := Subtype.ext (mul_inv_cancel_left₀ na _)
    exact nu (eq ▸ P.mul_mem_right z h)
  intro h
  exact ⟨a,a.property,h,by rw [inv_mul_cancel₀ na];exact A.one_mem⟩

theorem toricTest (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (P : Ideal A) [P.IsPrime] :
    ¬ Lost q t A P ↔ toric (rawX q t) (atContraction A P) := by
  let W := atContraction A P
  constructor
  · intro good
    obtain ⟨s,ns,all⟩ := R31Apart76.Retained.allColumns hc ker P good
    have sub : principal A (s:F) ≤ W :=
      sup_le (enterAt A P) (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr
        ((invLocal P s (nzOutside ns)).mpr ns)))
    intro i
    constructor
    · simpa [colVal,coordP,rawX] using sub (all (i.val+1) (by omega) 0 (by omega))
    simpa [colVal,coordP,rawX] using sub (all 0 (by omega) (i.val+1) (by omega))
  intro ok
  have cols (i) (hi : i < dimQ q+1) : colVal t i ∈ W ∧ (colVal t i)⁻¹ ∈ W := by
    cases i with
    | zero => simp [colVal,coordP]
    | succ i => exact ok ⟨i,by omega⟩
  rintro ⟨i,hi,j,hj,no⟩
  have nz : colVal t j ≠ 0 := by
    cases j with
    | zero => exact (map_one t).trans_ne one_ne_zero
    | succ j => exact tor_nonzero hc ker j (by omega)
  obtain ⟨a,_,na,m⟩ := W.mul_mem (cols i hi).1 (cols j hj).2
  refine no ⟨a,⟨_,m⟩,na,?_⟩
  change colVal t i * (a:F) = colVal t j * (colVal t i * (colVal t j)⁻¹ * (a:F))
  rw [← div_eq_mul_inv,← mul_assoc,mul_div_cancel₀ _ nz]

theorem supportTest (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) {y : Fin (dimQ q) → F}
    (eq : ∀ D, toric (rawX q t) D ↔ toric y D)
    (ny : ∀ i, y i ≠ 0) (a : Fin (dimQ q) → A) (val : ∀ i, (a i:F) = y i)
    (P : Ideal A) [P.IsPrime] :
    Lost q t A P ↔ ∃ i, a i ∈ P := by
  have test (i) : (y i)⁻¹ ∈ atContraction A P ↔ a i ∉ P := by
    rw [← val]
    exact invLocal P _ (by rw [val];exact ny _)
  constructor
  · intro lost
    by_contra! n
    apply (toricTest hc ker P).mpr _ lost
    apply (eq _).mpr
    exact fun i => ⟨by rw [← val];exact enterAt A P (a i).property,(test i).mpr (n i)⟩
  rintro ⟨i,m⟩
  by_contra no
  exact (test i).mp (((eq _).mp ((toricTest hc ker P).mp no) i).2) m

theorem radicalTest (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) {y : Fin (dimQ q) → F}
    (eq : ∀ D, toric (rawX q t) D ↔ toric y D) (ny : ∀ i, y i ≠ 0)
    (a : Fin (dimQ q) → A) (val : ∀ i, (a i:F) = y i) :
    (joint q t A).radical = (Ideal.span ({∏ i, a i} : Set A)).radical := by
  rw [Ideal.radical_eq_sInf,Ideal.radical_eq_sInf]
  congr 1
  ext P
  change (_ ∧ P.IsPrime) ↔ (_ ∧ P.IsPrime)
  apply and_congr_left
  intro pr
  rw [jointTest,supportTest hc ker eq ny a val,Ideal.span_singleton_le_iff_mem,
    Ideal.IsPrime.prod_mem_iff]
  simp

theorem chartRegular [Algebra K F] (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (co : ∀ c, algebraMap K F c = t (C c))
    {y : Fin (dimQ q) → F} (h : Chart K A y)
    (eq : ∀ D, toric (rawX q t) D ↔ toric y D) : Regular q t A := by
  obtain ⟨alg,f,c,val,op⟩ := openChart h
  have ny : ∀ i, y i ≠ 0 := fun i e => X_ne_zero i (h.1 (by rw [aeval_X,e,map_zero]))
  refine ⟨alg,fun a => (c a).trans (co a),R31Resolve71.openCrosses op (Set.range X) _ ?_ ?_⟩
  · intro P _
    rw [supportTest hc ker eq ny (fun i => f (X i)) val]
    exact ⟨fun ⟨i,m⟩ => ⟨_,⟨i,rfl⟩,m⟩,fun ⟨_,⟨i,rfl⟩,m⟩ => ⟨i,m⟩⟩
  intro k _ r
  refine ⟨X,Finset.univ.filter (fun i => r (X i) = 0),
    affineParameters (AlgEquiv.refl (R := K) (A₁ := Small K (dimQ q))) r,?_⟩
  intro a
  constructor
  · rintro ⟨⟨i,rfl⟩,z⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩,rfl⟩
  rintro ⟨i,h',rfl⟩
  exact ⟨⟨i,rfl⟩,(Finset.mem_filter.mp h').2⟩

/-- A projective pivot swap with integral weights. Taking all weights zero
inverts just the pivot. It is its own inverse on the torus. -/
def swapX (p : Fin d) (w : Fin d → ℕ) (x : Fin d → F) (i : Fin d) :=
  if i = p then (x p)⁻¹ else x i / x p ^ w i

theorem swapNZ (p : Fin d) (w : Fin d → ℕ) (nx : ∀ i, x i ≠ 0) :
    ∀ i, swapX p w x i ≠ 0 := by
  intro i
  unfold swapX
  split
  · exact inv_ne_zero (nx _)
  exact div_ne_zero (nx _) (pow_ne_zero _ (nx _))

theorem swapTwice (p : Fin d) (w : Fin d → ℕ) (nx : ∀ i, x i ≠ 0) :
    swapX p w (swapX p w x) = x := by
  funext i
  by_cases h : i = p
  · simp [h,swapX]
  simp [swapX,h,inv_pow,div_mul_cancel₀ _ (pow_ne_zero _ (nx p))]

theorem swapToric (p : Fin d) (w : Fin d → ℕ) (nx : ∀ i, x i ≠ 0) (A : Subring F) :
    toric x A ↔ toric (swapX p w x) A := by
  have step {z : Fin d → F} (h : toric z A) : toric (swapX p w z) A := by
    intro i
    unfold swapX
    split
    · rw [inv_inv];exact (h p).symm
    rw [inv_div,div_eq_mul_inv,div_eq_mul_inv,← inv_pow]
    exact ⟨A.mul_mem (h i).1 (A.pow_mem (h p).2 _),A.mul_mem (A.pow_mem (h p).1 _) (h i).2⟩
  exact ⟨step,fun h => by simpa only [swapTwice p w nx] using step h⟩

theorem swapIndependent [Algebra K F] (p : Fin d) (w : Fin d → ℕ)
    (inj : Function.Injective (aeval (R := K) x)) :
    Function.Injective (aeval (R := K) (swapX p w x)) := by
  let E := FractionRing (Small K d)
  let s := algebraMap (Small K d) E
  have si : Function.Injective s := IsFractionRing.injective _ _
  let y := fun i => s (X i)
  have ny : ∀ i, y i ≠ 0 := fun i => (map_ne_zero_iff s si).mpr (X_ne_zero _)
  let u := eval₂Hom (s.comp C) (swapX p w y)
  let t₀ := (aeval (R := K) x).toRingHom
  let r := (aeval (R := K) (swapX p w x)).toRingHom
  let m := Finset.univ.sup w + 1
  let z (i : Fin d) : Small K d :=
    if i = p then X p ^ (m-1) else X i * X p ^ (m-w i)
  have clear {G : Type} [Field G] (v : Small K d →+* G) (nv : v (X p) ≠ 0) (i : Fin d) :
      swapX p w (fun j => v (X j)) i * v (X p ^ m) = v (z i) := by
    have hi : w i ≤ m := le_trans (Finset.le_sup (f := w) (Finset.mem_univ i)) (Nat.le_succ _)
    unfold z swapX
    rw [map_pow]
    split
    · rw [map_pow,show m = (m-1)+1 by unfold m;omega,pow_succ',inv_mul_cancel_left₀ nv]
      simp
    rw [map_mul,map_pow,show v (X p)^m = v (X p)^w i * v (X p)^(m-w i) by
      rw [← pow_add,Nat.add_sub_of_le hi],← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ nv)]
  have nx : t₀ (X p) ≠ 0 := fun h => X_ne_zero p (inj (h.trans (map_zero t₀).symm))
  have ex : (fun i => u (X i)) = swapX p w y := by funext i;simp [u]
  have nu : u (X p) ≠ 0 := (congrFun ex p).trans_ne (swapNZ p w ny p)
  refine independentChart t₀ u inj C z (X p ^ m) (by rw [map_pow];exact pow_ne_zero _ nu)
    r s si (fun a => by simp [r,t₀]) (fun a => by simp [u]) ?_ ?_
  · intro i
    have et : (fun j => t₀ (X j)) = x := by funext j;exact aeval_X _ _
    have e := clear t₀ nx i
    rw [et] at e
    rw [show r (X i) = swapX p w x i from aeval_X _ _]
    exact e
  intro i
  have h := clear u nu i
  rw [ex,swapTwice p w ny] at h
  exact h

/-- Membership in a finite chart and its opposite. The affine slice b = 1
and the other projective pivots use the same fibre twist. -/
def sky (q : Request) (t : RingP K →+* F) (b : RingP K) (A : Subring F) :=
  (∀ a ∈ axes K (dimQ q-1), t a / t b ∈ A) ∧
  (t (fibreX K q) / t b ^ degreeP (graphP q))⁻¹ ∈ A

def flat (q : Request) (t : RingP K →+* F) (b : RingP K) (A : Subring F) :=
  (∀ a ∈ axes K (dimQ q-1), t a / t b ∈ A) ∧
  t (fibreX K q) / t b ^ degreeP (graphP q) ∈ A

theorem nzRaw (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) : ∀ i, rawX q t i ≠ 0 :=
  fun i => tor_nonzero hc ker _ i.isLt

theorem affineBasis [Algebra K F] (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (co : ∀ c, algebraMap K F c = t (C c))
    (l : Fin (dimQ q)) (hl : l.val = dimQ q-1)
    (hb : b ∈ axes K (dimQ q-1)) :
    ∃ y : Fin (dimQ q) → F, Function.Injective (aeval (R := K) y) ∧
      (∀ D, toric (rawX q t) D ↔ toric y D) ∧
      y l = t (fibreX K q) / t b ^ degreeP (graphP q) ∧
      ∀ D : Subring F, (∀ i, i ≠ l → y i ∈ D) ↔ ∀ a ∈ axes K (dimQ q-1), t a / t b ∈ D := by
  let x := rawX q t
  have nx := nzRaw hc ker
  have inj : Function.Injective (aeval (R := K) x) := by
    have e : R31Apart76.moved t l (0:K) = x := by
      funext i
      simp [R31Apart76.moved,R31Roots72.dx,x,rawX]
    rw [← e]
    exact R31Apart76.faithful hc rfl ker co l 0
  have ix (i : Fin (dimQ q)) (h : i ≠ l) : X i.val ∈ axes K (dimQ q-1) :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),rfl⟩)
  rcases List.mem_cons.mp hb with rfl|h
  · refine ⟨x,inj,fun _ => Iff.rfl,by simp [x,rawX,hl,fibreX],?_⟩
    intro D
    simp only [map_one,div_one]
    constructor
    · intro g a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · rw [map_one];exact D.one_mem
      obtain ⟨i,m,rfl⟩ := List.mem_map.mp ha
      have he := List.mem_range.mp m
      exact g ⟨i,by omega⟩ (by intro e;have := congrArg Fin.val e;dsimp at this;omega)
    exact fun g i hi => g _ (ix i hi)
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have lt := List.mem_range.mp hj
  let p : Fin (dimQ q) := ⟨j,by omega⟩
  have lp : l ≠ p := by intro e;have := congrArg Fin.val e;dsimp [p] at this;omega
  let w (i : Fin (dimQ q)) := if i = l then degreeP (graphP q) else 1
  refine ⟨swapX p w x,swapIndependent p w inj,swapToric p w nx,
    by simp [swapX,lp,x,rawX,hl,fibreX,p,w],?_⟩
  intro D
  constructor
  · intro g a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · simpa [swapX,x,rawX,p] using g p lp.symm
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp ha
    have he := List.mem_range.mp m
    let k : Fin (dimQ q) := ⟨i,by omega⟩
    have kl : k ≠ l := by intro e;have := congrArg Fin.val e;dsimp [k] at this;omega
    by_cases e : k = p
    · have eq : i = j := congrArg Fin.val e
      rw [eq,div_self (show t (X j) ≠ 0 from nx p)];exact D.one_mem
    simpa only [swapX,w,ite_eq_right e,ite_eq_right kl,pow_one,x,rawX] using g k kl
  intro g i hi
  by_cases e : i = p
  · rw [swapX,ite_eq_left e]
    simpa only [map_one,one_div,x,rawX,p] using g 1 List.mem_cons_self
  rw [swapX,ite_eq_right e,show w i = 1 by simp [w,hi],pow_one]
  exact g _ (ix i hi)

theorem basis [Algebra K F] (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (co : ∀ c, algebraMap K F c = t (C c))
    (hd : 0 < dimQ q) (hb : b ∈ axes K (dimQ q-1)) (opposite : Bool) :
    ∃ y : Fin (dimQ q) → F, Function.Injective (aeval (R := K) y) ∧
      (∀ D, toric (rawX q t) D ↔ toric y D) ∧
      ∀ D : Subring F, (∀ i, y i ∈ D) ↔ if opposite then sky q t b D else flat q t b D := by
  let l : Fin (dimQ q) := ⟨dimQ q-1,by omega⟩
  obtain ⟨z,inj,eq,e,ax⟩ := affineBasis hc ker co l rfl hb
  have nz : ∀ i, z i ≠ 0 := fun i h => X_ne_zero i (inj (by rw [aeval_X,h,map_zero]))
  have both (y : Fin (dimQ q) → F) (D : Subring F) :
      (∀ i, y i ∈ D) ↔ (∀ i, i ≠ l → y i ∈ D) ∧ y l ∈ D :=
    ⟨fun h => ⟨fun i _ => h i,h l⟩,fun h i => by by_cases a : i = l;exact a.symm ▸ h.2;exact h.1 i a⟩
  cases opposite with
  | false =>
    refine ⟨z,inj,eq,fun D => ?_⟩
    rw [both,ax,e];rfl
  | true =>
    let w := fun _ : Fin (dimQ q) => (0:ℕ)
    refine ⟨swapX l w z,swapIndependent l w inj,fun D => (eq D).trans (swapToric l w nz D),?_⟩
    intro D
    have same : (∀ i, i ≠ l → swapX l w z i ∈ D) ↔ ∀ i, i ≠ l → z i ∈ D := by
      apply forall_congr'
      intro i
      apply forall_congr'
      intro h
      simp [swapX,h,w]
    rw [both,same,ax]
    simp [sky,swapX,e]

/-- Principal tuples persist even when the retained pivot is different
from their generator. Each such pivot only forces a unit inversion. -/
def single (t : RingP K →+* F) (A : Subring F) (H : Rows K q) :=
  ∃ u, Generates t A H u

theorem gather {H : Rows K q} (h : single t A H) (g : ∀ G ∈ B, single t A G) :
    single t A (grow q H B) := by
  induction B generalizing H with
  | nil => exact h
  | cons G B ih =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := g G List.mem_cons_self
    exact ih ⟨_,tensorGen hx hy⟩ (fun Z m => g Z (List.mem_cons_of_mem _ m))

/-- On a singleton cell the two ends of a legal edge cannot both be present.
The other label equals one, so the row itself is principal in the parent. -/
theorem edge {r : Ray} {z : Ray → A} (h : Coordinates t M {r} z)
    {i : ℕ} {e : R31Refine70.Pair} (he : e ∈ R31Refine70.corners E i)
    (mem : ({r} : Cell) ∈ E) :
    ({r} : Cell) ∈ R31Refine70.subdivide E e ∧
    Coordinates t (R31Bridge71.next E e M) {r} z ∧
    single t A (row (M e.1) (M e.2)) := by
  have miss : ¬ (e.1 ∈ ({r} : Cell) ∧ e.2 ∈ ({r} : Cell)) := by
    rintro ⟨m,n⟩
    obtain ⟨a,b⟩ := ends he
    rw [Finset.mem_singleton.mp m] at a
    rw [Finset.mem_singleton.mp n] at b
    exact lt_asymm a b
  obtain ⟨a,c,_⟩ := unchanged h he mem miss
  obtain ⟨u,g,l,w⟩ := cross (h.1 e.1) (h.1 e.2)
  refine ⟨a,c,u,absorb l w ?_ ?_ ?_⟩
  · by_cases m : e.1 ∈ ({r} : Cell)
    · right;rw [h.2 e.2 (fun n => miss ⟨m,n⟩),Subring.coe_one,one_mul]
    left;rw [h.2 e.1 m,Subring.coe_one,one_mul]
  · rw [mul_div_cancel_right₀ _ g.1];exact (z e.1).property
  rw [mul_div_cancel_right₀ _ g.1];exact (z e.2).property

theorem propagate {r : Ray} {z : Ray → A} {D : Cover} {B₀ : List (Rows K q)}
    (built : Built D M B₀ E B N) (start : ({r} : Cell) ∈ D)
    (coords : Coordinates t M {r} z) (base : ∀ G ∈ B₀, single t A G) :
    ({r} : Cell) ∈ E ∧ Coordinates t N {r} z ∧ ∀ G ∈ B, single t A G := by
  induction built with
  | start => exact ⟨start,coords,base⟩
  | @step E B N i e _ he ih =>
    obtain ⟨m,c,p⟩ := ih
    obtain ⟨m',c',s⟩ := edge c he.1 m
    refine ⟨m',c',?_⟩
    intro G h
    rcases List.mem_append.mp h with g|g
    · exact p _ g
    obtain rfl := List.mem_singleton.mp g
    exact s

def work (q : Request) (L : List (RingP K)) (B : List (Rows K q)) :=
  grow q (startRows q L) B

theorem history {r : Ray} {z : Ray → A} (seed : Seeded q L M E B α)
    (mem : ({r} : Cell) ∈ arrangement q L) (pc : PacketChart q L t {r} z)
    (pack : ∀ Z ∈ (axes K (dimQ q-1) ++ L).sublists, single t A (packet q Z)) :
    single t A (work q L B) := by
  obtain ⟨N,built,_⟩ := seed.2.2.2.2.2.1
  have all : ∀ G ∈ initial q L, single t A G := by
    intro G m
    obtain ⟨Z,hz,rfl⟩ := List.mem_map.mp m
    exact pack Z hz
  exact gather (pack _ (List.mem_sublists.mpr (List.Sublist.refl _)))
    (propagate built mem (seed.1 t A _ mem z pc) all).2.2

theorem live (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (ac : R31Centres67.Actual α q) :
    t (ground K q) ≠ 0 ∧ t (fibreX K q) ≠ 0 := by
  have m := RingHom.mem_ker.mp (ker.symm ▸ gen α List.mem_cons_self :
    readP α (torusEq q) ∈ RingHom.ker t)
  rw [torus_read hc,productEq K (by have := ac.1;omega : 0 < dimQ q),
    map_sub,map_mul,map_mul,map_one,sub_eq_zero] at m
  have nz := left_ne_zero_of_mul_eq_one m
  exact ⟨left_ne_zero_of_mul nz,right_ne_zero_of_mul nz⟩

theorem skyGen (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (ac : R31Centres67.Actual α q)
    (sl : splitList α q L) (ne : L.prod ≠ 0) (seed : Seeded q L M E B α)
    (hb : b ∈ axes K (dimQ q-1)) (nb : t b ≠ 0) (co : ∀ c, t (C c) ∈ A)
    (op : sky q t b A) : single t A (work q L B) := by
  obtain ⟨g,n⟩ := live hc ker ac
  obtain ⟨m,c⟩ := infinityCover ac sl ne co g n hb nb op.1 op.2
  refine history seed m c.1 ?_
  intro Z h
  exact ⟨_,infinityPacket ac sl co n hb nb op.1 op.2 (List.mem_sublists.mp h).subset⟩

theorem flatGen (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (ac : R31Centres67.Actual α q)
    (sl : splitList α q L) (ne : L.prod ≠ 0) (seed : Seeded q L M E B α)
    (ft : t (fibreX K q) ∈ A)
    (units : ∀ a ∈ axes K (dimQ q-1) ++ L, t a ≠ 0 ∧ t a ∈ A ∧ (t a)⁻¹ ∈ A) :
    single t A (work q L B) := by
  obtain ⟨g,n⟩ := live hc ker ac
  let s (a : RingP K) : A := if h : a ∈ axes K (dimQ q-1) ++ L then ⟨_,(units a h).2.1⟩ else 0
  have base (a) (ha : a ∈ axes K (dimQ q-1) ++ L) : (s a:F) = t a ∧ IsUnit (s a) := by
    unfold s
    rw [dite_eq_left ha]
    exact ⟨rfl,IsUnit.of_mul_eq_one (⟨_,(units a ha).2.2⟩ : A)
      (Subtype.ext (mul_inv_cancel₀ (units a ha).1))⟩
  obtain ⟨p⟩ := strictSection q L (⟨_,ft⟩ : A) rfl n g s base (fun _ h => properForms sl ne h)
  refine history seed p.cell (packetFromLinear p sl ac) ?_
  intro Z h
  have sub := (List.mem_sublists.mp h).subset
  refine ⟨_,packetFromSpan p sl ac sub ?_ (flatIdeals p Z sub)⟩
  rw [← Subring.subtype_apply, map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => p.nonzero _

/-- The test subring need not be inside the chosen chart. Pass first to
its intersection with the chart to use the generator identity. -/
theorem contain {H : Rows K q} {j : ℕ} (v : R31Refine70.valid q H j t)
    (e : retained q H j t) (D : Subring F) (co : ∀ c, t (C c) ∈ D)
    (closed : ∀ a ∈ D, a⁻¹ ∈ principal (retained q H j t) (e:F) → a⁻¹ ∈ D)
    (sg : single t (D ⊓ principal (retained q H j t) (e:F)) H) :
    principal (retained q H j t) (e:F) ≤ D := by
  let W := principal (retained q H j t) (e:F)
  have sub : retained q H j t ≤ W := le_sup_left
  obtain ⟨u,g⟩ := sg
  let a := valRow q H t j / u
  have ma : a ∈ D := (entryDiv g v.1).1
  have inv : a⁻¹ ∈ W := by
    unfold a
    rw [inv_div]
    exact (g.2 W inf_le_right _).mp (retainedLe.mp sub).2
  have into : retained q H j t ≤ D := by
    refine retainedLe.mpr ⟨co,?_⟩
    intro i hi
    have mm := D.mul_mem (entryDiv g hi).1 (closed a ma inv)
    change valRow q H t i / u * (valRow q H t j / u)⁻¹ ∈ D at mm
    rwa [inv_div,div_mul_div_cancel₀ g.1] at mm
  have ie : (e:F)⁻¹ ∈ W := (show Subring.closure {(e:F)⁻¹} ≤ W from le_sup_right)
    (Subring.subset_closure (Set.mem_singleton _))
  exact sup_le into (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr
    (closed _ (into e.property) ie)))

theorem skyRegular (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (ac : R31Centres67.Actual α q)
    (sl : splitList α q L) (ne : L.prod ≠ 0) (seed : Seeded q L M E B α)
    (hb : b ∈ axes K (dimQ q-1)) (nb : t b ≠ 0)
    {j : ℕ} (v : R31Refine70.valid q (work q L B) j t)
    (e : retained q (work q L B) j t) :
    let W := principal (retained q (work q L B) j t) (e:F)
    sky q t b W → Regular q t W := by
  intro W ok
  let : Algebra K F := (t.comp C).toAlgebra
  obtain ⟨y,inj,eq,test⟩ := basis hc ker (fun _ => rfl) (by have := ac.1;omega) hb true
  have co := (retainedLe.mp (show retained q (work q L B) j t ≤ W from le_sup_left)).1
  refine chartRegular hc ker (fun _ => rfl) ⟨inj,co,(test W).mpr ok,?_⟩ eq
  intro D cd yd closed
  refine contain v e D cd closed (skyGen hc ker ac sl ne seed hb nb (fun c => ⟨cd c,co c⟩) ?_)
  exact (test _).mp fun i => ⟨yd i,(test W).mpr ok i⟩

theorem strictRegular (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (ac : R31Centres67.Actual α q)
    (sl : splitList α q L) (ne : L.prod ≠ 0) (seed : Seeded q L M E B α)
    {j : ℕ} (v : R31Refine70.valid q (work q L B) j t)
    (e : retained q (work q L B) j t) :
    let W := principal (retained q (work q L B) j t) (e:F)
    t (fibreX K q) ∈ W →
    (∀ a ∈ axes K (dimQ q-1) ++ L, t a ≠ 0 ∧ t a ∈ W ∧ (t a)⁻¹ ∈ W) → Regular q t W := by
  intro W ft units
  let : Algebra K F := (t.comp C).toAlgebra
  obtain ⟨y,inj,eq,test⟩ := basis hc ker (fun _ => rfl) (by have := ac.1;omega)
    (show (1 : RingP K) ∈ axes K (dimQ q-1) from List.mem_cons_self) false
  have co := (retainedLe.mp (show retained q (work q L B) j t ≤ W from le_sup_left)).1
  have ok : flat q t 1 W := by
    simp only [flat,map_one,one_pow,div_one]
    exact ⟨fun a ha => (units a (List.mem_append_left _ ha)).2.1,ft⟩
  refine chartRegular hc ker (fun _ => rfl) ⟨inj,co,(test W).mpr ok,?_⟩ eq
  intro D cd yd closed
  have fd : flat q t 1 D := (test D).mp yd
  simp only [flat,map_one,one_pow,div_one] at fd
  obtain ⟨s,scale⟩ := normalizedForms t (A := D) (n := dimQ q-1) cd 1
    (by simpa only [map_one,div_one] using fd.1)
  refine contain v e D cd closed (flatGen hc ker ac sl ne seed ⟨fd.2,ft⟩ ?_)
  intro a ha
  have m := scale a (allForms sl ha)
  rw [map_one,div_one] at m
  have ad : t a ∈ D := m ▸ (s a).property
  obtain ⟨na,aw,iw⟩ := units a ha
  exact ⟨na,⟨ad,aw⟩,closed _ ad iw,iw⟩

/-- Realize the deepest coordinate stratum by a single valuation.
There is no assumption that F is a minimal function field. -/
theorem centered [Algebra K F] (inj : Function.Injective (aeval (R := K) x)) :
    ∃ V : ValuationSubring F, (∀ c, algebraMap K F c ∈ V) ∧
      ∀ i, x i ∈ V ∧ (x i)⁻¹ ∉ V := by
  let f := (aeval (R := K) x).toRingHom
  let R := f.range
  have bi : Function.Bijective f.rangeRestrict := by
    constructor
    · exact fun _ _ e => inj (congrArg Subtype.val e)
    rintro ⟨_,u,rfl⟩
    exact ⟨u,rfl⟩
  let e : Small K d ≃+* R := RingEquiv.ofBijective f.rangeRestrict bi
  let ρ := (MvPolynomial.eval (fun _ : Fin d => (0:K))).comp e.symm.toRingHom
  let P := RingHom.ker ρ
  let : P.IsPrime := RingHom.ker_isPrime _
  let S := atContraction R P
  let : IsLocalRing S := localAt le_rfl P
  let T := LocalSubring.mk S
  obtain ⟨V,H⟩ := LocalSubring.exists_le_valuationSubring T
  obtain ⟨h,loc⟩ := LocalSubring.le_def.mp H
  have sub : S ≤ V.toSubring := h
  have base : R ≤ S := enterAt R P
  refine ⟨V,fun c => sub (base (show algebraMap K F c ∈ R from ⟨C c,aeval_C _ _⟩)),?_⟩
  intro i
  let a := e (X i)
  have eq : (a:F) = x i := aeval_X _ _
  have nz : (a:F) ≠ 0 := fun z => X_ne_zero i (inj (z.trans (map_zero f).symm))
  have hit : a ∈ P := by simp [P,ρ,a,RingHom.mem_ker]
  rw [← eq]
  refine ⟨sub (base a.property),?_⟩
  intro back
  let u : T.toSubring := ⟨_,base a.property⟩
  have unit : IsUnit (Subring.inclusion h u) :=
    IsUnit.of_mul_eq_one (⟨_,back⟩ : V.toLocalSubring.toSubring) (Subtype.ext (mul_inv_cancel₀ nz))
  obtain ⟨w,ew⟩ := (isUnit_of_map_unit (Subring.inclusion h) u unit).exists_right_inv
  apply (invLocal P a nz).mp _ hit
  rw [inv_eq_of_mul_eq_one_right (show (a:F)*(w:F) = 1 from congrArg Subtype.val ew)]
  exact w.property

def near (q : Request) (t : RingP K →+* F) (U : Subring F) (P : Ideal U) :=
  ∃ e : U, e ∉ P ∧ Regular q t (principal U (e:F))

theorem skyOpen (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (ac : R31Centres67.Actual α q)
    (sl : splitList α q L) (ne : L.prod ≠ 0) (seed : Seeded q L M E B α)
    (hb : b ∈ axes K (dimQ q-1)) (nb : t b ≠ 0)
    {j : ℕ} (v : R31Refine70.valid q (work q L B) j t)
    (op : sky q t b (retained q (work q L B) j t))
    (P : Ideal (retained q (work q L B) j t)) [pr : P.IsPrime] :
    near q t _ P := by
  refine ⟨1,pr.one_notMem,skyRegular hc ker ac sl ne seed hb nb v 1 ?_⟩
  have inc : retained q (work q L B) j t ≤ principal (retained q (work q L B) j t) (1:F) := le_sup_left
  exact ⟨fun a h => inc (op.1 a h),inc op.2⟩

/-- A valid retained row with a maximal Lost point exists for every such
history. All base coordinates and the reciprocal fibre vanish there. -/
theorem realized (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (ac : R31Centres67.Actual α q)
    (sl : splitList α q L) (ne : L.prod ≠ 0) (seed : Seeded q L M E B α) :
    let W := work q L B
    ∃ j, R31Refine70.valid q W j t ∧
      let U := retained q W j t
      sky q t 1 U ∧ ({zeroRay} : Cell) ∈ arrangement q L ∧
      ChainChart q L t {zeroRay} (fun _ => (1:U)) ∧
      ∃ P : Ideal U, P.IsMaximal ∧ Lost q t U P ∧
        (∀ i < dimQ q-1, ∃ a : U, (a:F) = t (X i) ∧ a ∈ P) ∧
        (∃ a : U, (a:F) = (t (fibreX K q))⁻¹ ∧ a ∈ P) ∧
        near q t U P := by
  intro W
  let : Algebra K F := (t.comp C).toAlgebra
  have hd := ac.1
  let l : Fin (dimQ q) := ⟨dimQ q-1,by omega⟩
  have inj : Function.Injective (aeval (R := K) (rawX q t)) := by
    have e : R31Apart76.moved t l (0:K) = rawX q t := by
      funext i
      simp [R31Apart76.moved,R31Roots72.dx,rawX]
    rw [← e]
    exact R31Apart76.faithful hc rfl ker (fun _ => rfl) l 0
  obtain ⟨V,cV,yV⟩ := centered (swapIndependent l (fun _ => 0) inj)
  have out (i) (hi : i < dimQ q-1) : (t (X i))⁻¹ ∉ V := by
    let k : Fin (dimQ q) := ⟨i,by omega⟩
    have kl : k ≠ l := by intro e;have := congrArg Fin.val e;dsimp [k,l] at this;omega
    simpa [swapX,kl,rawX,k,l,hi.ne] using (yV k).2
  have pole : t (fibreX K q) ∉ V := by simpa [swapX,rawX,fibreX,l] using (yV l).2
  have power : PowerRow q W := growPower (powerPacket _ _) seed.2.2.1
  have anchor := valAnchor hc ker V.valuation power
  rw [ValuationSubring.valuationSubring_valuation] at anchor
  obtain ⟨j,hj,nj,div⟩ := anchor
  have v : R31Refine70.valid q W j t := ⟨hj,nj⟩
  let U := retained q W j t
  have sub : U ≤ V.toSubring := retainedLe.mpr ⟨cV,div⟩
  have self := (retainedLe.mp (show retained q W j t ≤ U from le_rfl))
  obtain ⟨b,hb,nb,ax,side,_⟩ := recoverCharts ac sl seed.2.2.2.2.2.1
    (A := U) (t := t) ⟨j,hj,nj,self.2⟩
  have be : b = 1 := by
    rcases List.mem_cons.mp hb with he|m
    · exact he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    have h := ax 1 List.mem_cons_self
    rw [map_one,one_div] at h
    exact False.elim (out i (List.mem_range.mp hi) (sub h))
  subst b
  have inf := side.resolve_left fun m => pole (sub (by simpa using m))
  have op : sky q t 1 U := ⟨ax,inf⟩
  obtain ⟨g,n⟩ := live hc ker ac
  obtain ⟨m,cc⟩ := infinityCover ac sl ne self.1 g n hb nb ax inf
  let : IsLocalRing V.toSubring := V.toLocalSubring.isLocalRing
  let J := (IsLocalRing.maximalIdeal V.toSubring).comap (Subring.inclusion sub)
  have jp : J.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨P,mx,le⟩ := Ideal.exists_le_maximal J jp.ne_top
  have van (a : U) (no : (a:F)⁻¹ ∉ V) : a ∈ P := by
    apply le
    change Subring.inclusion sub a ∈ IsLocalRing.maximalIdeal V.toSubring
    rw [IsLocalRing.mem_maximalIdeal]
    intro u
    obtain ⟨w,h⟩ := IsUnit.exists_right_inv u
    apply no
    rw [inv_eq_of_mul_eq_one_right (show (a:F)*(w:F) = 1 from congrArg Subtype.val h)]
    exact w.property
  let a : U := ⟨(t (fibreX K q))⁻¹,by simpa using inf⟩
  have va : a ∈ P := van a (by change ((t (fibreX K q))⁻¹)⁻¹ ∉ V; rwa [inv_inv])
  refine ⟨j,v,op,m,cc,P,mx,?_,?_,⟨a,rfl,va⟩,skyOpen hc ker ac sl ne seed hb nb v op P⟩
  · by_contra good
    have x : t (fibreX K q) ∈ atContraction U P := ((toricTest hc ker P).mp good l).1
    exact (invLocal P a (inv_ne_zero n)).mp (by
      change ((t (fibreX K q))⁻¹)⁻¹ ∈ _
      rwa [inv_inv]) va
  intro i hi
  have h := ax (X i) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  rw [map_one,div_one] at h
  exact ⟨⟨_,h⟩,rfl,van _ (out i hi)⟩

/-- All passing base forms are tested simultaneously, including the
homogenizing axis. This shrink never changes a row or a history. -/
theorem clearUnits (P : Ideal A) [pr : P.IsPrime] {ι : Type} (Z : List ι) (s : ι → A)
    (all : ∀ i ∈ Z, s i ∉ P) :
    ∃ e : A, e ∉ P ∧ ∀ i ∈ Z, (s i : F)⁻¹ ∈ principal A (e:F) := by
  let e := (Z.map s).prod
  have n : e ∉ P := by
    unfold e
    induction Z with
    | nil => exact pr.one_notMem
    | cons i Z ih =>
      rw [List.map_cons,List.prod_cons]
      exact pr.mul_notMem (all i List.mem_cons_self) (ih (fun j m => all j (List.mem_cons_of_mem _ m)))
  refine ⟨e,n,?_⟩
  intro i hi
  obtain ⟨a,ha⟩ := List.dvd_prod (List.mem_map_of_mem (f := s) hi)
  let W := principal A (e:F)
  have inc : A ≤ W := le_sup_left
  have inv : (e:F)⁻¹ ∈ W := (show Subring.closure {(e:F)⁻¹} ≤ W from le_sup_right)
    (Subring.subset_closure (Set.mem_singleton _))
  have h : (e:F) = (s i:F)*(a:F) := congrArg Subtype.val ha
  have na := right_ne_zero_of_mul (show (s i:F)*(a:F) ≠ 0 by rw [← h];exact nzOutside n)
  have m := W.mul_mem (inc a.property) inv
  rwa [h,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ na,one_mul] at m

theorem smoothBase (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (ac : R31Centres67.Actual α q)
    (sl : splitList α q L) (ne : L.prod ≠ 0) (seed : Seeded q L M E B α)
    {j : ℕ} (v : R31Refine70.valid q (work q L B) j t)
    (nb : t b ≠ 0) :
    let U := retained q (work q L B) j t
    ∀ P : Ideal U, ∀ [P.IsPrime], flat q t b U →
      (∀ a ∈ axes K (dimQ q-1) ++ L, ∀ u : U, (u:F) = t a / t b → u ∉ P) →
      near q t U P := by
  intro U P pr h ok
  have co := (retainedLe.mp (show retained q (work q L B) j t ≤ U from le_rfl)).1
  obtain ⟨s,sc⟩ := normalizedForms t co b h.1
  let Z := axes K (dimQ q-1) ++ L
  have eq (a) (ha : a ∈ Z) := sc a (allForms sl ha)
  have out (a) (ha : a ∈ Z) := ok a ha (s a) (eq a ha)
  obtain ⟨e,he,invs⟩ := clearUnits P Z s out
  let W := principal U (e:F)
  have sub : U ≤ W := le_sup_left
  have m1 : (1 : RingP K) ∈ Z := List.mem_append_left _ List.mem_cons_self
  have ib := sub (s 1).property
  have mb := invs 1 m1
  rw [eq 1 m1,map_one,one_div] at ib mb
  rw [inv_inv] at mb
  refine ⟨e,he,strictRegular hc ker ac sl ne seed v e ?_ ?_⟩
  · have hh := W.mul_mem (sub h.2) (W.pow_mem mb (degreeP (graphP q)))
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ nb)] at hh
  intro a ha
  have m := sub (s a).property
  have inv := invs _ ha
  have n := nzOutside (out _ ha)
  rw [eq a ha] at m inv n
  have na : t a ≠ 0 := fun hz => n (by rw [hz,zero_div])
  refine ⟨na,?_,?_⟩
  · simpa only [div_mul_cancel₀ _ nb] using W.mul_mem m mb
  rw [inv_div] at inv
  have mm := W.mul_mem inv ib
  rwa [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ nb,one_mul] at mm

/-- Only contacts on the finite zero section with a passing base form
remain. Both equations are in the fixed retained ring. -/
def contact (q : Request) (L : List (RingP K)) (t : RingP K →+* F) (U : Subring F)
    (P : Ideal U) : Prop :=
  ∃ b ∈ axes K (dimQ q-1), t b ≠ 0 ∧ flat q t b U ∧
    (∃ u : U, (u:F) = t (fibreX K q) / t b ^ degreeP (graphP q) ∧ u ∈ P) ∧
    ∃ a ∈ axes K (dimQ q-1) ++ L, ∃ w : U, (w:F) = t a / t b ∧ w ∈ P

theorem offContact (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (ac : R31Centres67.Actual α q)
    (sl : splitList α q L) (ne : L.prod ≠ 0) (seed : Seeded q L M E B α)
    {j : ℕ} (v : R31Refine70.valid q (work q L B) j t) :
    let U := retained q (work q L B) j t
    ∀ P : Ideal U, ∀ [P.IsPrime], ¬ contact q L t U P → near q t U P := by
  intro U P pr miss
  have self := (retainedLe.mp (show retained q (work q L B) j t ≤ U from le_rfl))
  obtain ⟨b,hb,nb,ax,side,_⟩ := recoverCharts ac sl seed.2.2.2.2.2.1
    (A := U) (t := t) ⟨j,v.1,v.2,self.2⟩
  rcases side with fin|inf
  · let u : U := ⟨_,fin⟩
    by_cases m : u ∈ P
    · apply smoothBase hc ker ac sl ne seed v nb P ⟨ax,fin⟩
      exact fun a ha w e hit => miss ⟨b,hb,nb,⟨ax,fin⟩,⟨u,rfl,m⟩,a,ha,w,e,hit⟩
    have sub : U ≤ principal U (u:F) := le_sup_left
    refine ⟨u,m,skyRegular hc ker ac sl ne seed hb nb v u ⟨fun a h => sub (ax a h),?_⟩⟩
    exact (show Subring.closure {(u:F)⁻¹} ≤ principal U (u:F) from le_sup_right)
      (Subring.subset_closure (Set.mem_singleton _))
  exact skyOpen hc ker ac sl ne seed hb nb v ⟨ax,inf⟩ P

def Contacts (q : Request) (L : List (RingP K)) (B : List (Rows K q)) (t : RingP K →+* F) :=
  let W := work q L B
  ∀ j, R31Refine70.valid q W j t →
    let U := retained q W j t
    (∃ V ∈ arrangement q L, ∃ z : Ray → U, ChainChart q L t V z) →
    ∀ P : Ideal U, ∀ [P.IsMaximal], Lost q t U P → contact q L t U P → near q t U P

theorem exactRows (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (ac : R31Centres67.Actual α q)
    (sl : splitList α q L) (ne : L.prod ≠ 0) (seed : Seeded q L M E B α) :
    RowsTest q L B t ↔ Contacts q L B t := by
  constructor
  · intro h j v U ch P mx lost _
    exact @h j v ch P mx lost
  intro h j v U ch P mx lost
  by_cases hit : contact q L t U P
  · exact @h j v ch P mx lost hit
  have go := offContact hc ker ac sl ne seed v
  exact @go P mx.isPrime hit

end R31Boundary80
end
