import R31Refine70
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Refine70
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad Star gap peak dropPeak)
open R31Centres67 R31Arrangement68 R31Tail69
open R31Repair67 (SmallInc)
open R31Image68 (trim)
open R31Centres67 (entry)
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ}
  {q : R31Query57.Request} {H G : Rows K q} {τ : RingP K →+* F}

open scoped Classical

variable {v : Pivot} {J : Ideal (RingP K)} {A : Subring F}

def fullRatios (q : R31Query57.Request) (H : Rows K q) (v : Pivot) (t : RingP K →+* F) :=
  eval₂Hom (t.comp C) (fun j => t (entry q H j) / t (entry q H (slot q v)))

def finiteRatios (q : R31Query57.Request) (H : Rows K q) (v : Pivot) (t : RingP K →+* F) :=
  (fullRatios q H v t).comp (SmallInc K (sizeQ q H))

theorem properIff (hk : RingHom.ker τ = ideal α [torusEq q]) (im : ImageIdeal α q H v J) :
    (1 : RingP K) ∉ J ↔ τ (entry q H (slot q v)) ≠ 0 := by
  constructor
  · intro p z
    apply p
    apply (im _).mpr
    intro E _ t r h
    exact False.elim (h.2.1 (specialize hk t h.1 z))
  intro z h
  have pt : Ratio α q H v τ (fullRatios q H v τ) := by
    refine ⟨RingHom.mem_ker.mp (hk.symm ▸ gen α List.mem_cons_self :
      readP α (torusEq q) ∈ RingHom.ker τ),z,fun a => by simp [fullRatios],?_⟩
    intro j _
    simp [fullRatios,div_mul_cancel₀ _ z]
  exact one_ne_zero (show (1:F) = 0 from (map_one (fullRatios q H v τ)).symm.trans ((im _).mp h F τ _ pt))

theorem allContractions (hk : RingHom.ker τ = ideal α [torusEq q])
    {ρ : RingP K →+* F} (pt : Ratio α q H v τ ρ)
    {J : Ideal (RingP K)} (im : ImageIdeal α q H v J) :
    (1 : RingP K) ∉ J ∧ Ideal.comap (SmallInc K (sizeQ q H)) J =
      RingHom.ker (ρ.comp (SmallInc K (sizeQ q H))) := by
  refine ⟨fun h => one_ne_zero (show (1:F) = 0 from
    (map_one ρ).symm.trans ((im _).mp h F τ ρ pt)),?_⟩
  let m := sizeQ q H
  let D := entry q H (slot q v)
  let N := fun j : Fin m => entry q H j.val
  have usePt {E : Type} [Field E] {t r : RingP K →+* E}
      (z : Ratio α q H v t r) (j : Fin m) :
      (r.comp (SmallInc K m)) (X j) * t D = t (N j) := by
    change r (rename Fin.val (X j)) * t D = t (N j)
    rw [rename_X]
    exact z.2.2.2 j.val j.isLt
  ext p
  rw [Ideal.mem_comap,RingHom.mem_ker,RingHom.comp_apply,im]
  refine ⟨fun f => f F τ ρ pt,?_⟩
  intro hp E _ t r z
  obtain ⟨l,b,clear⟩ := clearSmall D N p
  have hb := clear τ (ρ.comp (SmallInc K m)) (fun c => by simpa [SmallInc] using pt.2.2.1 c)
    (usePt pt)
  rw [RingHom.comp_apply,hp,zero_mul] at hb
  have u := clear t (r.comp (SmallInc K m)) (fun c => by simpa [SmallInc] using z.2.2.1 c)
    (usePt z)
  rw [specialize hk t z.1 hb.symm] at u
  exact (mul_eq_zero.mp u).resolve_right (pow_ne_zero _ z.2.1)

theorem comparison (hk : RingHom.ker τ = ideal α [torusEq q]) (im : ImageIdeal α q H v J)
    (pr : (1 : RingP K) ∉ J) :
    let m := sizeQ q H
    let r := finiteRatios q H v τ
    Ideal.comap (SmallInc K m) J = RingHom.ker r ∧
    Nonempty ((Small K m ⧸ Ideal.comap (SmallInc K m) J) ≃+* ↥r.range) := by
  intro m r
  have z := (properIff hk im).mp pr
  have pt : Ratio α q H v τ (fullRatios q H v τ) := by
    refine ⟨RingHom.mem_ker.mp (hk.symm ▸ gen α List.mem_cons_self :
      readP α (torusEq q) ∈ RingHom.ker τ),z,fun a => by simp [fullRatios],?_⟩
    intro j _
    simp [fullRatios,div_mul_cancel₀ _ z]
  have ker : Ideal.comap (SmallInc K m) J = RingHom.ker r := (allContractions hk pt im).2
  exact ⟨ker,by rw [ker];exact ⟨RingHom.quotientKerEquivRange _⟩⟩

/-- A tuple which has a generating entry on the chosen open. -/
def Anchor (u : ℕ → F) (m : ℕ) (A : Subring F) :=
  ∃ a < m, u a ≠ 0 ∧ ∀ i < m, u i / u a ∈ A

theorem changePivot {u : ℕ → F} {m i : ℕ} (h : Anchor u m A) (hi : i < m) (nz : u i ≠ 0) :
    ∃ e ∈ A, e ≠ 0 ∧ ∀ U : Subring F, A ≤ U →
      ((∀ j < m, u j / u i ∈ U) ↔ e⁻¹ ∈ U) := by
  obtain ⟨a,ha,p,r⟩ := h
  refine ⟨u i / u a,r i hi,div_ne_zero nz p,fun U sub => ⟨fun z => ?_,?_⟩⟩
  · rw [inv_div];exact z a ha
  intro z j hj
  have b := U.mul_mem (sub (r j hj)) z
  rwa [inv_div,div_mul_div_cancel₀ p] at b

theorem inverseProduct {U : Subring F} {x y : F} (hx : x ∈ U) (hy : y ∈ U)
    (nx : x ≠ 0) (ny : y ≠ 0) :
    (x*y)⁻¹ ∈ U ↔ x⁻¹ ∈ U ∧ y⁻¹ ∈ U := by
  rw [mul_inv]
  refine ⟨fun h => ⟨?_,?_⟩,fun h => U.mul_mem h.1 h.2⟩
  · simpa only [mul_assoc,inv_mul_cancel₀ ny,mul_one] using U.mul_mem h hy
  simpa only [← mul_assoc,mul_inv_cancel₀ nx,one_mul] using U.mul_mem hx h

/-- Project the row pivot before choosing an open. The deleted factors
    contribute just one inversion on any open where they admit anchors. -/
def Projects (q : R31Query57.Request) (t : RingP K →+* F)
    (H W : Rows K q) (L : List (Rows K q)) : Prop :=
  ∀ i, valid q H i t → ∃ j, valid q W j t ∧
    ∀ A : Subring F, (∀ G ∈ L, Anchor (valRow q G t) G.length A) →
    ∃ e ∈ A, e ≠ 0 ∧ ∀ U : Subring F, A ≤ U →
      (InRows q H i t U ↔ InRows q W j t U ∧ e⁻¹ ∈ U)

variable {W : Rows K q} {L : List (Rows K q)}

theorem projectStart (q : R31Query57.Request) (t : RingP K →+* F) (H : Rows K q) :
    Projects q t H H [] := by
  intro i h
  exact ⟨i,h,fun A _ => ⟨1,A.one_mem,one_ne_zero,fun U _ => by simp⟩⟩

theorem splitValid {i : ℕ} (h : valid q (tensorRows q H G) i τ) :
    ∃ j k, i = j*G.length+k ∧ valid q H j τ ∧ valid q G k τ := by
  have bd := h.1
  rw [tensorLength] at bd
  obtain ⟨j,hj,k,hk,rfl⟩ := decompose bd
  have nz := h.2
  rw [atTensor hj hk,map_mul] at nz
  exact ⟨j,k,rfl,⟨hj,left_ne_zero_of_mul nz⟩,hk,right_ne_zero_of_mul nz⟩

theorem projectDelete (h : Projects q τ H W L) (G : Rows K q) :
    Projects q τ (tensorRows q H G) W (G::L) := by
  intro m hm
  obtain ⟨i,k,rfl,a,b⟩ := splitValid hm
  obtain ⟨j,p,r⟩ := h i a
  refine ⟨j,p,?_⟩
  intro A good
  obtain ⟨x,hx,nx,s⟩ := r A (fun Z g => good Z (List.mem_cons_of_mem _ g))
  obtain ⟨y,hy,ny,t⟩ := changePivot (good G List.mem_cons_self) b.1 b.2
  refine ⟨x*y,A.mul_mem hx hy,mul_ne_zero nx ny,?_⟩
  intro U sub
  have eq : InRows q G k τ U ↔ y⁻¹ ∈ U := t U sub
  rw [prodIn a b,s U sub,eq,inverseProduct (sub hx) (sub hy) nx ny,and_assoc]

theorem projectKeep (h : Projects q τ H W L) (G : Rows K q) :
    Projects q τ (tensorRows q H G) (tensorRows q W G) L := by
  intro m hm
  obtain ⟨i,k,rfl,a,b⟩ := splitValid hm
  obtain ⟨j,p,r⟩ := h i a
  refine ⟨_,prodValid p b,?_⟩
  intro A good
  obtain ⟨x,hx,nx,s⟩ := r A good
  refine ⟨x,hx,nx,?_⟩
  intro U sub
  rw [prodIn a b,prodIn p b,s U sub]
  tauto

theorem dropList (h : Projects q τ H W L) (B : List (Rows K q)) :
    Projects q τ (grow q H B) W (B.reverse ++ L) := by
  induction B generalizing H L with
  | nil => simpa [grow] using h
  | cons b B ih =>
    simpa only [grow,List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      using ih (projectDelete h b)

theorem keepList (h : Projects q τ H W L) (B : List (Rows K q)) :
    Projects q τ (grow q H B) (grow q W B) L := by
  induction B generalizing H W with
  | nil => exact h
  | cons b B ih => exact ih (projectKeep h b)

def colVal (t : RingP K →+* F) (j : ℕ) := t (coordP K j)

theorem rangeAt (ha : v.1 < H.length) (hb : v.2 < dimQ q+1)
    (nz : τ (entry q H (slot q v)) ≠ 0)
    (c : ∀ b, τ (C b) ∈ A) :
    (finiteRatios q H v τ).range ≤ A ↔
    InRows q H v.1 τ A ∧ ∀ j < dimQ q+1, colVal τ j / colVal τ v.2 ∈ A := by
  have ne := nz
  rw [show v = (v.1,v.2) from rfl,atSlot ha hb,map_mul] at ne
  have a : valRow q H τ v.1 ≠ 0 := left_ne_zero_of_mul ne
  have b : colVal τ v.2 ≠ 0 := right_ne_zero_of_mul ne
  let r := finiteRatios q H v τ
  have value (i j : ℕ) (hi : i < H.length) (hj : j < dimQ q+1) :
      r (X ⟨slot q (i,j),indexBound hi hj⟩) = valRow q H τ i / valRow q H τ v.1 *
        (colVal τ j / colVal τ v.2) := by
    change fullRatios q H v τ (rename (Fin.val : Fin (sizeQ q H) → ℕ)
      (X ⟨slot q (i,j),indexBound hi hj⟩)) = _
    simp only [rename_X,fullRatios,eval₂Hom_X',
      show slot q v = slot q (v.1,v.2) from rfl,atSlot hi hj,atSlot ha hb,
      valRow,colVal,map_mul,div_mul_div_comm]
  constructor
  · intro sub
    have on (i j : ℕ) (hi : i < H.length) (hj : j < dimQ q+1) :
        r (X ⟨slot q (i,j),indexBound hi hj⟩) ∈ A := sub ⟨_,rfl⟩
    constructor
    · intro i hi
      have d := on i _ hi hb
      rwa [value i _ hi hb,div_self b,mul_one] at d
    intro j hj
    have d := on _ j ha hj
    rwa [value _ j ha hj,div_self a,one_mul] at d
  rintro ⟨u,w⟩ _ ⟨p,rfl⟩
  change r p ∈ A
  induction p using MvPolynomial.induction_on with
  | C x => simpa [r,finiteRatios,SmallInc,fullRatios] using c x
  | add p l x y => rw [map_add];exact A.add_mem x y
  | mul_X p i x =>
    rw [map_mul]
    apply A.mul_mem x
    obtain ⟨j,hj,l,hl,eq⟩ := decompose (show i.val < H.length*(dimQ q+1) from i.isLt)
    rw [show i = ⟨slot q (j,l),indexBound hj hl⟩ from Fin.ext eq,value _ _ hj hl]
    exact A.mul_mem (u j hj) (w l hl)

theorem chartProjection (hk : RingHom.ker τ = ideal α [torusEq q])
    (proj : Projects q τ H W L) (ha : v.1 < H.length) (hb : v.2 < dimQ q+1)
    (im : ImageIdeal α q H v J) (pr : (1 : RingP K) ∉ J) :
    let m := sizeQ q H
    let r := finiteRatios q H v τ
    Ideal.comap (SmallInc K m) J = RingHom.ker r ∧
    Nonempty ((Small K m ⧸ Ideal.comap (SmallInc K m) J) ≃+* ↥r.range) ∧
    ∃ j, valid q W j τ ∧ ∀ A : Subring F, (∀ b, τ (C b) ∈ A) →
      (∀ G ∈ L, Anchor (valRow q G τ) G.length A) →
      Anchor (colVal τ) (dimQ q+1) A →
      ∃ e ∈ A, e ≠ 0 ∧ ∀ U : Subring F, A ≤ U →
        (r.range ≤ U ↔ InRows q W j τ U ∧ e⁻¹ ∈ U) := by
  intro m r
  obtain ⟨ker,iso⟩ := comparison hk im pr
  have nz := (properIff hk im).mp pr
  have ne := nz
  rw [show v = (v.1,v.2) from rfl,atSlot ha hb,map_mul] at ne
  obtain ⟨j,hj,p⟩ := proj _ ⟨ha,left_ne_zero_of_mul ne⟩
  refine ⟨ker,iso,j,hj,?_⟩
  intro A c rows cols
  obtain ⟨x,hx,nx,s⟩ := p A rows
  obtain ⟨y,hy,ny,t⟩ := changePivot cols hb (right_ne_zero_of_mul ne)
  refine ⟨x*y,A.mul_mem hx hy,mul_ne_zero nx ny,?_⟩
  intro U sub
  rw [rangeAt ha hb nz (fun z => sub (c z)),s U sub,t U sub,
    inverseProduct (sub hx) (sub hy) nx ny,and_assoc]

theorem orderedProjection (q : R31Query57.Request) (t : RingP K →+* F)
    (L : List (RingP K)) (S : List (List (RingP K))) (B : List (Rows K q)) :
    let R := startRows q L
    let P := S.map (packet q)
    let V := grow q (grow q R P) (strips q L ++ B)
    Projects q t (tensorRows q V (block q L.prod)) (grow q R B)
      (block q L.prod :: ((strips q L).reverse ++ (P.reverse ++ []))) := by
  intro R P V
  unfold V
  rw [grow,List.foldl_append]
  exact projectDelete (keepList (dropList (dropList (projectStart q t R) P) (strips q L)) B) _

/-- Compare the actual image in every column, using one fixed torus field
    for all proper images and one auxiliary row list before all choices. -/
theorem endProjection (hk : RingHom.ker τ = ideal α [torusEq q])
    (L : List (RingP K)) (S : List (List (RingP K))) (B : List (Rows K q)) :
    let R := startRows q L
    let P := S.map (packet q)
    let W := grow q R B
    let H := grow q (grow q R P) (strips q L ++ B)
    let V := tensorRows q H (block q L.prod)
    let m := sizeQ q V
    ∀ v : Pivot, v.1 < H.length → v.2 < dimQ q+1 → ∀ k < 2,
    ∀ J, ImageIdeal α q V (joined 2 v k) J → (1 : RingP K) ∉ J →
      let r := finiteRatios q V (joined 2 v k) τ
      Ideal.comap (SmallInc K m) J = RingHom.ker r ∧
      Nonempty ((Small K m ⧸ Ideal.comap (SmallInc K m) J) ≃+* ↥r.range) ∧
      ∃ j, valid q W j τ ∧ ∀ A : Subring F, (∀ b, τ (C b) ∈ A) →
        (∀ G ∈ P ++ strips q L ++ [block q L.prod], Anchor (valRow q G τ) G.length A) →
        Anchor (colVal τ) (dimQ q+1) A →
        ∃ e ∈ A, e ≠ 0 ∧ ∀ U : Subring F, A ≤ U →
          (r.range ≤ U ↔ InRows q W j τ U ∧ e⁻¹ ∈ U) := by
  intro R P W H V m v ha hb k h J im pr r
  have bound : (joined 2 v k).1 < V.length := by
    unfold V
    rw [tensorLength]
    exact indexBound ha h
  obtain ⟨ker,iso,j,p,g⟩ := chartProjection hk (orderedProjection q τ L S B) bound hb im pr
  refine ⟨ker,iso,j,p,?_⟩
  intro A c good
  apply g A c
  intro G hG
  apply good
  simp only [P,List.mem_cons,List.mem_append,List.mem_reverse,List.not_mem_nil,or_false] at hG ⊢
  tauto

def GenericFrames (α : K) (q : R31Query57.Request) (H : Rows K q) (p : RingP K)
    (t : RingP K →+* F) : Prop :=
  let V := tensorRows q H (block q p)
  let m := sizeQ q V
  ∀ v : Pivot, v.1 < H.length → v.2 < dimQ q+1 → ∀ k < 2,
    t (entry q V (slot q (joined 2 v k))) ≠ 0 →
    FrameAt (RingHom.ker (finiteRatios q V (joined 2 v k) t)) (dimQ q)
      (trim K m (readP α (divisorP q (joined 2 v k)))) (trim K m (other q v k))

theorem framesIff (hk : RingHom.ker τ = ideal α [torusEq q]) (H : Rows K q) (p : RingP K) :
    EndFrames α q H p ↔ GenericFrames α q H p τ := by
  constructor
  · intro endF v hv hj k h nz
    let V := tensorRows q H (block q p)
    obtain ⟨J,im,_⟩ := (kernelLaw α q V V).2 (joined 2 v k)
    have pr := (properIff hk im).mpr nz
    have frame := endF v hv hj k h J im pr
    rw [(comparison hk im pr).1] at frame
    exact frame
  intro genF v hv hj k h J im pr
  rw [(comparison hk im pr).1]
  exact genF v hv hj k h ((properIff hk im).mp pr)

/-- In a local chart, an arbitrary finite presentation of the same
    nonzero principal ideal has a generating entry. The scale lives in
    the fraction field and need not be a local unit. -/
theorem anchorPrincipal [IsLocalRing A] {u : ℕ → F} {m : ℕ} {d : F}
    (nd : d ≠ 0) (s : ℕ → A) (vals : ∀ i < m, u i = d * (s i : F))
    {g : A} (ng : g ≠ 0)
    (eq : Ideal.span {x | ∃ i < m, s i = x} = Ideal.span {g}) :
    Anchor u m A := by
  let M := IsLocalRing.maximalIdeal A
  have divides (i) (hi : i < m) : g ∣ s i := by
    apply Ideal.mem_span_singleton.mp
    rw [← eq]
    exact Ideal.subset_span ⟨i,hi,rfl⟩
  have get : ∃ i < m, ∃ b : A, s i = g*b ∧ IsUnit b := by
    by_contra! h
    have le : Ideal.span {x | ∃ i < m, s i = x} ≤ Ideal.span {g} * M := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      obtain ⟨b,e⟩ := divides i hi
      rw [e]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
        ((IsLocalRing.mem_maximalIdeal b).mpr (h i hi b e))
    rw [eq] at le
    obtain ⟨b,hb,be⟩ := Ideal.mem_span_singleton_mul.mp (le (Ideal.subset_span (Set.mem_singleton _)))
    have one : b = 1 := mul_left_cancel₀ ng (by rwa [mul_one])
    exact ((IsLocalRing.mem_maximalIdeal (1:A)).mp (one ▸ hb)) isUnit_one
  obtain ⟨i,hi,b,e,unit⟩ := get
  have live : u i ≠ 0 := by
    rw [vals i hi]
    exact mul_ne_zero nd (show (s i : F) ≠ 0 from fun z =>
      (show s i ≠ 0 by rw [e];exact mul_ne_zero ng unit.ne_zero) (Subtype.ext z))
  refine ⟨i,hi,live,?_⟩
  intro j hj
  obtain ⟨c,hc⟩ := divides j hj
  obtain ⟨w,hw⟩ := (unit.dvd : b ∣ c)
  have rel : s j = s i * w := by rw [hc,hw,e,mul_assoc]
  have val : u j / u i = (w:F) := by
    apply (div_eq_iff live).mpr
    rw [vals j hj,vals i hi,rel,Subring.coe_mul]
    ring
  rw [val]; exact w.property

/-- One terminating sequence suffices for every local presentation of
    every final two-monomial ideal, allowing repetitions and extra terms. -/
theorem anchorAll (q : R31Query57.Request) (L : List (RingP K)) :
    ∃ E, Relation.ReflTransGen Step (arrangement q L) E ∧
    ∀ i, (i ≤ L.length ∨ Comparable (arrangement q L) i) →
      ∀ U ∈ E, ∀ a b, presents U i a b →
      ∀ {T : Type} [Field T] (A : Subring T) [IsLocalRing A] (z : Ray → A),
      ∀ (m : ℕ) (s : ℕ → A) (u : ℕ → T) (d : T), d ≠ 0 →
      (∀ j < m, u j = d * (s j : T)) →
      Ideal.span {x | ∃ j < m, s j = x} = Ideal.span {mon U a z,mon U b z} →
      (mon U a z ≠ 0 ∨ mon U b z ≠ 0) →
      Anchor u m A := by
  obtain ⟨E,path,done⟩ := principalAll q L
  refine ⟨E,path,?_⟩
  intro i hi U hu a b p T _ A _ z m s u d nd h eq live
  obtain ⟨g,_,gen⟩ := (done i hi U hu a b p z).2
  have ng : g ≠ 0 := by
    intro zero
    rw [zero,Ideal.span_singleton_eq_bot.mpr rfl] at gen
    have gone (x : A) (h : x ∈ ({mon U a z,mon U b z} : Set A)) : x = 0 := by
      have hx := Ideal.subset_span (s := ({mon U a z,mon U b z} : Set A)) h
      rw [gen] at hx
      exact hx
    exact live.elim (fun n => n (gone _ (by simp))) (fun n => n (gone _ (by simp)))
  exact anchorPrincipal nd s h ng (eq.trans gen)

end R31Refine70
end
