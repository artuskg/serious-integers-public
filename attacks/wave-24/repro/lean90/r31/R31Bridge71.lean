import R31Bridge71Freeze
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Bridge71
open R31Query57 R31Target57 R31Recipes58 R31Graph57 R31Expand56 R31Effective
open R31Atlas59 R31Resolve60 R31Centres67 R31Arrangement68 R31Tail69 R31Refine70
open R31Repair67 (SmallInc)
open MvPolynomial
open scoped Classical
variable {K F : Type} [Field K] [Field F] {q : Request}
  {t : RingP K →+* F} {A : Subring F} {H G : Rows K q} {x y d : F}

/-- Equality of fractional principal ideals, tested after scalar extension in the field.
No inverse is placed in the local ring by definition. -/
def Generates (t : RingP K →+* F) (A : Subring F) (H : Rows K q) (x : F) : Prop :=
  x ≠ 0 ∧ ∀ U : Subring F, A ≤ U → ∀ b : F,
    ((∀ j < H.length, valRow q H t j / b ∈ U) ↔ x / b ∈ U)

theorem entryDiv (h : Generates t A H x) {j : ℕ} (hj : j < H.length) :
    valRow q H t j / x ∈ A :=
  (h.2 A le_rfl x).mpr (by rw [div_self h.1]; exact A.one_mem) j hj

theorem fromAnchor {i : ℕ} (a : R31Refine70.valid q H i t) (b : InRows q H i t A) :
    Generates t A H (valRow q H t i) := by
  refine ⟨a.2,fun U h z => ⟨fun g => g i a.1,?_⟩⟩
  intro e j hj
  have f := U.mul_mem (h (b j hj)) e
  rwa [div_mul_div_cancel₀ (show valRow q H t i ≠ 0 from a.2)] at f

theorem tensorGen (h : Generates t A H x) (g : Generates t A G y) :
    Generates t A (tensorRows q H G) (x*y) := by
  refine ⟨mul_ne_zero h.1 g.1,?_⟩
  intro U sub b
  have step (v : F) :
      (∀ k < G.length, v * valRow q G t k / b ∈ U) ↔ v*y / b ∈ U := by
    simpa only [div_div_eq_mul_div, mul_comm _ v] using g.2 U sub (b/v)
  have last : (∀ i < H.length, valRow q H t i * y / b ∈ U) ↔ x*y / b ∈ U := by
    simpa only [div_div_eq_mul_div] using h.2 U sub (b/y)
  have val (i k) (hi : i < H.length) (hk : k < G.length) :
      valRow q (tensorRows q H G) t (i*G.length+k) = valRow q H t i * valRow q G t k := by
    rw [valRow,atTensor hi hk,map_mul]; rfl
  rw [← last,tensorLength]
  constructor
  · intro a i hi
    apply (step _).mp
    intro k hk
    rw [← val i k hi hk]
    exact a _ (indexBound hi hk)
  intro a j hj
  obtain ⟨i,hi,k,hk,rfl⟩ := decompose hj
  rw [val i k hi hk]
  exact (step _).mpr (a i hi) k hk

theorem sumTest (h : Generates t A H x) (g : Generates t A G y)
    (U : Subring F) (sub : A ≤ U) (b : F) :
    (∀ j < (H ++ G).length, valRow q (H ++ G) t j / b ∈ U) ↔
    x/b ∈ U ∧ y/b ∈ U := by
  rw [← h.2 U sub,← g.2 U sub]
  have left (j) (hj : j < H.length) : valRow q (H ++ G) t j = valRow q H t j := by
    simp only [valRow,atRow,List.getElem?_append_left hj]
  have right (j) : valRow q (H ++ G) t (H.length+j) = valRow q G t j := by
    simp only [valRow,atRow,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  rw [List.length_append]
  constructor
  · intro p
    constructor
    · intro j hj
      rw [← left j hj]; exact p _ (by omega)
    intro j hj
    rw [← right j]; exact p _ (by omega)
  intro p j hj
  by_cases le : j < H.length
  · rw [left j le]; exact p.1 j le
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt le)
  rw [right]; exact p.2 k (by omega)

theorem absorb (h : Generates t A H x) (g : Generates t A G y)
    (left : x = d ∨ y = d) (a : x/d ∈ A) (b : y/d ∈ A) :
    Generates t A (H ++ G) d := by
  have nd : d ≠ 0 := left.elim (fun e => e ▸ h.1) (fun e => e ▸ g.1)
  refine ⟨nd,?_⟩
  intro U sub r
  rw [sumTest h g U sub]
  constructor
  · intro p
    exact left.elim (fun e => e ▸ p.1) (fun e => e ▸ p.2)
  intro z
  exact ⟨by simpa only [div_mul_div_cancel₀ nd] using U.mul_mem (sub a) z,
    by simpa only [div_mul_div_cancel₀ nd] using U.mul_mem (sub b) z⟩

/-- Each arbitrary nonzero entry opens just one of the two ratio charts,
possibly with an extra principal localization. -/
def Opens (t : RingP K →+* F) (A : Subring F) (G : Rows K q) (k : ℕ) (u : F) :=
  ∃ a ∈ A, a ≠ 0 ∧ ∀ U : Subring F, A ≤ U →
    (InRows q G k t U ↔ u ∈ U ∧ a⁻¹ ∈ U)

theorem oneSide {b : F} (nx : x ≠ 0) (nb : b ≠ 0) (small : b/x ∈ A)
    (U : Subring F) (sub : A ≤ U) :
    x/b ∈ U ∧ y/b ∈ U ↔ y/x ∈ U ∧ (b/x)⁻¹ ∈ U := by
  rw [inv_div]
  constructor
  · rintro ⟨a,c⟩
    exact ⟨by simpa only [div_mul_div_cancel₀ nb] using U.mul_mem c (sub small),a⟩
  rintro ⟨a,c⟩
  exact ⟨c,by simpa only [div_mul_div_cancel₀ nx] using U.mul_mem a c⟩

theorem bothSides (h : Generates t A H x) (g : Generates t A G y)
    {k : ℕ} (v : R31Refine70.valid q (H ++ G) k t) :
    Opens t A (H ++ G) k (y/x) ∨ Opens t A (H ++ G) k (x/y) := by
  let b := valRow q (H ++ G) t k
  have nb : b ≠ 0 := v.2
  by_cases e : k < H.length
  · have s : b/x ∈ A := by
      simpa only [b,valRow,atRow,List.getElem?_append_left e] using entryDiv h e
    left
    refine ⟨b/x,s,div_ne_zero nb h.1,fun U sub => ?_⟩
    exact (sumTest h g U sub b).trans (oneSide h.1 nb s U sub)
  have ge := le_of_not_gt e
  have bd := v.1
  rw [List.length_append] at bd
  have s : b/y ∈ A := by
    simpa only [b,valRow,atRow,List.getElem?_append_right ge] using
      entryDiv g (show k-H.length < G.length by omega)
  right
  refine ⟨b/y,s,div_ne_zero nb g.1,fun U sub => ?_⟩
  exact (sumTest h g U sub b).trans (and_comm.trans (oneSide g.1 nb s U sub))

/-- A fractional ideal represented by two global tuples. -/
structure Label (K : Type) [Field K] (q : Request) where
  num : Rows K q
  den : Rows K q
  pn : PowerRow q num
  pd : PowerRow q den

def Shows (t : RingP K →+* F) (A : Subring F) (X : Label K q) (x : F) :=
  ∃ b, Generates t A X.num (x*b) ∧ Generates t A X.den b

variable {P Q : Label K q}

def side (P Q : Label K q) := tensorRows q P.num Q.den
def row (P Q : Label K q) := side P Q ++ side Q P
theorem power (P Q : Label K q) : PowerRow q (row P Q) := by
  obtain ⟨a,h,n,e⟩ := powerTensor P.pn Q.pd
  exact ⟨a,List.mem_append_left _ h,n,e⟩

def exceptionalPair (P Q : Label K q) : Label K q :=
  ⟨row P Q,tensorRows q P.den Q.den,power P Q,powerTensor P.pd Q.pd⟩
def firstPair (P Q : Label K q) : Label K q :=
  ⟨side P Q,row P Q,powerTensor P.pn Q.pd,power P Q⟩
def secondPair (P Q : Label K q) : Label K q :=
  ⟨side Q P,row P Q,powerTensor Q.pn P.pd,power P Q⟩

theorem cross (p : Shows t A P x) (q' : Shows t A Q y) :
    ∃ c, Generates t A (tensorRows q P.den Q.den) c ∧
    Generates t A (side P Q) (x*c) ∧ Generates t A (side Q P) (y*c) := by
  obtain ⟨a,h,g⟩ := p
  obtain ⟨b,u,v⟩ := q'
  exact ⟨a*b,tensorGen g v,by rw [← mul_assoc]; exact tensorGen h v,
    by rw [mul_comm a b,← mul_assoc]; exact tensorGen u g⟩

theorem ratioCharts (p : Shows t A P x) (p' : Shows t A Q y)
    {k : ℕ} (v : valid q (row P Q) k t) :
    Opens t A (row P Q) k (y/x) ∨ Opens t A (row P Q) k (x/y) := by
  obtain ⟨c,h,a,b⟩ := cross p p'
  simpa only [row,mul_div_mul_right _ _ h.1] using bothSides a b v

theorem newLabels (p : Shows t A P x) (p' : Shows t A Q y)
    (e : x = d ∨ y = d) (a : x/d ∈ A) (b : y/d ∈ A) :
    Shows t A (exceptionalPair P Q) d ∧
    Shows t A (firstPair P Q) (x/d) ∧ Shows t A (secondPair P Q) (y/d) := by
  obtain ⟨c,h,u,v⟩ := cross p p'
  have nd : d ≠ 0 := by
    rcases e with rfl|rfl
    · exact left_ne_zero_of_mul u.1
    exact left_ne_zero_of_mul v.1
  have gen : Generates t A (row P Q) (d*c) := by
    apply absorb u v
    · exact e.imp (fun s => congrArg (· * c) s) (fun s => congrArg (· * c) s)
    · rwa [mul_div_mul_right _ _ h.1]
    rwa [mul_div_mul_right _ _ h.1]
  exact ⟨⟨c,gen,h⟩,⟨d*c,by rw [← mul_assoc,div_mul_cancel₀ _ nd];exact u,gen⟩,
    ⟨d*c,by rw [← mul_assoc,div_mul_cancel₀ _ nd];exact v,gen⟩⟩

/-- All original columns and arbitrary new pivots. The equality tests the
actual finite image against every overring of A, including the selected inverse. -/
theorem stepImage {α : K} (hk : RingHom.ker t = ideal α [torusEq q])
    (p : Shows t A P x) (p' : Shows t A Q y)
    {v : Pivot} (hv : v.1 < H.length) (hj : v.2 < dimQ q+1)
    {k : ℕ} (bk : k < (row P Q).length)
    {J : Ideal (RingP K)}
    (im : ImageIdeal α q (tensorRows q H (row P Q)) (joined (row P Q).length v k) J)
    (pr : (1 : RingP K) ∉ J) (co : ∀ b, t (C b) ∈ A) :
    let G := row P Q
    let V := tensorRows q H G
    let r := finiteRatios q V (joined G.length v k) t
    Ideal.comap (SmallInc K (sizeQ q V)) J = RingHom.ker r ∧
    Nonempty ((Small K (sizeQ q V) ⧸ Ideal.comap (SmallInc K (sizeQ q V)) J) ≃+* ↥r.range) ∧
    ∃ u ∈ [y/x,x/y], ∃ a ∈ A, a ≠ 0 ∧ ∀ U : Subring F, A ≤ U →
      (r.range ≤ U ↔ (finiteRatios q H v t).range ≤ U ∧ u ∈ U ∧ a⁻¹ ∈ U) := by
  intro G V r
  obtain ⟨ker,iso⟩ := comparison hk im pr
  have nz := (properIff hk im).mp pr
  have nv := nz
  rw [show slot q (joined G.length v k) = crossSlot q G.length v.1 k v.2 from rfl,
    crossEntry hv bk hj,map_mul] at nv
  have old : t (entry q H (slot q v)) ≠ 0 := left_ne_zero_of_mul nv
  have nh := old
  rw [show v = (v.1,v.2) from rfl,atSlot hv hj,map_mul] at nh
  have l : valid q H v.1 t := ⟨hv,left_ne_zero_of_mul nh⟩
  have w : valid q G k t := ⟨bk,right_ne_zero_of_mul nv⟩
  obtain ⟨u,hu,op⟩ : ∃ u ∈ [y/x,x/y], Opens t A G k u := by
    rcases ratioCharts p p' w with o|o
    · exact ⟨_,List.mem_cons_self,o⟩
    exact ⟨x/y,by simp,o⟩
  obtain ⟨a,ha,na,read⟩ := op
  refine ⟨ker,iso,u,hu,a,ha,na,?_⟩
  intro U sub
  have c := fun b => sub (co b)
  have bound : (joined G.length v k).1 < V.length := (prodValid l w).1
  change (finiteRatios q V (joined G.length v k) t).range ≤ U ↔ _
  rw [rangeAt bound hj nz c,rangeAt hv hj old c]
  change (InRows q V (v.1 * G.length + k) t U ∧ _) ↔ _
  rw [prodIn l w,read U sub]
  tauto


variable {D E : Cover} {U V : Cell} {e : R31Refine70.Pair} {i : ℕ}
    {L : Ray → Label K q}

def next (D : Cover) (e : R31Refine70.Pair) (L : Ray → Label K q) (r : Ray) :=
  if r = exceptional D e then exceptionalPair (L e.1) (L e.2)
  else if r = e.1 then firstPair (L e.1) (L e.2)
  else if r = e.2 then secondPair (L e.1) (L e.2)
  else L r

def Coordinates (t : RingP K →+* F) (L : Ray → Label K q) (U : Cell)
    {A : Subring F} (z : Ray → A) :=
  (∀ r, Shows t A (L r) (z r : F)) ∧ (∀ r ∉ U, z r = 1)

def Preserves {A : Subring F} (U : Cell) (z : Ray → A) (V : Cell) (w : Ray → A) :=
  ∀ i a b, presents U i a b →
    ∃ c d, presents V i c d ∧ mon U a z = mon V c w ∧ mon U b z = mon V d w

variable {z z' : Ray → A}
theorem coordNZ (h : Coordinates t L U z) (r : Ray) : (z r : F) ≠ 0 := by
  obtain ⟨_,a,_⟩ := h.1 r
  exact left_ne_zero_of_mul a.1

theorem nextAt (h : Coordinates t L U z) (D : Cover) (e : R31Refine70.Pair)
    (he : e ∈ corners D i) (b : F) (choose : (z e.1 : F) = b ∨ (z e.2 : F) = b)
    (exc : (z' (exceptional D e) : F) = b)
    (new : ∀ r, r ≠ exceptional D e → (z' r : F) =
      if r = e.1 ∨ r = e.2 then (z r : F)/b else (z r : F)) :
    ∀ r, Shows t A (next D e L r) (z' r : F) := by
  obtain ⟨T,ht,⟨p,r⟩,_⟩ := cornersIff.mp he
  have left : e.1 ≠ exceptional D e := fun eq => freshRay ht (eq ▸ p)
  have right : e.2 ≠ exceptional D e := fun eq => freshRay ht (eq ▸ r)
  have a := new _ left
  have c := new _ right
  rw [ite_eq_left (Or.inl rfl)] at a
  rw [ite_eq_left (Or.inr rfl)] at c
  obtain ⟨hw,hx,hy⟩ := newLabels (h.1 e.1) (h.1 e.2) choose
    (a ▸ (z' e.1).property) (c ▸ (z' e.2).property)
  intro r
  unfold next
  split
  · subst r; rw [exc]; exact hw
  next ne =>
    rw [new r ne]
    split
    next eq => rw [ite_eq_left (Or.inl eq),eq]; exact hx
    next n1 =>
      split
      next eq => rw [ite_eq_left (Or.inr eq),eq]; exact hy
      next n2 => rw [ite_eq_right (not_or.mpr ⟨n1,n2⟩)]; exact h.1 _


theorem unchanged (h : Coordinates t L U z) (he : e ∈ corners D i)
    (hu : U ∈ D) (absent : ¬(e.1 ∈ U ∧ e.2 ∈ U)) :
    U ∈ subdivide D e ∧ Coordinates t (next D e L) U z ∧ Preserves U z U z := by
  refine ⟨Finset.mem_biUnion.mpr ⟨U,hu,by simp [absent]⟩,
    ⟨?_,h.2⟩,fun _ a b p => ⟨a,b,p,rfl,rfl⟩⟩
  apply nextAt h D e he 1
  · by_cases a : e.1 ∈ U
    · right; rw [h.2 _ (fun b => absent ⟨a,b⟩),Subring.coe_one]
    left; rw [h.2 _ a,Subring.coe_one]
  · rw [h.2 _ (freshRay hu),Subring.coe_one]
  intro r _
  simp

/-- Both oriented charts occur for this same tuple, including localizations
where both ratios are regular. The coordinates lie in the actual subring. -/
theorem onChild (h : Coordinates t L U z) (he : e ∈ corners D i)
    (hu : U ∈ D) (l : e.1 ∈ U) (r : e.2 ∈ U) (a b : Ray)
    (dir : (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1))
    (reg : (z b : F)/(z a : F) ∈ A) :
    let V := insert (exceptional D e) (U.erase a)
    V ∈ subdivide D e ∧ ∃ z' : Ray → A, Coordinates t (next D e L) V z' ∧
      z' (exceptional D e) = z a ∧ z' a = 1 ∧ (z' b : F) = (z b : F)/(z a : F) ∧
      Preserves U z V z' := by
  intro V
  have ma : a ∈ U := dir.elim (fun s => s.1.symm ▸ l) (fun s => s.1.symm ▸ r)
  have mb : b ∈ U := dir.elim (fun s => s.2.symm ▸ r) (fun s => s.2.symm ▸ l)
  have ne : a ≠ b := by
    have ⟨p,n⟩ := ends he
    have xy : e.1 ≠ e.2 := by intro eq; rw [eq] at p; exact lt_asymm p n
    rcases dir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact xy
    exact xy.symm
  let w := exceptional D e
  have fw : w ∉ U := freshRay hu
  have aw : a ≠ w := fun eq => fw (eq ▸ ma)
  have bw : b ≠ w := fun eq => fw (eq ▸ mb)
  let z' := fun j => if j = w then z a else if j = a then (1:A)
    else if j = b then (⟨_,reg⟩ : A) else z j
  have hw : z' w = z a := by simp [z']
  have ha : z' a = 1 := by simp [z',aw]
  have hb : (z' b : F) = (z b : F)/(z a : F) := by simp [z',bw,ne.symm]
  obtain ⟨inV,m⟩ := bothOrders he hu l r a b dir
  refine ⟨inV,z',⟨?_,?_⟩,hw,ha,hb,?_⟩
  · apply nextAt h D e he (z a : F)
    · exact dir.imp (fun s => by rw [s.1]) (fun s => by rw [s.1])
    · rw [show exceptional D e = w from rfl,hw]
    intro j nj
    have iff' : j = e.1 ∨ j = e.2 ↔ j = a ∨ j = b := by
      rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      exact or_comm
    simp only [iff']
    by_cases u : j = a
    · subst j; rw [ha,ite_eq_left (Or.inl rfl),div_self (coordNZ h _),Subring.coe_one]
    by_cases v : j = b
    · subst j; rw [hb,ite_eq_left (Or.inr rfl)]
    simp [z',show j ≠ w from nj,u,v]
  · intro j hj
    have jw : j ≠ w := fun eq => hj (eq.symm ▸ Finset.mem_insert_self _ _)
    by_cases ja : j = a
    · exact ja.symm ▸ ha
    have ju : j ∉ U := fun g => hj (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ja,g⟩))
    have jb : j ≠ b := fun eq => ju (eq.symm ▸ mb)
    simp [z',jw,ja,jb,h.2 j ju]
  intro j f g p
  obtain ⟨ok,eq⟩ := m j f g p
  have agree (s : Ray → ℕ) : mon U s z = mon U s (pullPoint w a b z') := by
    apply Finset.prod_congr rfl
    intro u hu'
    have uw : u ≠ w := fun eq => fw (eq ▸ hu')
    apply congrArg (· ^ s u)
    by_cases ua : u = a
    · subst u; simp only [pullPoint,ite_true,hw]
    by_cases ub : u = b
    · subst u
      rw [pullPoint,ite_eq_right ua,ite_eq_left rfl,hw]
      apply Subtype.ext
      rw [Subring.coe_mul,hb,mul_div_cancel₀ _ (coordNZ h _)]
    simp [pullPoint,ua,ub,z',uw]
  exact ⟨_,_,ok,(agree f).trans (eq z').1,(agree g).trans (eq z').2⟩

theorem advance (h : Coordinates t L U z) (hu : U ∈ D) (he : e ∈ corners D i)
    (live : Anchor (valRow q (row (L e.1) (L e.2)) t) (row (L e.1) (L e.2)).length A) :
    ∃ V ∈ subdivide D e, ∃ z' : Ray → A,
      Coordinates t (next D e L) V z' ∧ Preserves U z V z' := by
  by_cases hit : e.1 ∈ U ∧ e.2 ∈ U
  · obtain ⟨k,hk,nk,inR⟩ := live
    rcases ratioCharts (h.1 e.1) (h.1 e.2) (k := k) ⟨hk,nk⟩ with
      ⟨_,_,_,op⟩|⟨_,_,_,op⟩
    · obtain ⟨m,w,c,_,_,_,s⟩ := onChild h he hu hit.1 hit.2 _ _ (.inl ⟨rfl,rfl⟩)
        (((op A le_rfl).mp inR).1)
      exact ⟨_,m,w,c,s⟩
    obtain ⟨m,w,c,_,_,_,s⟩ := onChild h he hu hit.1 hit.2 _ _ (.inr ⟨rfl,rfl⟩)
      (((op A le_rfl).mp inR).1)
    exact ⟨_,m,w,c,s⟩
  obtain ⟨m,c,s⟩ := unchanged h he hu hit
  exact ⟨U,m,z,c,s⟩


/-- The actual history forbids arbitrary extra rows at termination. -/
inductive Built (D : Cover) (L : Ray → Label K q) (B₀ : List (Rows K q)) :
    Cover → List (Rows K q) → (Ray → Label K q) → Prop
  | start : Built D L B₀ D B₀ L
  | step {E B M j edge} : Built D L B₀ E B M → highest E j edge →
      Built D L B₀ (subdivide E edge) (B ++ [row (M edge.1) (M edge.2)]) (next E edge M)

/-- A concrete invariant. All testing fields, local rings and cells are
quantified *after* both the row list and the new label representatives. -/
def Atlas (D : Cover) (L : Ray → Label K q) (B₀ : List (Rows K q)) (E : Cover) (B : List (Rows K q)) :=
  ∃ M : Ray → Label K q, Built D L B₀ E B M ∧ ∀ {T : Type} [Field T] (s : RingP K →+* T)
    (R : Subring T), (∀ G ∈ B, Anchor (valRow q G s) G.length R) →
    ∀ U ∈ D, ∀ z : Ray → R, Coordinates s L U z →
      ∃ V ∈ E, ∃ w : Ray → R, Coordinates s M V w ∧ Preserves U z V w

theorem beginAtlas (D : Cover) (L : Ray → Label K q) (B : List (Rows K q)) :
    Atlas D L B D B :=
  ⟨L,.start,fun _ _ _ _ hu z c => ⟨_,hu,z,c,fun _ a b p => ⟨a,b,p,rfl,rfl⟩⟩⟩

theorem commonStep (D : Cover) (L : Ray → Label K q) (B₀ : List (Rows K q)) (E : Cover)
    (B : List (Rows K q)) (a : Atlas D L B₀ E B) (i : ℕ) (e : R31Refine70.Pair)
    (he : highest E i e) :
    ∃ G, PowerRow q G ∧ Atlas D L B₀ (subdivide E e) (B ++ [G]) := by
  obtain ⟨M,built,r⟩ := a
  refine ⟨row (M e.1) (M e.2),power _ _,next E e M,.step built he,?_⟩
  intro T _ t A anc U hu z h
  obtain ⟨V,hv,w,v,p⟩ := r t A (fun G hg => anc G (List.mem_append_left _ hg)) U hu z h
  obtain ⟨W,hw,u,c,s⟩ := advance v hv he.1 (anc _ (List.mem_append_right _ List.mem_cons_self))
  refine ⟨W,hw,u,c,?_⟩
  intro j a b ab
  obtain ⟨l,r',lr,h1,h2⟩ := p j a b ab
  obtain ⟨f,g,fg,h3,h4⟩ := s j l r' lr
  exact ⟨f,g,fg,h1.trans h3,h2.trans h4⟩

theorem anchorsOfGrow {B : List (Rows K q)} {j : ℕ}
    (v : valid q (grow q H B) j t) (s : InRows q (grow q H B) j t A) :
    Anchor (valRow q H t) H.length A ∧ ∀ G ∈ B, Anchor (valRow q G t) G.length A := by
  induction B using List.reverseRecOn generalizing j with
  | nil => exact ⟨⟨j,v.1,v.2,s⟩,by simp⟩
  | append_singleton B G ih =>
    rw [grow,List.foldl_append,List.foldl_cons,List.foldl_nil] at v s
    obtain ⟨i,k,rfl,vi,vk⟩ := splitValid v
    obtain ⟨l,r⟩ := (prodIn vi vk).mp s
    obtain ⟨a,b⟩ := ih vi l
    refine ⟨a,?_⟩
    intro W hw
    rcases List.mem_append.mp hw with m|m
    · exact b _ m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨k,vk.1,vk.2,r⟩

/-- A two-monomial presentation of a literal tuple in a chart. This
allows a common fractional scale and any number of redundant generators. -/
def Job {A : Subring F} (U : Cell) (z : Ray → A) (i : ℕ) (u : ℕ → F) (m : ℕ) :=
  ∃ (a b : Ray → ℕ) (s : ℕ → A) (d : F), presents U i a b ∧ d ≠ 0 ∧
    (∀ j < m, u j = d * (s j : F)) ∧
    Ideal.span {x | ∃ j < m, s j = x} = Ideal.span {mon U a z,mon U b z}

theorem terminal [IsLocalRing A] (h : Coordinates t L U z)
    (p : Preserves U z V z') (hv : V ∈ E) (c : Comparable E i)
    {u : ℕ → F} {m : ℕ} (j : Job U z i u m) : Anchor u m A := by
  obtain ⟨a,b,s,d,ab,nd,vals,eq⟩ := j
  obtain ⟨f,g,fg,e1,e2⟩ := p i a b ab
  obtain ⟨v,_,gen⟩ := (principal c hv fg z').2
  rw [e1,e2,gen] at eq
  apply anchorPrincipal nd s vals _ eq
  intro zero
  have n : mon U a z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ =>
      pow_ne_zero _ (fun u => coordNZ h r (congrArg Subtype.val u))
  rw [zero,Ideal.span_singleton_eq_bot.mpr rfl] at gen
  exact n (show mon U a z ∈ (⊥ : Ideal A) from
    e1.symm ▸ gen ▸ (Ideal.subset_span (Set.mem_insert (mon V f z') {mon V g z'})))

/-- The starting auxiliary list takes the packet of every sublist.
In particular it simultaneously includes every scheduled packet,
the whole base, the empty representative, and all singleton traces. -/
def initial (q : Request) (l : List (RingP K)) :=
  (axes K (dimQ q - 1) ++ l).sublists.map (packet q)

theorem initialPower (q : Request) (l : List (RingP K)) : PowerList q (initial q l) := by
  intro G hG
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hG
  exact powerPacket _ _

theorem packetSpan {α : K} {l : List (RingP K)} (sl : splitList α q l) (hd : 0 < dimQ q)
    (B : List (RingP K)) (hb : B ∈ (axes K (dimQ q-1) ++ l).sublists) :
    packet q B ∈ initial q l ∧
    Ideal.span {p | p ∈ (packet q B).map inc} =
      Ideal.span {p | p ∈ (X (dimQ q-1) :: B)} := by
  refine ⟨List.mem_map_of_mem hb,?_⟩
  rw [packetExact sl (List.mem_sublists.mp hb).subset,affineIdeal q hd]

theorem orderedAtlas (q : Request) (l : List (RingP K)) (L : Ray → Label K q) :
    ∃ E T, Relation.ReflTransGen Step (arrangement q l) E ∧
      (∀ i ≤ l.length, Comparable E i) ∧ PowerList q (initial q l ++ T) ∧
      Atlas (arrangement q l) L (initial q l) E (initial q l ++ T) := by
  obtain ⟨E,path,_,done⟩ := fixedSequence q l
  obtain ⟨T,p,h⟩ := liftSteps (commonStep _ L (initial q l)) path (initialPower q l)
    (beginAtlas _ L _)
  exact ⟨E,T,path,done,p,h⟩


/- Recover single labels from cumulative packet ideals. -/
def unitPair (K : Type) [Field K] (q : Request) : Label K q :=
  ⟨[1],[1],⟨1,List.mem_cons_self,0,by simp [inc]⟩,
    ⟨1,List.mem_cons_self,0,by simp [inc]⟩⟩

theorem unitShows (t : RingP K →+* F) (A : Subring F) (q : Request) :
    Shows t A (unitPair K q) 1 := by
  have g : Generates t A (q := q) [1] 1 := by
    refine ⟨one_ne_zero,?_⟩
    intro U _ b
    simp [valRow,atRow,inc]
  exact ⟨1,by rw [mul_one];exact g,g⟩

def productPair (P Q : Label K q) : Label K q :=
  ⟨tensorRows q P.num Q.num,tensorRows q P.den Q.den,
    powerTensor P.pn Q.pn,powerTensor P.pd Q.pd⟩
def quotientPair (P Q : Label K q) : Label K q :=
  ⟨side P Q,side Q P,powerTensor P.pn Q.pd,powerTensor Q.pn P.pd⟩

theorem productShows (p : Shows t A P x) (p' : Shows t A Q y) :
    Shows t A (productPair P Q) (x*y) := by
  obtain ⟨a,h,g⟩ := p
  obtain ⟨b,u,v⟩ := p'
  exact ⟨a*b,by rw [mul_mul_mul_comm]; exact tensorGen h u,tensorGen g v⟩

theorem divideShows (p : Shows t A P (x*y)) (p' : Shows t A Q y) :
    Shows t A (quotientPair P Q) x := by
  obtain ⟨c,_,a,b⟩ := cross p p'
  exact ⟨y*c,by rw [← mul_assoc];exact a,b⟩

section Inversion
variable {ι : Type}

theorem combine (T : Finset ι) (p : ι → Label K q) :
    ∃ G : Label K q, ∀ {W : Type} [Field W] (τ : RingP K →+* W)
      (R : Subring W) (u : ι → W), (∀ i ∈ T, Shows τ R (p i) (u i)) →
      Shows τ R G (∏ i ∈ T, u i) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨unitPair K q,?_⟩
    intro W _ τ R u _
    rw [Finset.prod_empty]
    exact unitShows _ _ _
  | @insert i T hi ih =>
    obtain ⟨G,g⟩ := ih
    refine ⟨productPair (p i) G,?_⟩
    intro W _ τ R u ok
    rw [Finset.prod_insert hi]
    exact productShows (ok i (Finset.mem_insert_self _ _))
      (g τ R u fun _ h => ok _ (Finset.mem_insert_of_mem h))

/-- Recursion on the actual finite poset. For each flat divide by the
product over *all* proper subflats, which already have individual pairs. -/
theorem invertPackets [PartialOrder ι] (T : Finset ι) (p : ι → Label K q) :
    ∃ f : ι → Label K q, ∀ {W : Type} [Field W] (τ : RingP K →+* W)
      (R : Subring W) (u : ι → W),
      (∀ i ∈ T, Shows τ R (p i) (∏ j ∈ T.filter (· ≤ i), u j)) →
      ∀ i ∈ T, Shows τ R (f i) (u i) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T.Nonempty
    · obtain ⟨i,hi,maxi⟩ := T.exists_maximal h
      let S := T.erase i
      obtain ⟨f,good⟩ := ih S (Finset.erase_ssubset hi)
      obtain ⟨g,mul⟩ := combine (S.filter (· ≤ i)) f
      refine ⟨fun j => if j = i then quotientPair (p i) g else f j,?_⟩
      intro W _ τ R u ok
      have prev : ∀ k ∈ S, Shows τ R (f k) (u k) := by
        apply good τ R u
        intro k hk
        obtain ⟨ne,hk'⟩ := Finset.mem_erase.mp hk
        have eq : S.filter (· ≤ k) = T.filter (· ≤ k) := by
          ext a
          simp only [S,Finset.mem_filter,Finset.mem_erase]
          exact ⟨fun z => ⟨z.1.2,z.2⟩,fun z =>
            ⟨⟨fun e => ne (le_antisymm (maxi hk' (e ▸ z.2)) (e ▸ z.2)),z.1⟩,z.2⟩⟩
        rw [eq]; exact ok k hk'
      intro k hk
      dsimp only
      split
      next eq =>
        subst k
        have eq : T.filter (· ≤ i) = insert i (S.filter (· ≤ i)) := by
          ext a
          by_cases e : a = i
          · subst a; simp [hi]
          simp [S,e]
        have top := ok i hi
        rw [eq,Finset.prod_insert (by simp [S])] at top
        exact divideShows top (mul τ R u fun _ m => prev _ (Finset.mem_filter.mp m).1)
      next ne => exact prev k (Finset.mem_erase.mpr ⟨ne,hk⟩)
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact ⟨p,fun _ _ _ _ _ h' => False.elim (Finset.notMem_empty _ h')⟩
end Inversion


/-- Include the strict zero section as the top element. -/
def places (q : Request) (l : List (RingP K)) :=
  insert (locus (dimQ q-1) ([] : List (RingP K))) (flats (dimQ q-1) l)

def labelOf (q : Request) (l : List (RingP K)) (Z : FlatSet K) : Ray :=
  if Z = locus (dimQ q-1) [] then (0,fun _ => 1)
  else ((flats (dimQ q-1) l).toList.idxOf Z + 1,ordersAt q l Z)

def packetPair (q : Request) (l B : List (RingP K)) : Label K q :=
  ⟨packet q B,startRows q l,powerPacket _ _,powerPacket _ _⟩

/-- Cumulative flat ideal equations in the subring of the torus field.
Every representative is tested, so a scheduled representative need not
agree syntactically with the one used to build the global row pair. -/
def PacketChart (q : Request) (l : List (RingP K)) (t : RingP K →+* F)
    (U : Cell) {A : Subring F} (z : Ray → A) :=
  (∀ r ∉ U, z r = 1) ∧
  ∀ B ∈ (axes K (dimQ q-1) ++ l).sublists, locus (dimQ q-1) B ∈ places q l →
    Shows t A (packetPair q l B)
      (∏ Y ∈ (places q l).filter (· ≤ locus (dimQ q-1) B), (z (labelOf q l Y) : F))

theorem cellLabel {l : List (RingP K)} (h : U ∈ arrangement q l) {r : Ray} (hr : r ∈ U) :
    ∃ Z ∈ places q l, labelOf q l Z = r := by
  obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp h
  rcases Finset.mem_insert.mp hr with eq | m
  · exact ⟨_,Finset.mem_insert_self _ _,by rw [eq];simp [labelOf]⟩
  obtain ⟨Z,hz,rfl⟩ := Finset.mem_image.mp m
  have hf : Z ∈ flats (dimQ q-1) l := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1 hz
  exact ⟨Z,Finset.mem_insert_of_mem hf,ite_eq_right (Finset.mem_filter.mp hf).2.2⟩

theorem packetLabels (q : Request) (l : List (RingP K)) :
    ∃ L : Ray → Label K q, ∀ {W : Type} [Field W] (τ : RingP K →+* W)
      (R : Subring W), ∀ U ∈ arrangement q l, ∀ z : Ray → R,
      PacketChart q l τ U z → Coordinates τ L U z := by
  let T := places q l
  let B := (axes K (dimQ q-1) ++ l).sublists
  have reps : ∀ Z ∈ T, ∃ b ∈ B, locus (dimQ q-1) b = Z := by
    intro Z hz
    rcases Finset.mem_insert.mp hz with rfl|m
    · exact ⟨[],List.mem_sublists.mpr (List.nil_sublist _),rfl⟩
    obtain ⟨b,hb,e⟩ := Finset.mem_image.mp (Finset.mem_filter.mp m).1
    exact ⟨b,List.mem_toFinset.mp hb,e⟩
  choose! rep ok eq using reps
  obtain ⟨f,inv⟩ := invertPackets T (fun Z => packetPair q l (rep Z))
  let live := fun r => ∃ Z ∈ T, labelOf q l Z = r
  refine ⟨fun r => if h : live r then f h.choose else unitPair K q,?_⟩
  intro W _ τ R U hu z c
  have all : ∀ Z ∈ T, Shows τ R (f Z) (z (labelOf q l Z) : W) := by
    apply inv τ R (fun Z => (z (labelOf q l Z) : W))
    intro Z hz
    have a := c.2 _ (ok Z hz) ((eq Z hz).symm ▸ hz)
    rw [eq Z hz] at a
    exact a
  refine ⟨?_,c.1⟩
  intro r
  dsimp only
  split
  next h =>
    obtain ⟨m,e⟩ := h.choose_spec
    have w := all h.choose m
    rw [e] at w
    exact w
  next h =>
    have off : r ∉ U := fun m => h (cellLabel hu m)
    rw [c.1 r off,Subring.coe_one]
    exact unitShows _ _ _


/-- The full-product job is among the nonempty prefixes on the guarded branch. -/
theorem nonconstant {α : K} {l : List (RingP K)} (ac : R31Centres67.Actual α q)
    (sl : splitList α q l) (bad : R31Faces66.Singular (readP α (graphP q))) :
    (∀ a : K, l.prod ≠ C a) ∧ l ≠ [] ∧ l.prod ≠ 0 := by
  have h (a : K) (eq : l.prod = C a) : False := by
    rw [ac.2.2.2.1,sl.1,eq] at bad
    apply R31Faces66.simple _ bad
    intro E _ _ S sub f dep
    let j := dimQ q - 1
    let v : R31Faces66.Power := Finsupp.single j 1
    have cls (e) (he : e ∈ S) : e = 0 ∨ e = v := by
      by_contra! ne
      apply mem_support_iff.mp (sub he)
      rw [C_apply]
      simp only [R31Faces66.cadd,X,MvPolynomial.coeff_monomial]
      simp [ne.1.symm,show Finsupp.single (dimQ q - 1) 1 ≠ e from ne.2.symm]
    have zero (hv : v ∈ S) : f v = 0 := by
      have m := dep.2 j
      rw [Finset.sum_eq_single_of_mem _ hv] at m
      · simpa [v] using m
      intro k hk nk
      rw [(cls k hk).resolve_right nk]
      simp
    intro e he
    rcases cls e he with rfl|eq
    · have m := dep.1
      rw [Finset.sum_eq_single_of_mem _ he] at m
      · exact m
      intro k hk nk
      have ek := (cls k hk).resolve_left nk
      exact ek.symm ▸ zero (ek ▸ hk)
    exact eq.symm ▸ zero (eq ▸ he)
  exact ⟨h,fun eq => h 1 (by simp [eq]),fun eq => h 0 (by simp [eq])⟩

/-- The first job is the column tuple. The others keep the ordered
prefixes, including the last and any repetitions or scalar factors. -/
def ChainChart (q : Request) (l : List (RingP K)) (t : RingP K →+* F)
    (U : Cell) {A : Subring F} (z : Ray → A) : Prop :=
  PacketChart q l t U z ∧ Job U z 0 (colVal t) (dimQ q+1) ∧
  ∀ i, 0 < i → i ≤ l.length → Job U z i (valRow q (block q (l.take i).prod) t) 2

def LocalImages (α : K) (q : Request) (l : List (RingP K)) (S : List (List (RingP K)))
    (B : List (Rows K q)) : Prop :=
  let R := startRows q l
  let W := grow q R B
  let H := grow q (grow q R (S.map (packet q))) (strips q l ++ B)
  let V := tensorRows q H (block q l.prod)
  let m := sizeQ q V
  ∀ {F : Type} [Field F] (t : RingP K →+* F), RingHom.ker t = ideal α [torusEq q] →
  ∀ v : Pivot, v.1 < H.length → v.2 < dimQ q+1 → ∀ k < 2,
  ∀ J, ImageIdeal α q V (joined 2 v k) J → (1 : RingP K) ∉ J →
    let r := finiteRatios q V (joined 2 v k) t
    Ideal.comap (SmallInc K m) J = RingHom.ker r ∧
    Nonempty ((Small K m ⧸ Ideal.comap (SmallInc K m) J) ≃+* ↥r.range) ∧
    ∀ A : Subring F, ∀ [IsLocalRing A], (∀ b, t (C b) ∈ A) →
      Anchor (valRow q W t) W.length A →
      ∀ U ∈ arrangement q l, ∀ z : Ray → A, ChainChart q l t U z →
      ∃ e ∈ A, e ≠ 0 ∧ ∀ D : Subring F, A ≤ D → (r.range ≤ D ↔ e⁻¹ ∈ D)

def Seed (q : Request) (l : List (RingP K)) (L : Ray → Label K q) : Prop :=
  ∀ {W : Type} [Field W] (τ : RingP K →+* W) (R : Subring W),
    ∀ U ∈ arrangement q l, ∀ z : Ray → R, PacketChart q l τ U z → Coordinates τ L U z

theorem containsStart {B₀ B : List (Rows K q)} {M : Ray → Label K q}
    (a : Built D L B₀ E B M) : B₀ ⊆ B := by
  induction a with
  | start => exact fun _ h => h
  | step _ _ ih => exact fun _ h => List.mem_append_left _ (ih h)

theorem terminalImages {α : K} {l : List (RingP K)} (ac : R31Centres67.Actual α q)
    (sl : splitList α q l) (bad : R31Faces66.Singular (readP α (graphP q)))
    {B : List (Rows K q)} (init : Seed q l L) (done : ∀ i ≤ l.length, Comparable E i)
    (atlas : Atlas (arrangement q l) L (initial q l) E B) :
    ∀ S, Schedule (dimQ q-1) l S → LocalImages α q l S B := by
  intro S sch F _ t hk v hv hj k bk J im pr r
  let R := startRows q l
  let W := grow q R B
  obtain ⟨ker,iso,j,validj,proj⟩ := endProjection hk l S B v hv hj k bk J im pr
  refine ⟨ker,iso,?_⟩
  intro A _ co aw U hu z h
  obtain ⟨idx,bd,n,sub⟩ := aw
  have ok : valid q W idx t := ⟨bd,n⟩
  have rows := (anchorsOfGrow (H := R) (B := B) ok sub).2
  have c := init t A U hu z h.1
  obtain ⟨M,built,advanceAll⟩ := atlas
  obtain ⟨Y,hy,y',_,mov⟩ := advanceAll t A rows U hu z c
  have jobs' (i : ℕ) (lo : 0 < i) (hi : i ≤ l.length) :
      Anchor (valRow q (block q (l.take i).prod) t) (block q (l.take i).prod).length A :=
    terminal c mov hy (done i hi) (h.2.2 i lo hi)
  have anchors : ∀ G ∈ S.map (packet q) ++ strips q l ++ [block q l.prod],
      Anchor (valRow q G t) G.length A := by
    intro G hg
    rcases List.mem_append.mp hg with left|right
    · rcases List.mem_append.mp left with a|b
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp a
        exact rows _ (containsStart built (List.mem_map_of_mem (sch.1 b hb).2.1))
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp b
      have := List.mem_range.mp hi
      exact jobs' (i+1) (by omega) (by omega)
    obtain rfl := List.mem_singleton.mp right
    simpa only [List.take_length] using jobs' l.length
      (List.length_pos_iff.mpr (nonconstant ac sl bad).2.1) le_rfl
  obtain ⟨a,ha,na,o⟩ := proj A co anchors (terminal c mov hy (done 0 (Nat.zero_le _)) h.2.1)
  obtain ⟨b,hb,nb,s⟩ := changePivot (u := valRow q W t) (A := A)
    ⟨idx,bd,n,sub⟩ validj.1 validj.2
  refine ⟨b*a,A.mul_mem hb ha,mul_ne_zero nb na,?_⟩
  intro D hD
  exact (o D hD).trans ((and_congr (s D hD) Iff.rfl).trans
    (inverseProduct (hD hb) (hD ha) nb na).symm)


theorem globalRows {α : K} {l : List (RingP K)} (ac : R31Centres67.Actual α q)
    (sl : splitList α q l) (bad : R31Faces66.Singular (readP α (graphP q))) :
    ∃ (L : Ray → Label K q) (E : Cover) (T : List (Rows K q)),
      let B := initial q l ++ T
      (∀ {W : Type} [Field W] (τ : RingP K →+* W) (R : Subring W),
        ∀ U ∈ arrangement q l, ∀ z : Ray → R, PacketChart q l τ U z → Coordinates τ L U z) ∧
      PowerList q B ∧ Relation.ReflTransGen Step (arrangement q l) E ∧
      (∀ i ≤ l.length, Comparable E i) ∧ Atlas (arrangement q l) L (initial q l) E B ∧
      ∀ S, Schedule (dimQ q-1) l S → LocalImages α q l S B := by
  obtain ⟨L,init⟩ := packetLabels q l
  obtain ⟨E,T,path,done,p,atlas⟩ := orderedAtlas q l L
  exact ⟨L,E,T,init,p,path,done,atlas,terminalImages ac sl bad init done atlas⟩

section Linear
variable {R : Type} [CommRing R] {u a b c d : R}

theorem timesSame (h : Ideal.span ({u,a} : Set R) = Ideal.span {u,b}) (c : R) :
    Ideal.span ({u,a*c} : Set R) = Ideal.span {u,b*c} := by
  have aux (x y : R) (eq : Ideal.span ({u,x} : Set R) = Ideal.span {u,y}) :
      Ideal.span ({u,x*c} : Set R) ≤ Ideal.span {u,y*c} := by
    have m : x ∈ Ideal.span ({u,y} : Set R) := by
      rw [← eq]; exact Ideal.subset_span (by simp)
    obtain ⟨s,t,r⟩ := Ideal.mem_span_pair.mp m
    apply Ideal.span_le.mpr
    rintro w (rfl|e)
    · exact Ideal.subset_span (by simp)
    obtain rfl := Set.mem_singleton_iff.mp e
    exact Ideal.mem_span_pair.mpr ⟨s*c,t,by rw [← r];ring⟩
  exact le_antisymm (aux _ _ h) (aux _ _ h.symm)

theorem timesBoth (h : Ideal.span ({u,a} : Set R) = Ideal.span {u,b})
    (g : Ideal.span ({u,c} : Set R) = Ideal.span {u,d}) :
    Ideal.span ({u,a*c} : Set R) = Ideal.span {u,b*d} := by
  rw [timesSame h,mul_comm b c,timesSame g,mul_comm d b]

def multiplicity (passes : Ray → RingP K → Prop) (B : List (RingP K)) (r : Ray) :=
  (B.filter fun p => decide (passes r p)).length

theorem occurrence (passes : Ray → RingP K → Prop) (U : Cell) (z : Ray → R)
    (p : RingP K) (B : List (RingP K)) :
    mon U (multiplicity passes (p::B)) z =
      mon U (multiplicity passes [p]) z * mon U (multiplicity passes B) z := by
  rw [R31Refine70.mon,R31Refine70.mon,R31Refine70.mon,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  rw [← pow_add]
  by_cases h : passes r p <;> simp [multiplicity,h,Nat.add_comm]

theorem occursAppend (passes : Ray → RingP K → Prop) (U : Cell) (z : Ray → R)
    (P B : List (RingP K)) :
    mon U (multiplicity passes (P++B)) z =
      mon U (multiplicity passes P) z * mon U (multiplicity passes B) z := by
  simp only [R31Refine70.mon,multiplicity,List.filter_append,List.length_append,pow_add,Finset.prod_mul_distrib]

theorem wordIdeal (passes : Ray → RingP K → Prop) (U : Cell) (z : Ray → R)
    {B : List (RingP K)} (s : RingP K → R)
    (ideals : ∀ p ∈ B, Ideal.span ({u,s p} : Set R) =
      Ideal.span {u,mon U (multiplicity passes [p]) z}) :
    Ideal.span ({u,(B.map s).prod} : Set R) =
      Ideal.span {u,mon U (multiplicity passes B) z} := by
  induction B with
  | nil => simp [R31Refine70.mon,multiplicity]
  | cons p B ih =>
    rw [List.map_cons,List.prod_cons,occurrence]
    exact timesBoth (ideals p List.mem_cons_self)
      (ih (fun a ha => ideals a (List.mem_cons_of_mem _ ha)))
end Linear

/-- No prefix ideal is an input here. The linear traces are read with
the base axis scale h = 1/b, and scalar factors are kept as units. -/
structure LinearPatch (q : Request) (l : List (RingP K)) (t : RingP K →+* F)
    (U : Cell) {A : Subring F} (z : Ray → A) where
  h : A
  nh : (h : F) ≠ 0
  tau : A
  fibre : (tau : F) = t (fibreX K q) * (h : F) ^ degreeP (graphP q)
  live : t (ground K q) ≠ 0
  s : RingP K → A
  scale : ∀ p ∈ axes K (dimQ q-1) ++ l, (s p : F) = t p * (h : F)
  pureAxis : ∃ p ∈ axes K (dimQ q-1), s p = 1
  scalar : ∀ p ∈ l, p.totalDegree = 0 → ∃ u : A, IsUnit u ∧ (u : F) = t p
  passes : Ray → RingP K → Prop
  incidence : ∀ r ∈ U, (r = (0,fun _ => 1) ∧ ∀ p, ¬ passes r p) ∨
    ∃ Z ∈ flats (dimQ q-1) l, r = ((flats (dimQ q-1) l).toList.idxOf Z + 1,ordersAt q l Z) ∧
      ∀ p, passes r p ↔ Z ⊆ locus (dimQ q-1) [p]
  first : Ideal.span ({tau} : Set A) = Ideal.span {mon U (fun _ => 1) z}
  trace : ∀ p ∈ axes K (dimQ q-1) ++ l, Ideal.span ({tau,s p} : Set A) =
    Ideal.span {tau,mon U (multiplicity passes [p]) z}
  off : ∀ r ∉ U, z r = 1
  nonzero : ∀ r, (z r : F) ≠ 0
  proper : ∀ b ∈ axes K (dimQ q-1) ++ l, ¬ locus (dimQ q-1) [] ⊆ locus (dimQ q-1) [b]
  cell : U ∈ arrangement q l

variable {l : List (RingP K)} {α : K}

theorem signedOrders (p : LinearPatch q l t U z) (i : ℕ) :
    presents U i (fun _ => 1) (multiplicity p.passes (pencils q l i)) := by
  intro r hr
  rcases p.incidence r hr with ⟨eq,none⟩|⟨Z,_,eq,all⟩
  · have no : (pencils q l i).filter (fun b => decide (p.passes r b)) = [] := by
      simp [none]
    rw [multiplicity,no]
    rw [eq]; rfl
  have iden : (fun b => decide (p.passes r b)) =
      fun b => decide (Z ⊆ locus (dimQ q-1) [b]) := by
    funext b; simp [all b]
  rw [multiplicity,iden,eq];rfl

theorem scaleWord (p : LinearPatch q l t U z) (sl : splitList α q l)
    {B : List (RingP K)} (sub : B ⊆ l) (ne : B.prod ≠ 0) :
    ∃ u : A, IsUnit u ∧
      t B.prod * (p.h : F) ^ B.prod.totalDegree =
        u * (((B.filter fun x => decide (x.totalDegree ≠ 0)).map p.s).prod : A) := by
  induction B with
  | nil => exact ⟨1,isUnit_one,by simp⟩
  | cons a B ih =>
    have ha := sub (List.mem_cons_self (a := a) (l := B))
    rw [List.prod_cons] at ne
    obtain ⟨u,unit,v⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h)) (right_ne_zero_of_mul ne)
    rw [List.prod_cons,totalDegree_mul_of_isDomain (left_ne_zero_of_mul ne)
      (right_ne_zero_of_mul ne),map_mul,pow_add,mul_mul_mul_comm,v,List.filter_cons]
    by_cases eq : a.totalDegree = 0
    · obtain ⟨w,hw,ew⟩ := p.scalar _ ha eq
      refine ⟨w*u,hw.mul unit,?_⟩
      simp only [eq,pow_zero,mul_one,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,
        ite_false,Subring.coe_mul,ew,mul_assoc]
    refine ⟨u,unit,?_⟩
    have one : a.totalDegree = 1 := by have := (sl.2 a ha).1; omega
    rw [ite_eq_left (decide_eq_true eq),List.map_cons,List.prod_cons,Subring.coe_mul,
      p.scale _ (List.mem_append_right _ ha),one,pow_one]
    ring


theorem baseH (p : LinearPatch q l t U z) : p.s 1 = p.h := by
  apply Subtype.ext
  rw [p.scale _ (List.mem_append_left _ List.mem_cons_self),map_one,one_mul]

theorem prefixIdeal (p : LinearPatch q l t U z) (sl : splitList α q l)
    (ne : l.prod ≠ 0) (i : ℕ) (pos : 0 < i) :
    ∃ w : A, (w : F) = t (l.take i).prod * (p.h : F)^degreeP (graphP q) ∧
      Ideal.span ({p.tau,w} : Set A) =
        Ideal.span {mon U (fun _ => 1) z,mon U (multiplicity p.passes (pencils q l i)) z} := by
  let D := degreeP (graphP q)
  let B := l.take i
  have bound : l.prod.totalDegree ≤ D := by
    rw [← sl.1]
    exact (true_degree α _).trans (degreeAppend _ (shiftP q))
  have nz : B.prod * (l.drop i).prod ≠ 0 := by rw [List.prod_take_mul_prod_drop];exact ne
  have small : B.prod.totalDegree ≤ D := by
    rw [← List.prod_take_mul_prod_drop l i,totalDegree_mul_of_isDomain
      (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at bound
    exact le_trans (Nat.le_add_right _ _) bound
  obtain ⟨u,unit,sc⟩ := scaleWord p sl (List.take_subset i l) (left_ne_zero_of_mul nz)
  let w := ((pencils q l i).map p.s).prod
  refine ⟨u*w,?_,?_⟩
  · have eq : w = p.h^(D-B.prod.totalDegree) *
        ((B.filter fun x => decide (x.totalDegree ≠ 0)).map p.s).prod := by
      simp only [w,pencils,ite_eq_right pos.ne',List.map_append,List.map_replicate,
        List.prod_append,List.prod_replicate,baseH p,D,B]
    rw [eq,Subring.coe_mul,Subring.coe_mul,Subring.coe_pow,mul_left_comm,← sc]
    change _ = t B.prod * (p.h : F)^D
    rw [mul_left_comm,← pow_add,Nat.sub_add_cancel small]
  have sub : pencils q l i ⊆ axes K (dimQ q-1) ++ l := by
    intro a ha
    simp only [pencils,ite_eq_right pos.ne',List.mem_append] at ha
    rcases ha with f|g
    · rw [(List.mem_replicate.mp f).2];exact List.mem_append_left _ List.mem_cons_self
    exact List.mem_append_right _ (List.take_subset _ _ (List.mem_filter.mp g).1)
  have eq : Ideal.span ({u*w} : Set A) = Ideal.span {w} := by
    rw [← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr unit,← Ideal.one_eq_top,one_mul]
  rw [Ideal.span_insert,eq,← Ideal.span_insert,wordIdeal p.passes U z p.s
    (B := pencils q l i) (fun a h => p.trace _ (sub h)),Ideal.span_insert,p.first,← Ideal.span_insert]

theorem prefixJob (p : LinearPatch q l t U z) (sl : splitList α q l)
    (hd : 0 < dimQ q) (ne : l.prod ≠ 0) (i : ℕ) (pos : 0 < i) :
    Job U z i (valRow q (block q (l.take i).prod) t) 2 := by
  obtain ⟨w,eq,span⟩ := prefixIdeal p sl ne i pos
  let s : ℕ → A := fun j => if j = 0 then p.tau else w
  let d := (p.h : F)^degreeP (graphP q)
  have nd : d ≠ 0 := pow_ne_zero _ p.nh
  refine ⟨_,_,s,t (ground K q)/d,signedOrders p i,div_ne_zero p.live nd,?_,?_⟩
  · intro j hj
    have en := blockEntries hd (splitShort sl (List.take_subset i l))
    interval_cases j
    · rw [valRow,en.1,map_mul,show s 0 = p.tau from rfl,p.fibre]
      change _ = _ * (_ * d)
      rw [mul_comm _ d,← mul_assoc,div_mul_cancel₀ _ nd]
    rw [valRow,en.2,map_mul,show s 1 = w from rfl,eq]
    change _ = _ * (_ * d)
    rw [mul_comm _ d,← mul_assoc,div_mul_cancel₀ _ nd]
  have sets : {x | ∃ i < 2, s i = x} = ({p.tau,w} : Set A) := by
    ext b
    constructor
    · rintro ⟨j,hj,rfl⟩
      interval_cases j <;> simp [s]
    rintro (rfl|e)
    · exact ⟨0,by decide,rfl⟩
    exact ⟨1,by decide,(Set.mem_singleton_iff.mp e).symm⟩
  rwa [sets]


theorem columnJob (p : LinearPatch q l t U z) (ac : R31Centres67.Actual α q) :
    Job U z 0 (colVal t) (dimQ q+1) := by
  let D := degreeP (graphP q)
  let n := dimQ q - 1
  have dim : n + 1 = dimQ q := Nat.sub_add_cancel (by have := ac.1;omega)
  have deg : D-1+1 = D := Nat.sub_add_cancel ac.2.1
  let h := p.h^(D-1)
  let s := fun j => if j = dimQ q then p.tau else p.s (coordP K j) * h
  have base (j : ℕ) (hj : j < dimQ q) : coordP K j ∈ axes K n := by
    cases j with
    | zero => exact List.mem_cons_self
    | succ j =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)
  have pure : ∃ j < dimQ q, s j = h := by
    obtain ⟨b,hb,hp⟩ := p.pureAxis
    obtain ⟨j,hj,e⟩ : ∃ j < dimQ q, coordP K j = b := by
      rcases List.mem_cons.mp hb with rfl|m
      · exact ⟨0,by omega,rfl⟩
      obtain ⟨j,g,rfl⟩ := List.mem_map.mp m
      have a : j < n := List.mem_range.mp g
      exact ⟨j+1,by omega,rfl⟩
    exact ⟨j,hj,by simp [s,hj.ne,e,hp]⟩
  have nz := pow_ne_zero D p.nh
  refine ⟨_,_,s,((p.h : F)^D)⁻¹,signedOrders p 0,inv_ne_zero nz,?_,?_⟩
  · intro j hj
    apply mul_left_cancel₀ nz
    rw [← mul_assoc,mul_inv_cancel₀ nz,one_mul]
    by_cases eq : j = dimQ q
    · subst j
      rw [show s (dimQ q) = p.tau by simp [s],p.fibre,colVal,mul_comm]
      congr 1
      rw [← dim,coordP,fibreX]
    have lt : j < dimQ q := by omega
    rw [show s j = p.s (coordP K j) * h by simp [s,eq],Subring.coe_mul,
      p.scale _ (List.mem_append_left _ (base j lt)),colVal,mul_comm]
    unfold h
    rw [Subring.coe_pow,mul_assoc,← pow_succ',deg]
  have gen : Ideal.span {x | ∃ j < dimQ q + 1, s j = x} = Ideal.span {p.tau,h} := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨j,_,rfl⟩
      unfold s
      split
      · exact Ideal.subset_span (by simp)
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    apply Ideal.span_le.mpr
    rintro _ (rfl|e)
    · exact Ideal.subset_span ⟨dimQ q,by omega,by simp [s]⟩
    obtain rfl := Set.mem_singleton_iff.mp e
    obtain ⟨j,hj,m⟩ := pure
    exact Ideal.subset_span ⟨j,by omega,m⟩
  have pad : pencils q l 0 = List.replicate (D-1) 1 := by simp [pencils,D]
  have eq : ((pencils q l 0).map p.s).prod = h := by
    rw [pad,List.map_replicate,List.prod_replicate,baseH]
  have test : ∀ b ∈ pencils q l 0, Ideal.span ({p.tau,p.s b} : Set A) =
      Ideal.span {p.tau,mon U (multiplicity p.passes [b]) z} := by
    intro b hb
    rw [pad] at hb
    rw [(List.mem_replicate.mp hb).2]
    exact p.trace _ (List.mem_append_left _ List.mem_cons_self)
  rw [gen,← eq,wordIdeal p.passes U z p.s test,Ideal.span_insert,p.first,← Ideal.span_insert]

section Dressing
variable (p : LinearPatch q l t U z)

theorem wordMember {u : RingP K} {m : ℕ} (a : u ∈ wordsOf (axes K (dimQ q-1)) m) :
    t u * (p.h : F)^m ∈ A := by
  induction m generalizing u with
  | zero =>
    obtain rfl := List.mem_singleton.mp a
    simp
  | succ m ih =>
    obtain ⟨b,hb,r⟩ := List.mem_flatMap.mp a
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp r
    rw [map_mul,pow_succ',mul_mul_mul_comm,← p.scale _ (List.mem_append_left _ hb)]
    exact A.mul_mem (p.s b).property (ih hw)

theorem pureWord {b : RingP K} (hb : b ∈ axes K (dimQ q-1)) (m : ℕ) :
    b^m ∈ wordsOf (axes K (dimQ q-1)) m := by
  induction m with
  | zero => simp [wordsOf]
  | succ m ih => exact List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨_,ih,(pow_succ' b m).symm⟩⟩

theorem groundWord (K : Type) [Field K] (n : ℕ) :
    productX K n ∈ wordsOf (axes K n) n := by
  suffices ∀ m ≤ n, productX K m ∈ wordsOf (axes K n) m from this n le_rfl
  intro m
  induction m with
  | zero => simp [productX,wordsOf]
  | succ m ih =>
    intro hm
    have mem : X m ∈ axes K n := List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨m,List.mem_range.mpr hm,rfl⟩)
    exact List.mem_flatMap.mpr ⟨_,mem,List.mem_map.mpr
      ⟨_,ih (by omega),by rw [productX,productX,List.prod_range_succ,mul_comm]⟩⟩

/-- Exact normalized packet test, over an arbitrary overring. Take λ to
be the inverse of the common denominator of all dressed entries. -/
theorem rawTest (ac : R31Centres67.Actual α q)
    {B : List (RingP K)} (sub : B ⊆ axes K (dimQ q-1) ++ l)
    {W : Subring F} (le : A ≤ W) (scaleVal : F) :
    let n := dimQ q-1
    let D := degreeP (graphP q)
    (∀ a ∈ raw q B, t a * (p.h : F)^(D+n) * scaleVal ∈ W) ↔
      (p.tau : F)*scaleVal ∈ W ∧ ∀ b ∈ B, (p.s b : F)*scaleVal ∈ W := by
  intro n D
  have deg : D-1+1 = D := Nat.sub_add_cancel ac.2.1
  have f (w : RingP K) :
      t (fibreX K q * w) * (p.h : F)^(D+n) * scaleVal =
        (p.tau : F)*scaleVal * (t w * (p.h : F)^n) := by
    rw [p.fibre,map_mul,pow_add]; unfold D; ring
  have g (b : RingP K) (hb : b ∈ B) (u w : RingP K) :
      t (b*u*w) * (p.h : F)^(D+n) * scaleVal =
        (p.s b : F)*scaleVal * (t u * (p.h : F)^(D-1)) * (t w * (p.h : F)^n) := by
    rw [p.scale _ (sub hb),map_mul,map_mul,pow_add,← deg]
    rw [Nat.add_sub_cancel,pow_succ]
    ring
  constructor
  · intro all
    obtain ⟨a,ha,h⟩ := p.pureAxis
    have one (m : ℕ) : t (a^m) * (p.h : F)^m = 1 := by
      rw [map_pow,← mul_pow,← p.scale _ (List.mem_append_left _ ha),h,Subring.coe_one,one_pow]
    constructor
    · have m : fibreX K q * a^n ∈ raw q B := List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,List.mem_map.mpr ⟨_,pureWord ha n,rfl⟩⟩)
      have y := all _ m
      rwa [f,one,mul_one] at y
    intro b hb
    have m : b * a^(D-1) * a^n ∈ raw q B := List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨_,List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨_,hb,List.mem_map.mpr ⟨_,pureWord ha (D-1),rfl⟩⟩),
        List.mem_map.mpr ⟨_,pureWord ha n,rfl⟩⟩)
    have y := all _ m
    rwa [g b hb,one,one,mul_one,mul_one] at y
  rintro ⟨a,b⟩ x hx
  rcases List.mem_cons.mp hx with rfl|m
  · rw [productEq K (show 0 < dimQ q by have := ac.1;omega),mul_comm (ground K q),f]
    exact W.mul_mem a (le (wordMember p (groundWord K n)))
  obtain ⟨u,hu,r⟩ := List.mem_flatMap.mp m
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp r
  rcases List.mem_cons.mp hu with rfl|s
  · change t (fibreX K q * w) * _ * _ ∈ W
    rw [f]
    exact W.mul_mem a (le (wordMember p hw))
  obtain ⟨v,hv,m⟩ := List.mem_flatMap.mp s
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
  rw [g v hv]
  exact W.mul_mem (W.mul_mem (b v hv) (le (wordMember p hr))) (le (wordMember p hw))

theorem packetTest (sl : splitList α q l) (ac : R31Centres67.Actual α q)
    {B : List (RingP K)} (sub : B ⊆ axes K (dimQ q-1) ++ l)
    {W : Subring F} (le : A ≤ W) (b : F) :
    let g := ((p.h : F)^(degreeP (graphP q)+(dimQ q-1)))⁻¹
    (∀ j < (packet q B).length, valRow q (packet q B) t j / b ∈ W) ↔
      (p.tau : F)*(g/b) ∈ W ∧ ∀ a ∈ B, (p.s a : F)*(g/b) ∈ W := by
  intro g
  have test := rawTest p ac sub le (g/b)
  dsimp only at test
  rw [← test,← packetExact sl sub]
  have nz := pow_ne_zero (degreeP (graphP q)+(dimQ q-1)) p.nh
  have cancel (a : RingP K) :
      t a * (p.h : F)^(degreeP (graphP q)+(dimQ q-1)) * (g/b) = t a / b := by
    unfold g
    rw [← mul_div_assoc, mul_assoc, mul_inv_cancel₀ nz,mul_one]
  simp only [cancel,List.forall_mem_map]
  constructor
  · intro h a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
    simpa only [valRow,atRow,List.getElem?_eq_getElem hi,Option.getD_some] using h i hi
  intro h i hi
  simp only [valRow,atRow,List.getElem?_eq_getElem hi,Option.getD_some]
  exact h _ (List.getElem_mem hi)

def testIdeal {A W : Subring F} (le : A ≤ W) (c : F) : Ideal A where
  carrier := {a | (a : F) * c ∈ W}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ((x+y : A) : F) * c ∈ W
    rw [Subring.coe_add,add_mul]
    exact W.add_mem hx hy
  smul_mem' := by
    intro x y hy
    change ((x*y : A) : F) * c ∈ W
    rw [Subring.coe_mul,mul_assoc]
    exact W.mul_mem (le x.property) hy

theorem packetFromSpan (sl : splitList α q l) (ac : R31Centres67.Actual α q)
    {B : List (RingP K)} (sub : B ⊆ axes K (dimQ q-1) ++ l)
    {v : A} (nv : (v : F) ≠ 0)
    (span : Ideal.span (insert p.tau {w : A | ∃ a ∈ B, p.s a = w}) = Ideal.span {v}) :
    Generates t A (packet q B) ((v : F)*((p.h : F)^(degreeP (graphP q)+(dimQ q-1)))⁻¹) := by
  refine ⟨mul_ne_zero nv (inv_ne_zero (pow_ne_zero _ p.nh)),?_⟩
  intro W le b
  let g := ((p.h : F)^(degreeP (graphP q)+(dimQ q-1)))⁻¹
  have test := packetTest p sl ac sub le b
  dsimp only at test
  rw [test,mul_div_assoc]
  change _ ↔ v ∈ testIdeal le (g/b)
  rw [← Ideal.span_singleton_le_iff_mem,← span,Ideal.span_le]
  constructor
  · rintro ⟨h,f⟩ a (rfl|⟨i,m,rfl⟩)
    · exact h
    exact f i m
  intro h
  exact ⟨h (.inl rfl),fun a ha => h (.inr ⟨a,ha,rfl⟩)⟩

theorem injectLabel (q : Request) (l : List (RingP K)) :
    Set.InjOn (labelOf q l) ↑(places q l) := by
  intro X hx Y hy eq
  by_cases a : X = locus (dimQ q-1) []
  · by_cases b : Y = locus (dimQ q-1) []
    · exact a.trans b.symm
    simp [labelOf,a,b] at eq
  by_cases b : Y = locus (dimQ q-1) []
  · simp [labelOf,a,b] at eq
  have m := (Finset.mem_insert.mp hx).resolve_left a
  have e := congrArg Prod.fst eq
  simp only [labelOf,ite_eq_right a,ite_eq_right b,Nat.add_right_cancel_iff] at e
  exact (List.idxOf_inj (Finset.mem_toList.mpr m)).mp e

include p in
theorem labelTest {Y : FlatSet K} (hy : Y ∈ places q l)
    (mem : labelOf q l Y ∈ U) {b : RingP K} (hb : b ∈ axes K (dimQ q-1) ++ l) :
    p.passes (labelOf q l Y) b ↔ Y ⊆ locus (dimQ q-1) [b] := by
  rcases p.incidence _ mem with ⟨eq,no⟩ | ⟨Z,hz,eq,all⟩
  · have top : Y = locus (dimQ q-1) [] := by
      apply injectLabel q l hy (Finset.mem_insert_self _ _)
      rw [eq]; simp [labelOf]
    exact iff_of_false (no b) (by rw [top];exact p.proper b hb)
  have e : Y = Z := by
    apply injectLabel q l hy (Finset.mem_insert_of_mem hz)
    rw [eq,labelOf,ite_eq_right (Finset.mem_filter.mp hz).2.2]
  exact (all b).trans (by rw [e])

/-- Reindex the full product by its actual cell. All omitted rays are units. -/
theorem cellProduct (f : Ray → A) (outside : ∀ r ∉ U, f r = 1)
    (hu : U ∈ arrangement q l) :
    (∏ Y ∈ places q l, f (labelOf q l Y)) = ∏ r ∈ U, f r := by
  rw [← Finset.prod_image (injectLabel q l)]
  exact (Finset.prod_subset (fun _ h => Finset.mem_image.mpr (cellLabel hu h))
    (fun r _ m => outside r m)).symm

include p in
theorem flatProduct {B : List (RingP K)} (sub : B ⊆ axes K (dimQ q-1) ++ l) :
    (∏ Y ∈ (places q l).filter (· ≤ locus (dimQ q-1) B), z (labelOf q l Y)) =
      ∏ r ∈ U, if ∀ b ∈ B, p.passes r b then z r else 1 := by
  rw [Finset.prod_filter]
  let f := fun r => if ∀ b ∈ B, p.passes r b then z r else 1
  have out (r) (m : r ∉ U) : f r = 1 := by simp [f,p.off r m]
  rw [← cellProduct f out p.cell]
  apply Finset.prod_congr rfl
  intro Y hy
  by_cases live : labelOf q l Y ∈ U
  · have all : Y ⊆ locus (dimQ q-1) [] := by
      rcases Finset.mem_insert.mp hy with eq|m
      · exact eq.subset
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp m).1
      exact fun _ h => ⟨h.1,by simp⟩
    have iff' : Y ≤ locus (dimQ q-1) B ↔ ∀ b ∈ B, p.passes (labelOf q l Y) b := by
      constructor
      · intro h b hb
        apply (labelTest p hy live (sub hb)).mpr
        intro y m
        exact ⟨(h m).1,fun c hc => (List.mem_singleton.mp hc).symm ▸ (h m).2 b hb⟩
      intro h y m
      exact ⟨(all m).1,fun b hb =>
        (((labelTest p hy live (sub hb)).mp (h b hb)) m).2 b List.mem_cons_self⟩
    simp only [iff',f]
  simp [out _ live,p.off _ live]

include p in
theorem leastTrace (B : List (RingP K)) (ne : B ≠ []) :
    ∃ a ∈ B, ∀ b ∈ B, ∀ r ∈ U, p.passes r a → p.passes r b := by
  obtain ⟨T,m,eq⟩ := Finset.mem_image.mp p.cell
  obtain ⟨sub,ch⟩ := Finset.mem_filter.mp m
  obtain ⟨a,ha,least⟩ := chainChoice (n := dimQ q-1) ch B ne
  refine ⟨a,ha,?_⟩
  intro b hb r hr passes
  rw [← eq] at hr
  rcases Finset.mem_insert.mp hr with top|tag
  · rcases p.incidence _ (eq ▸ (Finset.mem_insert_self _ _)) with ⟨_,no⟩|⟨Z,_,im,_⟩
    · exact False.elim (no _ (top ▸ passes))
    have e := congrArg Prod.fst im
    simp at e
  obtain ⟨Z,hz,er⟩ := Finset.mem_image.mp tag
  have hf := Finset.mem_powerset.mp sub hz
  have iden : labelOf q l Z = r := by
    rw [labelOf,ite_eq_right (Finset.mem_filter.mp hf).2.2]
    exact er
  rcases p.incidence r (eq ▸ Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨Z,hz,er⟩)) with ⟨_,no⟩|⟨Y,hy,ey,test⟩
  · exact False.elim (no _ passes)
  have e : Z = Y := by
    apply injectLabel q l (Finset.mem_insert_of_mem hf) (Finset.mem_insert_of_mem hy)
    rw [iden,ey,labelOf,ite_eq_right (Finset.mem_filter.mp hy).2.2]
  exact (test _).mpr (least b hb Y (e ▸ hz) ((test _).mp passes))

include p in
theorem flatIdeals (B : List (RingP K)) (sub : B ⊆ axes K (dimQ q-1) ++ l) :
    Ideal.span (insert p.tau {w : A | ∃ a ∈ B, p.s a = w}) =
      Ideal.span {∏ Y ∈ (places q l).filter (· ≤ locus (dimQ q-1) B), z (labelOf q l Y)} := by
  rw [flatProduct p sub]
  by_cases ne : B = []
  · subst B; simpa [R31Refine70.mon] using p.first
  obtain ⟨a,ha,least⟩ := leastTrace p B ne
  let m := fun b => mon U (multiplicity p.passes [b]) z
  have eq : (∏ r ∈ U, if ∀ b ∈ B, p.passes r b then z r else 1) = m a := by
    apply Finset.prod_congr rfl
    intro r hr
    have iff' : (∀ b ∈ B, p.passes r b) ↔ p.passes r a :=
      ⟨fun h => h a ha,fun h b hb => least b hb r hr h⟩
    by_cases b : p.passes r a <;> simp [iff',multiplicity,b]
  rw [eq]
  have tau : p.tau ∈ Ideal.span {m a} := by
    apply Ideal.span_singleton_le_iff_mem _ |>.mp
    rw [p.first,Ideal.span_singleton_le_span_singleton]
    apply Finset.prod_dvd_prod_of_dvd
    intro r _
    by_cases e : p.passes r a <;> simp [multiplicity,e]
  have trace (b) (hb : b ∈ B) : Ideal.span ({p.tau,p.s b} : Set A) =
      Ideal.span {p.tau,m b} := p.trace b (sub hb)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (rfl|⟨b,hb,rfl⟩)
    · exact tau
    have le : Ideal.span ({p.tau,p.s b} : Set A) ≤ Ideal.span {m a} := by
      rw [trace b hb,Ideal.span_insert,sup_le_iff,Ideal.span_singleton_le_iff_mem,
        Ideal.span_singleton_le_span_singleton]
      refine ⟨tau,Finset.prod_dvd_prod_of_dvd _ _ ?_⟩
      intro r hr
      by_cases e : p.passes r a
      · simp [multiplicity,e,least b hb r hr e]
      simp [multiplicity,e]
    exact le (Ideal.subset_span (by simp))
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  have mem : m a ∈ Ideal.span ({p.tau,p.s a} : Set A) := by
    rw [trace _ ha];exact Ideal.subset_span (by simp)
  apply Ideal.span_mono _ mem
  rintro _ (rfl|h)
  · exact .inl rfl
  exact .inr ⟨a,ha,(Set.mem_singleton_iff.mp h).symm⟩

include p in
theorem packetFromLinear (sl : splitList α q l) (ac : R31Centres67.Actual α q) :
    PacketChart q l t U z := by
  refine ⟨p.off,?_⟩
  intro B hb _
  let g := ((p.h : F)^(degreeP (graphP q)+(dimQ q-1)))⁻¹
  refine ⟨g,?_,?_⟩
  · let V := (places q l).filter (· ≤ locus (dimQ q-1) B)
    let w := ∏ Y ∈ V, z (labelOf q l Y)
    have val : (w : F) = ∏ Y ∈ V, (z (labelOf q l Y) : F) := by
      exact map_prod A.subtype _ _
    have nz : (w : F) ≠ 0 := by
      rw [val]; exact Finset.prod_ne_zero_iff.mpr fun _ _ => p.nonzero _
    rw [← val]
    exact packetFromSpan p sl ac (List.mem_sublists.mp hb).subset nz (flatIdeals p _ (List.mem_sublists.mp hb).subset)
  have sp : Ideal.span (insert p.tau {w : A | ∃ a ∈ axes K (dimQ q-1) ++ l, p.s a = w}) =
      Ideal.span {(1:A)} := by
    obtain ⟨a,ha,e⟩ := p.pureAxis
    rw [Ideal.span_singleton_eq_top.mpr isUnit_one,Ideal.eq_top_iff_one]
    exact Ideal.subset_span (.inr ⟨a,List.mem_append_left _ ha,e⟩)
  have v := packetFromSpan p sl ac (B := axes K (dimQ q-1) ++ l) (v := 1) (fun _ h => h) (by simp) sp
  rw [Subring.coe_one,one_mul] at v
  exact v

theorem linearToChain (p : LinearPatch q l t U z) (ac : R31Centres67.Actual α q)
    (sl : splitList α q l) (ne : l.prod ≠ 0) :
    ChainChart q l t U z :=
  ⟨packetFromLinear p sl ac,columnJob p ac,fun i hi _ => prefixJob p sl
    (by have := ac.1;omega) ne i hi⟩
end Dressing


/-- The strict zero section away from all base hyperplanes. This patch permits
the fibre parameter to lie in the maximal ideal. It needs no reciprocal of it. -/
theorem strictSection (q : Request) (l : List (RingP K))
    (u : A) (fibre : (u:F) = t (fibreX K q)) (nz : (u:F) ≠ 0)
    (live : t (ground K q) ≠ 0)
    (s : RingP K → A) (base : ∀ b ∈ axes K (dimQ q-1) ++ l, (s b : F) = t b ∧ IsUnit (s b))
    (proper : ∀ b ∈ axes K (dimQ q-1) ++ l, ¬ locus (dimQ q-1) [] ⊆ locus (dimQ q-1) [b]) :
    let r : Ray := (0,fun _ => 1)
    let z := fun j : Ray => if j = r then u else 1
    Nonempty (LinearPatch q l t {r} z) := by
  intro r z
  have b1 := base 1 (List.mem_append_left _ List.mem_cons_self)
  refine ⟨⟨1,by simp,u,by simp [fibre],live,s,fun b hb => by simp [(base b hb).1],
    ⟨1,List.mem_cons_self,Subtype.ext (by rw [b1.1,map_one,Subring.coe_one])⟩,
    fun b hb _ => ⟨s b,(base b (List.mem_append_right _ hb)).2,(base b (List.mem_append_right _ hb)).1⟩,
    fun _ _ => False,?_,?_,?_,?_,?_,proper,?_⟩⟩
  · intro j hj
    exact .inl ⟨Finset.mem_singleton.mp hj,fun _ h => h⟩
  · simp [R31Refine70.mon,z]
  · intro b hb
    rw [show mon {r} (multiplicity (K := K) (fun _ _ => False) [b]) z = 1 by simp [R31Refine70.mon,multiplicity]]
    rw [Ideal.span_insert,Ideal.span_singleton_eq_top.mpr (base b hb).2,
      Ideal.span_insert,Ideal.span_singleton_eq_top.mpr isUnit_one]
  · intro j hj; exact ite_eq_right (fun e => hj (Finset.mem_singleton.mpr e))
  · intro j; by_cases h : j = r <;> simp [z,h,nz]
  exact Finset.mem_image.mpr ⟨∅,by simp,by simp [r]⟩

/-- The exact overring obtained after adjoining the local chart. -/
theorem patchImage {S : List (List (RingP K))} {B : List (Rows K q)}
    (localLaw : LocalImages α q l S B) (ac : R31Centres67.Actual α q)
    (sl : splitList α q l) (ne : l.prod ≠ 0)
    (ker : RingHom.ker t = ideal α [torusEq q]) [IsLocalRing A]
    (co : ∀ b, t (C b) ∈ A) (p : LinearPatch q l t U z)
    (aw : Anchor (valRow q (grow q (startRows q l) B) t) (grow q (startRows q l) B).length A) :
    let H := grow q (grow q (startRows q l) (S.map (packet q))) (strips q l ++ B)
    let V := tensorRows q H (block q l.prod)
    ∀ v : Pivot, v.1 < H.length → v.2 < dimQ q+1 → ∀ k < 2,
    ∀ J, ImageIdeal α q V (joined 2 v k) J → (1 : RingP K) ∉ J →
      let r := finiteRatios q V (joined 2 v k) t
      Ideal.comap (SmallInc K (sizeQ q V)) J = RingHom.ker r ∧
      ∃ e ∈ A, e ≠ 0 ∧ A ⊔ r.range = A ⊔ Subring.closure {e⁻¹} := by
  intro H V v hv hj k bk J im pr r
  obtain ⟨h,_,all⟩ := localLaw t ker v hv hj k bk J im pr
  obtain ⟨e,he,en,test⟩ := all A co aw U p.cell z (linearToChain p ac sl ne)
  refine ⟨h,e,he,en,le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)⟩
  · exact (test _ le_sup_left).mpr ((show Subring.closure {e⁻¹} ≤ A ⊔ Subring.closure {e⁻¹} from le_sup_right) (Subring.subset_closure (Set.mem_singleton _)))
  apply Subring.closure_le.mpr
  exact Set.singleton_subset_iff.mpr ((test _ le_sup_left).mp le_sup_right)


/-- The initial and universal extension clauses at their original types,
with the finite image comparison at every terminal state. -/
theorem invariant (ac : R31Centres67.Actual α q) (sl : splitList α q l)
    (bad : R31Faces66.Singular (readP α (graphP q))) :
    ∃ L : Ray → Label K q, Seed q l L ∧
      let I := Atlas (arrangement q l) L (initial q l)
      (∃ B, PowerList q B ∧ I (arrangement q l) B) ∧
      (∀ E B, I E B → ∀ i e, highest E i e →
        ∃ G, PowerRow q G ∧ I (subdivide E e) (B ++ [G])) ∧
      ∀ E B, I E B → (∀ i ∈ jobs K l, Comparable E i) →
        ∀ S, Schedule (dimQ q-1) l S → LocalImages α q l S B := by
  obtain ⟨M,seed⟩ := packetLabels q l
  refine ⟨M,seed,⟨initial q l,initialPower q l,beginAtlas _ _ _⟩,commonStep _ _ _,?_⟩
  intro E B a done
  exact terminalImages ac sl bad seed (fun i hi => done i (List.mem_range.mpr (by omega))) a

/-- A residual frame theorem for these histories would complete Geometry.
No premise about smoothness is used to construct or advance the atlas. -/
theorem finish {S : List (List (RingP K))} (ac : R31Centres67.Actual α q)
    (sl : splitList α q l) (bad : R31Faces66.Singular (readP α (graphP q)))
    (sch : Schedule (dimQ q-1) l S) (init : Seed q l L)
    (hk : RingHom.ker t = ideal α [torusEq q])
    (frames : ∀ E B, Atlas (arrangement q l) L (initial q l) E B →
      (∀ i ∈ jobs K l, Comparable E i) → LocalImages α q l S B →
      GenericFrames α q (grow q (grow q (startRows q l) (S.map (packet q)))
        (strips q l ++ B)) l.prod t) :
    R31Refine70.Geometry α q (grow q (startRows q l) (S.map (packet q))) l := by
  refine ⟨Atlas (arrangement q l) L (initial q l),
    ⟨initial q l,initialPower q l,beginAtlas _ _ _⟩,commonStep _ _ _,?_⟩
  intro E B a done
  have law : LocalImages α q l S B := terminalImages ac sl bad init (fun i hi => done i (List.mem_range.mpr (by omega))) a S sch
  exact (framesIff hk _ _).mpr (frames E B a done law)

end R31Bridge71
end
