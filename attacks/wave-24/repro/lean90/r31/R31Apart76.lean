import R31Apart76Freeze
import R31Roots72Apply

/-! One translated coordinate, an arbitrary ordered list of factors, one fan.
The fan is chosen for the actual start, packets, prefixes and last block together.
The argument works over the given coefficient field and in all dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Apart76
open R31Expand56 (Isolates)
open R31Query57 R31Target57 R31Recipes58 R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
open R31Centres67 R31Arrangement68 R31Tail69
open R31Refine70 (valRow InRows colVal finiteRatios GenericFrames)
open R31Image68 (trim torusEmbed)
open R31Model69 (DerivAt)
open R31Histories70 (affineParameters rowProduct)
open R31Resolve71 (Adapted addBranch OpenImage liftTangent)
open R31Newton67 (Lat axis mono down up_down chi chi_nz chi_up chi_add chi_sub chi_axis
  map_mono pull)
open R31Fan67 (Iso)
open R31Roots72 (View col dx monZ logN logLaw)
open R31Bridge71 (Generates tensorGen)
open R31Frames72 (Marked openMarked present)
open R31Frames72.Square (finiteC readSlot)
open R31Frames72.Apply (SquareCase Witness)
open scoped Classical

variable {K A F k : Type} [Field K] [CommRing A] [Field F] [Field k]
  {d n r : ℕ} {q : Request} {α : K} {σ : K →+* ℂ}
  {p l : Fin d} {G : Fin r → Lat d} {B : Fin n → Lat d} {w : Fin n}
  {t : RingP K →+* F} {x : Fin d → F} {b : K} {H J : Rows K q}
  {L D : List (RingP K)} {E T : List (Lat d)}

/-- Membership for all common multipliers also tests the zero denominator.
A span may contain repeated entries and the chosen monomial need not be an entry. -/
def Spans (t : RingP K →+* F) (x : Fin d → F) (L : List (RingP K))
    (E : List (Lat d)) : Prop :=
  ∀ U : Subring F, (∀ a, t (C a) ∈ U) → ∀ v : F,
    (∀ a ∈ L, t a * v ∈ U) ↔ ∀ e ∈ E, chi x e * v ∈ U

theorem spanSingle {z : RingP K} {e : Lat d} (eq : t z = chi x e) :
    Spans t x [z] [e] := by
  intro U _ v
  simp [eq]

theorem spanAppend (h : Spans t x L E) (h' : Spans t x D T) :
    Spans t x (L ++ D) (E ++ T) := by
  intro U c v
  simp only [List.forall_mem_append,h U c v,h' U c v]

theorem spanProduct (nx : ∀ i, x i ≠ 0) (h : Spans t x L E) (g : Spans t x D T) :
    Spans t x (L.flatMap fun a => D.map (a * ·)) (E.flatMap fun a => T.map (a + ·)) := by
  intro U c v
  have mult (a z : F) : a*z*v = z*(a*v) := by ring
  simp only [List.forall_mem_flatMap,List.forall_mem_map,map_mul,chi_add nx]
  constructor
  · intro H e he f hf
    rw [mul_assoc]
    apply (h U c _).mp _ _ he
    intro a ha
    rw [mul_left_comm]
    exact (g U c _).mp (fun z hz => by rw [← mult];exact H a ha z hz) f hf
  intro H a ha z hz
  rw [mul_assoc]
  apply (h U c _).mpr _ _ ha
  intro e he
  rw [mul_left_comm]
  exact (g U c _).mpr (fun f hf => by rw [← mult];exact H e he f hf) z hz

theorem spanWords (nx : ∀ i, x i ≠ 0) (h : Spans t x L E) (he : E ≠ []) (m : ℕ) :
    ∃ T, Spans t x (wordsOf L m) T ∧ T ≠ [] := by
  induction m with
  | zero => exact ⟨[0],spanSingle (by simp [chi]),by simp⟩
  | succ m ih =>
    obtain ⟨T,g,ht⟩ := ih
    refine ⟨_,spanProduct nx h g,?_⟩
    obtain ⟨e,l,rfl⟩ := List.exists_cons_of_ne_nil he
    simp [ht]

def moved (t : RingP K →+* F) (p : Fin d) (b : K) := fun i => t (dx p b i)

theorem scalarTest {U : Subring F} (c : ∀ a, t (C a) ∈ U) {a : K} (ha : a ≠ 0)
    (v : F) : t (C a) * v ∈ U ↔ v ∈ U := by
  refine ⟨fun h => ?_,U.mul_mem (c _)⟩
  have y := U.mul_mem (c a⁻¹) h
  rwa [← mul_assoc,← map_mul,← map_mul,inv_mul_cancel₀ ha,map_one,map_one,one_mul] at y

/-- A single shifted axis can occur arbitrarily often with independent scalars.
The remaining linear factors are coordinate axes away from the shifted and fibre slots. -/
def Line (p l : Fin d) (b : K) (z : RingP K) : Prop :=
  (∃ a : K, a ≠ 0 ∧ z = C a * dx p b p) ∨
  ∃ j : Fin d, j ≠ p ∧ j ≠ l ∧ z = X j.val

def Simple (p : Fin d) (b : K) (z : RingP K) : Prop :=
  z = 1 ∨ ∃ j : Fin d, ∃ a : K, a ≠ 0 ∧ z = C a * dx p b j

theorem simpleSpan (t : RingP K →+* F) (all : ∀ z ∈ L, Simple p b z) :
    ∃ E, Spans t (moved t p b) L E ∧ (L ≠ [] → E ≠ []) := by
  induction L with
  | nil => exact ⟨[],by intro U c v;simp,by simp⟩
  | cons z L ih =>
    obtain ⟨T,g,_⟩ := ih (fun y h => all y (List.mem_cons_of_mem _ h))
    rcases all z List.mem_cons_self with rfl|⟨j,a,ha,rfl⟩
    · exact ⟨_,spanAppend (E := [0]) (spanSingle (by simp [chi])) g,by simp⟩
    have h : Spans t (moved t p b) [C a * dx p b j] [axis j] := by
      intro U c v
      simp only [List.forall_mem_singleton,map_mul,chi_axis,mul_assoc,scalarTest c ha]
      rfl
    exact ⟨_,spanAppend h g,by simp⟩

/-- Inside a packet which contains the shifted form, testing X_p is
equivalent to also testing the constant. This step needs the shift to be nonzero. -/
theorem convertList (t : RingP K →+* F) (hb : b ≠ 0)
    (all : ∀ z ∈ L, z = X p.val ∨ Simple p b z)
    (rich : 1 ∈ L ∨ ∃ a : K, a ≠ 0 ∧ C a * dx p b p ∈ L) :
    ∃ E, Spans t (moved t p b) L E ∧ E ≠ [] := by
  let y := dx p b p
  let g := fun z : RingP K => if z = X p.val then [1,y] else [z]
  have simple : ∀ z ∈ L.flatMap g, Simple p b z := by
    intro z hz
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp hz
    unfold g at h
    split at h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact .inl rfl
      exact .inr ⟨p,1,one_ne_zero,by rw [map_one,one_mul]⟩
    rename_i ne
    exact (List.mem_singleton.mp h).symm ▸ (all u hu).resolve_left ne
  obtain ⟨E,we,ne⟩ := simpleSpan t simple
  have neL : L ≠ [] := by rintro rfl; simp at rich
  have full : L.flatMap g ≠ [] := by
    obtain ⟨u,V,eq⟩ := List.exists_cons_of_ne_nil neL
    rw [eq,List.flatMap_cons]
    by_cases e : u = X p.val <;> simp [g,e]
  refine ⟨E,?_,ne full⟩
  intro U c v
  rw [← we U c v]
  have sub : t y * v = t (X p.val)*v - t (C b)*v := by simp [y,dx,sub_mul]
  constructor
  · intro h z hz
    obtain ⟨u,hu,hz⟩ := List.mem_flatMap.mp hz
    unfold g at hz
    split at hz
    · rename_i eq
      have mx := h u hu
      rw [eq] at mx
      have mv : v ∈ U := by
        rcases rich with o|⟨a,ha,m⟩
        · simpa only [map_one,one_mul] using h _ o
        have yr := h _ m
        rw [map_mul,mul_assoc,scalarTest c ha] at yr
        change t y*v ∈ U at yr
        rw [sub] at yr
        apply (scalarTest c hb _).mp
        simpa only [sub_sub_cancel] using U.sub_mem mx yr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · rwa [map_one,one_mul]
      rw [sub]
      exact U.sub_mem mx (U.mul_mem (c _) mv)
    rw [List.mem_singleton.mp hz]
    exact h u hu
  intro h z hz
  have use := fun a ha => h a (List.mem_flatMap.mpr ⟨z,hz,ha⟩)
  by_cases e : z = X p.val
  · have v1 := use 1 (by simp [g,e])
    have vy := use y (by simp [g,e])
    rw [map_one,one_mul] at v1
    rw [sub] at vy
    rw [e]
    simpa only [sub_add_cancel] using U.add_mem vy (U.mul_mem (c b) v1)
  exact use z (by simp [g,e])

theorem baseList (t : RingP K →+* F) (hd : dimQ q = d)
    (hb : b ≠ 0) (lines : ∀ z ∈ L, Line p l b z)
    (sub : D ⊆ axes K (dimQ q-1) ++ L)
    (rich : 1 ∈ D ∨ ∃ a : K, a ≠ 0 ∧ C a * dx p b p ∈ D) :
    ∃ E, Spans t (moved t p b) D E ∧ E ≠ [] := by
  apply convertList t hb _ rich
  intro z hz
  have aux (i : Fin d) (e : z = X i.val) : z = X p.val ∨ Simple p b z := by
    by_cases h : i = p
    · left; rwa [← h]
    exact .inr (.inr ⟨i,1,one_ne_zero,by rw [e,dx,ite_eq_right h,map_one,one_mul]⟩)
  rcases List.mem_append.mp (sub hz) with h|h
  · rcases List.mem_cons.mp h with e|m
    · exact .inr (.inl e)
    obtain ⟨i,hi,e⟩ := List.mem_map.mp m
    have := List.mem_range.mp hi
    exact aux ⟨i,by omega⟩ e.symm
  rcases lines z h with ⟨a,ha,e⟩|⟨i,_,_,e⟩
  · exact .inr (.inr ⟨p,a,ha,e⟩)
  exact aux i e

theorem markedShift (hd : dimQ q = d) (hl : l.val = dimQ q-1)
    (lines : ∀ z ∈ L, Line p l b z) (m : marked (dimQ q-1) L D) :
    ∃ a : K, a ≠ 0 ∧ C a * dx p b p ∈ D := by
  obtain ⟨_,sub,_,z,hz,off,_⟩ := m
  have no : z ∉ axes K (dimQ q-1) := fun h => off z h rfl
  have mem := (List.mem_append.mp ((List.mem_sublists.mp sub).subset hz)).resolve_left no
  rcases lines z mem with ⟨a,ha,e⟩|⟨i,_,ne,e⟩
  · exact ⟨a,ha,e ▸ hz⟩
  have bd : i.val < dimQ q-1 := by
    have : i.val ≠ l.val := fun e => ne (Fin.ext e)
    omega
  exact (no (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr bd,e.symm⟩))).elim

/-- The duplicate product is already among the dressed fibre words. -/
theorem rawSpan (hd : dimQ q = d) (hl : l.val = dimQ q-1) (ne : l ≠ p)
    (nx : ∀ i, moved t p b i ≠ 0) (hb : b ≠ 0)
    (lines : ∀ z ∈ L, Line p l b z) (sub : D ⊆ axes K (dimQ q-1) ++ L)
    (rich : 1 ∈ D ∨ ∃ a : K, a ≠ 0 ∧ C a * dx p b p ∈ D) :
    ∃ E, Spans t (moved t p b) (raw q D) E ∧ E ≠ [] := by
  let a := axes K (dimQ q-1)
  have ht : t (X (dimQ q-1)) = chi (moved t p b) (axis l) := by
    rw [chi_axis,moved,dx,ite_eq_right ne,hl]
  obtain ⟨E,e,_⟩ := baseList t hd hb lines sub rich
  obtain ⟨U,u,un⟩ := baseList t hd hb lines (D := a) (fun _ h => List.mem_append_left _ h)
    (.inl List.mem_cons_self)
  obtain ⟨T,g,_⟩ := spanWords nx u un (degreeP (graphP q)-1)
  obtain ⟨V,v,vn⟩ := spanWords nx u un (dimQ q-1)
  have h := spanProduct nx (spanAppend (spanSingle ht) (spanProduct nx e g)) v
  refine ⟨_,fun W c y => Iff.trans ?_ (h W c y),by simp [vn]⟩
  rw [raw,List.forall_mem_cons]
  refine ⟨fun m => m.2,fun m => ⟨?_,m⟩⟩
  have pos : 0 < dimQ q := by omega
  rw [productEq _ pos,mul_comm (ground K q)]
  exact m _ (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,
    List.mem_map.mpr ⟨_,R31Bridge71.groundWord K (dimQ q-1),rfl⟩⟩)

theorem lineWord (t : RingP K →+* F) (lines : ∀ z ∈ L, Line p l b z)
    (nx : ∀ i, moved t p b i ≠ 0) (same : l ≠ p) :
    ∃ (a : K) (e : Lat d), a ≠ 0 ∧ e l = 0 ∧ t L.prod = t (C a) * chi (moved t p b) e := by
  induction L with
  | nil => exact ⟨1,0,one_ne_zero,rfl,by simp [chi]⟩
  | cons z L ih =>
    obtain ⟨a,e,ha,he,eq⟩ := ih (fun y hy => lines y (List.mem_cons_of_mem _ hy))
    rcases lines _ List.mem_cons_self with ⟨c,hc,rfl⟩|⟨j,hj,hjl,rfl⟩
    · refine ⟨c*a,axis p+e,mul_ne_zero hc ha,by simp [axis,same,he],?_⟩
      rw [List.prod_cons,map_mul,map_mul,eq,chi_add nx,chi_axis,map_mul,map_mul,mul_mul_mul_comm]
      rfl
    refine ⟨a,axis j+e,ha,by simp [axis,hjl.symm,he],?_⟩
    rw [List.prod_cons,map_mul,eq,chi_add nx,chi_axis,mul_left_comm]
    simp [moved,dx,hj]

def Signs (N : Iso d) (Q : Finset (Lat d)) : Prop :=
  ∀ z ∈ Q, 0 ≤ N z ∨ 0 ≤ N (-z)

def Inside (N : Iso d) (x : Fin d → F) (U : Subring F) : Prop :=
  ∀ z, 0 ≤ N z → chi x z ∈ U

def Controlled (t : RingP K →+* F) (x : Fin d → F) (H : Rows K q) : Prop :=
  ∃ Q : Finset (Lat d), ∀ N : Iso d, Signs N Q → ∀ U : Subring F,
    (∀ a, t (C a) ∈ U) → Inside N x U → ∃ g, Generates t U H g

theorem minimum {N : Iso d} (ne : E ≠ []) (s : Signs N (R31Fan67.diffs E.toFinset)) :
    ∃ e ∈ E, ∀ f ∈ E, 0 ≤ N (f-e) := by
  have pair (e) (he : e ∈ E) (f) (hf : f ∈ E) : 0 ≤ N (e-f) ∨ 0 ≤ N (f-e) := by
    have a := s (e-f) (Finset.mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr he,
      Finset.mem_image.mpr ⟨f,List.mem_toFinset.mpr hf,rfl⟩⟩)
    rwa [neg_sub] at a
  clear s
  induction E with
  | nil => exact (ne rfl).elim
  | cons a L ih =>
    by_cases h : L = []
    · subst L;exact ⟨a,by simp,by simp⟩
    obtain ⟨e,he,m⟩ := ih h (fun i hi j hj =>
      pair i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
    rcases pair a List.mem_cons_self e (List.mem_cons_of_mem _ he) with q|q
    · exact ⟨e,List.mem_cons_of_mem _ he,fun f hf =>
        (List.mem_cons.mp hf).elim (fun eq => eq.symm ▸ q) (m f)⟩
    refine ⟨a,List.mem_cons_self,?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · simp
    simpa only [← map_add,sub_add_sub_cancel] using add_nonneg (m _ hf) q

theorem control (nx : ∀ i, x i ≠ 0) (ne : E ≠ []) {a : F} (na : a ≠ 0)
    (test : ∀ U : Subring F, (∀ c, t (C c) ∈ U) → ∀ y : F,
      (∀ j < H.length, valRow q H t j / y ∈ U) ↔ ∀ e ∈ E, chi x e * (a/y) ∈ U) :
    Controlled t x H := by
  refine ⟨R31Fan67.diffs E.toFinset,?_⟩
  intro N s U c inU
  obtain ⟨e,he,low⟩ := minimum ne s
  refine ⟨chi x e * a,mul_ne_zero (chi_nz nx _) na,?_⟩
  intro W le y
  rw [test W (fun u => le (c u)),mul_div_assoc]
  refine ⟨fun h => h _ he,?_⟩
  intro m f hf
  have r := le (inU _ (low f hf))
  rw [chi_sub nx] at r
  exact R31Frames72.Square.timesMem (chi_nz nx _) r m

theorem packetControl (sl : splitList α q L) (sub : D ⊆ axes K (dimQ q-1) ++ L)
    (nx : ∀ i, x i ≠ 0) (h : ∃ E, Spans t x (raw q D) E ∧ E ≠ []) :
    Controlled t x (packet q D) := by
  obtain ⟨E,h,ne⟩ := h
  apply control nx ne (one_ne_zero : (1:F) ≠ 0)
  intro U c y
  rw [← h U c,one_div,← packetExact sl sub]
  constructor
  · intro m z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hu
    simpa only [valRow,atRow,List.getElem?_eq_getElem hi,Option.getD_some,
      div_eq_mul_inv] using m i hi
  intro all j hj
  rw [valRow,atRow,List.getElem?_eq_getElem hj,Option.getD_some,div_eq_mul_inv]
  exact all _ (List.mem_map_of_mem (List.getElem_mem hj))

theorem blockControl (hd : dimQ q = d) (hl : l.val = dimQ q-1)
    (ne : l ≠ p) (nx : ∀ i, moved t p b i ≠ 0) (nz : t (ground K q) ≠ 0)
    (lines : ∀ z ∈ L, Line p l b z) (sl : splitList α q L) (sub : D ⊆ L) :
    Controlled t (moved t p b) (block q D.prod) := by
  obtain ⟨a,e,ha,_,eq⟩ := lineWord t (L := D) (fun z h => lines z (sub h)) nx ne
  apply control nx (by simp : [axis l,e] ≠ []) nz
  intro U c y
  have ht : t (fibreX K q) = chi (moved t p b) (axis l) := by
    rw [chi_axis,moved,dx,ite_eq_right ne,hl,fibreX]
  obtain ⟨a0,a1⟩ := blockEntries (by omega : 0 < dimQ q) (splitShort sl sub)
  have two (f : ℕ → Prop) : (∀ j < 2, f j) ↔ f 0 ∧ f 1 := by
    refine ⟨fun h => ⟨h _ (by decide),h _ (by decide)⟩,?_⟩
    intro h j hj
    interval_cases j
    · exact h.1
    exact h.2
  rw [show (block q D.prod).length = 2 from rfl,two]
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    valRow,a0,a1,map_mul,ht,eq]
  rw [mul_comm (t (ground K q)),mul_div_assoc,mul_comm (t (ground K q)),mul_div_assoc,
    mul_assoc,scalarTest c ha]

theorem tensorControl (h : Controlled t x H) (j : Controlled t x J) :
    Controlled t x (tensorRows q H J) := by
  obtain ⟨P,h⟩ := h
  obtain ⟨Q,j⟩ := j
  refine ⟨P ∪ Q,?_⟩
  intro N s U c inside
  obtain ⟨_,u⟩ := h N (fun z hz => s z (Finset.mem_union_left _ hz)) U c inside
  obtain ⟨_,v⟩ := j N (fun z hz => s z (Finset.mem_union_right _ hz)) U c inside
  exact ⟨_,tensorGen u v⟩

theorem growControl {M : List (Rows K q)} (h : Controlled t x H)
    (all : ∀ J ∈ M, Controlled t x J) : Controlled t x (grow q H M) := by
  induction M generalizing H with
  | nil => exact h
  | cons J M ih =>
    exact ih (tensorControl h (all J List.mem_cons_self))
      (fun z m => all z (List.mem_cons_of_mem _ m))

def prior (q : Request) (L : List (RingP K)) (S : List (List (RingP K))) :=
  grow q (grow q (startRows q L) (S.map (packet q))) (strips q L)

theorem simultaneous (hd : dimQ q = d) (hl : l.val = dimQ q-1)
    (ne : l ≠ p) (nx : ∀ i, moved t p b i ≠ 0) (nz : t (ground K q) ≠ 0)
    (hb : b ≠ 0) (lines : ∀ z ∈ L, Line p l b z) (sl : splitList α q L)
    {S : List (List (RingP K))} (sch : Schedule (dimQ q-1) L S) :
    Controlled t (moved t p b) (prior q L S) ∧
      Controlled t (moved t p b) (block q L.prod) := by
  have first : Controlled t (moved t p b) (startRows q L) :=
    packetControl sl (fun _ h => h) nx
      (rawSpan hd hl ne nx hb lines (fun _ h => h) (.inl List.mem_cons_self))
  refine ⟨growControl (growControl first ?_) ?_,blockControl hd hl ne nx nz lines sl (fun _ h => h)⟩
  · intro W m
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp m
    have mark := sch.1 D hD
    have sub := (List.mem_sublists.mp mark.2.1).subset
    exact packetControl sl sub nx (rawSpan hd hl ne nx hb lines sub (.inr (markedShift hd hl lines mark)))
  intro W m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact blockControl hd hl ne nx nz lines sl (List.take_subset _ _)

/-- Variant of R31Roots72.organize imposing all the signs from the preceding
row ideals, without changing its integral convex certificates. -/
theorem organize (p : Fin d) (Q : Finset (Lat d)) :
    ∃ (n : ℕ) (B : Fin n → Lat d), (∀ j, 0 ≤ B j) ∧ (∃ j, B j p = 0) ∧
      ∀ w, ∃ V : View p (fun _ : Fin 1 => 0) B w, Signs V.N Q := by
  classical
  let c := Finset.univ.image (col (d := d))
  obtain ⟨U,H,s⟩ := R31Fan67.refine_many (R31Fan67.box_regular d)
    (insert (axis p) (R31Fan67.diffs c ∪ Q))
  have hc := R31Fan67.common_min c (Finset.univ_nonempty.image _)
    (F := U) (fun x h => s x (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
  let T := U.biUnion R31Fan67.pointSet
  let n := Fintype.card ↥T
  let e := (Fintype.equivFin ↥T).symm
  let z : Fin n → Lat d := fun i => (e i).val
  have get (x) (h : x ∈ T) : ∃ i, z i = x := ⟨e.symm ⟨x,h⟩,by simp [z]⟩
  have has (A) (h : A ∈ U) : A.v ∈ T :=
    Finset.mem_biUnion.mpr ⟨A,h,Finset.mem_insert_self _ _⟩
  obtain ⟨A₀,h₀,_⟩ := H.cover 0
  obtain ⟨a,_⟩ := get _ (has A₀ h₀)
  have mn (i : Fin d) := Finset.exists_min_image Finset.univ (fun j => z j i)
    ⟨a,Finset.mem_univ _⟩
  choose j₀ _ hj using mn
  let D := fun i => z (j₀ i) i
  let B := fun j => z j - D
  refine ⟨n,B,fun j i => sub_nonneg.mpr (hj i j (Finset.mem_univ _)),
    ⟨j₀ p,sub_self _⟩,?_⟩
  intro w
  have pick (A : R31Fan67.Cone d) : ∃ v, A ∈ U → z v = A.v := by
    by_cases ha : A ∈ U
    · obtain ⟨v,hv⟩ := get _ (has A ha)
      exact ⟨v,fun _ => hv⟩
    exact ⟨w,fun h => (ha h).elim⟩
  choose V hv using pick
  have lo (A) (ha : A ∈ U) (j) : 0 ≤ A.N (B j - B (V A)) := by
    rw [show B j - B (V A) = z j - A.v by unfold B;rw [hv A ha];abel]
    intro i
    change 0 ≤ A.row i (z j - A.v)
    rw [map_sub]
    exact sub_nonneg.mpr (R31Fan67.row_min H ha (e j).property i)
  have hz (j) : R31Fan67.Feas U B V 1 (B j) := by
    rintro ⟨A,i⟩ hp
    have h : 0 ≤ A.row i (B j - B (V A)) := lo A (Finset.mem_product.mp hp).1 j i
    rw [map_sub] at h
    unfold R31Fan67.slack
    rw [one_mul]
    exact h
  obtain ⟨A,ha,m,u,hm,hu,hot,eq⟩ := R31Fan67.weights H hz w
  have edge (i : Fin d) : ∃ j, z j = A.v + A.edge i :=
    get _ (Finset.mem_biUnion.mpr ⟨A,ha,Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun l => A.v + A.edge l) (Finset.mem_univ i))⟩)
  choose a he using edge
  obtain ⟨b,hb,least⟩ := hc A ha
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hb
  refine ⟨⟨A.N,V A,a,lo A ha,?_,0,by simp,
    k,fun j => least _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
    s _ (Finset.mem_insert_self _ _) A ha,m,u,hm,hu,hot,?_⟩,
    fun z hz => s z (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)) A ha⟩
  · intro j
    rw [show B (a j) - B (V A) = A.edge j by unfold B;rw [hv A ha,he];abel,
      R31Fan67.Cone.edge,LinearEquiv.apply_symm_apply]
    ext
    simp [axis,R31Fan67.unitVec,Pi.single_apply]
  funext j
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using eq j

def poly (p : Fin d) (b : K) (z : Lat d) := mono (dx p b) (down z)
def correction (q : Request) (p : Fin d) (b : K) (B : Fin n → Lat d) (u : RingP K) :=
  (List.finRange n).map fun i => shrink q (u * poly p b (B i))

theorem len (u : RingP K) : (correction q p b B u).length = n := by simp [correction]

theorem keepMono (z : Fin d → RingP K) (hz : ∀ i, kept q (z i)) (e : Fin d → ℕ) :
    kept q (mono z e) := by
  unfold kept inc shrink mono at *
  simp only [map_prod,map_pow,hz]

theorem keepDx (hd : dimQ q = d) (p : Fin d) (b : K) (i : Fin d) : kept q (dx p b i) := by
  have h : kept q (X i.val : RingP K) := keepX (by omega)
  by_cases e : i = p
  · rw [dx,ite_eq_left e]
    unfold kept inc shrink at *
    rw [map_sub,map_sub,h,rename_C,rename_C]
  rw [dx,ite_eq_right e]
  exact h

theorem correctionValue (hd : dimQ q = d) (hB : ∀ i, 0 ≤ B i)
    {u : RingP K} (hu : kept q u) (i : Fin n) :
    valRow q (correction q p b B u) t i = t u * chi (moved t p b) (B i) := by
  have eq : (correction q p b B u)[i.val]? = some (shrink q (u * poly p b (B i))) := by
    rw [List.getElem?_eq_getElem (by rw [len];exact i.isLt)]
    simp [correction]
  have ok : kept q (u * poly p b (B i)) := keepMul hu (keepMono _ (keepDx hd p b) _)
  rw [valRow,atRow,eq,Option.getD_some,show inc (shrink q _) = _ from ok,
    map_mul,poly,map_mono,← chi_up,up_down (hB i)]
  rfl

/-- Clear only ordinary torus coordinates. The chosen row has shifted
exponent zero, so no inverse of the translated form is used. -/
theorem clearRow (hd : dimQ q = d) (b : K) (hit : ∃ i, B i p = 0)
    (nz : ∀ i < dimQ q, t (X i) ≠ 0) :
    ∃ u : RingP K, kept q u ∧ t u ≠ 0 ∧ PowerRow q (correction q p b B u) := by
  obtain ⟨j,hj⟩ := hit
  let a := down (B j)
  let m := ∑ i, a i
  let r := fun i : Fin d => (X i.val : RingP K)
  let u := mono r (fun i => m-a i)
  have hu : kept q u := keepMono r (fun i => keepX (by omega)) _
  have eq : u * poly p b (B j) = productX K (dimQ q)^m := by
    have h : productX K (dimQ q) = ∏ i, r i := by
      rw [hd,productX,← List.prod_toFinset _ List.nodup_range,List.toFinset_range,
        ← Fin.prod_univ_eq_prod_range]
    rw [h,← Finset.prod_pow]
    unfold u poly mono
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have same : dx p b i ^ a i = r i ^ a i := by
      by_cases h : i = p
      · simp [a,h,down,hj]
      simp [r,dx,h]
    change r i ^ (m-a i) * dx p b i ^ a i = _
    rw [same,← pow_add,Nat.sub_add_cancel (Finset.single_le_sum
      (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))]
  have mem : shrink q (u * poly p b (B j)) ∈ correction q p b B u :=
    List.mem_map.mpr ⟨j,by simp,rfl⟩
  refine ⟨u,hu,?_,_,mem,m,Eq.trans (keepMul hu (keepMono _ (keepDx hd p b) _)) eq⟩
  rw [show u = _ from rfl,map_mono]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (nz i.val (by omega)))

theorem correctionGen [Algebra K F] (hd : dimQ q = d) (hB : ∀ i, 0 ≤ B i)
    (V : View p G B w) {u : RingP K} (hu : kept q u) (un : t u ≠ 0)
    (nx : ∀ i, moved t p b i ≠ 0) :
    let U := (aeval (R := K) (pull (moved t p b) V.N.symm)).range.toSubring
    ∃ z, Generates t U (correction q p b B u) z := by
  intro U
  refine ⟨_,R31Bridge71.fromAnchor (i := V.vertex.val) ⟨by rw [len];exact V.vertex.isLt,?_⟩ ?_⟩
  · change valRow q (correction q p b B u) t V.vertex ≠ 0
    rw [correctionValue hd hB hu]
    exact mul_ne_zero un (chi_nz nx _)
  intro j hj
  rw [len] at hj
  let i : Fin n := ⟨j,hj⟩
  change valRow q (correction q p b B u) t i / valRow q (correction q p b B u) t V.vertex ∈ U
  rw [correctionValue hd hB hu,correctionValue hd hB hu,mul_div_mul_left _ _ un,← chi_sub nx]
  exact ⟨_,V.evalMonZ nx (V.row i)⟩

theorem coordinates (hd : dimQ q = d) (hB : ∀ i, 0 ≤ B i)
    (V : View p G B w) {u : RingP K} (hu : kept q u) (un : t u ≠ 0)
    (nx : ∀ i, moved t p b i ≠ 0) {A : Subring F}
    (rows : InRows q (correction q p b B u) w t A) :
    ∀ i, pull (moved t p b) V.N.symm i ∈ A := by
  let x := moved t p b
  let z := fun i => chi x (B i)
  have nr (i) : z i ≠ 0 := chi_nz nx _
  have m (i : Fin n) : z i / z w ∈ A := by
    have e := rows i (by rw [len];exact i.isLt)
    rw [correctionValue hd hB hu,correctionValue hd hB hu,mul_div_mul_left _ _ un] at e
    exact e
  let R := fun i => (⟨_,m i⟩ : A)
  have eq : ∏ i, R i ^ V.u i = 1 := by
    apply Subtype.ext
    change A.subtype (∏ i, R i ^ V.u i) = A.subtype 1
    rw [map_prod,map_one]
    have val (i : Fin n) : R31Roots72.rows B x i = z i :=
      R31Roots72.value hB (RingHom.id F) x i
    have h := R31Roots72.cleared hB V x
    simp only [val] at h
    simp only [map_pow,show ∀ i, A.subtype (R i) = z i/z w from fun _ => rfl,
      div_pow,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,V.mass,h,
      div_self (pow_ne_zero _ (nr _))]
  obtain ⟨a,ea⟩ := (R31Roots72.vertexUnit V R eq).exists_right_inv
  have inv : (a:F) = z w / z V.vertex := by
    apply mul_left_cancel₀ (div_ne_zero (nr V.vertex) (nr w))
    rw [div_mul_div_cancel₀ (nr w),div_self (nr _)]
    exact congrArg Subtype.val ea
  intro i
  have h := A.mul_mem (m (V.neighbor i)) a.property
  rw [inv,div_mul_div_cancel₀ (nr w)] at h
  rw [pull,← V.step i,LinearEquiv.symm_apply_apply,chi_sub nx]
  exact h

section Columns
variable [Algebra K F] {v : Pivot}

theorem faithful (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = d)
    (ker : RingHom.ker t = ideal α [torusEq q]) (co : ∀ a, algebraMap K F a = t (C a))
    (p : Fin d) (b : K) :
    Function.Injective (aeval (R := K) (moved t p b)) := by
  obtain ⟨j,inj,ev⟩ := torusEmbed ker
  have c (a) : algebraMap K F a = j (R31Model69.scalar α q a) := by
    rw [R31Model69.scalar,RingHom.comp_apply,ev,inc,rename_C,co]
  have eq : moved t p b = (fun i => j (R31Roots72.Shifted α q p b i)) := by
    funext i
    have e : j (R31Model69.column α q (i.val+1)) = t (X i.val) := by
      rw [R31Model69.column,ev]
      simp [inc,trim,coordP,show i.val ≤ dimQ q by omega]
    by_cases h : i = p
    · rw [moved,dx,ite_eq_left h,map_sub,R31Roots72.Shifted,ite_eq_left h,map_sub,e,← c,co]
    rw [moved,dx,ite_eq_right h,R31Roots72.Shifted,ite_eq_right h,e]
  rw [eq]
  exact R31Roots72.shiftIndependent hc hd j inj c p b

theorem evalCol (V : View p G B w) (co : ∀ a, algebraMap K F a = t (C a))
    (nx : ∀ i, moved t p b i ≠ 0) (j : Fin (d+1)) :
    let x := moved t p b
    aeval (R := K) (pull x V.N.symm) (V.coord b j) =
      colVal t j / chi x (col V.anchor) := by
  intro x
  let f := aeval (R := K) (pull x V.N.symm)
  have ev (i : Fin (d+1)) : f (V.cm K i) = chi x (col i) / chi x (col V.anchor) := by
    rw [R31Roots72.View.cm,show f _ = _ from V.evalMonZ (K := K) nx (V.low i),chi_sub nx]
  have zero : f (V.cm K 0) = 1 / chi x (col V.anchor) := by
    rw [ev,show col (0:Fin (d+1)) = 0 from rfl];simp [chi]
  have next (i : Fin d) : f (V.cm K i.succ) = x i / chi x (col V.anchor) := by
    rw [ev,show col i.succ = axis i from rfl,chi_axis]
  change f (V.coord b j) = _
  cases j using Fin.cases with
  | zero => simpa [R31Roots72.View.coord,colVal,coordP,(Fin.succ_ne_zero p).symm] using zero
  | succ i =>
    by_cases hi : i = p
    · subst i
      rw [R31Roots72.View.coord,ite_eq_left rfl,map_add,map_mul,next,zero]
      simp [x,moved,dx,f,co,div_eq_mul_inv,sub_mul,colVal,coordP]
    rw [R31Roots72.View.coord,ite_eq_right (fun h => hi (Fin.succ_injective _ h)),next]
    simp [x,moved,dx,hi,colVal,coordP]

omit [Algebra K F] in
theorem colInverse {U : Subring F} (c : ∀ a, t (C a) ∈ U) (y : F)
    (h : ∀ i : Fin (d+1), colVal t i / y ∈ U) (j : Fin (d+1)) :
    chi (moved t p b) (col j) / y ∈ U := by
  have a := h 0
  simp only [colVal,Fin.val_zero,coordP,map_one] at a
  cases j using Fin.cases with
  | zero => simpa [col,chi] using a
  | succ i =>
    rw [show col i.succ = axis i from rfl,chi_axis,moved,dx]
    split
    · rw [map_sub,sub_div]
      apply U.sub_mem (h i.succ)
      simpa only [← mul_div_assoc,mul_one] using U.mul_mem (c b) a
    exact h i.succ

theorem includeRing (co : ∀ a, algebraMap K F a = t (C a))
    (inc : ∀ i, x i ∈ (finiteRatios q H v t).range) :
    (aeval (R := K) x).range.toSubring ≤ (finiteRatios q H v t).range := by
  let ρ := finiteRatios q H v t
  rintro _ ⟨p,rfl⟩
  change aeval x p ∈ ρ.range
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C,co];exact ⟨_,finiteC t H v a⟩
  | add p q u w => rw [map_add];exact ρ.range.add_mem u w
  | mul_X p i u => rw [map_mul,aeval_X];exact ρ.range.mul_mem u (inc i)

/-- The same nonzero scalar clears every row and column generator, and its
inverse belongs to the finite image itself, before any further shrinking. -/
theorem pivotOpen (hd : dimQ q = d) (V : View p G B w)
    (nx : ∀ i, moved t p b i ≠ 0) (co : ∀ a, algebraMap K F a = t (C a))
    (ha : v.1 < H.length) (hb : v.2 < dimQ q+1)
    (live : t (entry q H (slot q v)) ≠ 0)
    (inc : ∀ i, pull (moved t p b) V.N.symm i ∈ (finiteRatios q H v t).range)
    {g : F} (gen : Generates t (aeval (R := K) (pull (moved t p b) V.N.symm)).range.toSubring H g) :
    let R := finiteRatios q H v t
    let U := (aeval (R := K) (pull (moved t p b) V.N.symm)).range.toSubring
    let a := chi (moved t p b) (col V.anchor)
    let u := colVal t v.2 / a
    let s := valRow q H t v.1 / g * u
    u ≠ 0 ∧ u ∈ R.range ∧ u⁻¹ ∈ R.range ∧ s ≠ 0 ∧ s ∈ U ∧ s⁻¹ ∈ R.range ∧
      ∀ i, R (X i) * s ∈ U := by
  intro R U a u s
  have h := live
  rw [show v = (v.1,v.2) from rfl,atSlot ha hb,map_mul] at h
  have nr : valRow q H t v.1 ≠ 0 := left_ne_zero_of_mul h
  have nc : colVal t v.2 ≠ 0 := right_ne_zero_of_mul h
  have nu : u ≠ 0 := div_ne_zero nc (chi_nz nx _)
  have sub : U ≤ R.range := includeRing co inc
  have c (a) : t (C a) ∈ R.range := ⟨_,finiteC t H v a⟩
  obtain ⟨rows,cols⟩ := (R31Refine70.rangeAt (A := R.range) ha hb live c).mp le_rfl
  have colm (j) (hj : j < dimQ q+1) : colVal t j / a ∈ U :=
    ⟨_,evalCol V co nx ⟨j,by omega⟩⟩
  have um : u ∈ U := colm _ hb
  have ui : u⁻¹ ∈ R.range := by
    rw [show u = _ from rfl,inv_div]
    exact colInverse c _ (fun j => cols j (by omega)) V.anchor
  refine ⟨nu,sub um,ui,mul_ne_zero (div_ne_zero nr gen.1) nu,
    U.mul_mem (R31Bridge71.entryDiv gen ha) um,?_,?_⟩
  · rw [show s = _ from rfl,mul_inv,inv_div]
    exact R.range.mul_mem ((gen.2 R.range sub _).mp rows) ui
  intro i
  obtain ⟨l,hl,j,hj,eq⟩ := decompose (show i.val < H.length*(dimQ q+1) from i.isLt)
  have bd : slot q (l,j) < sizeQ q H := indexBound hl hj
  have e : X i = trim K (sizeQ q H) (X (slot q (l,j))) := by
    rw [trim,eval₂Hom_X',dite_eq_left bd,show i = ⟨slot q (l,j),bd⟩ from Fin.ext eq]
  unfold R s u
  rw [e,readSlot hl hj ha hb,mul_mul_mul_comm,div_mul_div_cancel₀ nr,div_mul_div_cancel₀ nc]
  exact U.mul_mem (R31Bridge71.entryDiv gen hl) (colm _ hj)

theorem divisor (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = d)
    (V : View p G B w) (co : ∀ a, algebraMap K F a = t (C a))
    (nx : ∀ i, moved t p b i ≠ 0)
    (ha : v.1 < H.length) (hb : v.2 < dimQ q+1)
    (nr : valRow q H t v.1 ≠ 0) (nc : colVal t v.2 ≠ 0) :
    let R := finiteRatios q H v t
    let x := moved t p b
    R (trim K (sizeQ q H) (readP α (divisorP q v))) *
      (colVal t v.2 / chi x (col V.anchor))^(d+1) =
      aeval (R := K) (pull x V.N.symm) (∏ j, V.coord b j) := by
  intro R x
  let f := R.comp (trim K (sizeQ q H))
  have e (j : ℕ) (h : j < dimQ q+1) :
      f (X (slot q (v.1,j))) = colVal t j / colVal t v.2 := by
    unfold f R
    rw [RingHom.comp_apply,readSlot ha h ha hb,div_self nr,one_mul]
  change f _ * _ = _
  rw [rowProduct hc,List.map_congr_left (l := List.range (dimQ q+1))
    (g := fun j => colVal t j / colVal t v.2) (fun j hj => e j (List.mem_range.mp hj)),
    ← List.prod_toFinset _ List.nodup_range,List.toFinset_range,hd,
    ← Fin.prod_univ_eq_prod_range,map_prod]
  rw [show (colVal t v.2 / chi x (col V.anchor))^(d+1) =
    ∏ _ : Fin (d+1), colVal t v.2 / chi x (col V.anchor) by simp [div_pow],← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [div_mul_div_cancel₀ nc]
  exact (evalCol V co nx j).symm
end Columns

def axesOf (K : Type) [Field K] (V : View p G B w) : Set (Small K d) :=
  {f | ∃ i, (∃ j, V.partExp j i ≠ 0) ∧ X i = f}

theorem support (V : View p G B w) (P : Ideal (Small K d)) [hp : P.IsPrime] :
    (∏ j, V.coord b j) ∈ P ↔ ∃ z ∈ insert (V.bin b) (axesOf K V), z ∈ P := by
  have mem (S : Finset (Fin (d+1))) : (∏ j ∈ S, V.coord b j) ∈ P ↔
      ∃ j ∈ S, V.coord b j ∈ P := by
    induction S using Finset.induction_on with
    | empty => simp [P.ne_top_iff_one.mp hp.ne_top]
    | @insert j S hj ih =>
      rw [Finset.prod_insert hj,hp.mul_mem_iff_mem_or_mem,ih];simp
  have cols (j) : V.coord b j ∈ P ↔
      (∃ i, V.partExp j i ≠ 0 ∧ X i ∈ P) ∨ (j = p.succ ∧ V.bin b ∈ P) := by
    rw [V.parts,hp.mul_mem_iff_mem_or_mem,R31Roots72.inMon _ (V.partPos j)]
    by_cases e : j = p.succ <;> simp [e,P.ne_top_iff_one.mp hp.ne_top]
  simp only [mem,Finset.mem_univ,true_and,cols,Set.mem_insert_iff,axesOf,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j,⟨i,hi,h⟩|⟨_,h⟩⟩
    · exact ⟨_,.inr ⟨i,⟨j,hi⟩,rfl⟩,h⟩
    exact ⟨_,.inl rfl,h⟩
  rintro ⟨_,rfl|⟨i,⟨j,hi⟩,rfl⟩,h⟩
  · exact ⟨p.succ,.inr ⟨rfl,h⟩⟩
  exact ⟨j,.inl ⟨i,hi,h⟩⟩

theorem deriv (V : View p G B w) (ρ : Small K d →+* k) (i : Fin d) :
    DerivAt (K := K) ρ (fun z => ρ (logN K V.N i z)) :=
  ⟨fun a => by simp,fun a b => by simp,fun a b => by simp [Derivation.leibniz]⟩

theorem adapted (V : View p G B w) (hb : b ≠ 0) (ρ : Small K d →+* k) :
    Adapted K d ρ (insert (V.bin b) (axesOf K V)) := by
  have base : Adapted K d ρ (axesOf K V) := by
    let I := Finset.univ.filter fun i => (∃ j, V.partExp j i ≠ 0) ∧ ρ (X i) = 0
    refine ⟨X,I,affineParameters (AlgEquiv.refl (R := K) (A₁ := Small K d)) ρ,?_⟩
    intro f
    constructor
    · rintro ⟨⟨i,e,rfl⟩,z⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,z⟩,rfl⟩
    rintro ⟨i,h,rfl⟩
    exact ⟨⟨i,(Finset.mem_filter.mp h).2.1,rfl⟩,(Finset.mem_filter.mp h).2.2⟩
  apply addBranch base _ (deriv V ρ p) _ (fun z => (V.binDerivative b hb ρ z p).2 rfl)
  rintro _ ⟨i,_,rfl⟩ hi
  simp [logN,hi]

/-- The logarithmic fibre weight is ±1 before reduction in any residue.
A reciprocal equation must be differentiated on the very same open. -/
theorem localMarked [Algebra K A] (V : View p G B w) (hb : b ≠ 0)
    (ne : l ≠ p) {f : Small K d →ₐ[K] A} (op : OpenImage f)
    {D Z u : A} (un : IsUnit u) (boundary : D*u = f (∏ j, V.coord b j))
    {a : K} {e : Lat d} (pos : 0 ≤ V.N e) (unit : e l = 1 ∨ e l = -1)
    (opp : Z = f (C a * monZ K (V.N e)) ∨ Z * f (C a * monZ K (V.N e)) = 1) :
    Marked K d D Z := by
  apply openMarked op (insert (V.bin b) (axesOf K V))
  · intro P hp
    have eq : D ∈ P ↔ D*u ∈ P := by
      obtain ⟨v,hv⟩ := un.exists_right_inv
      exact ⟨P.mul_mem_right _,fun h => by simpa only [mul_assoc,hv,mul_one] using P.mul_mem_right v h⟩
    have pr : (P.comap f.toRingHom).IsPrime := inferInstance
    rw [eq,boundary]
    exact support V (P.comap f.toRingHom)
  · exact fun _ _ ρ => adapted V hb ρ
  intro k _ ρ atOne
  let g := ρ.comp f.toRingHom
  obtain ⟨δ,hδ,val⟩ := liftTangent (ρ := ρ) op (deriv V g l)
  refine ⟨δ,hδ,?_,?_⟩
  · rintro z (rfl|⟨i,_,rfl⟩) hz
    · rw [val];exact (V.binDerivative b hb g hz l).1 ne
    rw [val];change g _ = _
    have zero : g (X i) = 0 := hz
    simp [logN,zero]
  let m := C a * monZ K (V.N e)
  have law : δ (f m) = (e l : k) * ρ (f m) := by
    rw [val]
    change g (logN K V.N l (C a * monZ K (V.N e))) = (e l : k) * g (C a * monZ K (V.N e))
    rw [Derivation.leibniz,logLaw _ _ pos]
    simp
    ring
  have nu : (e l : k) ≠ 0 := by rcases unit with h|h <;> simp [h]
  have nz : ρ Z ≠ 0 := fun h => one_ne_zero (by simpa only [h,add_zero] using atOne)
  rcases opp with h|h
  · change Z = f m at h
    rw [h,law,← h]
    exact mul_ne_zero nu nz
  change Z * f m = 1 at h
  intro hz
  have eq := congrArg δ h
  rw [hδ.2.2,law,hz,smul_zero,add_zero,smul_eq_mul,mul_left_comm,← map_mul,h,map_one,mul_one] at eq
  exact nu (eq.trans (by simpa using hδ.1 1))

theorem opposite [Algebra K F] (hd : dimQ q = d) (hl : l.val = dimQ q-1)
    (ne : l ≠ p) (nx : ∀ i, moved t p b i ≠ 0) (nz : t (ground K q) ≠ 0)
    (co : ∀ a, algebraMap K F a = t (C a))
    (sl : splitList α q L) {a : K} {e : Lat d} (ha : a ≠ 0) (el : e l = 0)
    (word : t L.prod = t (C a) * chi (moved t p b) e)
    (V : View p G B w) (sign : 0 ≤ V.N (e-axis l) ∨ 0 ≤ V.N (-(e-axis l)))
    {k : ℕ} (hk : k < 2) :
    let P := block q L.prod
    let z := valRow q P t (1-k) / valRow q P t k
    let f := aeval (R := K) (pull (moved t p b) V.N.symm)
    ∃ (a' : K) (u : Lat d), 0 ≤ V.N u ∧ (u l = 1 ∨ u l = -1) ∧
      (z = f (C a' * monZ K (V.N u)) ∨ z * f (C a' * monZ K (V.N u)) = 1) := by
  intro P z f
  let x := moved t p b
  let r := e-axis l
  let y := t (C a) * chi x r
  have ny : y ≠ 0 := mul_ne_zero ((map_ne_zero (t.comp C)).mpr ha) (chi_nz nx _)
  have rl : r l = -1 := by simp [r,el,axis]
  have tt : t (fibreX K q) = chi x (axis l) := by
    rw [chi_axis]
    simp [x,moved,dx,ne,hl,fibreX]
  obtain ⟨v0,v1⟩ := blockEntries (by omega : 0 < dimQ q) (splitShort sl (fun _ h => h))
  have ratio : valRow q P t 1 / valRow q P t 0 = y := by
    unfold P y r
    rw [valRow,valRow,v0,v1,map_mul,map_mul,mul_div_mul_left _ _ nz,tt,word,chi_sub nx,mul_div_assoc]
  have swap : z = y ∨ z = y⁻¹ := by
    unfold z
    interval_cases k
    · exact Or.inl ratio
    right;rw [← ratio,inv_div]
  rcases sign with h|h
  · refine ⟨a,r,h,.inr rl,?_⟩
    have eq : f (C a * monZ K (V.N r)) = y := by
      rw [map_mul,show f (C a) = _ from aeval_C _ _,co,
        show f (monZ K (V.N r)) = _ from V.evalMonZ (K := K) nx h]
    rw [eq]
    exact swap.imp_right fun e => by rw [e,inv_mul_cancel₀ ny]
  refine ⟨a⁻¹,-r,h,.inl (by simp [rl]),?_⟩
  have eq : f (C a⁻¹ * monZ K (V.N (-r))) = y⁻¹ := by
    rw [map_mul,show f (C a⁻¹) = _ from aeval_C _ _,co,
      show f (monZ K (V.N (-r))) = _ from V.evalMonZ (K := K) nx h]
    have eq : t (C a⁻¹) = (t (C a))⁻¹ := map_inv₀ (t.comp C) a
    have inv : chi x (-r) = (chi x r)⁻¹ := by
      rw [← zero_sub,chi_sub nx,show chi x 0 = 1 by simp [chi],one_div]
    change t (C a⁻¹) * chi x (-r) = (t (C a) * chi x r)⁻¹
    rw [eq,inv,mul_inv]
  rw [eq]
  exact swap.symm.imp_right fun e => by rw [e,mul_inv_cancel₀ ny]

theorem pickView (hd : dimQ q = d) (hB : ∀ i, 0 ≤ B i)
    {Q : Finset (Lat d)} (views : ∀ w, ∃ V : View p G B w, Signs V.N Q)
    {u : RingP K} (hu : kept q u) (un : t u ≠ 0)
    (nx : ∀ i, moved t p b i ≠ 0) {v : Pivot}
    (ha : v.1 < (tensorRows q (tensorRows q H (correction q p b B u)) J).length)
    (hb : v.2 < dimQ q+1)
    (live : t (entry q (tensorRows q (tensorRows q H (correction q p b B u)) J)
      (slot q v)) ≠ 0) :
    let W := tensorRows q (tensorRows q H (correction q p b B u)) J
    ∃ w, ∃ V : View p G B w, Signs V.N Q ∧
      ∀ i, pull (moved t p b) V.N.symm i ∈ (finiteRatios q W v t).range := by
  intro W
  let A := (finiteRatios q W v t).range
  have h := ((R31Refine70.rangeAt (A := A) ha hb live
    (fun a => ⟨_,finiteC t _ v a⟩)).mp le_rfl).1
  rw [show v = (v.1,v.2) from rfl,atSlot ha hb,map_mul] at live
  have vld : R31Refine70.valid q W v.1 t := ⟨ha,left_ne_zero_of_mul live⟩
  obtain ⟨a,k,eq,good,last⟩ := R31Refine70.splitValid vld
  rw [eq,R31Refine70.prodIn good last] at h
  obtain ⟨j,i,ee,start,m⟩ := R31Refine70.splitValid good
  have s := h.1
  rw [ee,R31Refine70.prodIn start m] at s
  have hi := m.1
  rw [len] at hi
  obtain ⟨V,sign⟩ := views ⟨i,hi⟩
  exact ⟨_,V,sign,coordinates hd hB V hu un nx s.2⟩

/-- Proper image ideals for one base row, *all* correction rows in the
constructed block and every column and orientation. -/
def Live (α : K) (q : Request) (H C : Rows K q) (L : List (RingP K)) : Prop :=
  let W := tensorRows q H C
  let V := tensorRows q W (block q L.prod)
  C ≠ [] ∧ ∃ i < H.length, ∀ a < C.length, ∀ j < dimQ q+1, ∀ k < 2,
    let v : Pivot := (i*C.length+a,j)
    v.1 < W.length ∧ ∃ J, ImageIdeal α q V (joined 2 v k) J ∧ (1 : RingP K) ∉ J

theorem validBase (hc : Isolates (fieldQ q) (σ α)) (ker : RingHom.ker t = ideal α [torusEq q])
    (h : PowerRow q H) : ∃ i, R31Refine70.valid q H i t := by
  obtain ⟨z,hz,m,eq⟩ := h
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
  refine ⟨i,hi,?_⟩
  have e := RingHom.mem_ker.mp (ker.symm ▸ gen α List.mem_cons_self :
    readP α (torusEq q) ∈ RingHom.ker t)
  rw [torus_read hc,map_sub,map_mul,map_one,sub_eq_zero] at e
  simp only [atRow,List.getElem?_eq_getElem hi,Option.getD_some,eq,map_pow]
  exact pow_ne_zero m (left_ne_zero_of_mul_eq_one e)

theorem liveBlock (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = d)
    (ker : RingHom.ker t = ideal α [torusEq q]) (sl : splitList α q L)
    (nz : t (ground K q) ≠ 0) (nl : t L.prod ≠ 0) (ph : PowerRow q H)
    (hB : ∀ i, 0 ≤ B i) (ex : ∃ i, B i p = 0) {u : RingP K} (hu : kept q u)
    (un : t u ≠ 0) (nx : ∀ i, moved t p b i ≠ 0) :
    Live α q H (correction q p b B u) L := by
  unfold Live
  intro W V
  obtain ⟨i,vi⟩ := validBase hc ker ph
  have pos : 0 < dimQ q := by have := p.isLt;omega
  refine ⟨?_,i,vi.1,?_⟩
  · obtain ⟨j,_⟩ := ex
    intro e
    have h := len (q := q) (p := p) (b := b) (B := B) u
    rw [e,List.length_nil] at h
    have := j.isLt
    omega
  intro a ha j hj k hk v
  have vc : R31Refine70.valid q (correction q p b B u) a t := by
    refine ⟨ha,?_⟩
    rw [len] at ha
    change valRow q (correction q p b B u) t (⟨a,ha⟩ : Fin n).val ≠ 0
    rw [correctionValue hd hB hu]
    exact mul_ne_zero un (chi_nz nx _)
  have vw : R31Refine70.valid q W v.1 t := R31Refine70.prodValid vi vc
  have good : R31Refine70.valid q (block q L.prod) k t := by
    refine ⟨hk,?_⟩
    obtain ⟨e,f⟩ := blockEntries pos (splitShort sl (fun _ a => a))
    interval_cases k
    · rw [e,map_mul];exact mul_ne_zero nz (tor_nonzero hc ker _ (by omega))
    rw [f,map_mul];exact mul_ne_zero nz nl
  have ok := R31Refine70.joinedValid rfl vw good
  obtain ⟨J,im,_⟩ := (kernelLaw α q V V).2 (joined 2 v k)
  refine ⟨vw.1,J,im,(R31Refine70.properIff ker im).mpr ?_⟩
  change t (entry q V (slot q (v.1*2+k,j))) ≠ 0
  rw [atSlot (show v.1*2+k < V.length from ok.1) hj,map_mul]
  apply mul_ne_zero ok.2
  cases j with
  | zero => exact (map_one t).trans_ne one_ne_zero
  | succ j => exact tor_nonzero hc ker _ (by omega)

/-- A single added power row list for the given schedule. The family of
local coordinate systems may depend on the pivot, the correction cannot. -/
theorem terminal (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = d)
    (hl : l.val = dimQ q-1) (ne : l ≠ p) (hb : b ≠ 0)
    (lines : ∀ z ∈ L, Line p l b z) (sl : splitList α q L)
    {S : List (List (RingP K))} (sch : Schedule (dimQ q-1) L S)
    (ker : RingHom.ker t = ideal α [torusEq q]) :
    ∃ C : Rows K q, PowerRow q C ∧ Live α q (prior q L S) C L ∧
      GenericFrames α q (tensorRows q (prior q L S) C) L.prod t := by
  let : Algebra K F := (t.comp C).toAlgebra
  have co : ∀ a, algebraMap K F a = t (C a) := fun _ => rfl
  have inj := faithful hc hd ker co p b
  have nx := R31Roots72.moved inj
  have nz : t (ground K q) ≠ 0 := by
    rw [ground,productX,map_list_prod,List.map_map]
    apply List.prod_ne_zero
    intro zero
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp zero
    have := List.mem_range.mp hi
    exact tor_nonzero hc ker i (by omega) eq
  obtain ⟨⟨Q,prev⟩,⟨T,last⟩⟩ := simultaneous hd hl ne nx nz hb lines sl sch
  obtain ⟨a,e,na,el,word⟩ := lineWord t lines nx ne
  obtain ⟨n,B,pos,hit,views⟩ := organize p (insert (e-axis l) (Q ∪ T))
  obtain ⟨u,hu,un,pow⟩ := clearRow hd b hit (tor_nonzero hc ker)
  let fix := correction q p b B u
  have ph : PowerRow q (prior q L S) := by
    apply growPower (growPower (powerPacket _ _) ?_)
    · intro Z h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact blockPower _ _
    intro Z h
    obtain ⟨A,_,rfl⟩ := List.mem_map.mp h
    exact powerPacket _ _
  have nl : t L.prod ≠ 0 := by
    rw [word]
    exact mul_ne_zero ((map_ne_zero (t.comp C)).mpr na) (chi_nz nx _)
  refine ⟨fix,pow,liveBlock hc hd ker sl nz nl ph pos hit hu un nx,?_⟩
  unfold GenericFrames
  intro W m v hv hj k hk live
  let w := joined 2 v k
  let R := finiteRatios q W w t
  have ha : w.1 < W.length := by
    unfold W
    rw [tensorLength]
    exact indexBound hv (show k < (block q L.prod).length from hk)
  have hj' : w.2 < dimQ q+1 := hj
  have lv : t (entry q W (slot q w)) ≠ 0 := live
  obtain ⟨i,V,sg,inc⟩ := pickView (H := prior q L S) (J := block q L.prod)
    (v := w) hd pos views hu un nx ha hj' lv
  let y := pull (moved t p b) V.N.symm
  let U := (aeval (R := K) y).range.toSubring
  have yi : Function.Injective (aeval (R := K) y) := R31Roots72.independent inj V pos
  have ct (a) : t (C a) ∈ U := ⟨C a,(aeval_C _ _).trans (co a)⟩
  have inside : Inside V.N (moved t p b) U := fun z h => ⟨_,V.evalMonZ nx h⟩
  obtain ⟨_,g⟩ := prev V.N (fun z hz => sg z (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ hz))) U ct inside
  obtain ⟨_,j⟩ := last V.N (fun z hz => sg z (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ hz))) U ct inside
  obtain ⟨_,h⟩ := correctionGen (K := K) hd pos V hu un nx
  have gen := tensorGen (tensorGen g h) j
  obtain ⟨nu,um,ui,ns,sm,si,mem⟩ := pivotOpen (v := w) (H := W) hd V nx co ha hj' lv inc gen
  let c := colVal t w.2 / chi (moved t p b) (col V.anchor)
  have cc (a) : algebraMap K F a = R (C a) := (co a).trans (finiteC t W w a).symm
  rw [hd]
  apply present R cc y yi inc (fun i => ⟨_,ns,sm,si,mem i⟩)
  intro A _ _ ι ii on f op ev D Z ed ez
  have eq (z) : ι (f z) = aeval y z := DFunLike.congr_fun ev z
  obtain ⟨r,er⟩ := on c um
  obtain ⟨r',er'⟩ := on (c⁻¹) ui
  have unit : IsUnit r := by
    apply isUnit_of_dvd_one
    exact ⟨r',ii (by rw [map_one,map_mul,er,er',mul_inv_cancel₀ nu])⟩
  obtain ⟨a',z,good,wt,opp⟩ := opposite hd hl ne nx nz co sl na el word V
    (sg _ (Finset.mem_insert_self _ _)) hk
  apply localMarked V hb ne op (unit.pow (d+1)) _ good wt (a := a')
  · have ez' : ι Z = valRow q (block q L.prod) t (1-k) / valRow q (block q L.prod) t k :=
      ez.trans (R31Frames72.Square.pencil hv hj hk live)
    rcases opp with h|h
    · left;apply ii;rw [ez',eq];exact h
    right;apply ii;rw [map_mul,ez',eq,map_one];exact h
  rw [show w = (w.1,w.2) from rfl,atSlot ha hj',map_mul] at lv
  apply ii
  rw [map_mul,map_pow,er,eq,ed]
  exact divisor (v := w) (H := W) hc hd V co nx ha hj' (left_ne_zero_of_mul lv) (right_ne_zero_of_mul lv)

theorem ready (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = d)
    (hl : l.val = dimQ q-1) (ne : l ≠ p) (hb : b ≠ 0)
    (lines : ∀ z ∈ L, Line p l b z) (sl : splitList α q L)
    {S : List (List (RingP K))} (sch : Schedule (dimQ q-1) L S) :
    ReadyFrames α q (grow q (startRows q L) (S.map (packet q))) L := by
  obtain ⟨F,fld,t,ker⟩ := torus_field hc
  obtain ⟨fix,pow,_,endF⟩ := terminal hc hd hl ne hb lines sl sch ker
  refine ⟨[fix],fun Z h => (List.mem_singleton.mp h).symm ▸ pow,?_⟩
  rw [grow,List.foldl_append]
  exact (R31Refine70.framesIff ker _ _).mpr endF


open R31Refine70 (familyQ repeatP linP)

def SingleShift (α : K) (q : Request) : Prop :=
  ∃ (p l : Fin (dimQ q)) (b : K) (L : List (RingP K)), l.val = dimQ q-1 ∧ l ≠ p ∧
    b ≠ 0 ∧ splitList α q L ∧ ∀ z ∈ L, Line p l b z

theorem witness (hc : Isolates (fieldQ q) (σ α)) (h : SingleShift α q) : Witness α q := by
  obtain ⟨p,l,b,L,hl,ne,hb,sl,lines⟩ := h
  obtain ⟨S,sch⟩ := schedule (dimQ q-1) L
  exact ⟨L,S,sl,sch,ready hc rfl hl ne hb lines sl sch⟩

/-- Uniform local witnesses on all higher powers, with proper finite images
for the same correction. This is a geometric family, without a path premise. -/
theorem powers {source : Request} (hc : Isolates (fieldQ source) (σ α)) (n : ℕ) (hn : 0 < n) :
    let q := familyQ source n
    let L := repeatP K n
    dimQ q = 4 ∧ R31Centres67.Actual α q ∧ R31Faces66.Singular (readP α (graphP q)) ∧
    ¬ SquareCase α q ∧ SingleShift α q ∧ Witness α q ∧
    ∃ (F : Type) (_ : Field F) (t : RingP K →+* F), RingHom.ker t = ideal α [torusEq q] ∧
      ∀ S, Schedule 3 L S → S ≠ [] ∧
        ∃ C : Rows K q, PowerRow q C ∧ Live α q (prior q L S) C L ∧
          GenericFrames α q (tensorRows q (prior q L S) C) L.prod t ∧
          EndFrames α q (tensorRows q (prior q L S) C) L.prod ∧
          ReadyFrames α q (grow q (startRows q L) (S.map (packet q))) L := by
  intro q L
  have iso : Isolates (fieldQ q) (σ α) := hc
  obtain ⟨ac,sl,_,bad⟩ := R31Refine70.actualFamily hc n
  have lines : ∀ z ∈ L, Line (0 : Fin 4) 3 (1:K) z := by
    intro z hz
    obtain rfl := (List.mem_replicate.mp hz).2
    exact .inl ⟨1,one_ne_zero,by simp [linP,dx]⟩
  have h : SingleShift α q := ⟨(0 : Fin 4),(3 : Fin 4),1,L,rfl,(by decide : (3 : Fin 4) ≠ 0),one_ne_zero,sl,lines⟩
  obtain ⟨F,fld,t,ker⟩ := torus_field iso
  refine ⟨rfl,ac,bad,?_,h,witness iso h,F,fld,t,ker,?_⟩
  · intro s
    exact (by omega : n+2 ≠ 2) ((R31Refine70.syntaxDegree source n).symm.trans s.2.1)
  intro S sch
  obtain ⟨C,pow,live,fr⟩ := terminal iso (d := 4) rfl (l := 3) rfl (by decide : (3 : Fin 4) ≠ 0)
    one_ne_zero lines sl sch ker
  have ends := (R31Refine70.framesIff ker _ _).mpr fr
  refine ⟨?_,C,pow,live,fr,ends,[C],fun Z h => (List.mem_singleton.mp h).symm ▸ pow,?_⟩
  · obtain ⟨z,hz,_⟩ := R31Refine70.active sch
    exact List.ne_nil_of_mem hz
  rw [grow,List.foldl_append]
  exact ends

/-! The opposite slot for general arrangements. A fibre Euler vector field
preserves every passing branch even when the boundary is nonreduced. -/
namespace Euler
open R31Histories70 (Crosses localizePrime PrimeHere)

theorem peel {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {x b : R} (hp : Prime x) (nb : b ≠ 0) (dv : x ∣ b) :
    ∃ (m : ℕ) (v : R), b = x^(m+1)*v ∧ ¬ x ∣ v := by
  let := IsNoetherianRing.wfDvdMonoid (R := R)
  induction b using (wellFounded_dvdNotUnit (α := R)).induction with
  | h b ih =>
    obtain ⟨a,rfl⟩ := dv
    have na := right_ne_zero_of_mul nb
    by_cases hd : x ∣ a
    · obtain ⟨m,v,e,no⟩ := ih a ⟨na,x,hp.not_isUnit,mul_comm _ _⟩ na hd
      exact ⟨m+1,v,by rw [e,← mul_assoc,← pow_succ'],no⟩
    exact ⟨0,a,by simp,hd⟩

/-- Work at the specified residue kernel. Clear the denominator of the
cofactor before differentiating, so the derivation need not be extended. -/
theorem tangency [IsDomain A] [IsNoetherianRing A] [Algebra K A] [CharZero K]
    (ρ : A →+* k) (sur : Function.Surjective ρ) (D : A → A) (mul : ∀ x y, D (x*y) = x * D y + y * D x)
    {b x : A} (nb : b ≠ 0) (log : b ∣ D b) (px : PrimeHere ρ x)
    (nx : x ≠ 0) (zx : ρ x = 0)
    (support : ∀ P : Ideal A, ∀ [P.IsPrime], P ≤ RingHom.ker ρ → x ∈ P → b ∈ P) :
    ρ (D x) = 0 := by
  have prime := (RingHom.ker_isMaximal_of_surjective ρ sur).isPrime
  let U := (RingHom.ker ρ).primeCompl
  let B := Localization U
  let j := algebraMap A B
  have sub : U ≤ nonZeroDivisors A := fun a ha =>
    mem_nonZeroDivisors_of_ne_zero (fun z => ha (RingHom.mem_ker.mpr (by rw [z,map_zero])))
  have dom : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B sub
  have inj : Function.Injective j := IsLocalization.injective B sub
  have unit (u : A) (hu : ρ u ≠ 0) : IsUnit (j u) :=
    IsLocalization.map_units B (⟨u,fun h => hu (RingHom.mem_ker.mp h)⟩ : U)
  have toK (u : U) : IsUnit (ρ u) := isUnit_iff_ne_zero.mpr (fun h => u.property (RingHom.mem_ker.mpr h))
  let r : B →+* k := IsLocalization.lift (S := B) toK
  have res (a) : r (j a) = ρ a := IsLocalization.lift_eq toK _
  have frac (a : B) : ∃ z u, ρ u ≠ 0 ∧ a*j u = j z := by
    obtain ⟨⟨z,u⟩,h⟩ := IsLocalization.surj U a
    exact ⟨z,u,(toK u).ne_zero,h⟩
  have pr := localizePrime j r inj res unit frac px nx zx
  let P := Ideal.span ({j x} : Set B)
  have pp : P.IsPrime := (Ideal.span_singleton_prime pr.ne_zero).mpr pr
  have le : P.comap j ≤ RingHom.ker ρ := by
    intro u hu
    by_contra z
    exact P.ne_top_iff_one.mp pp.ne_top (P.mem_of_dvd
      (unit _ (fun h => z (RingHom.mem_ker.mpr h))).dvd (show j u ∈ P from hu))
  have dv : j x ∣ j b := Ideal.mem_span_singleton.mp
    (show j b ∈ P from support (P.comap j) le (Ideal.subset_span (Set.mem_singleton _)))
  obtain ⟨m,w,eq,nd⟩ := peel pr ((map_ne_zero_iff j inj).mpr nb) dv
  obtain ⟨v,u,nu,ev⟩ := frac w
  have nv : ¬ j x ∣ j v := by rw [← ev];exact fun h => nd ((unit u nu).dvd_mul_right.mp h)
  have h : b*u = x^(m+1)*v := inj (by rw [map_mul,eq,mul_assoc,ev,map_mul,map_pow])
  have dup : b*u ∣ D (b*u)*u := by
    rw [mul,add_mul]
    apply dvd_add
    · rw [mul_right_comm];exact dvd_mul_right _ _
    rw [mul_comm u, mul_assoc]
    obtain ⟨a,ea⟩ := log
    exact ⟨u*a,by rw [ea];ring⟩
  have dx (n : ℕ) : D (x^(n+1)) = (↑(n+1:ℕ):A) * x^n * D x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ x (n+1),mul,ih,pow_succ];push_cast;ring
  rw [h,mul,dx,add_mul] at dup
  have e := (dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right (x^(m+1)) (D v)) u)).mp
    ((dvd_mul_right (x^(m+1)) v).trans dup)
  rw [pow_succ,show v * ((↑(m+1:ℕ):A)*x^m*D x)*u =
      x^m * (v * u * ↑(m+1:ℕ) * D x) by ring] at e
  have a := map_dvd j ((mul_dvd_mul_iff_left (pow_ne_zero m nx)).mp e)
  have nz : ρ (↑(m+1:ℕ):A) ≠ 0 := by
    rw [← map_natCast (algebraMap K A)]
    exact (map_ne_zero (ρ.comp (algebraMap K A))).mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  rw [map_mul,map_mul,map_mul] at a
  by_contra no
  have dd := (unit _ nz).dvd_mul_right.mp
    ((pr.dvd_or_dvd a).resolve_right (fun h => pr.not_isUnit (isUnit_of_dvd_unit h (unit _ no))))
  exact (nv ((unit _ nu).dvd_mul_right.mp dd)).elim

theorem mark [IsDomain A] [IsNoetherianRing A] [Algebra K A] [CharZero K]
    {b z : A} (D : A → A)
    (const : ∀ a : K, D (algebraMap K A a) = 0)
    (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x * D y + y * D x)
    (nb : b ≠ 0) (log : b ∣ D b) (wt : D z = z ∨ D z = -z)
    (cross : Crosses K d (fun P : Ideal A => b ∈ P)) : Marked K d b z := by
  refine ⟨cross.1,?_⟩
  intro k _ ρ sur
  obtain ⟨x,I,par,pass,sp⟩ := cross.2 k ρ sur
  refine ⟨x,I,par,pass,sp,?_⟩
  intro h
  refine ⟨fun a => ρ (D a),⟨fun a => by simp [const], fun a b => by simp [add],
    fun a b => by simp [mul]⟩,?_,?_⟩
  · intro i hi
    have nx : x i ≠ 0 := by
      obtain ⟨δ,law,m⟩ := par.1 i
      intro e
      have g := m i
      rw [e,← map_zero (algebraMap K A),law.1,ite_eq_left rfl] at g
      exact zero_ne_one g
    exact tangency (K := K) ρ sur D mul nb log (pass _ hi).2 nx (pass _ hi).1
      (fun P _ le h => (sp P le).mpr ⟨i,hi,h⟩)
  have nz : ρ z ≠ 0 := fun e => one_ne_zero (by simpa only [e,add_zero] using h)
  rcases wt with e|e <;> simp [e,nz]


def flow (K : Type) [Field K] (q : Request) : Derivation K (RingP K) (RingP K) :=
  (X (dimQ q-1) : RingP K) • pderiv (R := K) (dimQ q-1) -
    (X (dimQ q) : RingP K) • pderiv (R := K) (dimQ q)

theorem fixed {f : RingP K} (h : ∀ i ∈ f.vars, i < dimQ q-1) : flow K q f = 0 := by
  have a : dimQ q-1 ∉ f.vars := fun u => lt_irrefl _ (h _ u)
  have b : dimQ q ∉ f.vars := fun u => by have := h _ u;omega
  simp [flow,pderiv_eq_zero_of_notMem_vars a,pderiv_eq_zero_of_notMem_vars b]

theorem baseX {i : ℕ} (h : i < dimQ q-1) : flow K q (X i) = 0 :=
  fixed (by simpa using h)

theorem baseListFixed {W : List (RingP K)} (h : ∀ z ∈ W, flow K q z = 0) :
    flow K q W.prod = 0 := by
  induction W with
  | nil => simp
  | cons z W ih =>
    rw [List.prod_cons,Derivation.leibniz,h _ List.mem_cons_self,
      ih (fun _ e => h _ (List.mem_cons_of_mem _ e))]
    simp

theorem baseGround : flow K q (ground K q) = 0 := by
  apply baseListFixed (W := (List.range (dimQ q-1)).map X)
  intro z h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact baseX (List.mem_range.mp hi)

theorem fibre (hd : 0 < dimQ q) : flow K q (fibreX K q) = fibreX K q := by
  simp [flow,fibreX,pderiv_X_of_ne (show dimQ q-1 ≠ dimQ q by omega)]

theorem product (hd : 0 < dimQ q) : flow K q (productX K (dimQ q)) = productX K (dimQ q) := by
  rw [productEq K hd,Derivation.leibniz,fibre hd,baseGround];simp

theorem respects (hc : Isolates (fieldQ q) (σ α)) (hd : 0 < dimQ q)
    (ker : RingHom.ker t = ideal α [torusEq q]) {a b : RingP K}
    (h : t a = t b) : t (flow K q a) = t (flow K q b) := by
  have m : a-b ∈ ideal α [torusEq q] := by rw [← ker,RingHom.mem_ker,map_sub,sub_eq_zero];exact h
  have g : ideal α [torusEq q] = Ideal.span {readP α (torusEq q)} := by
    unfold ideal
    congr 1
    ext y
    simp [eq_comm]
  rw [g,Ideal.mem_span_singleton] at m
  obtain ⟨r,e⟩ := m
  have z := RingHom.mem_ker.mp (ker.symm ▸ gen α List.mem_cons_self :
    readP α (torusEq q) ∈ RingHom.ker t)
  have flat : flow K q (readP α (torusEq q)) = 0 := by
    have dx : flow K q (X (dimQ q)) = - X (dimQ q) := by
      simp [flow,pderiv_X_of_ne (show dimQ q ≠ dimQ q-1 by omega)]
    rw [torus_read hc,map_sub,Derivation.leibniz,product hd,dx]
    simp [mul_comm]
  rw [← sub_eq_zero,← map_sub,← map_sub,e,Derivation.leibniz,flat]
  simp [z]

/-- Rational differentiation with an explicit source denominator. -/
def Slope (q : Request) (t : RingP K →+* F) (x y : F) : Prop :=
  ∃ a b, t b ≠ 0 ∧ t a = x*t b ∧ t (flow K q a) = y*t b + x*t (flow K q b)

theorem unique (hc : Isolates (fieldQ q) (σ α)) (hd : 0 < dimQ q)
    (ker : RingHom.ker t = ideal α [torusEq q]) {x y z : F}
    (a : Slope q t x y) (b : Slope q t x z) : y = z := by
  obtain ⟨f,g,ng,ef,df⟩ := a
  obtain ⟨u,v,nv,eu,du⟩ := b
  have eq : t (f*v) = t (u*g) := by rw [map_mul,map_mul,ef,eu];ring
  have h := respects hc hd ker eq
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,ef,df,eu,du] at h
  apply mul_right_cancel₀ (mul_ne_zero ng nv)
  linear_combination h

theorem plus {x y z w : F} (a : Slope q t x y) (b : Slope q t z w) :
    Slope q t (x+z) (y+w) := by
  obtain ⟨f,g,ng,ef,df⟩ := a
  obtain ⟨u,v,nv,eu,du⟩ := b
  refine ⟨f*v+u*g,g*v,by rw [map_mul];exact mul_ne_zero ng nv,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,ef,eu];ring
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,ef,df,eu,du]
  ring

theorem times {x y z w : F} (a : Slope q t x y) (b : Slope q t z w) :
    Slope q t (x*z) (x*w+z*y) := by
  obtain ⟨f,g,ng,ef,df⟩ := a
  obtain ⟨u,v,nv,eu,du⟩ := b
  refine ⟨f*u,g*v,by rw [map_mul];exact mul_ne_zero ng nv,?_,?_⟩
  · rw [map_mul,map_mul,ef,eu];ring
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,ef,df,eu,du]
  ring

def Weight (q : Request) (a : RingP K) := ∃ m : ℤ, flow K q a = m * a
def Graded (q : Request) (H : Rows K q) := ∀ i < H.length, Weight q (atRow q H i)

theorem weightMul {a b : RingP K} (h : Weight q a) (g : Weight q b) : Weight q (a*b) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := g
  refine ⟨m+n,?_⟩
  rw [Derivation.leibniz,hm,hn,Int.cast_add]
  simp only [smul_eq_mul]
  ring

theorem ratio {a b : RingP K} (nb : t b ≠ 0) {m n : ℤ}
    (ha : flow K q a = m * a) (hb : flow K q b = n * b) :
    Slope q t (t a / t b) (((m-n:ℤ):F)*(t a/t b)) := by
  refine ⟨a,b,nb,(div_mul_cancel₀ _ nb).symm,?_⟩
  rw [ha,hb,map_mul,map_mul,map_intCast,map_intCast,Int.cast_sub]
  field_simp
  ring


theorem weightZero {a : RingP K} (h : flow K q a = 0) : Weight q a :=
  ⟨0,by simp [h]⟩

theorem weightOne {a : RingP K} (h : flow K q a = a) : Weight q a :=
  ⟨1,by simpa⟩

theorem axesFixed {a : RingP K} (h : a ∈ axes K (dimQ q-1)) : flow K q a = 0 := by
  rcases List.mem_cons.mp h with rfl|m
  · simp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
  exact baseX (List.mem_range.mp hi)

theorem dress {a : RingP K} {m : ℕ} (h : a ∈ wordsOf (axes K (dimQ q-1)) m) : Weight q a := by
  induction m generalizing a with
  | zero => obtain rfl := List.mem_singleton.mp h;exact weightZero (by simp)
  | succ m ih =>
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact weightMul (weightZero (axesFixed hb)) (ih hw)

theorem gradedIff : Graded q H ↔ ∀ a ∈ H.map inc, Weight q a := by
  constructor
  · intro h a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
    simpa only [atRow,List.getElem?_eq_getElem hi,Option.getD_some] using h i hi
  intro h i hi
  rw [atRow,List.getElem?_eq_getElem hi,Option.getD_some]
  exact h _ (List.mem_map_of_mem (List.getElem_mem hi))

theorem packets (hd : 0 < dimQ q) (sl : splitList α q L)
    (sub : D ⊆ axes K (dimQ q-1) ++ L) : Graded q (packet q D) := by
  rw [gradedIff,packetExact sl sub]
  intro z hz
  rcases List.mem_cons.mp hz with rfl|h
  · exact weightOne (product hd)
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  apply weightMul _ (dress hw)
  rcases List.mem_cons.mp ha with rfl|ha
  · exact weightOne (fibre hd)
  obtain ⟨a,inside,h⟩ := List.mem_flatMap.mp ha
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  apply weightMul _ (dress hw)
  rcases List.mem_append.mp (sub inside) with h|h
  · exact weightZero (axesFixed h)
  exact weightZero (fixed (sl.2 _ h).2)

theorem tensor (a : Graded q H) (b : Graded q J) : Graded q (tensorRows q H J) := by
  intro i hi
  rw [tensorLength] at hi
  obtain ⟨j,hj,k,hk,rfl⟩ := decompose hi
  rw [atTensor hj hk]
  exact weightMul (a j hj) (b k hk)

theorem growGraded {B : List (Rows K q)} (a : Graded q H) (h : ∀ G ∈ B, Graded q G) :
    Graded q (grow q H B) := by
  induction B generalizing H with
  | nil => exact a
  | cons G B ih =>
    exact ih (tensor a (h G List.mem_cons_self))
      (fun Z hz => h Z (List.mem_cons_of_mem _ hz))

theorem slots (hd : 0 < dimQ q) (sl : splitList α q L) (sub : D ⊆ L) :
    flow K q (atRow q (block q D.prod) 0) = atRow q (block q D.prod) 0 ∧
    flow K q (atRow q (block q D.prod) 1) = 0 := by
  obtain ⟨e,f⟩ := blockEntries hd (splitShort sl sub)
  have h : flow K q D.prod = 0 := baseListFixed (fun z hz => fixed (sl.2 _ (sub hz)).2)
  rw [e,f,Derivation.leibniz,Derivation.leibniz,baseGround,h,fibre hd]
  simp

theorem blocks (hd : 0 < dimQ q) (sl : splitList α q L) (sub : D ⊆ L) :
    Graded q (block q D.prod) := by
  intro i hi
  change i < 2 at hi
  interval_cases i
  · exact weightOne (slots hd sl sub).1
  exact weightZero (slots hd sl sub).2

theorem before (hd : 0 < dimQ q) (sl : splitList α q L) {S : List (List (RingP K))}
    (sch : Schedule (dimQ q-1) L S) : Graded q (prior q L S) := by
  apply growGraded (growGraded (packets hd sl (fun _ h => h)) ?_)
  · intro W h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact blocks hd sl (List.take_subset _ _)
  intro W h
  obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp h
  exact packets hd sl (List.mem_sublists.mp (sch.1 Z hZ).2.1).subset


theorem colWeight (hd : 0 < dimQ q) {j : ℕ} (hj : j < dimQ q + 1) :
    Weight q (coordP K j) := by
  cases j with
  | zero => exact weightZero (by simp [coordP])
  | succ i =>
    by_cases e : i = dimQ q-1
    · subst i
      exact weightOne (fibre hd)
    exact weightZero (baseX (by omega))

theorem entryWeight (hd : 0 < dimQ q) (h : Graded q H) {i : ℕ} (hi : i < sizeQ q H) :
    Weight q (entry q H i) := by
  obtain ⟨j,hj,k,hk,rfl⟩ := decompose hi
  rw [show j*(dimQ q+1)+k = slot q (j,k) from rfl,atSlot hj hk]
  exact weightMul (h j hj) (colWeight hd hk)

theorem slopes (hd : 0 < dimQ q) (h : Graded q H) {v : Pivot} (hv : v.1 < H.length)
    (hj : v.2 < dimQ q + 1) (live : t (entry q H (slot q v)) ≠ 0) :
    let R := finiteRatios q H v t
    ∀ x : R.range, ∃ y : R.range, Slope q t (x:F) (y:F) := by
  intro R x
  suffices ∀ a : Small K (sizeQ q H), ∃ y : F, y ∈ R.range ∧ Slope q t (R a) y by
    obtain ⟨z,u,hu⟩ := x
    obtain ⟨y,hy,dy⟩ := this u
    exact ⟨⟨y,hy⟩,by change Slope q t z y;rwa [← hu]⟩
  intro a
  induction a using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,R.range.zero_mem,?_⟩
    unfold R
    rw [finiteC]
    exact ⟨C a,1,by simp,by simp,by simp⟩
  | add a b ha hb =>
    obtain ⟨u,hu,du⟩ := ha
    obtain ⟨w,hw,dw⟩ := hb
    rw [map_add]
    exact ⟨_,R.range.add_mem hu hw,plus du dw⟩
  | mul_X a i ha =>
    obtain ⟨u,hu,du⟩ := ha
    have vi : slot q v < sizeQ q H := indexBound hv hj
    obtain ⟨m,hm⟩ := entryWeight hd h i.isLt
    obtain ⟨n,hn⟩ := entryWeight hd h vi
    have m1 : R a ∈ R.range := ⟨a,rfl⟩
    have m2 : R (X i) ∈ R.range := ⟨_,rfl⟩
    have dx : Slope q t (R (X i)) (((m-n:ℤ):F)*R (X i)) := by
      simp only [R,finiteRatios,R31Repair67.SmallInc,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rename_X,
        R31Refine70.fullRatios,eval₂Hom_X']
      exact ratio live hm hn
    rw [map_mul]
    exact ⟨_,R.range.add_mem (R.range.mul_mem m1
      (R.range.mul_mem (show ((m-n:ℤ):F) ∈ R.range from ⟨↑(m-n:ℤ),map_intCast _ _⟩) m2)) (R.range.mul_mem m2 hu),times du dx⟩

def Eigen (q : Request) (t : RingP K →+* F) (a : F) :=
  a ≠ 0 ∧ ∃ m : ℤ, Slope q t a (m*a)

theorem eigenProd {W : List F} (h : ∀ a ∈ W, Eigen q t a) : Eigen q t W.prod := by
  induction W with
  | nil => exact ⟨one_ne_zero,0,1,1,by simp,by simp,by simp⟩
  | cons a W ih =>
    obtain ⟨na,i,hi⟩ := h _ List.mem_cons_self
    obtain ⟨nw,j,hj⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    rw [List.prod_cons]
    refine ⟨mul_ne_zero na nw,i+j,?_⟩
    rw [Int.cast_add,show ((i:F)+j)*(a*W.prod) = a*(j*W.prod)+W.prod*(i*a) by ring]
    exact times hi hj

theorem divisorWeight (hc : Isolates (fieldQ q) (σ α)) (hd : 0 < dimQ q)
    (ker : RingHom.ker t = ideal α [torusEq q])
    (h : Graded q H) {v : Pivot} (hv : v.1 < H.length) (hj : v.2 < dimQ q + 1)
    (live : t (entry q H (slot q v)) ≠ 0) :
    Eigen q t (finiteRatios q H v t (trim K (sizeQ q H) (readP α (divisorP q v)))) := by
  let R := finiteRatios q H v t
  let r := R.comp (trim K (sizeQ q H))
  change Eigen q t (r _)
  rw [rowProduct hc]
  apply eigenProd
  intro z hz
  obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hz
  have bound := List.mem_range.mp hj'
  have vi : slot q v < sizeQ q H := indexBound hv hj
  have ij : slot q (v.1,j) < sizeQ q H := indexBound hv bound
  obtain ⟨m,hm⟩ := entryWeight hd h ij
  obtain ⟨n,hn⟩ := entryWeight hd h vi
  unfold r R
  rw [RingHom.comp_apply,R31Frames72.Square.rawSlot ij]
  refine ⟨div_ne_zero ?_ live,_,ratio live hm hn⟩
  rw [show v = (v.1,v.2) from rfl,atSlot hv hj,map_mul] at live
  rw [atSlot hv bound,map_mul]
  apply mul_ne_zero (left_ne_zero_of_mul live)
  cases j with
  | zero => exact (map_one t).trans_ne one_ne_zero
  | succ i => exact tor_nonzero hc ker i (by omega)


theorem oppositeWeight (hd : 0 < dimQ q) (sl : splitList α q L)
    {v : Pivot} (hv : v.1 < H.length) (hj : v.2 < dimQ q+1) {i : ℕ} (hi : i < 2)
    (live : t (entry q (tensorRows q H (block q L.prod)) (slot q (joined 2 v i))) ≠ 0) :
    let W := tensorRows q H (block q L.prod)
    let z := finiteRatios q W (joined 2 v i) t (trim K (sizeQ q W) (other q v i))
    Slope q t z z ∨ Slope q t z (-z) := by
  intro W z
  let P := block q L.prod
  have eq : z = t (atRow q P (1-i)) / t (atRow q P i) := R31Frames72.Square.pencil hv hj hi live
  have ev : slot q (joined 2 v i) = crossSlot q P.length v.1 i v.2 := rfl
  rw [ev,crossEntry hv (show i < P.length from hi) hj,map_mul] at live
  have nz : t (atRow q P i) ≠ 0 := right_ne_zero_of_mul live
  obtain ⟨e,f⟩ := slots hd sl (fun _ h => h)
  have e' : flow K q (atRow q P 0) = (↑(1:ℤ) : RingP K) * atRow q P 0 := by simpa using e
  have f' : flow K q (atRow q P 1) = (↑(0:ℤ) : RingP K) * atRow q P 1 := by simpa using f
  rw [eq]
  interval_cases i
  · right;simpa using ratio nz f' e'
  left;simpa using ratio nz e' f'

def Plain (K : Type) [Field K] {m : ℕ} (R : Small K m →+* F) (d : ℕ) (b : Small K m) :=
  letI := (R.rangeRestrict.comp C).toAlgebra
  Crosses K d (fun P : Ideal R.range => R.rangeRestrict b ∈ P)

theorem transfer [CharZero K] (hc : Isolates (fieldQ q) (σ α)) (hd : 0 < dimQ q)
    (ker : RingHom.ker t = ideal α [torusEq q])
    {m : ℕ} {R : Small K m →+* F} {b z : Small K m}
    (co : ∀ a, R (C a) = t (C a))
    (pres : ∀ x : R.range, ∃ y : R.range, Slope q t (x:F) (y:F))
    (eig : Eigen q t (R b)) (wt : Slope q t (R z) (R z) ∨ Slope q t (R z) (-R z))
    (plain : Plain K R d b) :
    FrameAt (RingHom.ker R) d b z := by
  let : Algebra K R.range := (R.rangeRestrict.comp C).toAlgebra
  let e : Small K m →ₐ[K] R.range := { toRingHom := R.rangeRestrict, commutes' := fun _ => rfl }
  have on : Function.Surjective e := by rintro ⟨_,p,rfl⟩;exact ⟨p,rfl⟩
  have ft := Algebra.FiniteType.of_surjective e on
  have no : IsNoetherianRing R.range := Algebra.FiniteType.isNoetherianRing K _
  have ke : RingHom.ker R = RingHom.ker e.toRingHom := by
    ext p
    simp only [RingHom.mem_ker]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [ke]
  apply R31Frames72.frameTransfer e on
  choose Δ h using pres
  obtain ⟨nb,n,en⟩ := eig
  refine mark Δ ?_ ?_ ?_ (fun h => nb (congrArg Subtype.val h)) ?_ ?_ plain
  · intro a
    apply Subtype.ext
    apply unique hc hd ker (h _)
    change Slope q t (R (C a)) 0
    rw [co]
    exact ⟨C a,1,by simp,by simp,by simp⟩
  · exact fun x y => Subtype.ext (unique hc hd ker (h (x+y)) (plus (h x) (h y)))
  · exact fun x y => Subtype.ext (unique hc hd ker (h (x*y)) (times (h x) (h y)))
  · refine ⟨(n : R.range),Subtype.ext ?_⟩
    rw [Subring.coe_mul,Subring.coe_intCast,mul_comm]
    exact unique hc hd ker (h (e b)) en
  rcases wt with a|a
  · exact .inl (Subtype.ext (unique hc hd ker (h (e z)) a))
  exact .inr (Subtype.ext (unique hc hd ker (h (e z)) a))

/-- No condition on the opposite function. Only the original projective
coordinate divisor occurs in the chart test. -/
def Ordinary (α : K) (q : Request) (H : Rows K q) (a : RingP K) (t : RingP K →+* F) :=
  let W := tensorRows q H (block q a)
  ∀ v : Pivot, v.1 < H.length → v.2 < dimQ q+1 → ∀ i < 2,
    let w := joined 2 v i
    t (entry q W (slot q w)) ≠ 0 →
    Plain K (finiteRatios q W w t) (dimQ q) (trim K (sizeQ q W) (readP α (divisorP q w)))

theorem automatic [CharZero K] (hc : Isolates (fieldQ q) (σ α)) (hd : 0 < dimQ q)
    (ker : RingHom.ker t = ideal α [torusEq q]) (sl : splitList α q L)
    (h : Graded q H) (plain : Ordinary α q H L.prod t) :
    GenericFrames α q H L.prod t := by
  unfold GenericFrames
  intro W m v hv hj k hk live
  let w := joined 2 v k
  have hw : w.1 < W.length := by
    unfold W
    rw [tensorLength]
    exact indexBound hv (show k < (block q L.prod).length from hk)
  have hw' : w.2 < dimQ q+1 := hj
  have g : Graded q W := tensor h (blocks hd sl (fun _ a => a))
  exact transfer hc hd ker (fun a => finiteC t W w a) (slopes hd g hw hw' live)
    (divisorWeight hc hd ker g hw hw' live) (oppositeWeight hd sl hv hj hk live)
    (plain v hv hj k hk live)


/- Strengthen R31Bridge71.combine, invertPackets and packetLabels by
carrying the fibre weights of both rows through the finite poset. -/
open R31Bridge71
open R31Refine70 (Ray Cover arrangement Comparable PowerList Step)
variable {ι : Type}

def Law (P : Label K q) := Graded q P.num ∧ Graded q P.den

theorem unitLaw : Law (unitPair K q) := by
  have h : Graded q ([1] : Rows K q) := by
    rw [gradedIff]
    simp only [List.map_singleton,List.forall_mem_singleton]
    exact weightZero (by simp [inc])
  exact ⟨h,h⟩

theorem gradedCombine (T : Finset ι) (p : ι → Label K q) :
    (∀ i ∈ T, Law (p i)) → ∃ G : Label K q, Law G ∧ ∀ {W : Type} [Field W] (τ : RingP K →+* W)
      (R : Subring W) (u : ι → W), (∀ i ∈ T, Shows τ R (p i) (u i)) →
      Shows τ R G (∏ i ∈ T, u i) := by
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨unitPair K q,unitLaw,?_⟩
    intro W _ τ R u _
    rw [Finset.prod_empty]
    exact unitShows _ _ _
  | @insert i T hi ih =>
    intro ok
    obtain ⟨G,hG,g⟩ := ih (fun j hj => ok j (Finset.mem_insert_of_mem hj))
    obtain ⟨hn,hd⟩ := ok i (Finset.mem_insert_self _ _)
    refine ⟨productPair (p i) G,⟨tensor hn hG.1,tensor hd hG.2⟩,?_⟩
    intro W _ τ R u ok
    rw [Finset.prod_insert hi]
    exact productShows (ok i (Finset.mem_insert_self _ _))
      (g τ R u fun _ h => ok _ (Finset.mem_insert_of_mem h))

/-- Recursion on the actual finite poset. For each flat divide by the
product over *all* proper subflats, which already have individual pairs. -/
theorem gradedInvert [PartialOrder ι] (T : Finset ι) (p : ι → Label K q) :
    (∀ i ∈ T, Law (p i)) → ∃ f : ι → Label K q, (∀ i ∈ T, Law (f i)) ∧ ∀ {W : Type} [Field W] (τ : RingP K →+* W)
      (R : Subring W) (u : ι → W),
      (∀ i ∈ T, Shows τ R (p i) (∏ j ∈ T.filter (· ≤ i), u j)) →
      ∀ i ∈ T, Shows τ R (f i) (u i) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ok
    by_cases h : T.Nonempty
    · obtain ⟨i,hi,maxi⟩ := T.exists_maximal h
      let S := T.erase i
      obtain ⟨f,gf,good⟩ := ih S (Finset.erase_ssubset hi) (fun j hj => ok j (Finset.mem_erase.mp hj).2)
      obtain ⟨g,gg,mul⟩ := gradedCombine (S.filter (· ≤ i)) f (fun j hj => gf j (Finset.mem_filter.mp hj).1)
      refine ⟨fun j => if j = i then quotientPair (p i) g else f j,?_,?_⟩
      · intro j hj
        dsimp only
        split
        · exact ⟨tensor (ok i hi).1 gg.2,tensor gg.1 (ok i hi).2⟩
        next ne => exact gf j (Finset.mem_erase.mpr ⟨ne,hj⟩)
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
    exact ⟨p,by simp,fun _ _ _ _ _ h' => False.elim (Finset.notMem_empty _ h')⟩
theorem seed (hd : 0 < dimQ q) (sl : splitList α q L) :
    ∃ M : Ray → Label K q, (∀ r, Law (M r)) ∧ Seed q L M := by
  let T := places q L
  let B := (axes K (dimQ q-1) ++ L).sublists
  have reps : ∀ Z ∈ T, ∃ b ∈ B, locus (dimQ q-1) b = Z := by
    intro Z hz
    rcases Finset.mem_insert.mp hz with rfl|m
    · exact ⟨[],List.mem_sublists.mpr (List.nil_sublist _),rfl⟩
    obtain ⟨b,hb,e⟩ := Finset.mem_image.mp (Finset.mem_filter.mp m).1
    exact ⟨b,List.mem_toFinset.mp hb,e⟩
  choose! rep ok eq using reps
  obtain ⟨f,gf,inv⟩ := gradedInvert T (fun Z => packetPair q L (rep Z))
    (fun Z hz => ⟨packets hd sl (List.mem_sublists.mp (ok Z hz)).subset,packets hd sl (fun _ m => m)⟩)
  let live := fun r => ∃ Z ∈ T, labelOf q L Z = r
  refine ⟨fun r => if h : live r then f h.choose else unitPair K q,?_,?_⟩
  · intro r
    dsimp only
    split
    next h => exact gf h.choose h.choose_spec.1
    exact unitLaw
  intro W _ τ R U hu z c
  have all : ∀ Z ∈ T, Shows τ R (f Z) (z (labelOf q L Z) : W) := by
    apply inv τ R (fun Z => (z (labelOf q L Z) : W))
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



theorem labelRow {P Q : Label K q} (hp : Law P) (hq : Law Q) :
    Graded q (row P Q) := by
  rw [gradedIff,row,List.map_append,List.forall_mem_append]
  exact ⟨gradedIff.mp (tensor hp.1 hq.2),gradedIff.mp (tensor hq.1 hp.2)⟩

theorem histories {U E : Cover} {M N : Ray → Label K q} {B C : List (Rows K q)}
    (a : Built U M B E C N) (g : ∀ r, Law (M r)) (h : ∀ G ∈ B, Graded q G) :
    (∀ r, Law (N r)) ∧ ∀ G ∈ C, Graded q G := by
  induction a with
  | start => exact ⟨g,h⟩
  | @step E C N i e _ _ ih =>
    obtain ⟨gn,hc⟩ := ih
    have p := gn e.1
    have r := gn e.2
    have b := labelRow p r
    constructor
    · intro j
      unfold R31Bridge71.next
      split
      · exact ⟨b,tensor p.2 r.2⟩
      split
      · exact ⟨tensor p.1 r.2,b⟩
      split
      · exact ⟨tensor r.1 p.2,b⟩
      exact gn _
    intro G hG
    rcases List.mem_append.mp hG with a|a
    · exact hc _ a
    exact (List.mem_singleton.mp a).symm ▸ b


/-- One graded label system, covering every edge of each accepted
history. The chosen sequence is independent of the schedule. -/
theorem common (hc : Isolates (fieldQ q) (σ α)) (ac : R31Centres67.Actual α q)
    (sl : splitList α q L) (bad : R31Faces66.Singular (readP α (graphP q))) :
    ∃ (M : Ray → Label K q) (E : Cover) (T : List (Rows K q)),
      let B := initial q L ++ T
      Seed q L M ∧ (∀ r, Law (M r)) ∧ PowerList q B ∧
      Relation.ReflTransGen Step (arrangement q L) E ∧
      (∀ i ≤ L.length, Comparable E i) ∧ Atlas (arrangement q L) M (initial q L) E B ∧
      (∀ G ∈ B, Graded q G) ∧
      ∀ S, Schedule (dimQ q-1) L S → CoveredImages α q L S B := by
  have hd : 0 < dimQ q := by have := ac.1;omega
  obtain ⟨M,g,s⟩ := seed hd sl
  obtain ⟨E,T,path,done,pow,atlas⟩ := orderedAtlas q L M
  obtain ⟨N,built,_⟩ := id atlas
  refine ⟨M,E,T,s,g,pow,path,done,atlas,(histories built g ?_).2,?_⟩
  · intro W h
    obtain ⟨Z,hz,rfl⟩ := List.mem_map.mp h
    exact packets hd sl (List.mem_sublists.mp hz).subset
  intro S sch
  exact sameNeighborhoods (projectedImages hc ac sl (nonconstant ac sl bad).2.2 atlas
    (terminalImages ac sl bad s done atlas S sch))

end Euler

namespace Retained
open R31Bridge71
open R31Refine70 (Ray Cover arrangement Comparable PowerList Step)
open R31Frames72.Descent
open R31Histories70 (Crosses PrimeHere Parameters)
variable {A' : Type} [CommRing A'] [Algebra K A] [Algebra K A']
  {f : A →ₐ[K] A'} {ρ : A' →+* k}

theorem pushPrime (hf : Fractions f) {x : A}
    (pr : PrimeHere (ρ.comp f.toRingHom) x) : PrimeHere ρ (f x) := by
  have side (b : A') (p u : A) (nu : IsUnit (f u)) (e : b*f u = f p)
      (hit : ∃ s, (ρ.comp f.toRingHom) s ≠ 0 ∧ x ∣ s*p) :
      ∃ s, ρ s ≠ 0 ∧ f x ∣ s*b := by
    obtain ⟨s,ns,div⟩ := hit
    refine ⟨f s,ns,nu.dvd_mul_right.mp ?_⟩
    rw [mul_assoc,e,← map_mul]
    exact map_dvd _ div
  rintro b c ⟨w,eq⟩
  obtain ⟨p,u,hu,ep⟩ := hf.2 b
  obtain ⟨r,v,hv,er⟩ := hf.2 c
  obtain ⟨z,s,hs,ez⟩ := hf.2 w
  have dv : x ∣ p * (r*s) := by
    refine ⟨z*(u*v),hf.1 ?_⟩
    simp only [map_mul,← ep,← er,← ez]
    linear_combination f u * f v * f s * eq
  rcases pr p (r*s) dv with h|h
  · exact .inl (side _ _ _ hu ep h)
  exact .inr (side c _ _ (hv.mul hs |> fun h => by rw [map_mul];exact h)
    (show c * f (v*s) = f (r*s) by rw [map_mul,map_mul,← mul_assoc,er]) h)

theorem pushParameters (hf : Fractions f) {x : Fin d → A}
    (hx : Parameters K (ρ.comp f.toRingHom) x) : Parameters K ρ (fun i => f (x i)) := by
  constructor
  · intro i
    obtain ⟨D,hd,val⟩ := hx.1 i
    obtain ⟨δ,hδ,eq⟩ := lift hf hd
    exact ⟨δ,hδ,fun j => (eq (x j)).trans (val j)⟩
  intro δ hδ hz a
  have zero := hx.2 _ (restrict f hδ) hz
  obtain ⟨p,u,hu,h⟩ := hf.2 a
  have e := congrArg δ h
  rw [hδ.2.2,zero,zero,smul_zero,zero_add,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (hu.map ρ).ne_zero

/-- The contraction is a closed point in this application. The map from
the retained ring hits the *same* field, including inverses of denominators. -/
theorem residueOfClear [Algebra.FiniteType K A']
    (hf : ∀ x : A', ∃ a b, ρ (f b) ≠ 0 ∧ x * f b = f a)
    (sur : Function.Surjective ρ) :
    Function.Surjective (ρ.comp f.toRingHom) := by
  let : Algebra K k := (ρ.comp (algebraMap K A')).toAlgebra
  let r : A' →ₐ[K] k := { toRingHom := ρ, commutes' := fun _ => rfl }
  let u := r.comp f
  have ft := Algebra.FiniteType.of_surjective r sur
  have fin := finite_of_algHom_finiteType_of_isJacobsonRing (AlgHom.id K k)
  have int := Algebra.IsIntegral.of_finite K k
  have ii := Algebra.IsIntegral.of_injective u.range.val (fun a b h => Subtype.ext h)
  intro y
  obtain ⟨x,rfl⟩ := sur y
  obtain ⟨a,b,hb,eq⟩ := hf x
  have nz : u.rangeRestrict b ≠ 0 := fun e => hb (congrArg Subtype.val e)
  obtain ⟨v,ev⟩ := ((ii.1 (u.rangeRestrict b)).isUnit nz).exists_right_inv
  obtain ⟨c,hc⟩ := v.property
  change u c = (v:k) at hc
  have one : u b * u c = 1 := by rw [hc];exact congrArg Subtype.val ev
  refine ⟨a*c,?_⟩
  change u (a*c) = ρ x
  rw [map_mul,show u a = ρ x * u b from (congrArg ρ eq).symm.trans (map_mul ρ _ _),
    mul_assoc,one,mul_one]

theorem residue [Algebra.FiniteType K A'] (hf : Fractions f) (sur : Function.Surjective ρ) :
    Function.Surjective (ρ.comp f.toRingHom) := by
  apply residueOfClear _ sur
  intro x
  obtain ⟨a,b,h,e⟩ := hf.2 x
  exact ⟨a,b,(h.map ρ).ne_zero,e⟩

theorem extend [Algebra.FiniteType K A'] (hf : Fractions f)
    {Z : Ideal A → Prop} {Y : Ideal A' → Prop} (cross : Crosses K d Z)
    (eq : ∀ P : Ideal A', ∀ [P.IsPrime], Y P ↔ Z (P.comap f.toRingHom)) :
    Crosses K d Y := by
  constructor
  · let : Algebra A A' := f.toRingHom.toAlgebra
    let T : Submonoid A := (IsUnit.submonoid A').comap f.toMonoidHom
    have : IsLocalization T A' := by
      refine ⟨⟨fun u => u.property,?_,?_⟩⟩
      · intro a
        obtain ⟨p,u,hu,h⟩ := hf.2 a
        exact ⟨(p,⟨u,hu⟩),h⟩
      intro x y h
      exact ⟨1,congrArg (fun z => (1:A)*z) (hf.1 h)⟩
    have : IsScalarTower K A A' := IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
    have : Algebra.FormallySmooth A A' := Algebra.FormallySmooth.of_isLocalization T
    have sm := cross.1
    exact Algebra.FormallySmooth.comp K A A'
  intro k _ r sur
  obtain ⟨x,I,h,hi,sp⟩ := cross.2 k (r.comp f.toRingHom) (residue hf sur)
  refine ⟨_,I,pushParameters hf h,fun i m => ⟨(hi i m).1,pushPrime hf (hi i m).2⟩,?_⟩
  intro P hp le
  exact (eq P).trans (sp (P.comap f.toRingHom) (fun _ h => le h))

/-- Intrinsic failure of at least one ratio of the original projective
columns to be regular at the prime. This tests both orders. -/
def Lost (q : Request) (t : RingP K →+* F) (U : Subring F) (P : Ideal U) :=
  ∃ i < dimQ q+1, ∃ j < dimQ q+1, ¬ ∃ a b : U, a ∉ P ∧
    colVal t i * (a:F) = colVal t j * (b:F)

theorem lostIff {U V : Subring F} [Algebra K U] [Algebra K V] {f : U →ₐ[K] V}
    (hf : Fractions f) (val : ∀ a, (f a:F) = (a:F)) (P : Ideal V) [hp : P.IsPrime] :
    Lost q t V P ↔ Lost q t U (P.comap f.toRingHom) := by
  unfold Lost
  refine exists_congr fun i => and_congr_right fun _ => exists_congr fun j =>
    and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨a,b,na,eq⟩
    obtain ⟨x,u,hu,ex⟩ := hf.2 a
    obtain ⟨y,v,hv,ey⟩ := hf.2 b
    have nv : f v ∉ P := fun h => hp.one_notMem (P.mem_of_dvd hv.dvd h)
    have nu : f u ∉ P := fun h => hp.one_notMem (P.mem_of_dvd hu.dvd h)
    refine ⟨x*v,y*u,?_,?_⟩
    · change f (x*v) ∉ P
      rw [map_mul,← ex]
      exact hp.mul_notMem (hp.mul_notMem na nu) nv
    rw [← val,← val (y*u),map_mul,map_mul,← ex,← ey]
    simp only [Subring.coe_mul]
    linear_combination (f u : F) * (f v : F) * eq
  rintro ⟨a,b,na,eq⟩
  exact ⟨f a,f b,na,by rw [val,val];exact eq⟩


theorem divisorLost (hc : Isolates (fieldQ q) (σ α)) {v : Pivot}
    (hv : v.1 < H.length) (hj : v.2 < dimQ q+1) (live : t (entry q H (slot q v)) ≠ 0) :
    let R := finiteRatios q H v t
    let b := trim K (sizeQ q H) (readP α (divisorP q v))
    ∀ P : Ideal R.range, ∀ [P.IsPrime], R.rangeRestrict b ∈ P ↔ Lost q t R.range P := by
  intro R b P hp
  let f := R.rangeRestrict.comp (trim K (sizeQ q H))
  let c := fun j => f (X (slot q (v.1,j)))
  rw [show v = (v.1,v.2) from rfl,atSlot hv hj,map_mul] at live
  have nr : valRow q H t v.1 ≠ 0 := left_ne_zero_of_mul live
  have nc : colVal t v.2 ≠ 0 := right_ne_zero_of_mul live
  have e (i) (hi : i < dimQ q+1) : (c i:F) = colVal t i / colVal t v.2 := by
    change finiteRatios q H v t (trim K (sizeQ q H) (X (slot q (v.1,i)))) = _
    rw [readSlot hv hi hv hj,div_self nr,one_mul]
  change f _ ∈ P ↔ _
  rw [rowProduct hc,R31Histories70.primeProduct]
  constructor
  · rintro ⟨x,hx,m⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    refine ⟨v.2,hj,i,List.mem_range.mp hi,?_⟩
    rintro ⟨a,b,na,ab⟩
    have eq : a = c i * b := by
      apply Subtype.ext
      rw [Subring.coe_mul,e _ (List.mem_range.mp hi)]
      field_simp
      linear_combination ab
    exact na (eq.symm ▸ P.mul_mem_right b (show c i ∈ P from m))
  rintro ⟨i,hi,j,hj',no⟩
  refine ⟨c j,List.mem_map.mpr ⟨j,List.mem_range.mpr hj',rfl⟩,?_⟩
  by_contra ne
  apply no
  refine ⟨c j,c i,ne,?_⟩
  rw [e j hj',e i hi]
  ring

theorem away {U V : Subring F} [Algebra K U] [Algebra K V] (j : U →ₐ[K] V)
    (val : ∀ a, (j a:F) = (a:F)) (s : U) (ns : (s:F) ≠ 0)
    (eq : principal U (s:F) = V) :
    Fractions j ∧ (letI := j.toRingHom.toAlgebra; IsLocalization.Away s V) := by
  have inj : Function.Injective j := fun x y h => Subtype.ext
    (by rw [← val x,← val y,h])
  have mem : (s:F)⁻¹ ∈ V := by
    rw [← eq]
    exact (show Subring.closure {(s:F)⁻¹} ≤ principal U (s:F) from le_sup_right)
      (Subring.subset_closure (Set.mem_singleton _))
  have unit : IsUnit (j s) := IsUnit.of_mul_eq_one (⟨_,mem⟩ : V) (Subtype.ext
    (by rw [Subring.coe_mul,val];exact mul_inv_cancel₀ ns))
  have clear (x : V) : ∃ n : ℕ, ∃ a : U, x*j (s^n) = j a := by
    obtain ⟨n,h⟩ := clearPower U s.property ns x (by rw [eq];exact x.property)
    exact ⟨n,⟨_,h⟩,Subtype.ext (by rw [Subring.coe_mul,val,val,Subring.coe_pow])⟩
  constructor
  · refine ⟨inj,?_⟩
    intro x
    obtain ⟨n,a,h⟩ := clear x
    exact ⟨a,s^n,by rw [map_pow];exact unit.pow _,h⟩
  let : Algebra U V := j.toRingHom.toAlgebra
  apply IsLocalization.Away.mk s unit
  · intro x
    obtain ⟨n,a,h⟩ := clear x
    rw [map_pow] at h
    exact ⟨n,a,h⟩
  intro a b h
  exact ⟨0,congrArg (fun x => s^0*x) (inj h)⟩

/-- Test only the retained ratio algebra with the original torus boundary.
No distinguished column, terminal orientation or candidate coordinate list. -/
def Regular (q : Request) (t : RingP K →+* F) (U : Subring F) :=
  ∃ _ : Algebra K U, (∀ a, (algebraMap K U a : F) = t (C a)) ∧ Crosses K (dimQ q) (Lost q t U)

/-- Away from the intrinsic boundary, one denominator clears all
projective ratios at once, with both orientations retained. -/
theorem allColumns (hc : Isolates (fieldQ q) (σ α)) (ker : RingHom.ker t = ideal α [torusEq q])
    {U : Subring F} (P : Ideal U) [pr : P.IsPrime] (ok : ¬ Lost q t U P) :
    ∃ e : U, e ∉ P ∧ ∀ i < dimQ q+1, ∀ j < dimQ q+1,
      colVal t i / colVal t j ∈ principal U (e:F) := by
  let Idx := Fin (dimQ q+1) × Fin (dimQ q+1)
  let y (ij : Idx) := colVal t ij.1.val / colVal t ij.2.val
  have one (ij : Idx) : ∃ e : U, e ∉ P ∧ y ij * (e:F) ∈ U := by
    obtain ⟨a,b,ha,h⟩ := Classical.byContradiction (fun n => ok ⟨ij.1,ij.1.isLt,ij.2,ij.2.isLt,n⟩)
    have nj : colVal t ij.2.val ≠ 0 := by
      obtain ⟨j,hj⟩ := ij.2
      cases j with
      | zero => exact (map_one t).trans_ne one_ne_zero
      | succ j => exact tor_nonzero hc ker j (by omega)
    refine ⟨a,ha,?_⟩
    rw [show y ij * (a:F) = (b:F) by unfold y;rw [div_mul_eq_mul_div,h,mul_div_cancel_left₀ _ nj]]
    exact b.property
  have many (T : Finset Idx) : ∃ e : U, e ∉ P ∧ ∀ i ∈ T, y i * (e:F) ∈ U := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,pr.one_notMem,by simp⟩
    | @insert i T _ ih =>
      obtain ⟨a,na,ai⟩ := one i
      obtain ⟨b,nb,all⟩ := ih
      refine ⟨a*b,pr.mul_notMem na nb,?_⟩
      intro j hj
      rw [Subring.coe_mul]
      rcases Finset.mem_insert.mp hj with rfl|h
      · rw [← mul_assoc];exact U.mul_mem ai b.property
      rw [mul_comm (a:F),← mul_assoc]
      exact U.mul_mem (all _ h) a.property
  obtain ⟨e,ne,h⟩ := many Finset.univ
  let W := principal U (e:F)
  have sub : U ≤ W := le_sup_left
  have inv : (e:F)⁻¹ ∈ W := (show Subring.closure {(e:F)⁻¹} ≤ W from le_sup_right)
    (Subring.subset_closure (Set.mem_singleton _))
  refine ⟨e,ne,?_⟩
  intro i hi j hj
  simpa only [mul_inv_cancel_right₀ (nzOutside ne),y] using
    W.mul_mem (sub (h (⟨i,hi⟩,⟨j,hj⟩) (Finset.mem_univ _))) inv

/-- Every retained power list is a polynomial open off the boundary.
The inverse of the pivot comes from an actual power entry. -/
theorem interior (hc : Isolates (fieldQ q) (σ α)) (ker : RingHom.ker t = ideal α [torusEq q])
    (pow : PowerRow q H) (j : ℕ) (P : Ideal (retained q H j t)) [P.IsPrime]
    (ok : ¬ Lost q t (retained q H j t) P) :
    ∃ e : retained q H j t, e ∉ P ∧ Regular q t (principal (retained q H j t) (e:F)) := by
  let U := retained q H j t
  obtain ⟨e,ne,all⟩ := allColumns hc ker P ok
  let W := principal U (e:F)
  have uw : U ≤ W := le_sup_left
  have iw : (e:F)⁻¹ ∈ W := (show Subring.closure {(e:F)⁻¹} ≤ W from le_sup_right)
    (Subring.subset_closure (Set.mem_singleton _))
  have col (i) (hi : i < dimQ q) : t (X i) ∈ W ∧ (t (X i))⁻¹ ∈ W := by
    constructor
    · simpa [colVal,coordP] using all (i+1) (by omega) 0 (by omega)
    simpa [colVal,coordP] using all 0 (by omega) (i+1) (by omega)
  have cu := (retainedLe (q := q) (W := H) (j := j) (t := t)).mp le_rfl
  let : Algebra K F := (t.comp C).toAlgebra
  let x (i : Fin (dimQ q)) := t (X i.val)
  have inj : Function.Injective (aeval (R := K) x) := by
    obtain ⟨r,ir,ev⟩ := torusEmbed ker
    have co (a) : algebraMap K F a = r (R31Model69.scalar α q a) := by
      rw [R31Model69.scalar,RingHom.comp_apply,ev,inc,rename_C];rfl
    have ex : x = fun i : Fin (dimQ q) => r (R31Model69.column α q (i.val+1)) := by
      funext i
      rw [R31Model69.column,ev]
      simp [x,inc,trim,coordP,show i.val ≤ dimQ q by omega]
    rw [ex]
    exact R31Resolve71.rawIndependent hc r ir co _ rfl
  have chart : R31Frames72.Edge.Chart K W x := by
    refine ⟨inj,fun a => uw (cu.1 a),fun i => (col i i.isLt).1,?_⟩
    intro D cd xd inv
    have product (A : Subring F) (m : ∀ i < dimQ q, t (X i) ∈ A) :
        t (productX K (dimQ q)) ∈ A := by
      rw [productX,map_list_prod,List.map_map]
      apply A.list_prod_mem
      intro z hz
      obtain ⟨i,h,rfl⟩ := List.mem_map.mp hz
      exact m i (List.mem_range.mp h)
    have pi : (t (productX K (dimQ q)))⁻¹ ∈ W := by
      rw [productX,map_list_prod,List.map_map,List.prod_inv]
      apply W.list_prod_mem
      intro z hz
      obtain ⟨v,h,rfl⟩ := List.mem_map.mp hz
      obtain ⟨i,g,rfl⟩ := List.mem_map.mp h
      exact (col i (List.mem_range.mp g)).2
    have pd := inv _ (product D (fun i h => xd ⟨i,h⟩)) pi
    have row (i : ℕ) : valRow q H t i ∈ D := by
      have incl (z : Small K (dimQ q+1)) : t (inc z) ∈ D := by
        unfold inc
        induction z using MvPolynomial.induction_on with
        | C a => rw [rename_C];exact cd a
        | add a b u v => rw [map_add,map_add];exact D.add_mem u v
        | mul_X p i a =>
          rw [map_mul,map_mul,rename_X]
          apply D.mul_mem a
          by_cases h : i.val < dimQ q
          · exact xd ⟨i.val,h⟩
          rw [show i.val = dimQ q by omega]
          have law := RingHom.mem_ker.mp (ker.symm ▸ gen α List.mem_cons_self :
            readP α (torusEq q) ∈ RingHom.ker t)
          rw [torus_read hc,map_sub,map_mul,map_one,sub_eq_zero] at law
          rwa [← inv_eq_of_mul_eq_one_right law]
      exact incl _
    have pj : (valRow q H t j)⁻¹ ∈ W := by
      obtain ⟨z,m,n,eq⟩ := pow
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
      have w := W.mul_mem (uw (cu.2 i hi)) (W.pow_mem pi n)
      have law : t (productX K (dimQ q)) ≠ 0 := by
        have g := RingHom.mem_ker.mp (ker.symm ▸ gen α List.mem_cons_self :
          readP α (torusEq q) ∈ RingHom.ker t)
        rw [torus_read hc,map_sub,map_mul,map_one,sub_eq_zero] at g
        exact left_ne_zero_of_mul_eq_one g
      have ez : valRow q H t i = t (productX K (dimQ q)) ^ n := by
        simp [valRow,atRow,List.getElem?_eq_getElem hi,eq]
      rwa [ez,div_eq_mul_inv,mul_right_comm,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ law),one_mul] at w
    have sub : U ≤ D := by
      refine retainedLe.mpr ⟨cd,?_⟩
      intro i _
      rw [div_eq_mul_inv];exact D.mul_mem (row i) (inv _ (row j) pj)
    exact sup_le sub (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (inv _ (sub e.property) iw)))
  obtain ⟨alg,f,c,_,op⟩ := R31Frames72.Edge.openChart chart
  refine ⟨e,ne,alg,c,R31Resolve71.openCrosses op ∅ _ ?_ ?_⟩
  · intro M pr
    simp only [Set.notMem_empty, false_and,exists_false,iff_false]
    rintro ⟨i,hi,j,hj,no⟩
    have nj : colVal t j ≠ 0 := by
      cases j with
      | zero => exact (map_one t).trans_ne one_ne_zero
      | succ j => exact tor_nonzero hc ker j (by omega)
    refine no ⟨1,⟨_,all i hi j hj⟩,pr.one_notMem,?_⟩
    change colVal t i * 1 = colVal t j * (colVal t i / colVal t j)
    rw [mul_one,mul_div_cancel₀ _ nj]
  intro k _ r
  exact ⟨X,∅,affineParameters (AlgEquiv.refl (R := K) (A₁ := Small K (dimQ q))) r,by simp⟩

/- Contract the chosen closed point before making the second shrink.
Clearing a power of the given common denominator proves surjectivity
onto the original residue field. -/
attribute [local instance] Ideal.Quotient.field in
theorem closed {U V : Subring F} [Algebra K V] [Algebra.FiniteType K V]
    (co : ∀ a, (algebraMap K V a : F) = t (C a)) (cu : ∀ a, t (C a) ∈ U)
    (sub : U ≤ V) (M : Ideal V) [M.IsMaximal] (s : V) (mem : (s:F) ∈ U) (miss : s ∉ M)
    (eq : principal U (s:F) = principal V (s:F)) :
    (M.comap (Subring.inclusion sub)).IsMaximal := by
  let : Algebra K U := ((t.comp C).codRestrict U cu).toAlgebra
  let f : U →ₐ[K] V := {
    toRingHom := Subring.inclusion sub
    commutes' := fun a => Subtype.ext (co a).symm }
  let r := Ideal.Quotient.mk M
  have sur : Function.Surjective (r.comp f.toRingHom) := by
    apply residueOfClear (ρ := r) (f := f) _ Ideal.Quotient.mk_surjective
    intro x
    have h : (x:F) ∈ principal U (s:F) := by rw [eq];exact (show V ≤ principal V (s:F) from le_sup_left) x.property
    obtain ⟨n,p⟩ := clearPower U mem (nzOutside miss) x h
    refine ⟨⟨_,p⟩,(⟨_,mem⟩ : U)^n,?_,Subtype.ext ?_⟩
    · rw [map_pow,map_pow]
      exact pow_ne_zero _ (fun e => miss (Ideal.Quotient.eq_zero_iff_mem.mp e))
    rw [map_pow,Subring.coe_mul,Subring.coe_pow]
    rfl
  have meq : M.comap (Subring.inclusion sub) = RingHom.ker (r.comp f.toRingHom) := by
    ext x
    change f x ∈ M ↔ Ideal.Quotient.mk M (f x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
  rw [meq]
  exact RingHom.ker_isMaximal_of_surjective _ sur

def LocalRegular (q : Request) (t : RingP K →+* F) (U : Subring F) :=
  ∀ M : Ideal U, ∀ [M.IsMaximal], ∃ e : U, e ∉ M ∧ Regular q t (principal U (e:F))

def BoundaryRegular (q : Request) (t : RingP K →+* F) (U : Subring F) :=
  ∀ M : Ideal U, ∀ [M.IsMaximal], Lost q t U M →
    ∃ e : U, e ∉ M ∧ Regular q t (principal U (e:F))

theorem localize (hc : Isolates (fieldQ q) (σ α)) (ker : RingHom.ker t = ideal α [torusEq q])
    (pow : PowerRow q H) (j : ℕ) (h : BoundaryRegular q t (retained q H j t)) :
    LocalRegular q t (retained q H j t) := by
  intro M mx
  by_cases hit : Lost q t (retained q H j t) M
  · exact h M hit
  exact interior hc ker pow j M hit

theorem twice {U V : Subring F} (sub : U ≤ V) {s e : F} (mem : s ∈ U)
    (ns : s ≠ 0) (he : e ∈ U) (ne : e ≠ 0)
    (eq : principal U s = principal V s) :
    principal (principal U e) (s*e) = principal V (s*e) := by
  rw [← refineOpen sub he ne eq]
  have h : U ≤ principal U (s*e) := le_sup_left
  have inv : (s*e)⁻¹ ∈ principal U (s*e) :=
    (show Subring.closure {(s*e)⁻¹} ≤ principal U (s*e) from le_sup_right)
      (Subring.subset_closure (Set.mem_singleton _))
  apply le_antisymm _ (sup_le_sup_right (show U ≤ principal U e from le_sup_left) _)
  refine sup_le (sup_le h (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr ?_))) le_sup_right
  change e⁻¹ ∈ principal U (s*e)
  simpa only [mul_inv,← mul_assoc,mul_inv_cancel₀ ns,one_mul] using
    (principal U (s*e)).mul_mem (h mem) inv

theorem push {U V : Subring F} [Algebra K V] [Algebra.FiniteType K V]
    (co : ∀ a, (algebraMap K V a : F) = t (C a)) {b : V}
    (support : ∀ P : Ideal V, ∀ [P.IsPrime], b ∈ P ↔ Lost q t V P)
    (reg : Regular q t U) (s : V) (mem : (s:F) ∈ U) (ns : (s:F) ≠ 0)
    (eq : principal U (s:F) = principal V (s:F)) :
    Patch K (dimQ q) b 0 s := by
  obtain ⟨alg,cu,cross⟩ := reg
  let W := principal V (s:F)
  have vw : V ≤ W := le_sup_left
  let : Algebra K W := ((Subring.inclusion vw).comp (algebraMap K V)).toAlgebra
  let j : V →ₐ[K] W := { toRingHom := Subring.inclusion vw, commutes' := fun _ => rfl }
  let f : U →ₐ[K] W := {
    toRingHom := Subring.inclusion ((show U ≤ principal U (s:F) from le_sup_left).trans eq.le)
    commutes' := fun a => Subtype.ext ((cu a).trans (co a).symm) }
  obtain ⟨jf,jl⟩ := away j (fun _ => rfl) s ns rfl
  have ff := (away f (fun _ => rfl) ⟨_,mem⟩ ns eq).1
  let : Algebra V W := j.toRingHom.toAlgebra
  have : IsLocalization.Away s W := jl
  have : IsScalarTower K V W := IsScalarTower.of_algebraMap_eq (fun a => (j.commutes a).symm)
  let iso := IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s) W
  have ft : Algebra.FiniteType V W := Algebra.FiniteType.of_surjective iso.toAlgHom iso.surjective
  have : Algebra.FiniteType K W := Algebra.FiniteType.trans (S := V) inferInstance ft
  have c : Crosses K (dimQ q) (fun P : Ideal W => j b ∈ P) :=
    extend ff cross (fun P _ => (support (P.comap j.toRingHom)).trans
      ((lostIff jf (fun _ => rfl) P).symm.trans (lostIff ff (fun _ => rfl) P)))
  refine ⟨W,inferInstance,inferInstance,j,jf.1,jl,c.1,?_⟩
  intro k _ r sur
  obtain ⟨x,I,px,pi,sp⟩ := c.2 k r sur
  exact ⟨x,I,px,pi,sp,fun h => by simp at h⟩


theorem descend (hc : Isolates (fieldQ q) (σ α)) {v : Pivot}
    (hv : v.1 < H.length) (hj : v.2 < dimQ q+1) (live : t (entry q H (slot q v)) ≠ 0)
    {U : Subring F} (cu : ∀ a, t (C a) ∈ U) (reg : LocalRegular q t U) (sub : U ≤ (finiteRatios q H v t).range)
    (opens : ∀ M : Ideal (finiteRatios q H v t).range, ∀ [M.IsMaximal],
      ∃ s : (finiteRatios q H v t).range, (s:F) ∈ U ∧ s ∉ M ∧ (s:F) ≠ 0 ∧
        principal U (s:F) = principal (finiteRatios q H v t).range (s:F)) :
    Euler.Plain K (finiteRatios q H v t) (dimQ q) (trim K (sizeQ q H) (readP α (divisorP q v))) := by
  let R := finiteRatios q H v t
  let : Algebra K R.range := (R.rangeRestrict.comp C).toAlgebra
  let e : Small K (sizeQ q H) →ₐ[K] R.range := { toRingHom := R.rangeRestrict, commutes' := fun _ => rfl }
  have on : Function.Surjective e := by rintro ⟨_,p,rfl⟩;exact ⟨p,rfl⟩
  have ft := Algebra.FiniteType.of_surjective e on
  let b := R.rangeRestrict (trim K (sizeQ q H) (readP α (divisorP q v)))
  have marked : Marked K (dimQ q) b 0 := by
    apply glue
    intro M mx
    obtain ⟨s,mem,miss,ns,eq⟩ := opens M
    have mx' := closed (V := R.range) (fun a => finiteC t H v a) cu sub M s mem miss eq
    obtain ⟨e,ne,reg'⟩ := reg (M.comap (Subring.inclusion sub))
    let a := Subring.inclusion sub e
    have na : a ∉ M := ne
    have outside := mx.isPrime.mul_notMem miss na
    have ue : (a:F) ∈ U := e.property
    refine ⟨s*a,outside,push (V := R.range) (fun c => finiteC t H v c)
      (divisorLost hc hv hj live) reg' (s*a) ?_ (nzOutside outside) ?_⟩
    · exact (show U ≤ principal U (e:F) from le_sup_left) (U.mul_mem mem ue)
    exact twice sub mem ns ue (nzOutside ne) eq
  refine ⟨marked.1,?_⟩
  intro k _ ρ sur
  obtain ⟨x,I,h,hi,sp,_⟩ := marked.2 k ρ sur
  exact ⟨x,I,h,hi,sp⟩

def RowsTest (q : Request) (L : List (RingP K)) (B : List (Rows K q)) (t : RingP K →+* F) :=
  let W := grow q (startRows q L) B
  ∀ j, R31Refine70.valid q W j t →
    let U := retained q W j t
    (∃ V ∈ arrangement q L, ∃ z : Ray → U, ChainChart q L t V z) → BoundaryRegular q t U

/-- Contract each maximal ideal of the finite image. Both principal
localization inclusions are used before passing to the residue field. -/
theorem ordinary (hc : Isolates (fieldQ q) (σ α)) (ker : RingHom.ker t = ideal α [torusEq q])
    {B : List (Rows K q)} {S : List (List (RingP K))}
    (pow : PowerList q B) (covered : CoveredImages α q L S B) (test : RowsTest q L B t) :
    Euler.Ordinary α q (R31Frames72.terminalRows q L S B) L.prod t := by
  unfold Euler.Ordinary
  intro W v hv hj i hi w live
  have br : w.1 < W.length := by
    unfold W
    rw [tensorLength]
    exact indexBound hv (show i < (block q L.prod).length from hi)
  obtain ⟨J,im,_⟩ := (kernelLaw α q W W).2 w
  obtain ⟨_,_,j,valid,sub,chain,law⟩ := covered t ker v hv hj i hi J im
    ((R31Refine70.properIff ker im).mpr live)
  exact descend (v := w) (H := W) hc br hj live (retainedLe.mp le_rfl).1
    (localize hc ker (growPower (powerPacket _ _) pow) j (test j valid chain)) sub (fun M mx => (@law M mx.isPrime).2)

theorem frames [CharZero K] (hc : Isolates (fieldQ q) (σ α)) (hd : 0 < dimQ q)
    (ker : RingHom.ker t = ideal α [torusEq q]) (sl : splitList α q L)
    {B : List (Rows K q)} {S : List (List (RingP K))} (sch : Schedule (dimQ q-1) L S)
    (pow : PowerList q B) (g : ∀ G ∈ B, Euler.Graded q G)
    (covered : CoveredImages α q L S B) (test : RowsTest q L B t) :
    GenericFrames α q (R31Frames72.terminalRows q L S B) L.prod t := by
  refine Euler.automatic hc hd ker sl ?_ (ordinary hc ker pow covered test)
  rw [R31Frames72.terminalRows,grow,List.foldl_append]
  exact Euler.growGraded (Euler.before hd sl sch) g


/-- Everything here except RowsTest is constructed. The same labelled
history and power list work for all schedules, over one torus field. -/
def Seeded (q : Request) (L : List (RingP K)) (M : Ray → Label K q) (E : Cover)
    (B : List (Rows K q)) (α : K) :=
  Seed q L M ∧ (∀ r, Euler.Law (M r)) ∧ PowerList q B ∧
    Relation.ReflTransGen Step (arrangement q L) E ∧ (∀ i ≤ L.length, Comparable E i) ∧
    Atlas (arrangement q L) M (initial q L) E B ∧ (∀ G ∈ B, Euler.Graded q G) ∧
    ∀ S, Schedule (dimQ q-1) L S → CoveredImages α q L S B

theorem prepared [CharZero K] (hc : Isolates (fieldQ q) (σ α)) (ac : R31Centres67.Actual α q)
    (sl : splitList α q L) (bad : R31Faces66.Singular (readP α (graphP q))) :
    ∃ (F : Type) (_ : Field F) (t : RingP K →+* F), RingHom.ker t = ideal α [torusEq q] ∧
    ∃ (M : Ray → Label K q) (E : Cover) (T : List (Rows K q)),
      let B := initial q L ++ T
      Seeded q L M E B α ∧
      (RowsTest q L B t → ∀ S, Schedule (dimQ q-1) L S →
        GenericFrames α q (R31Frames72.terminalRows q L S B) L.prod t ∧
        EndFrames α q (R31Frames72.terminalRows q L S B) L.prod ∧
        ReadyFrames α q (grow q (startRows q L) (S.map (packet q))) L) := by
  obtain ⟨F,fld,t,ker⟩ := torus_field hc
  obtain ⟨M,E,T,data⟩ := Euler.common hc ac sl bad
  refine ⟨F,fld,t,ker,M,E,T,data,?_⟩
  intro test S sch
  have fr := frames hc (by have := ac.1;omega) ker sl sch data.2.2.1 data.2.2.2.2.2.2.1
    (data.2.2.2.2.2.2.2 S sch) test
  have en := (R31Refine70.framesIff ker _ _).mpr fr
  exact ⟨fr,en,_,data.2.2.1,en⟩
end Retained


open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Glue63 R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Bridge71 (Label initial)
open R31Refine70 (Ray Cover)
open Retained (Seeded RowsTest)

/-- The remaining existential target with exactly one further exclusion. -/
def Residual : Prop :=
  ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
    ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
      let r := observed req
      letI := r.fld
      ¬ SquareCase r.α (ask a) → ¬ SingleShift r.α (ask a) → Witness r.α (ask a)

theorem reduction : Residual ↔ R31Frames72.Apply.Apart := by
  constructor
  · intro h g a aw st req bad large sp r
    let := r.fld
    let := r.nf
    intro ns
    by_cases hit : SingleShift r.α (ask a)
    · exact witness r.input.isolated hit
    exact h g a aw st req bad large sp ns hit
  intro h g a aw st req bad large sp r
  let := r.fld
  exact fun ns _ => h g a aw st req bad large sp ns

/-- A sufficient geometric task. One split list and one graded history
suffice. Only closed boundary points of retained ratio algebras occur. -/
def Boundary : Prop :=
  ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
    ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
      let r := observed req
      letI := r.fld
      let q := ask a
      ¬ SquareCase r.α q → ¬ SingleShift r.α q →
      ∃ L, splitList r.α q L ∧
      ∃ (F : Type) (_ : Field F) (t : RingP r.K →+* F), RingHom.ker t = ideal r.α [torusEq q] ∧
      ∃ (M : Ray → Label r.K q) (E : Cover) (T : List (Rows r.K q)),
        let B := initial q L ++ T
        Seeded q L M E B r.α ∧ RowsTest q L B t

theorem sufficient (h : Boundary) : Residual := by
  intro g a aw st req bad large sp r
  let := r.fld
  let := r.nf
  intro ns miss
  obtain ⟨L,sl,F,fld,t,ker,M,E,T,data,test⟩ := h g a aw st req bad large sp ns miss
  obtain ⟨S,sch⟩ := schedule (dimQ (ask a)-1) L
  have fr := Retained.frames r.input.isolated (by omega) ker sl sch data.2.2.1 data.2.2.2.2.2.2.1
    (data.2.2.2.2.2.2.2 S sch) test
  exact ⟨L,S,sl,sch,_,data.2.2.1,(R31Refine70.framesIff ker _ _).mpr fr⟩

/-- The preparation is unconditional for the actual request. A counterexample
forces a failed boundary point on a successfully prepared history. -/
theorem obstruction {g : Solver} {a : State} (req : Required g a) (bad : Bad req) (sp : Split req) :
    let r := observed req
    letI := r.fld
    let q := ask a
    ¬ Witness r.α q →
    ∃ L, splitList r.α q L ∧
    ∃ (F : Type) (_ : Field F) (t : RingP r.K →+* F), RingHom.ker t = ideal r.α [torusEq q] ∧
    ∃ (M : Ray → Label r.K q) (E : Cover) (T : List (Rows r.K q)),
      let B := initial q L ++ T
      let W := grow q (startRows q L) B
      Seeded q L M E B r.α ∧
      ∃ j, R31Refine70.valid q W j t ∧
        let U := R31Bridge71.retained q W j t
        (∃ V ∈ R31Refine70.arrangement q L, ∃ z : Ray → U, R31Bridge71.ChainChart q L t V z) ∧
        ∃ P : Ideal U, P.IsMaximal ∧ Retained.Lost q t U P ∧
          ∀ e : U, e ∉ P → ¬ Retained.Regular q t (R31Frames72.Descent.principal U (e:F)) := by
  intro r
  let := r.fld
  let := r.nf
  intro q no
  obtain ⟨L,sl⟩ : ∃ L, splitList r.α q L := sp
  obtain ⟨F,fld,t,ker,M,E,T,data,go⟩ :=
    Retained.prepared r.input.isolated (R31Centres67.actual r.input) sl bad
  refine ⟨L,sl,F,fld,t,ker,M,E,T,data,?_⟩
  by_contra none
  obtain ⟨S,sch⟩ := schedule (dimQ q-1) L
  apply no
  refine ⟨L,S,sl,sch,(go ?_ S sch).2.2⟩
  intro j v U ch P mx lost
  by_contra! fail
  exact none ⟨j,v,ch,P,mx,lost,fail⟩

end R31Apart76
end
