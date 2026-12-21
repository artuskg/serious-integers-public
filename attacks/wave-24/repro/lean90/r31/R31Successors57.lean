import R31Pullback57

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 3000
noncomputable section
namespace R31Successors57
open Polynomial R31Effective R31Expand56 R31Producer57 R31Relations57 R31Places57
open R31Finite57 R31Pullback57 Row31 Row31.Machine OAI.NumberTheory.EffectiveVojta
open R31Expand56.Ready

variable {K : Type} [Field K] {σ : K →+* ℂ} {α : K} {z : ℂ} {c : FieldCode}
  {l : List Fr} {r D : ℕ} {g : Fin r → Kˣ} {n : ℕ} {ambient : Fin n → Kˣ}
  {origin : List Fr} {M : Rows} {x : Node} {p : ℕ → K[X]} {b : ℕ → K}

abbrev Grid := List (List ℤ × List Fr)
def indexBound (s : List ℕ) := s.foldr (fun i j => max i j) 0 + 1
def line (t : Grid) (i : ℕ) := t[i]?.getD ([],[])
def atAxis (t : Grid) (i j : ℕ) := coord (line t i).1 j
def vector (t : Grid) (r i : ℕ) (j : Fin r) := atAxis t i j.val
def Carries (σ : K →+* ℂ) (z : ℂ) (g : Fin r → Kˣ) (x : Node)
    (t : Grid) (p : ℕ → K[X]) (b : ℕ → K) :=
  x.2.1.toFinset.Nonempty ∧ Set.InjOn b ↑x.2.1.toFinset ∧
  ∀ i ∈ x.2.1.toFinset, b i = (word g (vector t r i) : K) ∧
    p i ≠ 0 ∧ Describes σ z (line t i).2 (p i)

theorem below_index {s : List ℕ} {i : ℕ} (hi : i ∈ s) : i < indexBound s := by
  induction s with
  | nil => contradiction
  | cons j s ih =>
    rw [indexBound,List.foldr_cons]
    rcases List.mem_cons.mp hi with rfl|hi
    · exact Nat.lt_succ_of_le (le_max_left _ _)
    exact Nat.lt_succ_of_le ((Nat.le_of_lt_succ (ih hi)).trans (le_max_right _ _))

theorem line_spec {s : List ℕ} {i : ℕ} (hi : i ∈ s) (f : ℕ → List ℤ × List Fr) :
    line ((List.range (indexBound s)).map f) i = f i := by
  rw [line,List.getElem?_map,List.getElem?_range (below_index hi)]
  rfl

def minZ (u w : ℤ) := bif negative (u + -w) then u else w
def firstOf (s : List ℕ) := s[0]?.getD 0
def bottom (s : List ℕ) (t : Grid) (j : ℕ) :=
  s.foldr (fun i m => minZ (atAxis t i j) m) (atAxis t (firstOf s) j)
def offset (x : Node) (t : Grid) (r : ℕ) (j : Fin r) := bottom x.2.1 t j.val
def shifted (s : List ℕ) (t : Grid) (i j : ℕ) := atAxis t i j + -bottom s t j
def axes (s : List ℕ) (t : Grid) (r : ℕ) :=
  (List.range r).filter fun j => s.any fun i => !(same (shifted s t i j) 0)
def pivotAxis (s : List ℕ) (t : Grid) (r : ℕ) := firstOf (axes s t r)
def weights (s : List ℕ) (t : Grid) (r : ℕ) :=
  (List.range (indexBound s)).map fun i => shifted s t i (pivotAxis s t r)
def translate (s : List ℕ) (t : Grid) (r : ℕ) : Grid :=
  (List.range (indexBound s)).map fun i => ((List.range r).map (shifted s t i),(line t i).2)
def multiply (s : List ℕ) (t : Grid) (e : List ℤ) : Grid :=
  (List.range (indexBound s)).map fun i =>
    ((line t i).1, (line t i).2.map (mulF (intF (weight e i))))
def derived (s : List ℕ) (t : Grid) (r : ℕ) :=
  multiply s (translate s t r) (weights s t r)

theorem grids_prog : Prog indexBound ∧ Prog line ∧ Prog firstOf ∧ Prog shifted ∧
    Prog pivotAxis ∧ Prog weights ∧ Prog translate ∧ Prog multiply ∧ Prog derived := by
  obtain ⟨hi,_,_,hm,_,_,_⟩ := arithmetic_prog
  have : Prog coord := by unfold coord; code_proof
  have : Prog weight := by unfold weight; code_proof
  have hb : Prog indexBound := by unfold indexBound; code_proof
  have hl : Prog line := by unfold line; code_proof
  have : Prog atAxis := by unfold atAxis; code_proof
  have : Prog minZ := by unfold minZ; code_proof
  have hf : Prog firstOf := by unfold firstOf; code_proof
  have : Prog bottom := by unfold bottom; code_proof
  have hs : Prog shifted := by unfold shifted; code_proof
  have : Prog axes := by unfold axes; code_proof
  have ha : Prog pivotAxis := by unfold pivotAxis; code_proof
  have hw : Prog weights := by unfold weights; code_proof
  have ht : Prog translate := by unfold translate; code_proof
  have hm' : Prog multiply := by unfold multiply; code_proof
  exact ⟨hb,hl,hf,hs,ha,hw,ht,hm',by unfold derived; code_proof⟩

theorem first_mem {s : List ℕ} (h : s.toFinset.Nonempty) : firstOf s ∈ s := by
  cases s with
  | nil => simp at h
  | cons a s => exact List.mem_cons_self

theorem minZ_eq (u v : ℤ) : minZ u v = min u v := by
  by_cases h : u < v
  · have hn : u + -v < 0 := by omega
    simp [minZ,negative,hn,min_eq_left h.le]
  · have hn : ¬u + -v < 0 := by omega
    simp [minZ,negative,hn,min_eq_right (le_of_not_gt h)]

theorem lowest (s : List ℕ) (t : Grid) (j : ℕ) (hne : s.toFinset.Nonempty) :
    (∀ i ∈ s, 0 ≤ shifted s t i j) ∧ ∃ i ∈ s, shifted s t i j = 0 := by
  let a := fun i => atAxis t i j
  let w := fun u : List ℕ => u.foldr (fun i m => minZ (a i) m) (a (firstOf s))
  have h (u : List ℕ) : (∀ i ∈ u, w u ≤ a i) ∧
      ∃ i ∈ firstOf s :: u, w u = a i := by
    induction u with
    | nil => exact ⟨by simp,firstOf s,List.mem_cons_self,rfl⟩
    | cons i u ih =>
      have he : w (i::u) = min (a i) (w u) := minZ_eq _ _
      rw [he]
      constructor
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih.1 b hb)
      · rcases le_total (a i) (w u) with h|h
        · exact ⟨i,by simp,min_eq_left h⟩
        obtain ⟨b,hb,hh⟩ := ih.2
        exact ⟨b,by simp only [List.mem_cons] at *; tauto,(min_eq_right h).trans hh⟩
  obtain ⟨hl,i,hi,he⟩ := h s
  refine ⟨fun i hi => ?_,i,?_,?_⟩
  · rw [shifted,← sub_eq_add_neg]
    exact sub_nonneg.mpr (hl i hi)
  · exact (List.mem_cons.mp hi).elim (fun e => e.symm ▸ first_mem hne) id
  · rw [shifted,← sub_eq_add_neg]
    exact sub_eq_zero.mpr he.symm

variable {t : Grid}
theorem variation (h : Carries σ z g x t p b) (hcard : 1 < x.2.1.toFinset.card) :
    (axes x.2.1 t r).toFinset.Nonempty := by
  by_contra hn
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp hcard
  apply hne
  apply h.2.1 hi hj
  rw [(h.2.2 _ hi).1,(h.2.2 _ hj).1]
  have hz (k) (hk : k ∈ x.2.1.toFinset) (u : Fin r) : vector t r k u = offset x t r u := by
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg]
    by_contra hne'
    exact hn ⟨u.val,List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr u.isLt,List.any_eq_true.mpr ⟨k,List.mem_toFinset.mp hk,by
        rw [Bool.not_eq_true',Bool.eq_false_iff]
        exact mt of_decide_eq_true hne'⟩⟩)⟩
  rw [funext (hz _ hi),funext (hz _ hj)]

theorem weights_spec (h : Carries σ z g x t p b) (hcard : 1 < x.2.1.toFinset.card) :
    let j := pivotAxis x.2.1 t r
    let e := weights x.2.1 t r
    j < r ∧ (∀ i ∈ x.2.1, weight e i = shifted x.2.1 t i j) ∧
    (∃ i ∈ x.2.1, weight e i = 0) ∧ (∃ i ∈ x.2.1, weight e i ≠ 0) := by
  intro j e
  obtain ⟨hj,hh⟩ := List.mem_filter.mp (first_mem (variation h hcard))
  obtain ⟨k,hk,hn⟩ := List.any_eq_true.mp hh
  obtain ⟨i,hi,hz⟩ := (lowest _ t j h.1).2
  have he (a : ℕ) (ha : a ∈ x.2.1) : weight e a = shifted x.2.1 t a j := by
    unfold e
    rw [weight,weights,List.getElem?_map,List.getElem?_range (below_index ha)]
    rfl
  refine ⟨List.mem_range.mp hj,he,⟨i,hi,(he i hi).trans hz⟩,k,hk,?_⟩
  rw [he k hk]
  intro h'
  change (!(same (shifted x.2.1 t k j) 0)) = true at hn
  simp [same,h'] at hn

def translateBase (g : Fin r → Kˣ) (x : Node) (t : Grid) (b : ℕ → K) (i : ℕ) :=
  b i / (word g (offset x t r) : K)

theorem translation (h : Carries σ z g x t p b) :
    Carries σ z g x (translate x.2.1 t r) p (translateBase g x t b) ∧
    (∀ i ∈ x.2.1, ∀ j : Fin r, 0 ≤ vector (translate x.2.1 t r) r i j) := by
  have he (i : ℕ) (hi : i ∈ x.2.1) (j : Fin r) :
      vector (translate x.2.1 t r) r i j = shifted x.2.1 t i j.val := by
    rw [vector,atAxis,translate,line_spec hi]
    simp [coord]
  refine ⟨⟨h.1,?_,?_⟩,fun i hi j => (he i hi j).symm ▸ (lowest _ _ _ h.1).1 i hi⟩
  · intro i hi j hj hij
    exact h.2.1 hi hj ((div_left_inj' (Units.ne_zero _)).mp hij)
  intro i hi
  have hi' := List.mem_toFinset.mp hi
  obtain ⟨hb,hn,hp⟩ := h.2.2 i hi
  refine ⟨?_,hn,?_⟩
  · have eq : vector (translate x.2.1 t r) r i =
        fun j => vector t r i j - offset x t r j := by
      funext j
      rw [he i hi' j,sub_eq_add_neg]
      rfl
    rw [translateBase,hb,eq,← Units.val_div_eq_div_val]
    simp only [word,zpow_sub,Finset.prod_mul_distrib,Finset.prod_inv_distrib,div_eq_mul_inv]
  · rw [translate,line_spec hi']
    exact hp

theorem translate_event (v : AbsoluteValue K ℝ) (hg : ∀ j, v (g j : K) = 1)
    (x : Node) (t : Grid) (p : ℕ → K[X]) (b : ℕ → K) (m : ℕ) :
    small v x p (translateBase g x t b) m ↔ small v x p b m := by
  have hu : v (word g (offset x t r) : K) = 1 := by
    change v (Units.coeHom K (∏ i, g i ^ offset x t r i)) = 1
    simp only [map_prod,Units.coeHom_apply,Units.val_zpow_eq_zpow_val,map_zpow₀,hg,one_zpow,
      Finset.prod_const_one]
  simp only [small,expSum,translateBase,div_pow,← mul_div_assoc,← Finset.sum_div,
    map_div₀,map_pow,hu,one_pow,div_one]

theorem scaled_row {q : K[X]} {L : List Fr} (h : Describes σ z L q) (a : ℤ) :
    Describes σ z (L.map (mulF (intF a))) (C (a:K) * q) := by
  constructor
  · rw [List.length_map]
    apply natDegree_mul_le.trans_lt
    simpa only [natDegree_C,zero_add] using h.1
  · intro i
    have hi : i.val < L.length := by simpa using i.isLt
    have hr := readMul (readInt a) (h.2 ⟨i.val,hi⟩)
    rw [coeff_C_mul,map_mul,map_intCast,List.get_eq_getElem,List.getElem_map]
    exact hr

theorem euler_child [CharZero K] (h : Carries σ z g x t p b)
    (hcard : 1 < x.2.1.toFinset.card) :
    let e := weights x.2.1 t r
    let y := diff x e
    let a := translateBase g x t b
    Carries σ z g y (derived x.2.1 t r) (weighted e p) a ∧
    Drop (rank y) (rank x) ∧
    ∀ m, euler x.2.1.toFinset (weight e) p a m =
        expSum y.2.1.toFinset (weighted e p) a m := by
  intro e y a
  obtain ⟨_,_,⟨i,hi,hz⟩,j,hj,hn⟩ := weights_spec h hcard
  have ht := (translation h).1
  obtain ⟨hne,hd,hp,he⟩ := eulerStep x e p a hi hj hz hn (fun i hi => (h.2.2 i hi).2.1)
  have sub : y.2.1.toFinset ⊆ x.2.1.toFinset := by
    intro u hu
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hu)).1
  refine ⟨⟨hne,ht.2.1.mono sub,?_⟩,Prod.Lex.right _ hd,he⟩
  intro u hu
  have hu' := List.mem_toFinset.mp (sub hu)
  obtain ⟨ha,_,hq⟩ := ht.2.2 u (sub hu)
  have hh : line (derived x.2.1 t r) u =
      ((line (translate x.2.1 t r) u).1,
        (line (translate x.2.1 t r) u).2.map (mulF (intF (weight e u)))) := line_spec hu' _
  refine ⟨?_,hp u hu,?_⟩
  · have hx : vector (derived x.2.1 t r) r u = vector (translate x.2.1 t r) r u := by
      funext j; rw [vector,atAxis,hh]; rfl
    rw [hx]
    exact ha
  · rw [hh]
    exact scaled_row hq _

/- The stored pivot and parent recover the full quotient table even
when repeated labels occur in the maximal face. -/
def positions (s : List ℕ) (b : ℕ) :=
  (List.range s.length).filter fun j => same (s[j]?.getD 0) b
def pos (s : List ℕ) (b : ℕ) := firstOf (positions s b)
def ratiosAt (c : FieldCode) (l : List Fr) (f : Fac) :=
  f.2.1.map fun b => mulF (baseCode c l b) (invF c (baseCode c l f.2.2.2))
def difference (r a b : ℕ) :=
  (List.range r).map fun j => coord (intsOf a) j + -coord (intsOf b) j
def differences (r : ℕ) (f : Fac) :=
  f.2.1.map fun a => difference r a f.2.2.2
def projectRow (A : Rows) (i n : ℕ) :=
  (List.range n).map fun j => coord (matrixRow A i) j
def productRows (k r n : ℕ) (A M : Rows) :=
  (List.range k).map fun i => liftVector n r M (projectRow A i r)
def newFrame (n r : ℕ) (M : Rows) (f : Fac) (w : Witness) :=
  productRows w.1 f.2.1.length n w.2.1 (productRows f.2.1.length r n (differences r f) M)
def faceGrid (c : FieldCode) (s : Terms) (f : Fac) (w : Witness) : Grid :=
  (List.range (indexBound f.2.1)).map fun i =>
    (projectRow w.2.2 (pos f.2.1 i) w.1,coefficients c s i)
abbrev Frame := List Fr × Rows × Grid
abbrev Request := FieldCode × List Fr × ℕ × Rows × Terms × Fac
def request (c : FieldCode) (l : List Fr) (n : ℕ) (M : Rows) (s : Terms) (f : Fac) :
    Request := (c,l,n,M,s,f)
def query (a : Request) := (a.1,ratiosAt a.1 a.2.1 a.2.2.2.2.2)
def reconstruct (a : Request) (j : ℕ) : Frame :=
  let w := decodeW j
  let f := a.2.2.2.2.2
  (generators a.1 (query a).2 w, newFrame a.2.2.1 a.2.1.length a.2.2.2.1 f w,
    faceGrid a.1 a.2.2.2.2.1 f w)
def reframe (a : Request) : Part Frame := Part.map (reconstruct a) (rebase (query a))

theorem frames_prog : Prog request ∧ Prog query ∧ Prog reconstruct := by
  obtain ⟨hb,_,hf,_⟩ := grids_prog
  have : Prog coord := by unfold coord; code_proof
  have : Prog matrixRow := by unfold matrixRow; code_proof
  have : Prog powersOf := fromComp (Computable.option_getD Computable.decode (Computable.const []))
  have : Prog intsOf := by unfold intsOf; code_proof
  have : Prog wordCode := decision_prog.1
  have : Prog baseCode := by unfold baseCode; code_proof
  have : Prog liftVector := lift_prog.1
  obtain ⟨hi,_,_,hm,hv,_,_⟩ := arithmetic_prog
  obtain ⟨hg,_,hh,_,_⟩ := collect_prog
  have : Prog width := by unfold width; code_proof
  have : Prog coefficients := by unfold coefficients; code_proof
  have : Prog positions := by unfold positions; code_proof
  have : Prog pos := by unfold pos; code_proof
  have : Prog ratiosAt := by unfold ratiosAt; code_proof
  have : Prog difference := by unfold difference; code_proof
  have : Prog differences := by unfold differences; code_proof
  have : Prog projectRow := by unfold projectRow; code_proof
  have : Prog productRows := by unfold productRows; code_proof
  have : Prog newFrame := by unfold newFrame; code_proof
  have : Prog faceGrid := by unfold faceGrid; code_proof
  have hq : Prog query := by unfold query; code_proof
  obtain ⟨hd,hg',_⟩ := cert_prog
  exact ⟨by unfold request; code_proof,hq,by unfold reconstruct; dsimp only; code_proof⟩

theorem reframe_partrec : Partrec reframe := by
  obtain ⟨_,hq,hr⟩ := frames_prog
  exact (rebase_partrec.comp (toComp hq)).map (toComp₂ hr)

theorem pos_spec {s : List ℕ} {i : ℕ} (hi : i ∈ s) :
    ∃ j : Fin s.length, pos s i = j.val ∧ s.get j = i := by
  have h : (positions s i).toFinset.Nonempty := by
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hi
    exact ⟨j,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hj,
      by simp [same,hj,he]⟩)⟩
  obtain ⟨hj,he⟩ := List.mem_filter.mp (first_mem h)
  have hj' : pos s i < s.length := List.mem_range.mp hj
  refine ⟨⟨_,hj'⟩,rfl,?_⟩
  have hh : s[pos s i]?.getD 0 = i := of_decide_eq_true he
  simpa [hj'] using hh

theorem projectRow_eq (A : Rows) (k d : ℕ) (i : Fin k) :
    projectRow A i.val d = List.ofFn (matrix A k d i) := by
  apply List.ext_getElem (by simp [projectRow])
  intro j _ _
  simp [projectRow,matrix,coord]

theorem product_eq (M A : Rows) (k r n : ℕ) (i : Fin k) (j : Fin n) :
    matrix (productRows k r n A M) k n i j = ∑ u, matrix M r n u j * matrix A k r i u := by
  change (matrixRow (productRows k r n A M) i.val)[j.val]?.getD 0 = _
  rw [matrixRow,productRows,List.getElem?_map,List.getElem?_range i.isLt,Option.map_some,
    Option.getD_some,projectRow_eq A k r i,lifted_spec,List.getElem?_ofFn,dite_eq_left j.isLt]
  rfl

theorem express (hm : ∀ i, g i = word ambient (matrix M r n i)) (A : Rows)
    (k : ℕ) (j : Fin k) :
    word g (matrix A k r j) = word ambient (matrix (productRows k r n A M) k n j) := by
  rw [funext hm,expand_words]
  exact congrArg (word ambient) (funext (fun i => (product_eq M A k r n j i).symm))

def family (g : Fin r → Kˣ) (f : Fac) (i : Fin f.2.1.length) :=
  word g (matrix (differences r f) f.2.1.length r i)

theorem family_eq (g : Fin r → Kˣ) (f : Fac) (i : Fin f.2.1.length) :
    family g f i = groupRow g (f.2.1.get i) / groupRow g f.2.2.2 := by
  have h : matrix (differences r f) f.2.1.length r i =
      fun j => exps r (f.2.1.get i) j - exps r f.2.2.2 j := by
    funext j
    simp [matrix,matrixRow,differences,difference,coord,exps,i.isLt,j.isLt,sub_eq_add_neg]
  simp only [family,h,groupRow,word,zpow_sub,Finset.prod_mul_distrib,Finset.prod_inv_distrib,div_eq_mul_inv]

theorem ratio_reads (hc : Isolates c z) (hg : Based z l σ g) (f : Fac) :
    Based z (ratiosAt c l f) σ (family g f) := by
  refine ⟨by simp [ratiosAt],?_⟩
  intro i
  rw [family_eq,Units.val_div_eq_div_val,map_div₀,div_eq_mul_inv,
    dataAt,ratiosAt,List.getElem?_map,List.getElem?_eq_getElem i.isLt,
    Option.map_some,Option.getD_some]
  exact readMul (eval_row _ g hc hg _) (readInv hc (eval_row _ g hc hg _))

theorem frame_eq (hm : ∀ i, g i = word ambient (matrix M r n i)) (f : Fac)
    (w : Witness) (j : Fin w.1) :
    lifted (family g f) w j = word ambient (matrix (newFrame n r M f w) w.1 n j) :=
  express (g := family g f) (fun i => express hm (differences r f) _ i) w.2.1 _ j

def faceBase (g : Fin r → Kˣ) (f : Fac) (j : ℕ) : K :=
  (groupRow g j : K) / (groupRow g f.2.2.2 : K)

variable {G : Subgroup Kˣ} {V : ℕ → AbsoluteValue K ℝ} {f : Fac} {cut : Poly}

theorem face_rows (hc : Isolates c z) (hs : σ α = z) (hf : FreeWords g)
    (face : SoundFace V x G (labels c (cleared r cut)).toFinset (groupRow g) f)
    (w : Witness) (hw : ∀ i, family g f i =
      word (lifted (family g f) w) (matrix w.2.2 f.2.1.length w.1 i)) :
    let s := cleared r cut
    Carries σ z (lifted (family g f) w) (Ready.restrict x f)
      (faceGrid c s f w) (fieldRow s α (highest c s)) (faceBase g f) := by
  intro s
  have sub := face.2.2.1.1
  refine ⟨⟨_,face.2.1⟩,?_,?_⟩
  · intro a ha b hb h
    exact distinct hf c cut (sub ha) (sub hb)
      (Units.val_inj.mp ((div_left_inj' (groupRow g f.2.2.2).ne_zero).mp h))
  intro a ha
  have ha' : a ∈ f.2.1 := List.mem_toFinset.mp ha
  obtain ⟨i,hi,he⟩ := pos_spec ha'
  have hrow : line (faceGrid c s f w) a =
      (List.ofFn (matrix w.2.2 f.2.1.length w.1 i),coefficients c s a) := by
    rw [faceGrid,line_spec ha',hi,projectRow_eq _ _ _ i]
  refine ⟨?_,(in_top hc hs s a).mp (sub ha),?_⟩
  · have hvec : vector (faceGrid c s f w) w.1 a = matrix w.2.2 f.2.1.length w.1 i := by
      funext j
      rw [vector,atAxis,hrow]
      simp [coord]
    rw [hvec,← hw,family_eq,he,Units.val_div_eq_div_val]
    rfl
  · rw [hrow]
    exact describes hc hs s a (sub ha)

theorem inherited (hm : ∀ i, g i = word ambient (matrix M r n i))
    (face : SoundFace V x G (labels c (cleared r cut)).toFinset (groupRow g) f)
    (w : Witness) :
    let y := Ready.restrict x f
    let b := lifted (family g f) w
    let H := G ⊓ kerPlace (V f.1)
    Detect V y.1.toFinset H ∧ (∀ j, b j ∈ H) ∧ (∀ j, V f.1 (b j : K) = 1) ∧
    (∀ j, b j = word ambient (matrix (newFrame n r M f w) w.1 n j)) ∧
    (∀ j ∈ y.1, j ∈ x.1) ∧ Drop (rank y) (rank x) := by
  intro y b H
  have hb (i) : family g f i ∈ H := by
    rw [family_eq]
    exact face.2.2.2.2 _ (List.mem_toFinset.mpr (List.get_mem _ _))
  have hm' (j) : b j ∈ H := word_mem _ _ hb _
  refine ⟨face.2.2.2.1,hm',fun j => (hm' j).2,frame_eq hm f w,?_,Prod.Lex.left _ _ ?_⟩
  · exact fun _ h => (List.mem_filter.mp h).1
  · change (Ready.restrict x f).1.toFinset.card < x.1.toFinset.card
    rw [Ready.erase]
    exact Finset.card_erase_lt_of_mem (List.mem_toFinset.mpr face.1)

theorem face_child [NumberField K] (hc : Isolates c z) (hs : σ α = z)
    (hg : Based z l σ g) (hf : FreeWords g) (hm : ∀ i, g i = word ambient (matrix M r n i))
    (hD : (minimal c).length = Module.finrank ℚ K + 1)
    (face : SoundFace V x G (labels c (cleared r cut)).toFinset (groupRow g) f) :
    let s := cleared r cut
    let y := Ready.restrict x f
    let H := G ⊓ kerPlace (V f.1)
    let P := fieldRow s α (highest c s)
    let a := faceBase g f
    ∃ out ∈ reframe (request c l n M s f), ∃ u : ℕ, ∃ b : Fin u → Kˣ,
      FreeWords b ∧ Based z out.1 σ b ∧ Carries σ z b y out.2.2 P a ∧
      Detect V y.1.toFinset H ∧ (∀ j, b j ∈ H) ∧ (∀ j, V f.1 (b j : K) = 1) ∧
      (∀ j, b j = word ambient (matrix out.2.1 u n j)) ∧
      (∀ j ∈ y.1, j ∈ x.1) ∧ Drop (rank y) (rank x) ∧
      ∀ m, FaceEvent V x (groupRow g) P f m ↔ small (V f.1) y P a m := by
  intro s y H P a
  obtain ⟨j,hj,hfree,hbased,he,_⟩ := rebase_spec σ g hf
    (matrix (differences r f) f.2.1.length r) hc (ratio_reads hc hg f) hD
  let w := decodeW j
  let b := lifted (family g f) w
  have hx := inherited hm face w
  obtain ⟨hd,hm',hu,hmat,hsub,hrank⟩ := hx
  refine ⟨_,Part.mem_map (reconstruct (request c l n M s f)) hj,w.1,b,hfree,hbased,
    face_rows hc hs hf face w he,hd,hm',hu,?_,hsub,hrank,fun _ => Iff.rfl⟩
  change ∀ i, b i = word ambient (matrix (newFrame n l.length M f w) w.1 n i)
  rw [hg.1]
  exact hmat

/- A parent carries the pre-translation grid and the literal answer.
The unchanged Ready nodes already retain the complete parent code. -/
abbrev Address := Bool × ℕ
abbrev Context := FieldCode × List Fr × Address × Frame
abbrev Memo := Context × Poly
abbrev Link := Bool × ℕ × ℕ
def cache (x : Node) (a : Context) (cut : Poly) : Node :=
  (x.1,x.2.1,x.2.2.1,Encodable.encode (a,cut))
def readNode (i : ℕ) := (Encodable.decode (α := Node) i).getD ([],[],0,0)
def readLink (x : Node) := (Encodable.decode (α := Link) x.2.2.2).getD (false,0,0)
def parent (x : Node) := readNode (readLink x).2.1
def memo (x : Node) := (Encodable.decode (α := Memo) (parent x).2.2.2).getD default
def saved (x : Node) := (memo x).1
def missing (s t : List ℕ) := firstOf (s.filter fun i => !(t.any (same i)))
def spending (x : Node) := missing (parent x).1 x.1
def recoverFac (x : Node) : Fac := (spending x,x.2.1,x.2.2.1,(readLink x).2.2)
def prior (x : Node) := (saved x).2.2.2
def childRequest (x : Node) := request (saved x).1 (prior x).1 (saved x).2.1.length
  (prior x).2.1 (cleared (prior x).1.length (memo x).2) (recoverFac x)
def atFace (x : Node) (a : Frame) : Context := ((saved x).1,(saved x).2.1,(false,spending x),a)
def atEuler (x : Node) : Context :=
  ((saved x).1,(saved x).2.1,(saved x).2.2.1,(prior x).1,(prior x).2.1,
    derived (parent x).2.1 (prior x).2.2 (prior x).1.length)
def restore (x : Node) : Part Context :=
  bif (readLink x).1 then Part.some (atEuler x)
  else Part.map (atFace x) (reframe (childRequest x))

theorem cache_prog : Prog cache := by
  have : Prog (@Encodable.encode Memo _) := fromComp Computable.encode
  have h : Prog cache := by unfold cache; code_proof
  exact h

theorem restore_partrec : Partrec restore := by
  have hr : Computable readNode := Computable.option_getD Computable.decode
    (Computable.const ([],[],0,0))
  have hl : Computable readLink := Computable.option_getD (Computable.decode.comp
    (Computable.snd.comp (Computable.snd.comp Computable.snd))) (Computable.const (false,0,0))
  have : Prog readNode := fromComp hr
  have : Prog readLink := fromComp hl
  have hp : Prog parent := by unfold parent; code_proof
  have hm : Computable memo := Computable.option_getD (Computable.decode.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (toComp hp))))) (Computable.const default)
  have : Prog memo := fromComp hm
  have : Prog saved := by unfold saved; code_proof
  have : Prog prior := by unfold prior; code_proof
  obtain ⟨_,_,hf,_,_,_,_,_,hd⟩ := grids_prog
  have : Prog missing := by unfold missing; code_proof
  have : Prog spending := by unfold spending; code_proof
  have : Prog recoverFac := by unfold recoverFac; code_proof
  have : Prog request := frames_prog.1
  have : Prog cleared := clear_prog
  have hq : Prog childRequest := by unfold childRequest; code_proof
  have ha : Prog atFace := by unfold atFace; code_proof
  have he : Prog atEuler := by unfold atEuler; code_proof
  exact Partrec.cond (Computable.fst.comp hl) (toComp he).partrec
    ((reframe_partrec.comp (toComp hq)).map (toComp₂ ha))

theorem spent {s : List ℕ} {a : ℕ} (h : a ∈ s) :
    missing s (s.filter (fun i => !(i == a))) = a := by
  let d := s.filter fun i => !((s.filter (fun j => !(j == a))).any (same i))
  have hh (i : ℕ) : i ∈ d ↔ i = a := by
    simp [d,same]
    constructor
    · rintro ⟨hi,hs⟩
      by_contra hn
      exact hs i hi hn rfl
    · rintro rfl
      exact ⟨h,fun j _ hn => Ne.symm hn⟩
  have hn : d.toFinset.Nonempty := ⟨a,List.mem_toFinset.mpr ((hh a).mpr rfl)⟩
  exact (hh _).mp (first_mem hn)

theorem euler_restore (x : Node) (a : Context) (cut : Poly) (e : List ℤ) :
    restore (diff (cache x a cut) e) = Part.some (a.1,a.2.1,a.2.2.1,a.2.2.2.1,
      a.2.2.2.2.1,derived x.2.1 a.2.2.2.2.2 a.2.2.2.1.length) := by
  simp only [restore,diff,readLink,cache,Encodable.encodek,Option.getD_some,Bool.cond_true,
    atEuler,saved,prior,memo,parent,readNode]

theorem face_restore (x : Node) (a : Context) (cut : Poly) (f : Fac) (hf : f.1 ∈ x.1) :
    restore (Ready.restrict (cache x a cut) f) =
      Part.map (fun out => (a.1,a.2.1,(false,f.1),out))
        (reframe (request a.1 a.2.2.2.1 a.2.1.length a.2.2.2.2.1
          (cleared a.2.2.2.1.length cut) f)) := by
  unfold restore atFace
  simp only [Ready.restrict,readLink,cache,Encodable.encodek,Option.getD_some,
    Bool.cond_false,saved,prior,memo,parent,readNode,childRequest,spending,recoverFac,
    spent hf,Prod.mk.eta]

end R31Successors57
