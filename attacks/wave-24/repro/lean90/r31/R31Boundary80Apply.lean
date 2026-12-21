import R31Boundary80

/-! Edge induction, the exact guarded reduction and a geometric example.
The T76 dependency is provisional throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Boundary80Apply
open R31Boundary80
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Arrangement68 R31Tail69
open R31Bridge71 (Label initial)
open R31Refine70 (Ray Cover)
open R31Frames72.Apply (SquareCase)
open R31Image68 (OnRoots)
open R31Apart76 (SingleShift)
open R31Apart76.Retained (Seeded RowsTest)
open scoped Classical



namespace Subdivision
open R31Bridge71
open R31Refine70 (Anchor valRow Pair exceptional ends)
open R31Frames72.Edge (Chart child independent openChart)
open R31Frames72.Descent (principal)
open R31Histories70 (affineParameters)
open R31Apart76.Retained (Regular Lost)
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ}
    {q : Request} {t : RingP K →+* F} {A : Subring F} {L : List (RingP K)}
    {M N : Ray → Label K q} {E H : Cover} {B C₀ : List (Rows K q)}
    {d : ℕ} {x : Fin d → F} {f : Ray → Option (Fin d)}

/-- A ray either carries one distinguished coordinate or has value one.
Unmarked parameters can still be active rays. -/
def value (f : Ray → Option (Fin d)) (x : Fin d → F) (r : Ray) :=
  (f r).elim 1 x

def slots (f : Ray → Option (Fin d)) : Prop :=
  ∀ r s i, f r = some i → f s = some i → r = s

def shift (f : Ray → Option (Fin d)) (a w r : Ray) :=
  if r = w then f a else if r = a then none else f r

theorem shiftSlots (s : slots f) (a w : Ray) : slots (shift f a w) := by
  intro r u i h g
  unfold shift at h g
  split_ifs at h g <;> first | contradiction | (subst_vars; rfl) | solve_by_elim

def marks (I : Fin d → Prop) (i j k : Fin d) := I k ∨ k = i ∧ I j

def avoids (x : Fin d → F) (I : Fin d → Prop) (D : Subring F) :=
  ∀ k, I k → (x k)⁻¹ ∈ D

theorem pull {i j : Fin d} (ne : i ≠ j) (nj : x j ≠ 0) (ni : x i ≠ 0)
    (I : Fin d → Prop) (D : Subring F) (old : ∀ k, x k ∈ D) (reg : x j / x i ∈ D) :
    avoids x I D ↔ avoids (child x i j) (marks I i j) D := by
  constructor
  · intro h k hit
    by_cases eq : k = j
    · subst k
      have hj : I j := hit.elim id (fun e => e.2)
      rw [child,ite_eq_left rfl,inv_div,div_eq_mul_inv]
      exact D.mul_mem (old _) (h j hj)
    rw [child,ite_eq_right eq]
    rcases hit with g|⟨rfl,g⟩
    · exact h k g
    have m := D.mul_mem reg (h j g)
    rwa [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ nj,one_mul] at m
  intro h k hit
  by_cases eq : k = j
  · subst k
    have a := h i (.inr ⟨rfl,hit⟩)
    have b := h j (.inl hit)
    rw [child,ite_eq_right ne] at a
    rw [child,ite_eq_left rfl,inv_div] at b
    have m := D.mul_mem b a
    rwa [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ ni,one_mul] at m
  simpa only [child,ite_eq_right eq] using h k (.inl hit)

/-- A test subring is closed under just those inversions present in the
target principal chart. This accounts for arbitrary retained pivots. -/
def test (t : RingP K →+* F) (A : Subring F) (x : Fin d → F) (D : Subring F) :=
  D ≤ A ∧ (∀ c, t (C c) ∈ D) ∧ (∀ i, x i ∈ D) ∧
    ∀ a ∈ D, a⁻¹ ∈ A → a⁻¹ ∈ D

def dataAt (t : RingP K →+* F) (A : Subring F) (M : Ray → Label K q)
    (B : List (Rows K q)) (x : Fin d → F) (f : Ray → Option (Fin d)) :=
  ∀ D, test t A x D → (∀ G ∈ B, single t D G) ∧ ∀ r, Shows t D (M r) (value f x r)

def stage [Algebra K F] (t : RingP K →+* F) (A : Subring F) (M : Ray → Label K q)
    (B : List (Rows K q)) :=
  ∃ (x : Fin (dimQ q) → F) (I : Fin (dimQ q) → Prop) (f : Ray → Option (Fin (dimQ q))),
    Function.Injective (aeval (R := K) x) ∧ (∀ i, x i ∈ A) ∧ slots f ∧
      (∀ D : Subring F, A ≤ D → (toric (rawX q t) D ↔ avoids x I D)) ∧
      dataAt t A M B x f

theorem memValue (f : Ray → Option (Fin d)) (m : ∀ i, x i ∈ A) (r : Ray) :
    value f x r ∈ A := by
  unfold value
  cases f r with
  | none => exact A.one_mem
  | some i => exact m i

theorem pass {y : Fin d → F} {a b w : Ray} {e : Pair} (wdef : w = exceptional E e)
    (dir : (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1))
    (old : dataAt t A M B x f) (sub : ∀ D, test t A y D → test t A x D)
    (isExc : value (shift f a w) y w = value f x a)
    (new : ∀ r, r ≠ w → value (shift f a w) y r =
      if r = a ∨ r = b then value f x r / value f x a else value f x r)
    (aw : a ≠ w) (bw : b ≠ w) :
    dataAt t A (R31Bridge71.next E e M) (B ++ [row (M e.1) (M e.2)]) y (shift f a w) := by
  intro D td
  obtain ⟨pack,sh⟩ := old D (sub _ td)
  have choice : value f x e.1 = value f x a ∨ value f x e.2 = value f x a :=
    dir.imp (fun h => by rw [h.1]) (fun h => by rw [h.1])
  have iff' (r : Ray) : r = a ∨ r = b ↔ r = e.1 ∨ r = e.2 := by
    rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact or_comm
  have upd (r) (n : r ≠ w) := (new r n).trans (if_congr (iff' r) rfl rfl)
  have left : e.1 ≠ w := by rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have right : e.2 ≠ w := by rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have get (r) (h : r ≠ w) (m : r = e.1 ∨ r = e.2) : value f x r / value f x a ∈ D := by
    have g := memValue (shift f a w) td.2.2.1 r
    rwa [upd r h,ite_eq_left m] at g
  obtain ⟨exc,p,s⟩ := newLabels (sh e.1) (sh e.2) choice
    (get _ left (.inl rfl)) (get _ right (.inr rfl))
  constructor
  · intro G hg
    rcases List.mem_append.mp hg with h|h
    · exact pack G h
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨u,g,_⟩ := exc
    exact ⟨_,g⟩
  intro r
  rw [R31Bridge71.next,← wdef]
  split
  · subst r;rw [isExc];exact exc
  next h =>
    rw [upd _ h]
    split
    next eq => rw [ite_eq_left (Or.inl eq),eq];exact p
    next n =>
      split
      next eq => rw [ite_eq_left (Or.inr eq),eq];exact s
      next k => rw [ite_eq_right (not_or.mpr ⟨n,k⟩)];exact sh r

theorem transport [Algebra K F] {e : Pair} (co : ∀ c, t (C c) ∈ A)
    (h : stage t A M B) {n : ℕ} (he : e ∈ R31Refine70.corners E n)
    (anch : Anchor (valRow q (row (M e.1) (M e.2)) t) (row (M e.1) (M e.2)).length A) :
    stage t A (R31Bridge71.next E e M) (B ++ [row (M e.1) (M e.2)]) := by
  obtain ⟨x,I,f,inj,m,s,supp,data⟩ := h
  have nz (i) : x i ≠ 0 := fun hz => X_ne_zero i (inj (by rw [aeval_X,hz,map_zero]))
  have sh := (data A ⟨le_rfl,co,m,fun _ _ h => h⟩).2
  let w := exceptional E e
  obtain ⟨U,mem,⟨a₁,a₂⟩,_⟩ := R31Refine70.cornersIff.mp he
  have l : e.1 ≠ w := fun h => R31Refine70.freshRay mem (h ▸ a₁)
  have r : e.2 ≠ w := fun h => R31Refine70.freshRay mem (h ▸ a₂)
  have diff : e.1 ≠ e.2 := by
    obtain ⟨hl,hr⟩ := ends he
    intro eq;rw [eq] at hl;exact lt_asymm hl hr
  let dir := fun a b => (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)
  have pick : ∃ a b, dir a b ∧
      (f a = none ∨ ∃ i j, f a = some i ∧ f b = some j ∧ x j / x i ∈ A) := by
    cases ha : f e.1 with
    | none => exact ⟨_,_,.inl ⟨rfl,rfl⟩,.inl ha⟩
    | some i =>
      cases hb : f e.2 with
      | none => exact ⟨_,_,.inr ⟨rfl,rfl⟩,.inl hb⟩
      | some j =>
        obtain ⟨k,hk,nk,inR⟩ := anch
        rcases ratioCharts (sh e.1) (sh e.2) (k := k) ⟨hk,nk⟩ with
          ⟨_,_,_,op⟩|⟨_,_,_,op⟩
        · exact ⟨_,_,.inl ⟨rfl,rfl⟩,.inr ⟨i,j,ha,hb,
            by simpa [value,ha,hb] using ((op A le_rfl).mp inR).1⟩⟩
        exact ⟨_,_,.inr ⟨rfl,rfl⟩,.inr ⟨j,i,hb,ha,
          by simpa [value,ha,hb] using ((op A le_rfl).mp inR).1⟩⟩
  obtain ⟨a,b,ab,opt⟩ := pick
  have aw : a ≠ w := ab.elim (fun h => h.1.symm ▸ l) (fun h => h.1.symm ▸ r)
  have bw : b ≠ w := ab.elim (fun h => h.2.symm ▸ r) (fun h => h.2.symm ▸ l)
  rcases opt with idle|⟨i,j,ha,hb,reg⟩
  · refine ⟨x,I,shift f a w,inj,m,shiftSlots s _ _,supp,
      pass (w := w) rfl ab data (fun _ g => g) ?_ ?_ aw bw⟩
    · simp [shift,value]
    intro u nw
    by_cases ua : u = a
    · subst u;simp [value,shift,aw,idle]
    simp [value,shift,nw,ua,idle]
  have ne : i ≠ j := by
    intro eq
    have u := s a b j (eq ▸ ha) hb
    rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact diff u
    exact diff u.symm
  let y := child x i j
  have my (k) : y k ∈ A := by
    unfold y child
    split
    · exact reg
    exact m _
  have sub (D) (td : test t A y D) : test t A x D := by
    refine ⟨td.1,td.2.1,?_,td.2.2.2⟩
    intro k
    by_cases eq : k = j
    · subst k
      have a' := D.mul_mem (td.2.2.1 j) (td.2.2.1 i)
      simpa only [y,child,ite_true,ite_eq_right ne,div_mul_cancel₀ _ (nz i)] using a'
    simpa only [y,child,ite_eq_right eq] using td.2.2.1 k
  refine ⟨y,marks I i j,shift f a w,independent inj ne,my,shiftSlots s _ _,
    fun D le => (supp D le).trans (pull ne (nz j) (nz i) I D (fun k => le (m k)) (le reg)),
    pass (w := w) rfl ab data sub ?_ ?_ aw bw⟩
  · simp [shift,value,ha,y,child,ne]
  intro u nw
  by_cases ua : u = a
  · subst u;simp [value,shift,aw,ha,nz]
  by_cases ub : u = b
  · subst u;simp [value,shift,bw,ua,ha,hb,y,child]
  cases h : f u with
  | none => simp [value,shift,nw,ua,ub,h]
  | some k =>
    have kj : k ≠ j := fun eq => ub (s u b j (eq ▸ h) hb)
    simp [value,shift,nw,ua,ub,h,y,child,kj]

theorem run [Algebra K F] (co : ∀ c, t (C c) ∈ A)
    (built : Built H M C₀ E B N)
    (anc : ∀ G ∈ B, Anchor (valRow q G t) G.length A)
    (base : stage t A M C₀) : stage t A N B := by
  induction built with
  | start => exact base
  | step _ he ih =>
    exact transport co (ih (fun G h => anc G (List.mem_append_left _ h))) he.1
      (anc _ (List.mem_append_right _ List.mem_cons_self))

theorem markedChart [Algebra K F] (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (co : ∀ c, algebraMap K F c = t (C c))
    {y : Fin (dimQ q) → F} {I : Fin (dimQ q) → Prop} (c : Chart K A y)
    (eq : ∀ D : Subring F, A ≤ D → (toric (rawX q t) D ↔ avoids y I D)) :
    Regular q t A := by
  obtain ⟨alg,f,h,val,op⟩ := openChart c
  have ny : ∀ i, y i ≠ 0 := fun i e => X_ne_zero i (c.1 (by rw [aeval_X,e,map_zero]))
  let S : Set (Small K (dimQ q)) := {a | ∃ i, I i ∧ X i = a}
  refine ⟨alg,fun a => (h a).trans (co a),R31Resolve71.openCrosses op S _ ?_ ?_⟩
  · intro P pr
    have test (i) : (y i)⁻¹ ∈ atContraction A P ↔ f (X i) ∉ P := by
      rw [← val]
      exact invLocal P _ (by rw [val];exact ny _)
    have both := (toricTest hc ker P).trans (eq _ (enterAt A P))
    constructor
    · intro lost
      by_contra none
      apply both.mpr _ lost
      exact fun i hi => (test i).mpr (fun m => none ⟨_,⟨i,hi,rfl⟩,m⟩)
    rintro ⟨_,⟨i,hi,rfl⟩,hit⟩
    by_contra no
    exact (test i).mp (both.mp no i hi) hit
  intro k _ r
  refine ⟨X,Finset.univ.filter (fun i => I i ∧ r (X i) = 0),
    affineParameters (AlgEquiv.refl (R := K) (A₁ := Small K (dimQ q))) r,?_⟩
  intro a
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,z⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,z⟩,rfl⟩
  rintro ⟨i,h',rfl⟩
  exact ⟨⟨i,(Finset.mem_filter.mp h').2.1,rfl⟩,(Finset.mem_filter.mp h').2.2⟩

/-- Only an initial packet presentation is needed. No individual later
edge chart, terminal chart or regularity witness is assumed. -/
theorem fromInitial [Algebra K F] (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (co : ∀ c, algebraMap K F c = t (C c))
    (seed : Seeded q L M E B α)
    {j : ℕ} (v : R31Refine70.valid q (work q L B) j t)
    (e : retained q (work q L B) j t) :
    let W := principal (retained q (work q L B) j t) (e:F)
    stage t W M (initial q L) → Regular q t W := by
  intro W base
  have inc : retained q (work q L B) j t ≤ W := le_sup_left
  have p := retainedLe.mp inc
  obtain ⟨N,built,_⟩ := seed.2.2.2.2.2.1
  have anc := (anchorsOfGrow (H := startRows q L) (B := B) v p.2).2
  obtain ⟨x,I,f,inj,m,_,eq,data⟩ := run p.1 built anc base
  refine markedChart hc ker co (y := x) ⟨inj,fun c => by rw [co];exact p.1 _,m,?_⟩ eq
  intro D cd xd cl
  have const (a) : t (C a) ∈ D := by rw [← co];exact cd a
  apply contain v e D const cl
  have all := (data (D ⊓ W) ⟨inf_le_right,fun a => ⟨const a,p.1 a⟩,fun i => ⟨xd i,m i⟩,
    fun a h k => ⟨cl a h.1 k,k⟩⟩).1
  have st : startRows q L ∈ B := containsStart built
    (List.mem_map.mpr ⟨_,List.mem_sublists.mpr (List.Sublist.refl _),rfl⟩)
  exact gather (all _ st) all


variable {b p : RingP K}
theorem positioned [Algebra K F] (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (co : ∀ c, algebraMap K F c = t (C c))
    (l : Fin (dimQ q)) (hl : l.val = dimQ q-1)
    (hb : b ∈ axes K (dimQ q-1)) :
    ∃ y : Fin (dimQ q) → F, Function.Injective (aeval (R := K) y) ∧
      (∀ D, toric (rawX q t) D ↔ toric y D) ∧
      y l = t (fibreX K q) / t b ^ degreeP (graphP q) ∧
      (∀ D : Subring F, (∀ i, i ≠ l → y i ∈ D) ↔ ∀ a ∈ axes K (dimQ q-1), t a / t b ∈ D) ∧
      (∀ k, k ≠ l → ∃ a ∈ axes K (dimQ q-1), y k = t a / t b) ∧
      ∀ a ∈ axes K (dimQ q-1), a ≠ b → ∃ k, k ≠ l ∧ y k = t a / t b := by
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
  · refine ⟨x,inj,fun _ => Iff.rfl,by simp [x,rawX,hl,fibreX],?_,?_,?_⟩
    case refine_2 =>
      exact fun k hk => ⟨_,ix k hk,by simp [x,rawX]⟩
    case refine_3 =>
      intro a ha ne
      obtain ⟨i,m,rfl⟩ := List.mem_map.mp ((List.mem_cons.mp ha).resolve_left ne)
      have hi := List.mem_range.mp m
      exact ⟨⟨i,by omega⟩,by intro eq;have := congrArg Fin.val eq;dsimp at this;omega,
        by simp [x,rawX]⟩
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
    by simp [swapX,lp,x,rawX,hl,fibreX,p,w],?_,?_,?_⟩
  case refine_2 =>
    intro k hk
    by_cases e : k = p
    · exact ⟨1,List.mem_cons_self,by simp [e,swapX,x,rawX,p]⟩
    exact ⟨_,ix k hk,by simp [swapX,e,x,rawX,w,hk];rfl⟩
  case refine_3 =>
    intro a ha ne
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨p,lp.symm,by simp [swapX,x,rawX,p]⟩
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp ha
    have hi := List.mem_range.mp m
    let k : Fin (dimQ q) := ⟨i,by omega⟩
    have kl : k ≠ l := by intro e;have := congrArg Fin.val e;dsimp [k] at this;omega
    have kp : k ≠ p := fun eq => ne (congrArg (fun a : Fin (dimQ q) => X a.val) eq)
    exact ⟨k,kl,by simp [swapX,kp,x,rawX,w,kl];rfl⟩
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


def replaceAt (x : Fin d → F) (i : Fin d) (u : F) (j : Fin d) := if j = i then u else x j

theorem linearSwap [Algebra K F] {l : Fin d} (inj : Function.Injective (aeval (R := K) x))
    (co : ∀ c, algebraMap K F c = t (C c)) {u : F} (nc : ∀ a, u ≠ t (C a))
    (expr : ∃ (a : K) (c : Fin d → K), c l = 0 ∧
      u = t (C a) + ∑ k, t (C (c k)) * x k) :
    ∃ i, i ≠ l ∧ Function.Injective (aeval (R := K) (replaceAt x i u)) ∧
      ∀ D : Subring F, (∀ a, t (C a) ∈ D) → ((∀ k, replaceAt x i u k ∈ D) ↔ ∀ k, x k ∈ D) := by
  obtain ⟨a,c,zero,eq⟩ := expr
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact nc a (by simpa [h] using eq)
  let J := Finset.univ.erase i
  let v : Small K d := C a + ∑ k ∈ J, C (c k) * X k
  let g : Small K d := v + C (c i) * X i
  let y := replaceAt x i u
  have split : u = (t (C a) + ∑ k ∈ J, t (C (c k)) * x k) + t (C (c i)) * x i := by
    rw [eq,add_assoc,Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have gv : aeval x g = u := by
    rw [split]
    simp [g,v,co]
  let z := fun k => if k = i then g else (X k : Small K d)
  let z' := fun k => if k = i then C (c i)⁻¹ * (X i - v) else (X k : Small K d)
  have fix : aeval z' v = v := by
    simp only [v,map_add,map_sum,map_mul,aeval_C,aeval_X]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp [z',(Finset.mem_erase.mp hk).1]
  have back : (aeval z').comp (aeval z) = AlgHom.id K (Small K d) := by
    ext k : 1
    by_cases h : k = i
    · subst k
      simp only [AlgHom.comp_apply,aeval_X,z,ite_true,g,map_add,fix,map_mul,aeval_C,z',AlgHom.id_apply]
      change v + C (c i) * (C (c i)⁻¹ * (X i - v)) = X i
      rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hi,map_one,one_mul]
      ring
    simp [z,z',h]
  have comp : (aeval x).comp (aeval z) = aeval y := by
    ext k
    by_cases h : k = i <;> simp [h,z,y,replaceAt,gv]
  refine ⟨i,fun h => hi (h.symm ▸ zero),?_,?_⟩
  · change Function.Injective (aeval (R := K) y)
    rw [← comp]
    intro f g e
    have e' : aeval z f = aeval z g := inj e
    simpa only [← AlgHom.comp_apply,back,AlgHom.id_apply] using congrArg (aeval z') e'
  intro D cd
  constructor
  · intro m k
    by_cases h : k = i
    · subst k
      have mv : t (C a) + ∑ k ∈ J, t (C (c k)) * x k ∈ D := by
        exact D.add_mem (cd a) (D.sum_mem (fun k hk => D.mul_mem (cd _)
          (by simpa [replaceAt,(Finset.mem_erase.mp hk).1] using m k)))
      have mu : u ∈ D := by simpa [replaceAt] using m i
      have out := D.mul_mem (cd (c i)⁻¹) (D.sub_mem mu mv)
      rwa [split,add_sub_cancel_left,← mul_assoc,← map_mul,← map_mul,inv_mul_cancel₀ hi,
        map_one,map_one,one_mul] at out
    simpa [replaceAt,h] using m k
  intro m k
  by_cases h : k = i
  · rw [replaceAt,ite_eq_left h,eq]
    exact D.add_mem (cd _) (D.sum_mem fun _ _ => D.mul_mem (cd _) (m _))
  simpa [replaceAt,h] using m k

theorem express {l : Fin (dimQ q)} {y : Fin (dimQ q) → F} (nb : t b ≠ 0)
    (pos : ∀ a ∈ axes K (dimQ q-1), a ≠ b → ∃ k, k ≠ l ∧ y k = t a / t b)
    (hp : p ∈ linearSpace K (dimQ q-1)) :
    ∃ (a : K) (c : Fin (dimQ q) → K), c l = 0 ∧
      t p / t b = t (C a) + ∑ k, t (C (c k)) * y k := by
  induction hp using Submodule.span_induction with
  | mem a ha =>
    by_cases h : a = b
    · exact ⟨1,fun _ => 0,rfl,by simp [h,div_self nb]⟩
    obtain ⟨i,hi,eq⟩ := pos a ha h
    exact ⟨0,fun k => if k = i then 1 else 0,by simp [hi.symm],
      by simp [apply_ite,ite_mul,eq]⟩
  | zero => exact ⟨0,fun _ => 0,rfl,by simp⟩
  | add a b _ _ h g =>
    obtain ⟨s,c,n,h⟩ := h
    obtain ⟨r,d,m,g⟩ := g
    refine ⟨s+r,fun i => c i + d i,by simp [n,m],?_⟩
    simp only [map_add,add_div,h,g,add_mul,Finset.sum_add_distrib]
    ring
  | smul c a _ h =>
    obtain ⟨s,d,n,h⟩ := h
    refine ⟨c*s,fun i => c*d i,by simp [n],?_⟩
    simp only [smul_eq_C_mul,map_mul,mul_div_assoc,h,mul_add,Finset.mul_sum,mul_assoc]

def axisList (q : Request) (L : List (RingP K)) := axes K (dimQ q-1) ++ L

def proportional (a p : RingP K) := ∃ c : K, c ≠ 0 ∧ a = C c * p

def preferred (q : Request) (p : RingP K) :=
  p ∉ axes K (dimQ q-1) → ∀ a ∈ axes K (dimQ q-1), ¬ proportional a p

def pairBasis [Algebra K F] (q : Request) (t : RingP K →+* F) (A : Subring F)
    (b p : RingP K) (x : Fin (dimQ q) → F) (i l : Fin (dimQ q)) (I : Fin (dimQ q) → Prop) :=
  i ≠ l ∧ Function.Injective (aeval (R := K) x) ∧
    x i = t p / t b ∧ x l = t (fibreX K q) / t b ^ degreeP (graphP q) ∧
    (∀ D : Subring F, (∀ c, t (C c) ∈ D) → ((∀ k, x k ∈ D) ↔ flat q t b D)) ∧
    ∀ D : Subring F, A ≤ D → (toric (rawX q t) D ↔ avoids x I D)

theorem preparePair [Algebra K F] (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (co : ∀ c, algebraMap K F c = t (C c))
    (sl : splitList α q L) (hp : p ∈ axisList q L) (hb : b ∈ axes K (dimQ q-1))
    (nb : t b ≠ 0) (hd : 0 < dimQ q) (nc : ∀ a, t p / t b ≠ t (C a))
    (fin : flat q t b A)
    (pref : preferred q p) (unit : ∀ a ∈ axisList q L, ¬ proportional a p → (t a / t b)⁻¹ ∈ A) :
    ∃ x i l I, pairBasis q t A b p x i l I := by
  let l : Fin (dimQ q) := ⟨dimQ q-1,by omega⟩
  obtain ⟨y,inj,eq,tau,ax,coord,pos⟩ := positioned hc ker co l rfl hb
  have all (D : Subring F) : (∀ k, y k ∈ D) ↔ flat q t b D := by
    rw [flat,← tau,← ax]
    exact ⟨fun h => ⟨fun i _ => h i,h l⟩,fun h i => by
      by_cases a : i = l
      · exact a.symm ▸ h.2
      exact h.1 i a⟩
  have m := (all A).mpr fin
  by_cases h : p ∈ axes K (dimQ q-1)
  · obtain ⟨i,il,pi⟩ := pos p h (by intro e;apply nc 1;rw [e,div_self nb,map_one,map_one])
    refine ⟨y,i,l,fun _ => True,il,inj,pi,tau,fun D _ => all D,?_⟩
    intro D le
    rw [eq]
    exact ⟨fun g k _ => (g k).2,fun g k => ⟨le (m k),g k trivial⟩⟩
  obtain ⟨i,il,ind,law⟩ := linearSwap inj co nc (express nb pos (allForms sl hp))
  refine ⟨_,i,l,fun k => k = l,il,ind,by simp [replaceAt],by simp [replaceAt,il.symm,tau],
    fun D cd => (law D cd).trans (all D),?_⟩
  intro D le
  rw [eq]
  have inv (k) (kl : k ≠ l) : (y k)⁻¹ ∈ D := by
    obtain ⟨a,ha,hit⟩ := coord k kl
    rw [hit]
    exact le (unit a (List.mem_append_left _ ha) (pref h a ha))
  exact ⟨fun g k e => by subst k;simpa [replaceAt,il.symm] using (g l).2,
    fun g k => ⟨le (m k),by
      by_cases e : k = l
      · subst k;simpa [replaceAt,il.symm] using g l rfl
      exact inv k e⟩⟩


theorem evalNZ [Algebra K F] (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (co : ∀ c, algebraMap K F c = t (C c))
    (sl : splitList α q L) (ne : L.prod ≠ 0) (hd : 0 < dimQ q) (hp : p ∈ axisList q L) :
    t p ≠ 0 := by
  have expr (u) (m : u ∈ linearSpace K (dimQ q-1)) :
      ∃ g : Small K (dimQ q), rename Fin.val g = u ∧ aeval (rawX q t) g = t u := by
    induction m using Submodule.span_induction with
    | mem a ha =>
      rcases List.mem_cons.mp ha with rfl|m
      · exact ⟨1,by simp⟩
      obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
      have := List.mem_range.mp h
      exact ⟨X ⟨i,by omega⟩,by simp [rawX]⟩
    | zero => exact ⟨0,by simp⟩
    | add a b _ _ h k =>
      obtain ⟨g,r,s⟩ := h
      obtain ⟨f,o,w⟩ := k
      exact ⟨g+f,by simp [r,s,o,w]⟩
    | smul c a _ h =>
      obtain ⟨g,r,s⟩ := h
      exact ⟨C c * g,by simp [r,s,smul_eq_C_mul,co]⟩
  obtain ⟨g,e,h⟩ := expr _ (allForms sl hp)
  let l : Fin (dimQ q) := ⟨0,hd⟩
  have inj := R31Apart76.faithful hc rfl ker co l 0
  rw [show R31Apart76.moved t l (0:K) = rawX q t by funext i;simp [R31Apart76.moved,R31Roots72.dx,rawX]] at inj
  intro n
  have z : g = 0 := inj (by rw [h,n,map_zero])
  rw [z,map_zero] at e
  apply properForms sl ne hp
  rw [← e]
  intro y hy
  exact ⟨hy.1,by simp [lin]⟩

open R31Refine70 (flats ordersAt Cell arrangement mon)
def flatRay (q : Request) (L : List (RingP K)) (p : RingP K) : Ray :=
  let Z := locus (dimQ q-1) [p]
  ((flats (dimQ q-1) L).toList.idxOf Z + 1,ordersAt q L Z)

theorem notZero (q : Request) (L : List (RingP K)) (p : RingP K) : flatRay q L p ≠ zeroRay := by
  simp [flatRay,zeroRay]

/-- On a lone passing hyperplane the actual packet equations reduce to
the two generators of the first blow-up, in either orientation. -/
theorem packetPairData (ac : R31Centres67.Actual α q) (sl : splitList α q L)
    (ne : L.prod ≠ 0) (seed : Seed q L M) (live : t (ground K q) ≠ 0)
    (hp : p ∈ axisList q L) (hb : b ∈ axes K (dimQ q-1)) (nb : t b ≠ 0)
    (nonempty : (locus (dimQ q-1) [p]).Nonempty)
    (separate : ∀ a ∈ axisList q L, ¬ proportional a p → ¬ locus (dimQ q-1) [p] ⊆ locus (dimQ q-1) [a])
    (nonvanish : ∀ a ∈ axisList q L, t a ≠ 0)
    (cd : ∀ c, t (C c) ∈ A) (fin : flat q t b A)
    (units : ∀ a ∈ axisList q L, ¬ proportional a p → (t a / t b)⁻¹ ∈ A)
    (z : Ray → A) (off : ∀ r ∉ ({zeroRay,flatRay q L p} : Cell), z r = 1)
    (nz : ∀ r, (z r:F) ≠ 0)
    (tau : t (fibreX K q) / t b ^ degreeP (graphP q) = (z zeroRay:F)*(z (flatRay q L p):F))
    (orient : t p / t b = (z (flatRay q L p):F) ∨
      (z zeroRay = 1 ∧ (t p / t b) / (z (flatRay q L p):F) ∈ A)) :
    (∀ G ∈ initial q L, single t A G) ∧ ∀ r, Shows t A (M r) (z r:F) := by
  let r := flatRay q L p
  let U : Cell := {zeroRay,r}
  let Y := locus (dimQ q-1) [p]
  have mem : Y ∈ flats (dimQ q-1) L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨[p],
      List.mem_toFinset.mpr (List.mem_sublists.mpr (List.singleton_sublist.mpr hp)),rfl⟩,nonempty,?_⟩
    exact fun e => properForms sl ne hp e.ge
  have cell : U ∈ arrangement q L := by
    refine Finset.mem_image.mpr ⟨{Y},by simp;exact mem,?_⟩
    simp only [Finset.image_singleton];rfl
  have diff : r ≠ zeroRay := notZero q L p
  obtain ⟨s,eq⟩ := normalizedForms t cd b fin.1
  have scale (a) (ha : a ∈ axisList q L) := eq a (allForms sl ha)
  have u (a) (ha : a ∈ axisList q L) (h : ¬ proportional a p) : IsUnit (s a) :=
    IsUnit.of_mul_eq_one (⟨_,units a ha h⟩ : A)
      (Subtype.ext (by
        change (s a:F) * (t a / t b)⁻¹ = (1:F)
        rw [scale a ha,mul_inv_cancel₀ (div_ne_zero (nonvanish a ha) nb)]))
  have inv := fin.1 1 List.mem_cons_self
  rw [map_one,one_div] at inv
  let h : A := ⟨_,inv⟩
  let v : A := ⟨_,fin.2⟩
  let passes := fun j a => j = r ∧ Y ⊆ locus (dimQ q-1) [a]
  have patch : Nonempty (LinearPatch q L t U z) := by
    refine ⟨⟨h,inv_ne_zero nb,v,?_,live,s,?_,⟨b,hb,?_⟩,?_,passes,?_,?_,?_,off,nz,
      fun _ ha => properForms sl ne ha,cell⟩⟩
    · change _ / _ = _ * (t b)⁻¹ ^ _
      rw [inv_pow,div_eq_mul_inv]
    · intro a ha
      rw [scale _ ha,div_eq_mul_inv]
    · exact Subtype.ext (by rw [eq _ (Submodule.subset_span hb),div_self nb,Subring.coe_one])
    · intro a ha deg
      have e := totalDegree_eq_zero_iff_eq_C.mp deg
      have n : a.coeff 0 ≠ 0 := by
        intro g
        rw [g,map_zero] at e
        exact ne (List.prod_eq_zero (e ▸ ha))
      refine ⟨⟨_,cd (a.coeff 0)⟩,IsUnit.of_mul_eq_one (⟨_,cd (a.coeff 0)⁻¹⟩ : A) ?_,congrArg t e.symm⟩
      apply Subtype.ext
      change t (C _) * t (C _) = (1:F)
      rw [← map_mul,← map_mul,mul_inv_cancel₀ n,map_one,map_one]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact .inl ⟨rfl,fun _ hit => diff hit.1.symm⟩
      obtain rfl := Finset.mem_singleton.mp hj
      exact .inr ⟨Y,mem,rfl,fun _ => ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩⟩
    · have vt : v = z zeroRay * z r := Subtype.ext tau
      simp [U,R31Refine70.mon,diff.symm,vt]
    intro a ha
    by_cases e : proportional a p
    · obtain ⟨k,nk,ek⟩ := e
      have through : Y ⊆ locus (dimQ q-1) [a] := by
        intro y hy
        refine ⟨hy.1,?_⟩
        intro x hx
        obtain rfl := List.mem_singleton.mp hx
        have m := hy.2 p List.mem_cons_self
        rw [ek,lin,map_mul,map_mul,eval_C,eval_C]
        unfold lin at m
        linear_combination k*m
      have prod : mon U (multiplicity passes [a]) z = z r := by
        simp [U,R31Refine70.mon,R31Bridge71.multiplicity,passes,diff.symm,through]
      let c := (⟨_,cd k⟩ : A)
      have cu : IsUnit c := by
        refine IsUnit.of_mul_eq_one (⟨_,cd k⁻¹⟩ : A) (Subtype.ext ?_)
        change t (C k)*t (C k⁻¹) = (1:F)
        rw [← map_mul,← map_mul,mul_inv_cancel₀ nk,map_one,map_one]
      have mul : s a = c*s p := by
        apply Subtype.ext
        rw [scale a ha,Subring.coe_mul,scale p hp,ek,map_mul,mul_div_assoc]
      rw [prod,mul,Ideal.span_insert,Ideal.span_singleton_mul_left_unit cu,← Ideal.span_insert]
      rcases orient with eqp|⟨one,reg⟩
      · rw [show s p = z r from Subtype.ext ((scale p hp).trans eqp)]
      have ev : v = z r := Subtype.ext (by rw [show (v:F) = _ from tau,one,Subring.coe_one,one_mul])
      have dv : s p ∈ Ideal.span {v} := by
        rw [Ideal.mem_span_singleton]
        refine ⟨⟨_,reg⟩,Subtype.ext ?_⟩
        rw [scale _ hp,Subring.coe_mul,ev]
        exact (mul_div_cancel₀ _ (nz r)).symm
      rw [ev] at dv ⊢
      rw [Ideal.span_insert,sup_eq_left.mpr (Ideal.span_singleton_le_iff_mem _ |>.mpr dv),
        Ideal.span_insert,sup_idem]
    have miss := separate _ ha e
    have prod : mon U (multiplicity passes [a]) z = 1 := by
      simp [U,R31Refine70.mon,R31Bridge71.multiplicity,passes,show ¬ Y ⊆ locus (dimQ q-1) [a] from miss]
    rw [prod,Ideal.span_insert,Ideal.span_singleton_eq_top.mpr (u _ ha e),
      Ideal.span_insert,Ideal.span_singleton_eq_top.mpr isUnit_one]
  obtain ⟨d⟩ := patch
  refine ⟨?_,(seed t A U cell z (packetFromLinear d sl ac)).1⟩
  intro G g
  obtain ⟨Z,hz,rfl⟩ := List.mem_map.mp g
  have sub := (List.mem_sublists.mp hz).subset
  refine ⟨_,packetFromSpan d sl ac sub ?_ (flatIdeals d Z sub)⟩
  rw [← Subring.subtype_apply,map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => d.nonzero _


theorem pairStage [Algebra K F] (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (co : ∀ c, algebraMap K F c = t (C c))
    (ac : R31Centres67.Actual α q) (sl : splitList α q L) (ne : L.prod ≠ 0)
    (seed : Seed q L M) (hp : p ∈ axisList q L) (hb : b ∈ axes K (dimQ q-1))
    (nb : t b ≠ 0) (nc : ∀ a, t p / t b ≠ t (C a))
    (pref : preferred q p) (nonempty : (locus (dimQ q-1) [p]).Nonempty)
    (separate : ∀ a ∈ axisList q L, ¬ proportional a p → ¬ locus (dimQ q-1) [p] ⊆ locus (dimQ q-1) [a])
    (cd : ∀ c, t (C c) ∈ A) (fin : flat q t b A)
    (units : ∀ a ∈ axisList q L, ¬ proportional a p → (t a / t b)⁻¹ ∈ A)
    (anc : Anchor (valRow q (packet q [p]) t) (packet q [p]).length A) :
    stage t A M (initial q L) := by
  have hd : 0 < dimQ q := by have := ac.1;omega
  have nonvanish (a) (ha : a ∈ axisList q L) := evalNZ hc ker co sl ne hd ha
  obtain ⟨x,i,l,I,il,inj,pi,tau,basis,eq⟩ := preparePair hc ker co sl hp hb nb hd nc fin pref units
  have mx := (basis A cd).mpr fin
  have nx (k) : x k ≠ 0 := fun e => X_ne_zero k (inj (by rw [aeval_X,e,map_zero]))
  let r := flatRay q L p
  have diff : r ≠ zeroRay := notZero q L p
  have lift (a c : Fin (dimQ q)) (ac' : a ≠ c) (reg : x c / x a ∈ A)
      (f : Ray → Option (Fin (dimQ q))) (slot : slots f)
      (off : ∀ u ∉ ({zeroRay,r} : Cell), f u = none)
      (formula : x l = value f (child x a c) zeroRay * value f (child x a c) r)
      (how : x i = value f (child x a c) r ∨
        (value f (child x a c) zeroRay = 1 ∧
          ∀ D : Subring F, (∀ k, child x a c k ∈ D) → x i / value f (child x a c) r ∈ D)) :
      stage t A M (initial q L) := by
    let y := child x a c
    have my (k) : y k ∈ A := by
      unfold y child
      split
      · exact reg
      exact mx _
    have ind : Function.Injective (aeval (R := K) y) := independent inj ac'
    refine ⟨y,marks I a c,f,ind,my,slot,
      fun D le => (eq D le).trans (pull ac' (nx c) (nx a) _ D (fun k => le (mx k)) (le reg)),?_⟩
    intro D td
    have xd (k) : x k ∈ D := by
      by_cases h : k = c
      · subst k
        simpa only [y,child,ite_true,ite_eq_right ac',div_mul_cancel₀ _ (nx a)] using
          D.mul_mem (td.2.2.1 c) (td.2.2.1 a)
      simpa only [y,child,ite_eq_right h] using td.2.2.1 k
    have fd := (basis D td.2.1).mp xd
    obtain ⟨s,sc⟩ := normalizedForms t td.2.1 b fd.1
    let z := fun u => (⟨_,memValue f td.2.2.1 u⟩ : D)
    refine packetPairData ac sl ne seed (live hc ker ac).1 hp hb nb nonempty separate
      nonvanish td.2.1 fd ?_ z ?_ ?_ (tau.symm.trans formula) ?_
    · intro g hg h
      apply td.2.2.2 _ _ (units _ hg h)
      rw [← sc g (allForms sl hg)];exact (s g).property
    · intro u hu
      apply Subtype.ext
      change value f y u = (1:F)
      simp [value,off u hu]
    · intro u
      change value f y u ≠ 0
      unfold value
      cases f u with
      | none => exact one_ne_zero
      | some k => exact fun e => X_ne_zero k (ind (by rw [aeval_X,show y k = 0 from e,map_zero]))
    rcases how with h|⟨h,g⟩
    · exact .inl (pi.symm.trans h)
    exact .inr ⟨Subtype.ext h,by rw [← pi];exact g D td.2.2.1⟩
  obtain ⟨u,hu,_,div⟩ := dressedChoice ac hb nb fin.1
    (readAnchor sl ((List.singleton_sublist.mpr hp).subset) anc)
  have order : x l / x i ∈ A ∨ x i / x l ∈ A := by
    rw [pi,tau]
    rcases hu with rfl|⟨a,ha,rfl⟩
    · exact .inr (div _ (.inr ⟨p,List.mem_cons_self,rfl⟩))
    obtain rfl := List.mem_singleton.mp ha
    exact .inl (div _ (.inl rfl))
  rcases order with reg|reg
  · let f := fun u => if u = r then some i else if u = zeroRay then some l else none
    refine lift i l il reg f ?_ ?_ ?_ (.inl ?_)
    · intro u v k h g
      unfold f at h g
      split_ifs at h g <;> simp_all only [Option.some.injEq] <;> grind
    · intro u m
      simp at m
      simp [f,m.1,m.2]
    · simp [value,f,diff.symm,child,il,div_mul_cancel₀ _ (nx i)]
    simp [value,f,child,il]
  let f := fun u => if u = r then some l else none
  refine lift l i il.symm reg f ?_ ?_ ?_ (.inr ⟨?_,?_⟩)
  · intro u v k h g
    unfold f at h g
    split_ifs at h g;grind
  · intro u m
    simp at m
    simp [f,m.2]
  · simp [value,f,diff.symm,child,il.symm]
  · simp [value,f,diff.symm]
  intro D m
  simpa [value,f,child,il.symm] using m i

theorem lone (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (ac : R31Centres67.Actual α q)
    (sl : splitList α q L) (ne : L.prod ≠ 0) (seed : Seeded q L M E B α)
    {j : ℕ} (v : R31Refine70.valid q (work q L B) j t)
    (hb : b ∈ axes K (dimQ q-1)) (nb : t b ≠ 0) (hp : p ∈ axisList q L) (pref : preferred q p) :
    let U := retained q (work q L B) j t
    ∀ P : Ideal U, ∀ [P.IsPrime], flat q t b U →
      (∃ w : U, (w:F) = t p / t b ∧ w ∈ P) →
      (∀ a ∈ axisList q L, ¬ proportional a p → ∀ w : U, (w:F) = t a / t b → w ∉ P) →
      near q t U P := by
  intro U P pr fin hit other
  let : Algebra K F := (t.comp C).toAlgebra
  have co (a) : algebraMap K F a = t (C a) := rfl
  have hd : 0 < dimQ q := by have := ac.1;omega
  have sub := retainedLe.mp (show retained q (work q L B) j t ≤ U from le_rfl)
  obtain ⟨s,sc⟩ := normalizedForms t sub.1 b fin.1
  have val (a) (ha : a ∈ axisList q L) := sc a (allForms sl ha)
  obtain ⟨w,we,wp⟩ := hit
  have ps : s p ∈ P := (show w = s p from Subtype.ext (we.trans (val _ hp).symm)) ▸ wp
  have sb : s b = 1 := Subtype.ext (by rw [sc _ (Submodule.subset_span hb),div_self nb,Subring.coe_one])
  have nc (a) : t p / t b ≠ t (C a) := by
    intro h
    have n : a ≠ 0 := by
      intro z
      rw [z,map_zero,map_zero] at h
      exact div_ne_zero (evalNZ hc ker co sl ne hd hp) nb h
    apply pr.one_notMem
    have eq : (⟨_,sub.1 a⁻¹⟩ : U)*w = 1 := by
      apply Subtype.ext
      rw [Subring.coe_mul,we,h,Subring.coe_one]
      change t (C a⁻¹) * t (C a) = (1:F)
      rw [← map_mul,← map_mul,inv_mul_cancel₀ n,map_one,map_one]
    exact eq ▸ P.mul_mem_left (⟨_,sub.1 a⁻¹⟩ : U) wp
  have sep (a) (ha : a ∈ axisList q L) (out : s a ∉ P) :
      ∃ y ∈ locus (dimQ q-1) [p], y ∉ locus (dimQ q-1) [a] := by
    obtain ⟨y,hy,miss⟩ := incidenceLaw sl sub.1 sc P a ha out
    refine ⟨y,⟨hy.1,?_⟩,miss⟩
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact hy.2 _ (List.mem_filter.mpr ⟨hp,decide_eq_true ps⟩)
  have out (a) (ha : a ∈ axisList q L) (h : ¬ proportional a p) := other _ ha h _ (val _ ha)
  obtain ⟨y,hy,_⟩ := sep b (List.mem_append_left _ hb) (by rw [sb];exact pr.one_notMem)
  let Z := (axisList q L).filter (fun a => decide (¬ proportional a p))
  obtain ⟨e,he,inv⟩ := clearUnits P Z s
    (fun a ha => out _ (List.mem_filter.mp ha).1 (of_decide_eq_true (List.mem_filter.mp ha).2))
  let A := principal U (e:F)
  have inc : U ≤ A := le_sup_left
  refine ⟨e,he,fromInitial hc ker co seed v e ?_⟩
  apply pairStage hc ker co ac sl ne seed.1 hp hb nb nc pref ⟨y,hy⟩
  · intro a ha h k
    obtain ⟨z,m,c⟩ := sep _ ha (out _ ha h)
    exact c (k m)
  · exact fun c => inc (sub.1 c)
  · exact ⟨fun a h => inc (fin.1 a h), inc fin.2⟩
  · intro a ha h
    rw [← val _ ha]
    exact inv _ (List.mem_filter.mpr ⟨ha,decide_eq_true h⟩)
  obtain ⟨_,built,_⟩ := seed.2.2.2.2.2.1
  have anchors := (anchorsOfGrow (H := startRows q L) (B := B) v (retainedLe.mp inc).2).2
  exact anchors _ (containsStart built (List.mem_map.mpr ⟨[p],
    List.mem_sublists.mpr (List.singleton_sublist.mpr hp),rfl⟩))


theorem translate [Algebra K F] (inj : Function.Injective (aeval (R := K) x))
    (z : Fin d → K) :
    Function.Injective (aeval (R := K) (fun i => x i - algebraMap K F (z i))) := by
  let f := aeval (R := K) (fun i => X i - C (z i) : Fin d → Small K d)
  let g := aeval (R := K) (fun i => X i + C (z i) : Fin d → Small K d)
  have inv : g.comp f = AlgHom.id K (Small K d) := by
    ext i
    simp [f,g]
  have comp : aeval (R := K) (fun i => x i - algebraMap K F (z i)) = (aeval x).comp f := by
    ext i
    simp [f]
  rw [comp]
  intro a b h
  have e : f a = f b := inj h
  simpa only [← AlgHom.comp_apply,inv,AlgHom.id_apply] using congrArg g e

theorem differences {D : Subring F} {J : Ideal D} (z : ℕ → K)
    (c : ∀ a, t (C a) ∈ D)
    (xy : ∀ i : Fin (dimQ q), ∃ u : D, (u:F) = t (X i.val) - t (C (z i.val)) ∧ u ∈ J)
    (a : RingP K) (ha : a ∈ linearSpace K (dimQ q-1)) :
    ∃ v : D, (v:F) = t a - t (C (MvPolynomial.eval z a)) ∧ v ∈ J := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      rcases List.mem_cons.mp ha with rfl|h
      · exact ⟨0,by simp⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      have := List.mem_range.mp hi
      let k : Fin (dimQ q) := ⟨i,by omega⟩
      rw [eval_X];exact xy k
    | zero => exact ⟨0,by simp⟩
    | add a b _ _ h g =>
      obtain ⟨u,e,m⟩ := h
      obtain ⟨v,d,n⟩ := g
      exact ⟨u+v,by rw [Subring.coe_add,e,d,map_add,map_add,map_add,map_add];ring,J.add_mem m n⟩
    | smul k a _ h =>
      obtain ⟨u,e,m⟩ := h
      let f : D := ⟨_,c k⟩
      exact ⟨f*u,by rw [Subring.coe_mul,e,smul_eq_C_mul,map_mul,map_mul,eval_C,map_mul,map_mul,mul_sub],
        J.mul_mem_left _ m⟩

theorem transferPoint {U D : Subring F} {J : Ideal D}
    (sl : splitList α q L) (z : ℕ → K)
    (hb : b ∈ axes K (dimQ q-1)) (nb : t b ≠ 0)
    (cd : ∀ a, t (C a) ∈ U)
    (axesIn : ∀ a ∈ axes K (dimQ q-1), t a / t b ∈ U)
    (ib : (t b)⁻¹ ∈ U) (inv : (t b)⁻¹ ∈ D)
    (P : Ideal U) (mx : P.IsMaximal)
    (dp : ∀ u : U, ∀ v : D, (u:F) = (v:F) → v ∈ J → u ∈ P)
    (delta : ∀ a ∈ linearSpace K (dimQ q-1),
      ∃ v : D, (v:F) = t a - t (C (MvPolynomial.eval z a)) ∧ v ∈ J) :
    ∀ a ∈ axisList q L, ∃ u : U, (u:F) = t a / t b ∧ (u ∈ P ↔ MvPolynomial.eval z a = 0) := by
  obtain ⟨s,sc⟩ := normalizedForms t cd b axesIn
  let o : U := ⟨_,ib⟩
  have rel (a) (ha : a ∈ axisList q L) :
      s a - (⟨_,cd (MvPolynomial.eval z a)⟩ : U) * o ∈ P := by
    obtain ⟨v,e,m⟩ := delta _ (allForms sl ha)
    refine dp _ (v * (⟨_,inv⟩ : D)) ?_ (J.mul_mem_right _ m)
    rw [show ((s a - (⟨_,cd (MvPolynomial.eval z a)⟩ : U)*o : U):F) = (s a:F) - (((⟨_,cd (MvPolynomial.eval z a)⟩ : U)*o:U):F) from rfl,Subring.coe_mul,sc _ (allForms sl ha),Subring.coe_mul,e,sub_mul,div_eq_mul_inv]
  have no : o ∉ P := by
    intro m
    have r := rel b (List.mem_append_left _ hb)
    rw [show s b = 1 from Subtype.ext (by rw [sc _ (Submodule.subset_span hb),div_self nb,Subring.coe_one])] at r
    exact mx.isPrime.one_notMem (by simpa using P.add_mem r (P.mul_mem_left (⟨_,cd (MvPolynomial.eval z b)⟩ : U) m))
  intro a ha
  refine ⟨s a,sc _ (allForms sl ha),?_⟩
  have r := rel a ha
  constructor
  · intro m
    by_contra hn
    let u : U := ⟨_,cd (MvPolynomial.eval z a)⟩
    have cu : IsUnit u := by
      refine IsUnit.of_mul_eq_one (⟨_,cd (MvPolynomial.eval z a)⁻¹⟩ : U) (Subtype.ext ?_)
      change t (C _) * t (C _) = (1:F)
      rw [← map_mul,← map_mul,mul_inv_cancel₀ hn,map_one,map_one]
    have hit : u * o ∈ P := by simpa using P.sub_mem m r
    exact no ((mx.isPrime.mem_or_mem hit).resolve_left (fun k => mx.isPrime.ne_top (P.eq_top_of_isUnit_mem k cu)))
  intro zero
  rw [show (⟨_,cd (MvPolynomial.eval z a)⟩ : U) = 0 from
    Subtype.ext (by change t (C _) = 0;rw [zero,map_zero,map_zero]),zero_mul,sub_zero] at r
  exact r
def PointAt (q : Request) (L : List (RingP K)) (B : List (Rows K q)) (t : RingP K →+* F) (z : ℕ → K) :=
    let W := work q L B
    ∃ j, R31Refine70.valid q W j t ∧
      let U := retained q W j t
      (∃ V ∈ arrangement q L, ∃ w : Ray → U, ChainChart q L t V w) ∧
      ∃ P : Ideal U, P.IsMaximal ∧ Lost q t U P ∧
        ∃ b ∈ axes K (dimQ q-1), t b ≠ 0 ∧ flat q t b U ∧
          (∃ u : U, (u:F) = t (fibreX K q) / t b ^ degreeP (graphP q) ∧ u ∈ P) ∧
          ∀ a ∈ axisList q L, ∃ u : U, (u:F) = t a / t b ∧ (u ∈ P ↔ MvPolynomial.eval z a = 0)

/-- Realization on the finite zero section above any prescribed affine
K-point. The same history works for every such point. -/
theorem zeroSection (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (ac : R31Centres67.Actual α q)
    (sl : splitList α q L) (ne : L.prod ≠ 0) (seed : Seeded q L M E B α)
    (z : ℕ → K) (hz : z (dimQ q-1) = 0) :
    PointAt q L B t z := by
  unfold PointAt
  intro W
  let : Algebra K F := (t.comp C).toAlgebra
  have hd := ac.1
  let l : Fin (dimQ q) := ⟨dimQ q-1,by omega⟩
  have inj : Function.Injective (aeval (R := K) (R31Apart76.moved t l (0:K))) :=
    R31Apart76.faithful hc rfl ker (fun _ => rfl) l 0
  rw [show R31Apart76.moved t l (0:K) = rawX q t by funext i;simp [R31Apart76.moved,R31Roots72.dx,rawX]] at inj
  obtain ⟨V,cv,xy⟩ := centered (translate inj (fun i => z i.val))
  let D := V.toSubring
  let : IsLocalRing D := V.toLocalSubring.isLocalRing
  let J := IsLocalRing.maximalIdeal D
  have c (a) : t (C a) ∈ D := cv a
  have vanish (a : D) (no : (a:F)⁻¹ ∉ V) : a ∈ J := by
    unfold J
    rw [IsLocalRing.mem_maximalIdeal]
    intro h
    obtain ⟨u,g⟩ := h.exists_right_inv
    apply no
    rw [inv_eq_of_mul_eq_one_right (show (a:F)*(u:F) = 1 from congrArg Subtype.val g)]
    exact u.property
  have delta := differences (q := q) (J := J) z c
    (fun k => ⟨⟨_,(xy k).1⟩,rfl,vanish _ (xy k).2⟩)
  have fv : t (fibreX K q) ∈ V ∧ (t (fibreX K q))⁻¹ ∉ V := by
    have co (a) : algebraMap K F a = t (C a) := rfl
    simpa [rawX,fibreX,l,co,hz] using xy l
  have power : PowerRow q W := growPower (powerPacket _ _) seed.2.2.1
  have anchor := valAnchor hc ker V.valuation power
  rw [ValuationSubring.valuationSubring_valuation] at anchor
  obtain ⟨j,hj,nj,div⟩ := anchor
  have valid : R31Refine70.valid q W j t := ⟨hj,nj⟩
  let U := retained q W j t
  have sub : U ≤ D := retainedLe.mpr ⟨c,div⟩
  have self := retainedLe.mp (show retained q W j t ≤ U from le_rfl)
  have anc : Anchor (valRow q W t) W.length U := ⟨j,hj,nj,self.2⟩
  have atlas := seed.2.2.2.2.2.1
  obtain ⟨b,hb,nb,axesIn,side,_⟩ := recoverCharts ac sl atlas anc
  have ib := axesIn 1 List.mem_cons_self
  rw [map_one,one_div] at ib
  have inv : (t b)⁻¹ ∈ D := sub ib
  let n := degreeP (graphP q)
  have finite : t (fibreX K q) / t b ^ n ∈ U := by
    rcases side with g|g
    · exact g
    have m := D.mul_mem (sub g) (D.pow_mem inv n)
    rw [inv_div,inv_pow,div_eq_mul_inv,mul_right_comm] at m
    apply False.elim
    change t b ^ n * (t b ^ n)⁻¹ * (t (fibreX K q))⁻¹ ∈ D at m
    rw [mul_inv_cancel₀ (pow_ne_zero n nb),one_mul] at m
    exact fv.2 m
  let T := J.comap (Subring.inclusion sub)
  have jp : T.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨P,mx,le⟩ := Ideal.exists_le_maximal T jp.ne_top
  have dp (u : U) (v : D) (e : (u:F) = (v:F)) (m : v ∈ J) : u ∈ P := by
    apply le
    change Subring.inclusion sub u ∈ J
    rwa [show Subring.inclusion sub u = v from Subtype.ext e]
  let g : U := ⟨_,finite⟩
  have gf : g ∈ P := by
    let u := (⟨_,fv.1⟩ : D)
    apply dp g (u * (⟨_,inv⟩ : D)^n)
    · rw [Subring.coe_mul,Subring.coe_pow]
      change _ / _ = t (fibreX K q) * (t b)⁻¹ ^ n
      rw [div_eq_mul_inv,inv_pow]
    exact J.mul_mem_right _ (vanish u fv.2)
  refine ⟨j,valid,retainedCover hc ac sl ne atlas ker self.1 anc,P,mx,?_,b,hb,nb,⟨axesIn,finite⟩,⟨g,rfl,gf⟩,?_⟩
  · by_contra good
    have ok := (toricTest hc ker P).mp good
    have bm : t b ∈ atContraction U P := by
      rcases List.mem_cons.mp hb with rfl|h
      · rw [map_one];exact (atContraction U P).one_mem
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      have := List.mem_range.mp hi
      exact (ok ⟨i,by omega⟩).1
    have nz : (g:F) ≠ 0 := div_ne_zero (live hc ker ac).2 (pow_ne_zero _ nb)
    apply (invLocal P g nz).mp _ gf
    change (t (fibreX K q) / t b ^ n)⁻¹ ∈ _
    rw [inv_div,div_eq_mul_inv]
    exact (atContraction U P).mul_mem ((atContraction U P).pow_mem bm _) (ok l).2
  exact transferPoint sl z hb nb self.1 axesIn ib inv P mx dp delta


/-- Two nonproportional normalized forms passing through the
same point on the finite zero section, at a single fixed base pivot. -/
def double (q : Request) (L : List (RingP K)) (t : RingP K →+* F) (A : Subring F)
    (P : Ideal A) :=
  ∃ b ∈ axes K (dimQ q-1), t b ≠ 0 ∧ flat q t b A ∧
    (∃ u : A, (u:F) = t (fibreX K q) / t b ^ degreeP (graphP q) ∧ u ∈ P) ∧
    ∃ p ∈ axisList q L, (∃ w : A, (w:F) = t p / t b ∧ w ∈ P) ∧
      ∃ a ∈ axisList q L, ¬ proportional a p ∧ ∃ v : A, (v:F) = t a / t b ∧ v ∈ P

def Doubles (q : Request) (L : List (RingP K)) (B : List (Rows K q)) (t : RingP K →+* F) :=
  let W := work q L B
  ∀ j, R31Refine70.valid q W j t →
    let U := retained q W j t
    (∃ V ∈ arrangement q L, ∃ z : Ray → U, ChainChart q L t V z) →
    ∀ P : Ideal U, ∀ [P.IsMaximal], Lost q t U P → double q L t U P → near q t U P

theorem exactDoubles (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (ac : R31Centres67.Actual α q)
    (sl : splitList α q L) (ne : L.prod ≠ 0) (seed : Seeded q L M E B α) :
    RowsTest q L B t ↔ Doubles q L B t := by
  constructor
  · intro h j v U ch P mx lost _
    exact @h j v ch P mx lost
  intro h
  apply (exactRows hc ker ac sl ne seed).mpr
  intro j v U ch P mx lost hit
  obtain ⟨b,hb,nb,fin,tau,p,hp,w,we,wp⟩ := hit
  have solve (a) (ha : a ∈ axisList q L) (pref : preferred q a)
      (pass : ∃ w : U, (w:F) = t a / t b ∧ w ∈ P) : near q t U P := by
    by_cases g : ∃ c ∈ axisList q L, ¬ proportional c a ∧ ∃ u : U, (u:F) = t c / t b ∧ u ∈ P
    · exact @h j v ch P mx lost ⟨b,hb,nb,fin,tau,a,ha,pass,g⟩
    have go := lone hc ker ac sl ne seed v hb nb ha pref
    exact @go P mx.isPrime fin pass (fun c hc e u hu m => g ⟨c,hc,e,u,hu,m⟩)
  by_cases good : preferred q p
  · exact solve p hp good ⟨w,we,wp⟩
  unfold preferred at good
  push Not at good
  obtain ⟨_,a,ha,c,_,e⟩ := good
  have co := (retainedLe.mp (show retained q (work q L B) j t ≤ U from le_rfl)).1
  let d : U := ⟨_,co c⟩
  refine solve a (List.mem_append_left _ ha) (fun no => False.elim (no ha))
    ⟨d*w,?_,P.mul_mem_left d wp⟩
  rw [Subring.coe_mul,we,e,map_mul,mul_div_assoc]

theorem failedHistory (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (ac : R31Centres67.Actual α q)
    (sl : splitList α q L) (ne : L.prod ≠ 0) (seed : Seeded q L M E B α) :
    ¬ RowsTest q L B t ↔
      let W := work q L B
      ∃ j, R31Refine70.valid q W j t ∧
        let U := retained q W j t
        (∃ V ∈ arrangement q L, ∃ z : Ray → U, ChainChart q L t V z) ∧
        ∃ P : Ideal U, P.IsMaximal ∧ Lost q t U P ∧ double q L t U P ∧
          ∀ e : U, e ∉ P → ¬ Regular q t (principal U (e:F)) := by
  rw [exactDoubles hc ker ac sl ne seed]
  constructor
  · intro no W
    by_contra miss
    apply no
    intro j v U ch P mx lost hit
    by_contra! fail
    exact miss ⟨j,v,ch,P,mx,lost,hit,fun e he reg => fail ⟨e,he,reg⟩⟩
  rintro ⟨j,v,ch,P,mx,lost,hit,no⟩ ok
  obtain ⟨e,he,reg⟩ := @ok j v ch P mx lost hit
  exact no e he reg

end Subdivision
open Subdivision (Doubles exactDoubles)

/-- Precisely the same choices before all rows and points. -/
def DoubleBoundary : Prop :=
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
        Seeded q L M E B r.α ∧ Doubles q L B t

theorem exactBoundary : DoubleBoundary ↔ R31Apart76.Boundary := by
  constructor
  · intro h g a aw st req bad large sp r
    let := r.fld
    let := r.nf
    intro q ns miss
    obtain ⟨L,sl,F,fld,t,ker,M,E,T,seed,test⟩ := h g a aw st req bad large sp ns miss
    have ac := R31Centres67.actual r.input
    exact ⟨L,sl,F,fld,t,ker,M,E,T,seed,
      (exactDoubles r.input.isolated ker ac sl (R31Bridge71.nonconstant ac sl bad).2.2 seed).mpr test⟩
  · intro h g a aw st req bad large sp r
    let := r.fld
    let := r.nf
    intro q ns miss
    obtain ⟨L,sl,F,fld,t,ker,M,E,T,seed,test⟩ := h g a aw st req bad large sp ns miss
    have ac := R31Centres67.actual r.input
    exact ⟨L,sl,F,fld,t,ker,M,E,T,seed,
      (exactDoubles r.input.isolated ker ac sl (R31Bridge71.nonconstant ac sl bad).2.2 seed).mp test⟩

theorem apart (h : DoubleBoundary) : R31Frames72.Apply.Apart :=
  R31Boundary80.Freeze.apart (exactBoundary.mp h)

theorem supply (h : DoubleBoundary) : R31Tail69.Supply :=
  R31Boundary80.Freeze.supply (exactBoundary.mp h)

theorem combined (h : DoubleBoundary) (r : OnRoots @R31Roots72.Apply.Remaining)
    (c : R31Children72.Residual) (g : R31Seven70.Guarded @R31Supply72.Apply.Pivots)
    (s : solveSpec) : R31Tail69.Supply ∧ R31Resolve71.Freeze.Result :=
  R31Boundary80.Freeze.consume (exactBoundary.mp h) r c g s

namespace Example
open R31Refine70 (repeatP linP)
open R31Faces66 (Singular)
open R31Apart76 (Line)
variable {K : Type} [Field K] [CharZero K] {α : K} {σ : K →+* ℂ}

def request (src : Request) : Request :=
  (src.1,[],4,([([],[(1,1)]),([1],[(1,1)]),([2],[(1,1)]),([1,2],[(1,1)])],atom 1),0)

def factors (K : Type) [Field K] : List (RingP K) := [1+X 1,1+X 2]

theorem twoShifts {q : Request}
    (base : readP α q.2.2.2.1.1 = (1+X 1)*(1+X 2)) :
    ¬ SquareCase α q ∧ ¬ SingleShift α q := by
  let u := fun _ : ℕ => (1:K)
  have nz : MvPolynomial.eval u (readP α q.2.2.2.1.1) ≠ 0 := by rw [base];norm_num [u]
  constructor
  · intro h
    apply nz
    rw [h.2.2.1]
    norm_num [repeatP,linP,u,List.prod_replicate]
  rintro ⟨p,l,b,L,_,_,_,sl,lines⟩
  rw [sl.1] at nz
  obtain ⟨k,hk,ne⟩ : ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ k ≠ p.val := by
    by_cases h : 1 = p.val
    · exact ⟨2,.inr rfl,by omega⟩
    exact ⟨1,.inl rfl,h⟩
  let v := fun j : ℕ => if j = k then (-1:K) else 1
  have zero : MvPolynomial.eval v L.prod = 0 := by
    rw [← sl.1,base]
    rcases hk with rfl|rfl <;> simp [v]
  have good (f) (m : f ∈ L) : MvPolynomial.eval v f ≠ 0 := by
    rcases lines _ m with ⟨a,_,rfl⟩|⟨j,_,_,rfl⟩
    · obtain ⟨g,hg⟩ := List.dvd_prod m
      have eq : MvPolynomial.eval v (C a * R31Roots72.dx p b p) =
          MvPolynomial.eval u (C a * R31Roots72.dx p b p) := by
        simp [u,v,ne.symm,R31Roots72.dx]
      rw [eq]
      rw [hg,map_mul] at nz
      exact left_ne_zero_of_mul nz
    simp [v];split <;> simp
  apply (show MvPolynomial.eval v L.prod ≠ 0 from ?_) zero
  clear zero nz lines sl
  induction L with
  | nil => simp
  | cons f L ih =>
    rw [List.prod_cons,map_mul]
    exact mul_ne_zero (good _ List.mem_cons_self)
      (ih (fun g mg => good _ (List.mem_cons_of_mem _ mg)))


open Subdivision (axisList proportional preferred double lone zeroSection)
open R31Bridge71 (ChainChart retained)
open R31Refine70 (arrangement)
open R31Apart76.Retained (Lost)
def singlePoint (K : Type) [Field K] (i : ℕ) : K :=
  if i = 3 then 0 else if i = 1 then -1 else 1

def bothPoint (K : Type) [Field K] (i : ℕ) : K :=
  if i = 3 then 0 else if i = 0 then 1 else -1

def atPoint {F : Type} [Field F] (q : Request) (L : List (RingP K)) (B : List (Rows K q))
    (t : RingP K →+* F) (joint : Bool) : Prop :=
  let W := work q L B
  ∃ j, R31Refine70.valid q W j t ∧
    let U := retained q W j t
    (∃ V ∈ arrangement q L, ∃ w : Ray → U, ChainChart q L t V w) ∧
    ∃ P : Ideal U, P.IsMaximal ∧ Lost q t U P ∧
      if joint then double q L t U P else contact q L t U P ∧ ¬ double q L t U P ∧ near q t U P

theorem faces {F : Type} [Field F] {q : Request} {M : Ray → Label K q} {t : RingP K →+* F}
    {B : List (Rows K q)} {E : Cover}
    (hc : Isolates (fieldQ q) (σ α)) (ker : RingHom.ker t = ideal α [torusEq q])
    (hd : dimQ q = 4) (ac : R31Centres67.Actual α q)
    (sl : splitList α q (factors K)) (ne : (factors K).prod ≠ 0)
    (seed : Seeded q (factors K) M E B α) :
    atPoint q (factors K) B t false ∧ atPoint q (factors K) B t true := by
  let p : RingP K := 1+X 1
  let a : RingP K := 1+X 2
  let L := factors K
  have hp : p ∈ axisList q L := List.mem_append_right _ List.mem_cons_self
  have ha : a ∈ axisList q L := List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ep : MvPolynomial.eval (singlePoint K) p = 0 := by simp [p,singlePoint]
  have ea : MvPolynomial.eval (singlePoint K) a ≠ 0 := by norm_num [a,singlePoint]
  have vanish (c) (m : c ∈ axisList q L) (z : MvPolynomial.eval (singlePoint K) c = 0) :
      c = p := by
    rcases List.mem_append.mp m with h|h
    · rcases List.mem_cons.mp h with rfl|g
      · simp at z
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp g
      have lt := List.mem_range.mp hi
      rw [hd] at lt
      simp [singlePoint,show i ≠ 3 by omega] at z
      split at z <;> simp at z
    rcases List.mem_cons.mp h with rfl|k
    · rfl
    obtain rfl := List.mem_singleton.mp k
    exact False.elim (ea z)
  have pref : preferred q p := by
    rintro h c m ⟨k,_,e⟩
    have eq := vanish c (List.mem_append_left _ m) (by rw [e,map_mul,ep,mul_zero])
    exact h (eq ▸ m)
  constructor
  · obtain ⟨j,v,ch,P,mx,lost,b,hb,nb,fin,tau,all⟩ :=
      zeroSection hc ker ac sl ne seed (singlePoint K) (by rw [hd];rfl)
    let U := retained q (work q L B) j t
    obtain ⟨w,we,van⟩ := all p hp
    have wp := van.mpr ep
    have only (c) (m : c ∈ axisList q L) (u : U) (val : (u:F) = t c / t b) (hit : u ∈ P) :
        c = p := by
      obtain ⟨y,ye,vy⟩ := all c m
      exact vanish c m (vy.mp ((show u = y from Subtype.ext (val.trans ye.symm)) ▸ hit))
    have go := lone hc ker ac sl ne seed v hb nb hp pref
    refine ⟨j,v,ch,P,mx,lost,?_⟩
    rw [ite_eq_right (by decide : ¬ false = true)]
    refine ⟨⟨b,hb,nb,fin,tau,p,hp,w,we,wp⟩,?_,@go P mx.isPrime fin ⟨w,we,wp⟩ ?_⟩
    · rintro ⟨d,hd',nd,fd,_,c,mc,⟨u,ue,hu⟩,e,me,non,y,ye,hy⟩
      have cmp (g) (m : g ∈ axisList q L) (s : U) (eq : (s:F) = t g / t d) (inP : s ∈ P) :
          g = p := by
        let r : U := ⟨_,fin.1 _ hd'⟩
        exact only g m (s*r) (by rw [Subring.coe_mul,eq];exact div_mul_div_cancel₀ nd)
          (P.mul_mem_right r inP)
      exact non ⟨1,one_ne_zero,by rw [cmp c mc u ue hu,cmp e me y ye hy,map_one,one_mul]⟩
    intro c m diff u ue hit
    exact diff ⟨1,one_ne_zero,by rw [only c m u ue hit,map_one,one_mul]⟩
  obtain ⟨j,v,ch,P,mx,lost,b,hb,nb,fin,tau,all⟩ :=
    zeroSection hc ker ac sl ne seed (bothPoint K) (by rw [hd];rfl)
  obtain ⟨u,ue,hu⟩ := all p hp
  obtain ⟨w,we,hw⟩ := all a ha
  have diff : ¬ proportional a p := by
    rintro ⟨k,_,e⟩
    exact ea (by rw [e,map_mul,ep,mul_zero])
  refine ⟨j,v,ch,P,mx,lost,?_⟩
  rw [ite_eq_left rfl]
  exact ⟨b,hb,nb,fin,tau,p,hp,⟨u,ue,hu.mpr (by simp [p,bothPoint])⟩,
    a,ha,diff,w,we,hw.mpr (by simp [a,bothPoint])⟩

def ExampleAt (α : K) (src : Request) : Prop :=
  let q := request src
  let L := factors K
  dimQ q = 4 ∧ degreeP (graphP q) = 2 ∧
    readP α (graphP q) = (1+X 1)*(1+X 2)+X 3 ∧ R31Centres67.Actual α q ∧
    Singular (readP α (graphP q)) ∧ splitList α q L ∧
    ¬ SquareCase α q ∧ ¬ SingleShift α q ∧
    ∃ (F : Type) (_ : Field F) (t : RingP K →+* F), RingHom.ker t = ideal α [torusEq q] ∧
      ∃ (M : Ray → Label K q) (E : Cover) (T : List (Rows K q)),
        let B := initial q L ++ T
        let W := work q L B
        Seeded q L M E B α ∧ (atPoint q L B t false ∧ atPoint q L B t true) ∧
        ∃ j, R31Refine70.valid q W j t ∧
          let U := R31Bridge71.retained q W j t
          (∃ V ∈ R31Refine70.arrangement q L, ∃ z : Ray → U, R31Bridge71.ChainChart q L t V z) ∧
          ∃ P : Ideal U, P.IsMaximal ∧ R31Apart76.Retained.Lost q t U P ∧
            (∀ i < dimQ q-1, ∃ a : U, (a:F) = t (X i) ∧ a ∈ P) ∧
            (∃ a : U, (a:F) = (t (fibreX K q))⁻¹ ∧ a ∈ P) ∧ near q t U P

theorem exampleAt {src : Request} (hc : Isolates (fieldQ src) (σ α)) : ExampleAt α src := by
  unfold ExampleAt
  intro q L
  have iso : Isolates (fieldQ q) (σ α) := hc
  have hd : dimQ q = 4 := rfl
  have deg : degreeP (graphP q) = 2 := rfl
  have base : readP α q.2.2.2.1.1 = (1+X 1)*(1+X 2) := by
    simp [q,request,R31Atlas59.readP,word_eval,Coeff.eval]
    ring
  have g : R31Query57.Good 2 q.2.2.2.1.1 := by simp [q,request,R31Query57.Good]
  have eq : readP α (graphP q) = readP α q.2.2.2.1.1 + X 3 := by
    rw [graphP,shiftP,read_append,read_atom];rfl
  have ac : R31Centres67.Actual α q := ⟨by rw [hd];decide,by rw [deg];decide,
    R31Resolve60.true_degree _ _,eq,R31Atlas59.transverse _ _ g,g⟩
  have graph := eq.trans (congrArg (· + X 3) base)
  have bad : Singular (readP α (graphP q)) := by
    let e := ((Equiv.swap (2:ℕ) 3).trans (Equiv.swap 1 2)).trans (Equiv.swap 0 1)
    have h : Singular (R31Apply68.rect (1:K) 1 1 1) :=
      R31Apply68.singularIff.mpr (by simp)
    rw [graph,show (1+X 1)*(1+X 2)+X 3 = rename e (R31Apply68.rect (1:K) 1 1 1) by
      simp [R31Apply68.rect,e,Equiv.swap_apply_def]
      ring]
    exact R31Children72.Example.singularRename e h
  have sl : splitList α q L := by
    refine ⟨by rw [base];simp [L,factors],?_⟩
    intro p hp
    have form (i : ℕ) (hi : i < 3) : (1 + X i : RingP K).totalDegree ≤ 1 ∧
        ∀ j ∈ (1 + X i : RingP K).vars, j < dimQ q-1 := by
      refine ⟨(totalDegree_add _ _).trans (by simp),?_⟩
      intro j hj
      have hx := Finset.mem_union.mp (vars_add_subset _ _ hj)
      simp at hx
      rw [hd,hx];exact hi
    simp [L,factors] at hp
    rcases hp with rfl|rfl
    · exact form 1 (by decide)
    exact form 2 (by decide)
  obtain ⟨ns,no⟩ := twoShifts (q := q) base
  obtain ⟨F,fld,t,ker,M,E,T,data,_⟩ := R31Apart76.Retained.prepared iso ac sl bad
  obtain ⟨j,v,_,m,ch,P,mx,lost,all,pole,ok⟩ :=
    R31Boundary80.realized iso ker ac sl (R31Bridge71.nonconstant ac sl bad).2.2 data
  exact ⟨hd,deg,graph,ac,bad,sl,ns,no,F,fld,t,ker,M,E,T,data,
    faces iso ker hd ac sl (R31Bridge71.nonconstant ac sl bad).2.2 data,j,v,⟨_,m,_,ch⟩,P,mx,lost,all,pole,ok⟩

theorem observedExample :
    let r := observed (live_request (fun _ => Part.none) 1)
    letI := r.fld
    ExampleAt r.α (movingQ 1) := by
  intro r
  let := r.fld
  let := r.nf
  exact exampleAt (σ := r.σ) r.input.isolated

end Example

end R31Boundary80Apply
end
