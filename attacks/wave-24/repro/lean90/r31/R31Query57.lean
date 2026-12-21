import R31Disc57

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000
noncomputable section
namespace R31Query57
open Polynomial R31Effective R31Expand56 R31Producer57 R31Relations57 R31Places57
open R31Finite57 R31Pullback57 R31Successors57 R31Walk57 R31Roots57 R31Disc57
open R31Expand56.Ready Row31 Row31.Machine Row31.Ladder OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {σ : K →+* ℂ} {α : K} {z : ℂ} {c : FieldCode}
  {r : ℕ} {g : Fin r → Kˣ} {x : Node} {t : Grid} {p : ℕ → K[X]} {b : ℕ → K}

/- List support is a set. A repeated variable inside a word is a power. -/
def indices (s : List ℕ) := (List.range (indexBound s)).filter fun i => s.any (same i)
def times (n j : ℕ) := Nat.repeat (fun l => j::l) n []
def letters (t : Grid) (r i : ℕ) :=
  (List.range r).flatMap fun j => times (atAxis t i j).natAbs (j+1)
def termsAt (c : FieldCode) (t : Grid) (r i : ℕ) : Poly :=
  (List.range (line t i).2.length).map fun k =>
    (times k 0 ++ letters t r i, emit c (dataAt (line t i).2 k))
def encodeGrid (c : FieldCode) (s : List ℕ) (t : Grid) (r : ℕ) : Poly :=
  (indices s).flatMap (termsAt c t r)
def pair (c : FieldCode) (x : Node) (t : Grid) (r : ℕ) :=
  (encodeGrid c x.2.1 (translate x.2.1 t r) r,
   encodeGrid c (diff x (weights x.2.1 t r)).2.1 (derived x.2.1 t r) r)

theorem pair_prog : Prog pair := by
  obtain ⟨hi,hl,_,_,_,hw,ht,_,hd⟩ := grids_prog
  have : Prog coord := by unfold coord; code_proof
  have : Prog atAxis := by unfold atAxis; code_proof
  have : Prog indices := by unfold indices; code_proof
  have : Prog times := by unfold times; code_proof
  have : Prog letters := by unfold letters; code_proof
  have : Prog dataAt := by unfold dataAt; code_proof
  have : Prog emit := fromComp₂ emit_comp
  have : Prog termsAt := by unfold termsAt; code_proof
  have : Prog encodeGrid := by unfold encodeGrid; code_proof
  have : Prog weight := by unfold weight; code_proof
  have : Prog keep := by unfold keep; code_proof
  have hh : Prog (fun (c : FieldCode) (x : Node) (t : Grid) (r : ℕ) =>
      (encodeGrid c x.2.1 (translate x.2.1 t r) r,
       encodeGrid c (x.2.1.filter (keep (weights x.2.1 t r))) (derived x.2.1 t r) r)) := by
    code_proof
  exact hh

theorem indices_spec (s : List ℕ) : (indices s).Nodup ∧ (indices s).toFinset = s.toFinset := by
  refine ⟨List.nodup_range.filter _,?_⟩
  ext i
  simp only [indices,List.mem_toFinset,List.mem_filter,List.mem_range,List.any_eq_true,same,
    decide_eq_true_eq]
  exact ⟨fun ⟨_,j,h,e⟩ => e.symm ▸ h,fun h => ⟨below_index h,i,h,rfl⟩⟩

theorem times_eq (n j : ℕ) : times n j = List.replicate n j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,← ih]; rfl

def Good (r : ℕ) (f : Poly) :=
  ∀ a ∈ f, (∀ j ∈ a.1, j ≤ r) ∧ (∀ u ∈ a.2, 0 < u.2)

theorem letters_le (t : Grid) (i j : ℕ) (h : j ∈ letters t r i) : j ≤ r := by
  obtain ⟨k,hk,he⟩ := List.mem_flatMap.mp h
  rw [times_eq,List.mem_replicate] at he
  exact he.2.symm ▸ List.mem_range.mp hk

theorem encoded_good (hc : Isolates c z) (h : Carries σ z g x t p b) :
    Good r (encodeGrid c x.2.1 t r) := by
  intro a ha
  obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
  have hi' : i ∈ x.2.1.toFinset := (indices_spec _).2 ▸ List.mem_toFinset.mpr hi
  have hk' := List.mem_range.mp hk
  constructor
  · intro j hj
    rcases List.mem_append.mp hj with hj|hj
    · rw [times_eq,List.mem_replicate] at hj
      exact hj.2.symm ▸ Nat.zero_le _
    exact letters_le _ _ _ hj
  · have he := (h.2.2 i hi').2.2.2 ⟨k,hk'⟩
    simpa [dataAt,hk'] using (emit_spec hc he).2.1

def coords (σ : K →+* ℂ) (g : Fin r → Kˣ) (m : ℕ) (u : K) :=
  point (r+2) (tuple σ g m u)

theorem letters_spec (t : Grid) (i : ℕ) (hn : ∀ j : Fin r, 0 ≤ vector t r i j)
    (σ : K →+* ℂ) (g : Fin r → Kˣ) (m : ℕ) (u : K) :
    ((letters t r i).map fun j => (coords σ g m u)[j]?.getD 0).prod =
      σ (word g (vector t r i) : K) ^ m := by
  rw [letters,List.flatMap_def,List.map_flatten,List.prod_flatten,List.map_map,List.map_map,
    ← List.prod_toFinset _ List.nodup_range,List.toFinset_range,map_word,← Finset.prod_pow,
    ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro j _
  have he : (coords σ g m u)[j.val+1]?.getD 0 = σ (g j : K) ^ m := by
    have hj : j.val+1 < r+2 := by omega
    simp [coords,point,List.getElem?_append,hj,tuple_mid]
  simp only [Function.comp_apply,times_eq,List.map_replicate,List.prod_replicate,he]
  have hj : vector t r i j = ((atAxis t i j).natAbs : ℤ) := by
    change vector t r i j = ((vector t r i j).natAbs : ℤ)
    have := hn j
    omega
  rw [hj,zpow_natCast,← pow_mul,← pow_mul,mul_comm]

theorem terms_spec (hc : Isolates c z) (h : Carries σ z g x t p b) {i : ℕ}
    (hi : i ∈ x.2.1.toFinset) (hn : ∀ j : Fin r, 0 ≤ vector t r i j)
    (m : ℕ) (u : K) :
    (termsAt c t r i).eval z (coords σ g m u) =
      σ ((p i).eval (m : K) * b i ^ m) := by
  obtain ⟨hb,_,hd,hp⟩ := h.2.2 _ hi
  have hx : (coords σ g m u)[0]?.getD 0 = (m : ℂ) := by
    simp [coords,point,tuple_zero]
  rw [termsAt,Poly.eval,List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    (p i).as_sum_range_C_mul_X_pow' hd,eval_finsetSum,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have he : (emit c (dataAt (line t i).2 k)).eval z = σ ((p i).coeff k) := by
    simpa [dataAt,hk'] using (emit_spec hc (hp ⟨k,hk'⟩)).1
  simp only [Function.comp_apply,List.map_append,List.prod_append,letters_spec t i hn σ g m u,
    times_eq,List.map_replicate,List.prod_replicate,hx,he,eval_mul,eval_C,eval_pow,eval_X,
    map_mul,map_pow,map_natCast,hb,mul_assoc]

theorem encode_spec (hc : Isolates c z) (h : Carries σ z g x t p b)
    (hn : ∀ i ∈ x.2.1, ∀ j : Fin r, 0 ≤ vector t r i j) (m : ℕ) (u : K) :
    (encodeGrid c x.2.1 t r).eval z (coords σ g m u) = σ (expSum x.2.1.toFinset p b m) := by
  rw [encodeGrid,Poly.eval,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,
    List.map_map,← List.sum_toFinset _ (indices_spec _).1,(indices_spec _).2,expSum,map_sum]
  exact Finset.sum_congr rfl (fun i hi => terms_spec hc h hi (hn _ (List.mem_toFinset.mp hi)) m u)

theorem pair_spec [CharZero K] (hc : Isolates c z) (h : Carries σ z g x t p b)
    (hcard : 1 < x.2.1.toFinset.card) :
    let FJ := pair c x t r
    let a := translateBase g x t b
    let e := weights x.2.1 t r
    Good r FJ.1 ∧ Good r FJ.2 ∧
    ∀ (m : ℕ) (u : K), FJ.1.eval z (coords σ g m u) = σ (expSum x.2.1.toFinset p a m) ∧
      FJ.2.eval z (coords σ g m u) = σ (euler x.2.1.toFinset (weight e) p a m) := by
  intro FJ a e
  obtain ⟨ht,hn⟩ := translation h
  obtain ⟨hj,_,he⟩ := euler_child h hcard
  have hd (i : ℕ) (hi : i ∈ (diff x e).2.1) (j : Fin r) :
      0 ≤ vector (derived x.2.1 t r) r i j := by
    have his : i ∈ x.2.1 := (List.mem_filter.mp hi).1
    rw [vector,atAxis,derived,multiply,line_spec his]
    exact hn _ his j
  refine ⟨encoded_good hc ht,encoded_good hc hj,fun m u => ⟨encode_spec hc ht hn m u,?_⟩⟩
  rw [he m]
  exact encode_spec hc hj hd m u

/- The requested allowance uses one bound for every finite target and
every conjugate. Only the recipe lists remain external to this builder. -/
def quota (c : FieldCode) (a : Fr) := cap c (invF c a)
def allowance (c : FieldCode) (o l : List Fr) :=
  1 + 2 * (separator c o + 2) + l.foldr (fun a n => 2 * quota c a + n) (0 : ℕ)
def denominator (x : Node) (a : Context) :=
  4 * (dim a.1 * (slow x.2.2.1+2)) * allowance a.1 a.2.1 a.2.2.2.1

abbrev Request := State × Coeff × ℕ × (Poly × Poly) × ℕ
abbrev Recipes := (List Poly × List Poly) × (List Poly × List Poly) ×
    List Coeff × List Poly × List Poly
abbrev Provider := Request →. Recipes

def ask (s : State) : Request :=
  let r := s.2.2.2.2.1.length
  (s,minimal s.2.1,r+2,pair s.2.1 s.1 s.2.2.2.2.2.2 r,denominator s.1 s.2)

def fill (a : Request) (h : Recipes) : R31Effective.Code.Data :=
  (a.2.1,a.2.2.1,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,a.2.2.2.2 - 1)

def serve (service : Provider) (s : State) :=
  Part.map (fill (ask s)) (service (ask s))

theorem ask_comp : Computable ask := by
  have : Prog minimal := fromComp minimal_comp
  have : Prog pair := pair_prog
  have : Prog dim := jobs_prog.1
  have : Prog slow := by unfold slow; code_proof
  have : Prog cap := cap_prog.2
  have : Prog invF := arithmetic_prog.2.2.2.2.1
  have : Prog quota := by unfold quota; code_proof
  have : Prog separator := separator_prog
  have : Prog allowance := by unfold allowance; code_proof
  have : Prog denominator := by unfold denominator; code_proof
  apply toComp
  unfold ask
  dsimp only
  code_proof

theorem serve_partrec {service : Provider} (hs : Partrec service) : Partrec (serve service) := by
  have hf : Computable₂ fill := by apply toComp₂; unfold fill; code_proof
  exact (hs.map hf).comp ask_comp

variable [NumberField K] {o : List Fr} {a : Context} {n : ℕ} {ambient : Fin n → Kˣ}
    {V : ℕ → AbsoluteValue K ℝ} {v : AbsoluteValue K ℝ} {G : Subgroup Kˣ}

theorem quota_spec (hc : Isolates c z) {l : List Fr} (hb : Based z l σ g) (i : Fin r) :
    let q := quota c (dataAt l i.val)
    ∃ L : ℕ, 0 < L ∧ L ≤ q ∧ IsIntegral ℤ ((L : K) * (g i : K)) ∧
      ∀ ρ : K →+* ℂ, ‖ρ ((L : K) * (g i : K))‖ ≤ q := by
  have hr : Reads z (invF c (dataAt l i.val)) (σ ((g i)⁻¹ : Kˣ)) := by
    rw [Units.val_inv_eq_inv_val,map_inv₀]
    exact readInv hc (hb.2 i)
  obtain ⟨h1,h2,h3,h4⟩ := cap_one σ _ hc hr
  rw [Units.val_inv_eq_inv_val,inv_inv] at h3 h4
  exact ⟨_,h1,h2,h3,h4⟩

theorem allowance_eq (c : FieldCode) (o l : List Fr) :
    allowance c o l = 1 + 2 * (separator c o + 2) +
      ∑ i : Fin l.length, 2 * quota c (l.get i) := by
  unfold allowance
  have he : l.foldr (fun a n => 2 * quota c a + n) (0 : ℕ) =
      (l.map fun a => 2 * quota c a).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (2 * quota c a + ·) ih
  rw [he,← List.sum_ofFn,← Function.comp_def (f := fun a => 2 * quota c a) (g := l.get),
    ← List.map_ofFn,List.ofFn_get]

theorem quota_bound {l : List Fr} (hc : Isolates c z) (hb : Based z l σ g)
    {p₀ : ℕ} (hp : 0 < p₀) (hS : p₀ ≤ separator c o + 2) :
    1 + 2 * Real.log p₀ +
      (∑ i : Fin r, 2 * Real.log (quota c (dataAt l i.val))) ≤ (allowance c o l : ℝ) := by
  obtain ⟨rfl,hb'⟩ := hb
  rw [allowance_eq,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum]
  apply add_le_add
  · apply add_le_add_right
    have hl := Real.log_le_sub_one_of_pos (show 0 < (p₀ : ℝ) by exact_mod_cast hp)
    have hle : (p₀ : ℝ) ≤ ↑(separator c o + 2) := by exact_mod_cast hS
    linarith
  · apply Finset.sum_le_sum
    intro i _
    obtain ⟨L,hL,hq,_⟩ := quota_spec hc (g := g) (l := l) (σ := σ) ⟨rfl,hb'⟩ i
    have hp' : (0 : ℝ) < quota c (dataAt l i.val) := by exact_mod_cast hL.trans_le hq
    have hv : dataAt l i.val = l.get i := by simp [dataAt]
    rw [Nat.cast_mul,Nat.cast_ofNat,← hv]
    linarith [Real.log_le_sub_one_of_pos hp']

theorem ask_spec (hs : Scene σ α z c o ambient V)
    (hx : Local σ z c o ambient V v x a p b G g) (ha : alone x.2.1 = false) :
    let q := ask (x,a)
    let w := q.2.2.2.1
    let e := weights x.2.1 a.2.2.2.2.2 r
    let b' := translateBase g x a.2.2.2.2.2 b
    q.2.1 = minimal c ∧ q.2.2.1 = r+2 ∧ Good r w.1 ∧ Good r w.2 ∧
    (∀ (m : ℕ) (u : K), w.1.eval z (coords σ g m u) = σ (expSum x.2.1.toFinset p b' m) ∧
      w.2.eval z (coords σ g m u) = σ (euler x.2.1.toFinset (weight e) p b' m)) ∧
    0 < q.2.2.2.2 ∧ ∀ h : Recipes, (R31Effective.Code.packet (fill q h)).2.2 = (1,q.2.2.2.2) := by
  obtain ⟨hc,ho,_,_,_,hg,_,ht,_⟩ := hx
  obtain ⟨h1,h2,h3⟩ := pair_spec hs.1 ht (many ht.1 ha)
  have hp : 0 < dim a.1 := by rw [hc,scene_dim hs]; exact Module.finrank_pos
  have hu : 0 < denominator x a := by unfold denominator allowance; positivity
  dsimp only [ask]
  rw [hc,hg.1]
  refine ⟨rfl,rfl,h1,h2,h3,hu,fun h => ?_⟩
  exact Prod.ext rfl (Nat.sub_add_cancel hu)

theorem cutoff_from_recipes {f : Solver} {service : Provider} (hf : Partrec f)
    (hs : Positive f) (he : Partrec service) (h : AlongGeometry f (serve service)) :
    ∃ B : Datum → ℕ, Computable B ∧
      (∀ d, B d ∈ PFun.fix (walkStep (prepared (runOnce f (serve service) discriminant)))
        (beginWork first d)) ∧
      ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false :=
  cutoff_with_geometry hf hs (serve_partrec he) h

end R31Query57
