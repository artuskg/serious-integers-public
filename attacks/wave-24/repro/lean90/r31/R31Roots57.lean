import R31Walk57

set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000
noncomputable section
namespace R31Roots57
open Polynomial IntermediateField R31Effective R31Expand56 R31Producer57 R31Relations57 R31Places57
open R31Finite57 R31Pullback57 R31Successors57 R31Walk57 Row31 Row31.Machine Row31.Ladder Row31.Phase
open R31Expand56.Ready SkolemPositivity.Arithmetic.Roth.Positivity SkolemPositivity.Arithmetic.Roth.Subspace

variable {d : Datum} {c : FieldCode} {z : ℂ} {s r : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

def eye (n : ℕ) := (List.range n).map fun i =>
  (List.range n).map fun j => bif same j i then (1 : ℤ) else 0
def start (t : Seed56) (ch : Charts) : State :=
  let c := t.2.1.2.1
  let S := inventory c ch.1 (dim c)
  ((List.range S.length,Encode.dom t.2.1.1,scale t.1,0),c,ch.1,(true,0),ch.1,
    eye ch.1.length,ch.2)
abbrev Raw := Tag × Packed × Charts
def openState (a : Raw) : Part State :=
  bif a.1.1 then Part.some (start (readSeed a.1.2) a.2.2) else
    Part.map (fun t => (readNode a.1.2,t)) (restore (readNode a.1.2))
def runOnce (f : Solver) (enc : Geometry) (disc : Disc) (a : Raw) : Part Job :=
  (openState a).bind (execute f enc disc)
def seedState (d : Datum) (s : ℕ) := start (seed56 d s) (chart d s)
def measureTag (a : Tag) :=
  bif a.1 then rank (start (readSeed a.2) (install (payload a)).2.2).1
  else rank (readNode a.2)

theorem start_prog : Prog start := by
  have : Prog inventory := comparison_prog.1
  have : Prog dim := jobs_prog.1
  have : Prog Encode.idx := by unfold Encode.idx; code_proof
  have : Prog Encode.dom := by unfold Encode.dom; code_proof
  have : Prog scale := fromComp scale_comp
  have : Prog eye := by unfold eye; code_proof
  have h : Prog start := by unfold start; dsimp only; code_proof
  exact h

theorem opening_partrec : Partrec openState := by
  have hs : Computable readSeed := Computable.option_getD Computable.decode (Computable.const default)
  have hr : Computable readNode := Computable.option_getD Computable.decode
    (Computable.const ([],[],0,0))
  have : Prog readSeed := fromComp hs
  have : Prog start := start_prog
  have hi : Computable (fun a : Raw => readNode a.1.2) :=
    hr.comp (Computable.snd.comp Computable.fst)
  have hh : Computable (fun a : Raw => start (readSeed a.1.2) a.2.2) := by apply toComp; code_proof
  exact Partrec.cond (Computable.fst.comp Computable.fst) hh.partrec
    ((restore_partrec.comp hi).map ((hi.comp Computable.fst).pair Computable.snd))

theorem once_partrec {f : Solver} {enc : Geometry} {disc : Disc} (hf : Partrec f)
    (he : Partrec enc) (hd : Partrec disc) : Partrec (runOnce f enc disc) :=
  opening_partrec.bind ((execute_partrec hf he hd).comp Computable.snd)

theorem open_root (d : Datum) (s : ℕ) :
    openState (install (payload (true,Encodable.encode (seed56 d s)))) =
      Part.some (seedState d s) ∧
    measureTag (true,Encodable.encode (seed56 d s)) = rank (seedState d s).1 := by
  simp only [measureTag,openState,installed,Bool.cond_true,seed_round,seedState,and_self]

theorem open_child (x : Node) :
    openState (install (payload (false,Encodable.encode x))) =
      Part.map (fun a => (x,a)) (restore x) ∧
    measureTag (false,Encodable.encode x) = rank x := by
  simp only [measureTag,openState,install,payload,Bool.cond_false,readNode,
    Encodable.encodek,Option.getD_some,and_self]

theorem eye_eq (n : ℕ) : matrix (eye n) n n = fun i => axisRow i := by
  funext i j
  simp [matrix,matrixRow,eye,i.isLt,j.isLt,same,axisRow,Fin.ext_iff]

theorem selected_indices (h : Represents d (obtainTicket d) z β Q) :
    (Encode.dom (obtainTicket d).1).toFinset = (dominantIndices β).image Fin.val := by
  rw [h.2.1]
  ext i
  rw [List.mem_toFinset,Finset.mem_image]
  constructor
  · intro hi
    have hs : i < s := by simpa [Encode.profile] using Encode.dom_bound hi
    exact ⟨⟨i,hs⟩,(Encode.profile_dom β Q _).mp hi,rfl⟩
  rintro ⟨j,hj,rfl⟩
  exact (Encode.profile_dom β Q j).mpr hj

theorem scalar_poly (L : List Fr) (P : ℂ[X])
    (hd : P.natDegree < L.length) (hr : ∀ i < L.length,
      ∃ f, L[i]? = some f ∧ Reads z f (P.coeff i)) :
    ∃ p : ℚ⟮z⟯[X], p.map (R31Relations57.place z) = P ∧
      Describes (R31Relations57.place z) z L p := by
  have h (i) (hi : i < L.length) : P.coeff i ∈ ℚ⟮z⟯ := by
    obtain ⟨_,_,h⟩ := hr _ hi
    exact fractionIn h
  let a := fun i => if hi : i < L.length then (⟨P.coeff i,h i hi⟩ : ℚ⟮z⟯) else 0
  let p : ℚ⟮z⟯[X] := ∑ i ∈ Finset.range L.length, C (a i) * X^i
  have he : p.map (R31Relations57.place z) = P := by
    ext i
    rw [coeff_map]
    simp only [p,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]
    by_cases hi : i < L.length
    · rw [ite_eq_left hi]
      simp only [a,dite_eq_left hi]
      rfl
    · rw [ite_eq_right hi,map_zero,coeff_eq_zero_of_natDegree_lt (hd.trans_le (le_of_not_gt hi))]
  refine ⟨p,he,?_,?_⟩
  · rw [← natDegree_map_eq_of_injective (R31Relations57.place z).injective p,he]
    exact hd
  intro i
  obtain ⟨f,hf,hv⟩ := hr _ i.isLt
  rw [← coeff_map,he]
  rw [List.getElem?_eq_getElem i.isLt] at hf
  rw [List.get_eq_getElem,Option.some.inj hf]
  exact hv

theorem grid_image (hr : Represents d (obtainTicket d) z β Q)
    (g : Fin r → ℚ⟮z⟯ˣ) (w : Fin s → Fin r → ℤ) (τ : Fin s → ℂ)
    (ht : ∀ i, τ i ^ period56 d = 1) (u : ℕ)
    (hi : Set.InjOn (fun i => imageWord z g (w i)) ↑(dominantIndices β))
    (t : Grid) (rows : ∀ i, ∃ q : List ℤ × List Fr, t[i.val]? = some q ∧
      q.1 = List.ofFn (w i) ∧ q.2.length = d.1.1.length ∧
      ∀ j < d.1.1.length, ∃ f, q.2[j]? = some f ∧ Reads z f ((C (τ i ^ u) * Q i).coeff j))
    (x : Node) (hs : x.2.1 = Encode.dom (obtainTicket d).1)
    (ne : (dominantIndices β).Nonempty) :
    ∃ (p : ℕ → ℚ⟮z⟯[X]) (b : ℕ → ℚ⟮z⟯), Carries (R31Relations57.place z) z g x t p b ∧
      ∀ m, R31Relations57.place z (expSum x.2.1.toFinset p b m) =
        expSum (dominantIndices β) (fun i => C (τ i ^ u) * Q i) (fun i => imageWord z g (w i)) m := by
  have hh (i : Fin s) :
      vector t r i.val = w i ∧
      ∃ p : ℚ⟮z⟯[X], p.map (R31Relations57.place z) = C (τ i ^ u) * Q i ∧
        p ≠ 0 ∧ Describes (R31Relations57.place z) z (line t i.val).2 p := by
    obtain ⟨q,hq,hw,hl,hf⟩ := rows i
    have hline : line t i.val = q := by rw [line,hq]; rfl
    have hn : τ i ≠ 0 := by
      intro e
      have := ht i
      rw [e,zero_pow (period_pos d).ne'] at this
      exact zero_ne_one this
    have hne : C (τ i ^ u) * Q i ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hn)) ((sampled hr.1).2.2.2.1 i)
    have hdeg : (C (τ i ^ u) * Q i).natDegree < q.2.length := by
      rw [hl]
      apply natDegree_mul_le.trans_lt
      rw [natDegree_C,zero_add]
      exact (Finset.single_le_sum (f := fun j => (Q j).natDegree+1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (sampled hr.1).2.2.2.2.1
    obtain ⟨p,he,hd⟩ := scalar_poly q.2 _ hdeg (by rw [hl]; exact hf)
    refine ⟨?_,p,he,fun e => hne (he.symm.trans (by simp [e])),by rw [hline]; exact hd⟩
    funext j
    rw [vector,atAxis,hline,hw]
    simp [coord]
  choose P hP using fun i => (hh i).2
  let p := fun i => if h : i < s then P ⟨i,h⟩ else 0
  let b := fun i => (word g (vector t r i) : ℚ⟮z⟯)
  have hp (i : Fin s) : p i.val = P i := dite_eq_left i.isLt
  have hb (i : Fin s) : R31Relations57.place z (b i.val) = imageWord z g (w i) := by
    unfold b
    rw [(hh i).1]
    rfl
  have hsup := congrArg List.toFinset hs |>.trans (selected_indices hr)
  refine ⟨p,b,⟨hsup.symm ▸ ne.image _,?_,?_⟩,?_⟩
  · intro i hi' j hj hij
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (hsup ▸ hi' : i ∈ (dominantIndices β).image Fin.val)
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp (hsup ▸ hj : j ∈ (dominantIndices β).image Fin.val)
    exact congrArg Fin.val (hi hk hl (by dsimp only; rw [← hb,← hb,hij]))
  · intro i hi'
    rw [hsup] at hi'
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi'
    rw [hp]
    exact ⟨rfl,(hP k).2⟩
  · intro m
    rw [expSum,hsup,Finset.sum_image Fin.val_injective.injOn,map_sum,expSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_pow,hb,hp,← eval_map_apply,map_natCast,(hP i).1]

/- Mathematical interpretations are witnesses, never input to runOnce. -/
def Realized (a : State) (hit : Option ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → K[X]) (b : ℕ → K) (G : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    Scene σ α z c o ambient V ∧ Local σ z c o ambient V v a.1 a.2 p b G g ∧
    ∀ m ∈ hit, small (target v V a.2) a.1 p b m

theorem root_scene (hl : live d = true) (s : ℕ) (hit : Option ℕ)
    (hh : ∀ m ∈ hit, R31Expand56.hit (Encodable.encode (seed56 d s)) m) :
    Realized (seedState d s) hit := by
  obtain ⟨z,β,Q,hr⟩ := extracted hl
  obtain ⟨u,hu,he⟩ := live_pivot hl hr
  let _ : FiniteDimensional ℚ ℚ⟮z⟯ := (acceptedField hr.2.2.1).2
  let _ : NumberField ℚ⟮z⟯ := NumberField.mk
  let g := lifted (phaseUnit hr u hu) (findBasis d)
  let v := NumberField.place (R31Relations57.place z)
  let a := seedState d s
  have hc := hr.2.2.1
  have hd := (field_interface hc).2.2
  obtain ⟨hf,hg,hv,ht,hi,hr',hs⟩ := chart_spec hl hr u hu he s
  obtain ⟨p,b,hgrid,hmap⟩ := grid_image hr g _ _ ht s hi (chart d s).2 hr' a.1 rfl ⟨u,hu⟩
  have hD : dim (obtainTicket d).2.1 = Module.finrank ℚ ℚ⟮z⟯ := by
    rw [dim,hd,Nat.add_sub_cancel]
  obtain ⟨V,hV,hdet⟩ := initial hc hg hf (α := AdjoinSimple.gen ℚ z) rfl (selected_arch hc) hD
  refine ⟨ℚ⟮z⟯,inferInstance,inferInstance,R31Relations57.place z,AdjoinSimple.gen ℚ z,z,
    (obtainTicket d).2.1,(chart d s).1,_,g,V,v,p,b,wordsGroup g,_,g,
    ⟨hc,rfl,hd,hg,hV⟩,
    ⟨rfl,rfl,.inl ⟨R31Relations57.place z,fun _ => rfl⟩,
      fun _ hj => List.mem_range.mp hj,hf,hg,?_,hgrid,hdet,?_,hv⟩,?_⟩
  · intro j
    change g j = word g (matrix (eye (chart d s).1.length) _ _ j)
    rw [hg.1,eye_eq,axis_word]
  · exact fun i => ⟨axisRow i,axis_word g i⟩
  · intro m hm
    have hh' := hh m hm
    rw [R31Expand56.hit,seed_round,seed56] at hh'
    obtain ⟨hmod,z',β',Q',j,hr'',hj,_,hsmall⟩ := hh'
    obtain ⟨rfl,rfl,rfl⟩ := R31Expand56.unique hr hr''
    have heq : j = u := Fin.ext (hj.trans he.symm)
    subst j
    change ‖R31Relations57.place _ (expSum a.1.2.1.toFinset p b m)‖ * sep (scale d)^m ≤ 1
    rw [hmap m,hs m hmod]
    exact hsmall

/- Path uses only actual selected roots and the unique computed jobs.
The geometry and the discriminant are required only along those paths. -/
inductive Path (f : Solver) (enc : Geometry) (disc : Disc) : Tag → Prop where
  | root (d : Datum) (s : ℕ) (hd : live d = true) (hs : s < period56 d) :
      Path f enc disc (true,Encodable.encode (seed56 d s))
  | edge {t : Tag} (ht : Path f enc disc t) {j : Job}
      (hj : j ∈ runOnce f enc disc (install (payload t))) {i : ℕ}
      (hi : i ∈ (Ready.run (planOf j)).2) : Path f enc disc (false,i)

def WithInput (enc : Geometry) (disc : Disc) (a : State) (hit : Option ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → K[X]) (b : ℕ → K) (G : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    Scene σ α z c o ambient V ∧ Local σ z c o ambient V v a.1 a.2 p b G g ∧
    (∀ m ∈ hit, small (target v V a.2) a.1 p b m) ∧
    (alone a.1.2.1 = false → (NumberField.discr K).natAbs ∈ disc a.2.1 ∧
      Geometric enc σ z V v a.1 a.2 p b g)

def Along (f : Solver) (enc : Geometry) (disc : Disc) :=
  ∀ t, Path f enc disc t → ∀ a ∈ openState (install (payload t)),
    ∀ hit, Realized a hit → WithInput enc disc a hit

def Meaning (t : Tag) (hit : Option ℕ) :=
  ∃ a ∈ openState (install (payload t)), measureTag t = rank a.1 ∧ Realized a hit
def validChild (f : Solver) (enc : Geometry) (disc : Disc) (i : ℕ) :=
  Path f enc disc (false,i) ∧ Meaning (false,i) none
def late (i m : ℕ) := Meaning (false,i) (some m)

variable {f : Solver} {enc : Geometry} {disc : Disc}

theorem seen_meaning {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {α : K}
    {o : List Fr} {n : ℕ} {ambient : Fin n → Kˣ} {V : ℕ → AbsoluteValue K ℝ}
    {v : AbsoluteValue K ℝ} {i : ℕ} {hit : Option ℕ}
    (h : Scene σ α z c o ambient V) (hs : Seen σ z c o ambient V v i hit) :
    Meaning (false,i) hit := by
  obtain ⟨y,rfl,a,ha,p,b,G,r,g,hx,hh⟩ := hs
  refine ⟨(y,a),?_,(open_child y).2,_,inferInstance,inferInstance,σ,α,z,c,o,n,ambient,
    V,v,p,b,G,r,g,h,hx,hh⟩
  rw [(open_child y).1]
  exact Part.mem_map _ ha

theorem meaning_root (hl : live d = true) (s : ℕ) (hit : Option ℕ)
    (hh : ∀ m ∈ hit, R31Expand56.hit (Encodable.encode (seed56 d s)) m) :
    Meaning (true,Encodable.encode (seed56 d s)) hit := by
  exact ⟨seedState d s,by rw [(open_root d s).1]; exact Part.mem_some _,
    (open_root d s).2,root_scene hl s hit hh⟩

theorem start_ok (t : Tag) (ht : reachableTag (validChild f enc disc) t) :
    Path f enc disc t ∧ Meaning t none ∧ ∀ m, event late t m → Meaning t (some m) := by
  obtain ⟨b,i⟩ := t
  cases b with
  | false =>
    change validChild f enc disc i at ht
    exact ⟨ht.1,ht.2,fun _ h => h⟩
  | true =>
    change ∃ d s, live d = true ∧ s < period56 d ∧ i = Encodable.encode (seed56 d s) at ht
    obtain ⟨d,s,hd,hs,rfl⟩ := ht
    refine ⟨Path.root d s hd hs,meaning_root hd s none (by simp),?_⟩
    intro m hm
    simp only [event,↓reduceIte] at hm
    refine meaning_root hd s (some m) ?_
    intro i hi
    rw [← Option.mem_some_iff.mp hi]
    exact hm

theorem paid_once (hf : Positive f) (h : Along f enc disc) (t : Tag) (ht : Path f enc disc t)
    (hit : Option ℕ) (hs : Meaning t hit) :
    ∃ j ∈ runOnce f enc disc (install (payload t)),
      let job := Ready.run (planOf j)
      (∀ i ∈ job.2, validChild f enc disc i ∧ Drop (measureTag (false,i)) (measureTag t)) ∧
      ∀ m ∈ hit, job.1 ≤ m → ∃ i ∈ job.2, late i m := by
  obtain ⟨a,ha,he,hm⟩ := hs
  obtain ⟨K,hK,hN,σ,α,z,c,o,n,ambient,V,v,p,b,G,r,g,hscene,hx,hh,hi⟩ := h _ ht _ ha hit hm
  obtain ⟨j,hj,hchildren,hcover⟩ := paid hscene hx hf (fun ha => (hi ha).1) (fun ha => (hi ha).2)
  have hcall : j ∈ runOnce f enc disc (install (payload t)) := Part.mem_bind_iff.mpr ⟨a,ha,hj⟩
  refine ⟨j,hcall,?_,?_⟩
  · intro i hi
    obtain ⟨hy,hd⟩ := hchildren i hi
    rw [he]
    exact ⟨⟨Path.edge ht hcall hi,seen_meaning hscene hy⟩,hd⟩
  · intro m hm hprice
    obtain ⟨i,hi',hs⟩ := hcover m hprice (hh m hm)
    exact ⟨i,hi',seen_meaning hscene hs⟩

theorem ok (hf : Positive f) (h : Along f enc disc) :
    ∀ t, reachableTag (validChild f enc disc) t →
      ∃ j ∈ runOnce f enc disc (install (payload t)),
        let job := Ready.run (planOf j)
        (∀ i ∈ job.2, validChild f enc disc i ∧ Drop (measureTag (false,i)) (measureTag t)) ∧
        ∀ m, job.1 ≤ m → event late t m → ∃ i ∈ job.2, late i m := by
  intro t ht
  obtain ⟨hpath,h0,hh⟩ := start_ok t ht
  obtain ⟨j,hj,hs,_⟩ := paid_once hf h t hpath none h0
  refine ⟨j,hj,hs,?_⟩
  intro m hm hit
  obtain ⟨k,hk,_,hc⟩ := paid_once hf h t hpath (some m) (hh m hit)
  have eq := Part.mem_unique hj hk
  subst k
  exact hc m rfl hm

theorem cutoff_on_paths (hf : Partrec f) (hs : Positive f)
    (he : Partrec enc) (hd : Partrec disc) (h : Along f enc disc) :
    ∃ B : Datum → ℕ, Computable B ∧
      (∀ d, B d ∈ PFun.fix (walkStep (prepared (runOnce f enc disc))) (beginWork first d)) ∧
      ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false :=
  prepared_splice (once_partrec hf he hd) (validChild f enc disc) late measureTag (ok hs h)

end R31Roots57
