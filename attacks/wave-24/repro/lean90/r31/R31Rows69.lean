import R31RowsData69
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Rows69
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31General64 (spanOne)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad LocalData ProjectiveData Criterion Singular)
open R31Centres67
open R31Repair67 (Sq)
open R31Plane68
open R31Faces66 (Star Edge gap)
open R31Image68 (rel Laurent sectionAt Restricts ReducedChart trim)
variable {K F R : Type} [Field K] [Field F] [CommRing R] {α : K} {σ : K →+* ℂ}
  {q : Request} {a : State} {f : Solver} {H G : Rows K q}

section Ideals
variable {c : Bool} {h x y s t : R}

theorem cover [IsLocalRing R] (c : Bool) (h x y s t : R)
    (base : IsUnit h ∨ IsUnit x ∨ IsUnit y) (fib : IsUnit s ∨ IsUnit t) :
    PatchOK c h x y s t := by
  refine ⟨?_,fib⟩
  by_cases hh : IsUnit h
  · exact .inl hh
  let M := IsLocalRing.maximalIdeal R
  have hm : h ∈ M := (IsLocalRing.mem_maximalIdeal h).mpr hh
  rcases base.resolve_left hh with hx|hy
  · refine .inr (.inl ⟨hx,IsLocalRing.notMem_maximalIdeal.mp ?_⟩)
    intro a
    cases c
    · apply (IsLocalRing.notMem_maximalIdeal.mpr hx)
      exact sub_add_cancel x h ▸ M.add_mem (show x-h ∈ M from a) hm
    · apply (IsLocalRing.notMem_maximalIdeal.mpr (hx.pow 2))
      have h2 : h^2 ∈ M := by rw [sq]; exact M.mul_mem_left _ hm
      simpa only [add_sub_cancel_right] using M.sub_mem (show x^2+h^2 ∈ M from a) h2
  refine .inr (.inr (IsLocalRing.notMem_maximalIdeal.mp ?_))
  intro a
  exact IsLocalRing.notMem_maximalIdeal.mpr hy (by simpa only [sub_add_cancel] using M.add_mem a hm)

theorem addGen (a : R) (S : Set R) :
    Ideal.span (insert a S) = Ideal.span {a} ⊔ Ideal.span S := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro b (rfl|hb)
    · exact (show Ideal.span {b} ≤ Ideal.span {b} ⊔ Ideal.span S from le_sup_left)
        (Ideal.subset_span (Set.mem_singleton _))
    exact (show Ideal.span S ≤ Ideal.span {a} ⊔ Ideal.span S from le_sup_right)
      (Ideal.subset_span hb)
  exact sup_le (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
    (Ideal.span_mono (Set.subset_insert _ _))

theorem rowForm (c : Bool) (d : ℕ) (h x y s t : R) :
    rowIdeal c d h x y s t =
      (Ideal.span {t*h^2} ⊔ Ideal.span {t*x*y}) ⊔
      (Ideal.span {coeffU c d h s * up c h x} ⊔ Ideal.span {s*h^(d+1)*(y-h)}) := by
  rw [rowIdeal,sections,show {u | u ∈ [t*h^2,coeffU c d h s * up c h x,s*h^(d+1)*(y-h),t*x*y]} =
    ({t*h^2,coeffU c d h s * up c h x,s*h^(d+1)*(y-h),t*x*y} : Set R) by ext; simp,
    addGen,addGen,addGen]
  ac_rfl

theorem resForm (c : Bool) (d : ℕ) (h x y s t : R) :
    residualIdeal c d h x y s t =
      (Ideal.span {t*h^2} ⊔ Ideal.span {t*x*y}) ⊔
      (Ideal.span {s*h^(d+1)} ⊔ Ideal.span {fourth c d h x s}) := by
  rw [residualIdeal,addGen,addGen,addGen,sup_assoc]

theorem pairQuad (k h x : R) :
    Ideal.span {k*(x^2+h^2)} ⊔ Ideal.span {k*h} =
    Ideal.span {k*h} ⊔ Ideal.span {k*x^2} := by
  rw [← addGen,← addGen]
  have mult (I : Ideal R) (m : k*h ∈ I) : k*h^2 ∈ I := by
    rw [sq,← mul_assoc]; exact I.mul_mem_right h m
  rw [mul_add]
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro z (rfl|hz)
    · exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (mult _ (Ideal.subset_span (by simp)))
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact Ideal.subset_span (by simp)
  rintro z (rfl|hz)
  · exact Ideal.subset_span (by simp)
  obtain rfl := Set.mem_singleton_iff.mp hz
  let I := Ideal.span ({k*x^2+k*h^2,k*h} : Set R)
  have m : k*x^2+k*h^2 ∈ I := Ideal.subset_span (by simp)
  simpa using I.sub_mem m (mult I (Ideal.subset_span (by simp)))

theorem infinity (d : ℕ) (s : R)
    (hu : (IsUnit x ∧ IsUnit (up c h x)) ∨ IsUnit (y-h)) :
    Ideal.span {coeffU c d h s * up c h x} ⊔ Ideal.span {s*h^(d+1)*(y-h)} =
    Ideal.span {s*h^(d+1)} ⊔ Ideal.span {fourth c d h x s} := by
  cases c
  · simp only [coeffU,fourth,Bool.false_eq_true,ite_false,sup_idem]
    rcases hu with ⟨_,hx⟩|hy
    · rw [Ideal.span_singleton_mul_right_unit hx,sup_eq_left]
      exact Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right _ _)
    rw [Ideal.span_singleton_mul_right_unit hy,sup_eq_right]
    exact Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right _ _)
  · simp only [coeffU,fourth,ite_true,pow_succ h d,← mul_assoc]
    rcases hu with ⟨hx,hx'⟩|hy
    · rw [Ideal.span_singleton_mul_right_unit hx',Ideal.span_singleton_mul_right_unit (hx.pow 2),
        sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr
          ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))]
      symm
      rw [sup_eq_right]
      exact Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right _ _)
    rw [Ideal.span_singleton_mul_right_unit hy]
    exact pairQuad _ _ _

theorem factor (c : Bool) (d : ℕ) : Factor c d := by
  intro A _ h x y s t pat
  rw [rowForm,resForm,pointIdeal,addGen,addGen]
  rcases pat with ⟨hh|hu,hst⟩
  · rw [Ideal.span_singleton_mul_right_unit (hh.pow 2)]
    have le : Ideal.span {t*x*y} ≤ Ideal.span {t} :=
      Ideal.span_singleton_le_span_singleton.mpr ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    rw [sup_eq_left.mpr le]
    rcases hst with hs|ht
    · have hsu : IsUnit (coeffU c d h s) := by
        unfold coeffU; split <;> exact hs.mul (hh.pow _)
      have hsv := hs.mul (hh.pow (d+1))
      rw [Ideal.span_singleton_mul_left_unit hsu,Ideal.span_singleton_mul_left_unit hsv,
        Ideal.span_singleton_eq_top.mpr hsv,top_sup_eq,sup_top_eq,Ideal.mul_top]
    rw [Ideal.span_singleton_eq_top.mpr ht,top_sup_eq,top_sup_eq,top_sup_eq,Ideal.mul_top]
  rw [infinity d s hu]
  have u : Ideal.span {up c h x} ⊔ Ideal.span {y-h} = ⊤ := by
    rcases hu with ⟨_,a⟩|b
    · rw [Ideal.span_singleton_eq_top.mpr a,top_sup_eq]
    rw [Ideal.span_singleton_eq_top.mpr b,sup_top_eq]
  rw [u,sup_top_eq,Ideal.top_mul]

theorem affine (c : Bool) (d : ℕ) (x y t : R) :
    rowIdeal c d 1 x y 1 t = Ideal.span ({t,centreU c x,y-1} : Set R) := by
  rw [factor c d 1 x y 1 t ⟨.inl isUnit_one,.inl isUnit_one⟩,resForm,
    Ideal.span_singleton_eq_top.mpr (isUnit_one.mul (isUnit_one.pow (d+1))),
    top_sup_eq,sup_top_eq,Ideal.mul_top]
  cases c <;> simp [pointIdeal,centreU,up]

theorem frame (K : Type) [Field K] (hd : dimQ q = 3) (c : Bool) : FrameLaw K q c := by
  intro A _ φ h s d x y t
  have ev : ((pointRows K q c).map inc).map φ = [t,centreU c x,y-1,x*y*t] := by
    cases c <;> simp [pointRows,inc,hd,x,y,t,centreU]
  have framed : sections c d h (h*x) (h*y) s (s*h^d*t) =
      [s*h^(d+2)*t,s*h^(d+2)*centreU c x,s*h^(d+2)*(y-1),s*h^(d+2)*(x*y*t)] := by
    cases c <;> simp [sections,coeffU,up,centreU,pow_add] <;> ring_nf <;> trivial
  refine ⟨?_,?_⟩
  · have he := congrArg (List.map (fun u => s*h^(d+2)*u)) ev
    rw [List.map_map] at he
    exact framed.trans he.symm
  intro hh hs
  have hu := hs.mul (hh.pow (d+2))
  rw [rowIdeal,framed,show {u | u ∈ [s*h^(d+2)*t,s*h^(d+2)*centreU c x,
      s*h^(d+2)*(y-1),s*h^(d+2)*(x*y*t)]} = ({s*h^(d+2)*t,s*h^(d+2)*centreU c x,
      s*h^(d+2)*(y-1),s*h^(d+2)*(x*y*t)} : Set A) by ext; simp,
    addGen,addGen,addGen,Ideal.span_singleton_mul_left_unit hu,Ideal.span_singleton_mul_left_unit hu,
    Ideal.span_singleton_mul_left_unit hu,Ideal.span_singleton_mul_left_unit hu,
    ← addGen,← addGen,← addGen,centreIdeal]

theorem pointBlow (c : Bool) (d : ℕ) (x y t e : R) (he : e ∈ [t,centreU c x,y-1,x*y*t])
    (ht : e ∣ t) (hx : e ∣ centreU c x) (hy : e ∣ y-1) :
    rowIdeal c d 1 x y 1 t = Ideal.span {e} := by
  rw [affine,← centreIdeal]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro a ha
    apply Ideal.mem_span_singleton.mpr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact ht
    · exact hx
    · exact hy
    exact ht.trans (dvd_mul_left _ _)
  apply Ideal.span_mono
  simpa using he

theorem splitCentre (i x y t : R) (hi : i^2+1 = 0) (u : IsUnit (2*i)) :
    pointIdeal true 1 x y t =
      Ideal.span ({t,x-i,y-1} : Set R) * Ideal.span ({t,x+i,y-1} : Set R) := by
  let A := Ideal.span ({t,x-i,y-1} : Set R)
  let B := Ideal.span ({t,x+i,y-1} : Set R)
  have a : x-i ∈ A := Ideal.subset_span (by simp)
  have b : x+i ∈ B := Ideal.subset_span (by simp)
  have prod : (x-i)*(x+i) = x^2+1 := by linear_combination -hi
  have both (z : R) (za : z ∈ A) (zb : z ∈ B) : z ∈ A * B := by
    have hz : z*(2*i) ∈ A * B := by
      rw [show z*(2*i) = z*(x+i) - (x-i)*z by ring]
      exact (A * B).sub_mem (Ideal.mul_mem_mul za b) (Ideal.mul_mem_mul a zb)
    obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp u
    simpa only [mul_assoc,hr,mul_one] using (A*B).mul_mem_right r hz
  simp only [pointIdeal,up,ite_true,one_pow]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro z (rfl|rfl|hz)
    · exact both _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    · rw [← prod]; exact Ideal.mul_mem_mul a b
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact both _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  rw [Ideal.span_mul_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨u₁,h₁,u₂,h₂,rfl⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h₁ h₂
  rcases h₁ with rfl|rfl|rfl <;> rcases h₂ with rfl|rfl|rfl
  all_goals first
    | apply Ideal.mul_mem_left; apply Ideal.subset_span; simp; done
    | apply Ideal.mul_mem_right; apply Ideal.subset_span; simp; done
    | change (x-i)*(x+i) ∈ Ideal.span ({t,x^2+1,y-1} : Set R); rw [prod]; exact Ideal.subset_span (by simp)

theorem arcsIdeal (c : Bool) (n : ℕ) (h x : R) (hy : IsUnit (1-h)) :
    rowIdeal c (n+3) h x 1 1 1 = Ideal.span ({h^2,x} : Set R) := by
  rw [factor c _ _ _ _ _ _ ⟨.inr (.inr hy),.inl isUnit_one⟩,pointIdeal,addGen,addGen,
    Ideal.span_singleton_eq_top.mpr isUnit_one,top_sup_eq,Ideal.top_mul,resForm,one_mul,
    one_mul,mul_one,one_mul,addGen,sup_eq_left]
  apply sup_le
  · apply le_trans _ le_sup_left
    exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (by omega))
  apply le_trans _ le_sup_left
  apply Ideal.span_singleton_le_span_singleton.mpr
  unfold fourth
  split
  · rw [one_mul]
    exact (pow_dvd_pow _ (by omega : 2 ≤ n+3)).trans (dvd_mul_right _ _)
  rw [one_mul]
  exact pow_dvd_pow _ (by omega)
/-- Principalization gives genuine homogeneous coordinates in the same
    order. Cancellation only takes place over a domain with nonzero pivot. -/
theorem normalizeRows [IsDomain R] (L : List R) (g : R) (ng : g ≠ 0)
    (gen : Ideal.span {u | u ∈ L} = Ideal.span {g}) :
    ∃ W : List R, W.map (fun w => g*w) = L ∧ Ideal.span {u | u ∈ W} = ⊤ := by
  classical
  have div (x : R) (hx : x ∈ L) : ∃ w, x = g*w :=
    Ideal.mem_span_singleton.mp (gen ▸ (show x ∈ Ideal.span {u | u ∈ L} from Ideal.subset_span hx))
  let f := fun x => if hx : x ∈ L then (div x hx).choose else 0
  have eq (x : R) (hx : x ∈ L) : g*f x = x := by
    simp only [f,dite_eq_left hx]
    exact (div x hx).choose_spec.symm
  let J := Ideal.span {u | u ∈ L.map f}
  refine ⟨L.map f,?_,(Ideal.eq_top_iff_one J).mpr ?_⟩
  · rw [List.map_map]
    exact (List.map_congr_left (g := id) eq).trans (List.map_id _)
  have sub : Ideal.span {u | u ∈ L} ≤ Ideal.span {g} * J := by
    apply Ideal.span_le.mpr
    intro x hx
    rw [← eq x hx]
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
      (Ideal.subset_span (List.mem_map.mpr ⟨x,hx,rfl⟩))
  rw [gen] at sub
  have mg : g ∈ Ideal.span {g} * J := sub (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨y,hy,he⟩ := Ideal.mem_span_singleton_mul.mp mg
  have ey : y = 1 := mul_left_cancel₀ ng (by rw [mul_one]; exact he)
  exact ey ▸ hy

end Ideals

theorem degreeBound (c : Bool) (hg : readP α (graphP q) = cuspPoly K c) :
    (if c then 6 else 3) ≤ degreeP (graphP q) := by
  let u := centreU c (X 0 : RingP K)
  have lo : (if c then 2 else 1) ≤ u.totalDegree := by
    cases c
    · have h := totalDegree_add (X 0 - 1 : RingP K) 1
      rw [sub_add_cancel,totalDegree_X,totalDegree_one,max_eq_left (Nat.zero_le _)] at h
      exact h
    have h := totalDegree_sub (X 0 ^ 2 + 1 : RingP K) 1
    rw [add_sub_cancel_right,totalDegree_X_pow,totalDegree_one,max_eq_left (Nat.zero_le _)] at h
    exact h
  have hn : u ≠ 0 := by
    intro e
    rw [e,totalDegree_zero] at lo
    split at lo <;> omega
  have cube : (u^3).totalDegree = u.totalDegree + u.totalDegree + u.totalDegree := by
    rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero _ hn) hn,
      sq,totalDegree_mul_of_isDomain hn hn]
  let v := (X 1 - 1 : RingP K)
  have hv : v.totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
  have hs : (X 2 + v^2).totalDegree ≤ 2 := by
    apply (totalDegree_add _ _).trans
    rw [totalDegree_X,sq]
    exact max_le (by decide) ((totalDegree_mul _ _).trans (by omega))
  have eq : u^3 = (X 2 + v^2) - readP α (graphP q) := by
    rw [hg]; unfold cuspPoly u v; ring
  have le := totalDegree_sub (X 2 + v^2) (readP α (graphP q))
  rw [← eq,cube] at le
  have bound := true_degree α (graphP q)
  cases c <;> simp only [ite_true,Bool.false_eq_true,ite_false] at lo ⊢ <;> omega

section Subdivide
variable {A : Table} {p : Col × Col} {i j : Axis} {c : Bool} {d : ℕ}

theorem edgeIff (e : Edge Tag) : e ∈ conflicts p A ↔
    (∃ i, tag A i = e.1) ∧ (∃ j, tag A j = e.2) ∧ 0 < diff p e.1 ∧ diff p e.2 < 0 := by
  simp only [conflicts,Finset.mem_filter,Finset.mem_product,Finset.mem_image,
    Finset.mem_univ,true_and,and_assoc]

theorem signs (p : Col × Col) (A : Table) (e : Edge Tag) (he : e ∈ conflicts p A) :
    0 < diff p e.1 ∧ diff p e.2 < 0 := (edgeIff e).mp he |>.2.2

theorem decomposeEdge (e : Edge Tag) (he : e ∈ conflicts p A) :
    ∃ i j, e = (tag A i,tag A j) := by
  obtain ⟨a,b⟩ := e
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,_⟩ := (edgeIff _).mp he
  exact ⟨i,j,Prod.ext hi.symm hj.symm⟩

theorem distinctAxes (he : (tag A i,tag A j) ∈ conflicts p A) : i ≠ j := by
  rintro rfl
  obtain ⟨a,b⟩ := signs p A _ he
  exact lt_asymm a b

theorem sumOrder (A : Table) (i j : Axis) (p : Col × Col) :
    fork A i j i = A i + A j ∧
    diff p (tag (fork A i j) i) = diff p (tag A i) + diff p (tag A j) := by
  constructor
  · exact Function.update_self _ _ _
  simp only [fork,Function.update_self,diff,tag,Pi.add_apply,Nat.cast_add]
  ring

theorem starBoth (he : (tag A i,tag A j) ∈ conflicts p A)
    {u v : Axis} (side : (u = i ∧ v = j) ∨ (u = j ∧ v = i)) :
    Star (diff p) (conflicts p A) (conflicts p (fork A u v)) (tag A i,tag A j) := by
  obtain ⟨hi,hj⟩ := signs p A _ he
  have val : diff p (tag (fork A u v) u) = diff p (tag A i) + diff p (tag A j) := by
    rw [(sumOrder A u v p).2]
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact add_comm _ _
  have old (k : Axis) (ne : k ≠ u) : tag (fork A u v) k = tag A k := by
    simp [tag,fork,ne]
  refine ⟨hi,hj,?_⟩
  intro e hm
  obtain ⟨k,l,rfl⟩ := decomposeEdge e hm
  have kl := distinctAxes hm
  obtain ⟨hk,hl⟩ := signs p _ _ hm
  dsimp only at hk hl ⊢
  by_cases ku : k = u
  · subst k
    rw [old l kl.symm] at hl ⊢
    exact .inr (.inl ⟨val,hk,(edgeIff _).mpr ⟨⟨i,rfl⟩,⟨l,rfl⟩,hi,hl⟩⟩)
  rw [old k ku] at hk ⊢
  by_cases lu : l = u
  · subst l
    exact .inr (.inr ⟨val,hl,(edgeIff _).mpr ⟨⟨k,rfl⟩,⟨j,rfl⟩,hk,hj⟩⟩)
  rw [old l lu] at hl ⊢
  refine .inl ⟨(edgeIff _).mpr ⟨⟨k,rfl⟩,⟨l,rfl⟩,hk,hl⟩,?_⟩
  intro eq
  have ki : k = i := congrArg (fun a : Edge Tag => a.1.1) eq
  have lj : l = j := congrArg (fun a : Edge Tag => a.2.1) eq
  exact side.elim (fun h => ku (ki.trans h.1.symm)) (fun h => lu (lj.trans h.1.symm))

theorem orientKeep (h : Oriented A p) (i j : Axis) : Oriented (fork A i j) p := by
  intro k
  by_cases e : k = i
  · subst k
    rw [(sumOrder _ _ _ p).1]
    exact Nat.add_le_add (h i) (h j)
  simpa only [fork,Function.update_of_ne e] using h k

theorem noEdges (h : conflicts p A = ∅) : Oriented A p ∨ Oriented A p.swap := by
  by_cases h1 : Oriented A p
  · exact .inl h1
  unfold Oriented at h1
  push Not at h1
  obtain ⟨i,hi⟩ := h1
  right
  intro j
  change A j p.2 ≤ A j p.1
  by_contra! hj
  have he : (tag A i,tag A j) ∈ conflicts p A := by
    apply (edgeIff _).mpr
    refine ⟨⟨i,rfl⟩,⟨j,rfl⟩,?_,?_⟩ <;> simp only [diff,tag] <;> omega
  rw [h] at he
  exact Finset.notMem_empty _ he

theorem chartOrder (A : Table) (i j : Axis) (ne : i ≠ j) (z : Axis → R) (k : Col) :
    mono A (pull i j z) k = mono (fork A i j) z k := by
  have lhs (a : Axis) :
      (pull i j z a)^(A a k) = z a^(A a k) * (if a = j then z i^(A j k) else 1) := by
    by_cases e : a = j
    · subst a; simp [pull,mul_pow,mul_comm]
    simp [pull,e]
  have rhs (a : Axis) :
      (z a)^(fork A i j a k) = z a^(A a k) * (if a = i then z i^(A j k) else 1) := by
    by_cases e : a = i
    · subst a; simp [fork,pow_add]
    simp [fork,e]
  have _ := ne
  simp only [mono,lhs,rhs,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]

def FitsTable (c : Bool) (d : ℕ) (A : Table) (b : Substitution69) : Prop :=
  ∀ {B : Type} [CommRing B] (z : Axis → B) (l : Col),
    mono (initialTable c d) (b z) l = mono A z l

theorem fitPull {b : Substitution69} (h : FitsTable c d A b) (ne : i ≠ j) :
    FitsTable c d (fork A i j) (compose b i j) := by
  intro B _ z l
  exact (h (pull i j z) l).trans (chartOrder A i j ne z l)

theorem generators (c : Bool) (d : ℕ) (v : Axis → R) :
    residualIdeal c d (v 0) (v 1) (v 2) (v 3) (v 4) =
      Ideal.span (Set.range (mono (initialTable c d) v)) := by
  have h0 : mono (initialTable c d) v 0 = v 4 * v 0 ^ 2 := by
    simp [mono,Fin.prod_univ_succ,initialTable,mul_comm]
  have h1 : mono (initialTable c d) v 1 = v 4 * v 1 * v 2 := by
    simp [mono,Fin.prod_univ_succ,initialTable]; ring
  have h2 : mono (initialTable c d) v 2 = v 3 * v 0 ^ (d+1) := by
    simp [mono,Fin.prod_univ_succ,initialTable,mul_comm]
  have h3 : mono (initialTable c d) v 3 = fourth c d (v 0) (v 1) (v 3) := by
    cases c <;> simp [mono,Fin.prod_univ_succ,initialTable,fourth] <;> ring
  unfold residualIdeal
  rw [← h0,← h1,← h2,← h3]
  congr 1
  ext u
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    exact ⟨3,rfl⟩
  rintro ⟨k,rfl⟩
  fin_cases k <;> simp

theorem common (h : Linearized A) : ∃ k : Col, ∀ l i, A i k ≤ A i l := by
  obtain ⟨k,_,low⟩ := Finset.exists_min_image Finset.univ
    (fun l : Col => ∑ i, A i l) Finset.univ_nonempty
  refine ⟨k,?_⟩
  intro l
  rcases h (k,l) with pos|neg
  · exact pos
  intro i
  by_contra! hi
  exact (not_lt.mpr (low l (Finset.mem_univ _))) (Finset.sum_lt_sum
    (fun j _ => show A j l ≤ A j k from neg j) ⟨i,Finset.mem_univ _,hi⟩)

theorem atLeaf {b : Substitution69} (eq : Factor c d) (fit : FitsTable c d A b)
    (lin : Linearized A) : Leaf c d A b := by
  obtain ⟨k,low⟩ := common lin
  refine ⟨lin,k,low,?_⟩
  intro B _ z v
  have h : residualIdeal c d (v 0) (v 1) (v 2) (v 3) (v 4) = Ideal.span {mono A z k} := by
    rw [generators]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨l,rfl⟩
      rw [show mono (initialTable c d) v l = _ from fit z l]
      apply Ideal.mem_span_singleton.mpr
      unfold mono
      apply Finset.prod_dvd_prod_of_dvd
      intro i _
      exact pow_dvd_pow _ (low l i)
    apply Ideal.span_mono
    exact Set.singleton_subset_iff.mpr ⟨k,fit z k⟩
  refine ⟨fit z,h,?_⟩
  intro pat e ce
  rw [eq _ _ _ _ _ pat,ce,h,Ideal.span_singleton_mul_span_singleton]

/-- Work down one difference. Every choice of affine side is covered.
    Earlier componentwise comparisons are retained in both children. -/
theorem resolvePair (c : Bool) (d : ℕ) (p : Col × Col) (A : Table) (b : Substitution69)
    (fit : FitsTable c d A b)
    (finish : ∀ T g, FitsTable c d T g → (∀ q, Oriented A q → Oriented T q) →
      (Oriented T p ∨ Oriented T p.swap) → Resolution c d T g) :
    Resolution c d A b := by
  suffices aux : ∀ n : ℕ, ∀ (T : Table) (g : Substitution69), FitsTable c d T g →
      (∀ q, Oriented A q → Oriented T q) →
      (∀ e ∈ conflicts p T, gap (diff p) e ≤ n) → Resolution c d T g by
    exact aux ((conflicts p A).sup (gap (diff p))) A b fit (fun _ h => h)
      (fun _ he => Finset.le_sup he)
  intro n
  induction n with
  | zero =>
    intro T g ht keep bd
    refine finish _ _ ht keep (noEdges (Finset.eq_empty_of_forall_notMem ?_))
    intro e he
    have l := bd e he
    obtain ⟨a,a'⟩ := signs p T _ he
    unfold gap at l
    omega
  | succ n ih =>
    intro T g ht keep bd
    generalize eq : (R31Faces66.peak (diff p) (conflicts p T) (n+1)).card = m
    induction m using Nat.strong_induction_on generalizing T g with
    | h m sub =>
      by_cases em : R31Faces66.peak (diff p) (conflicts p T) (n+1) = ∅
      · refine ih T g ht keep ?_
        intro e he
        have lt : gap (diff p) e ≠ n+1 := by
          intro heq
          have hm : e ∈ R31Faces66.peak (diff p) (conflicts p T) (n+1) :=
            Finset.mem_filter.mpr ⟨he,heq⟩
          rw [em] at hm
          exact Finset.notMem_empty _ hm
        exact Nat.le_of_lt_succ ((bd e he).lt_of_ne lt)
      obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr em
      obtain ⟨hm,high⟩ := Finset.mem_filter.mp he
      obtain ⟨i,j,rfl⟩ := decomposeEdge e hm
      have ne := distinctAxes hm
      have lhs := starBoth hm (Or.inl ⟨rfl,rfl⟩)
      have rhs := starBoth hm (Or.inr ⟨rfl,rfl⟩)
      refine .split p i j hm (fun e h => (bd e h).trans_eq high.symm) lhs rhs ?_ ?_
      · obtain ⟨bound,lt⟩ := R31Faces66.dropPeak _ _ _ _ _ (signs p _) bd he lhs
        exact sub _ (lt.trans_eq eq) _ _ (fitPull ht ne)
          (fun q h => orientKeep (keep q h) i j) bound rfl
      obtain ⟨bound,lt⟩ := R31Faces66.dropPeak _ _ _ _ _ (signs p _) bd he rhs
      exact sub _ (lt.trans_eq eq) _ _ (fitPull ht ne.symm)
        (fun q h => orientKeep (keep q h) j i) bound rfl

theorem boundaryTree (eq : Factor c d) : Resolution c d (initialTable c d) Root := by
  suffices aux : ∀ L : Finset (Col × Col), ∀ (A : Table) (b : Substitution69),
      FitsTable c d A b → (∀ p, p ∉ L → Oriented A p ∨ Oriented A p.swap) →
      Resolution c d A b by
    exact aux Finset.univ _ Root (fun _ _ => rfl) (by simp)
  intro L
  induction L using Finset.induction_on with
  | empty =>
    intro A b ht hs
    exact .finish (atLeaf eq ht (fun p => hs p (Finset.notMem_empty _)))
  | @insert p L _ ih =>
    intro A b ht hs
    apply resolvePair c d p A b ht
    intro T g fit keep done
    refine ih T g fit ?_
    intro q hq
    by_cases e : q = p
    · exact e.symm ▸ done
    exact (hs q (by simp [e,hq])).imp (keep _) (keep _)

theorem localLaw (c : Bool) (d : ℕ) : Factor c d ∧ Resolution c d (initialTable c d) Root :=
  ⟨factor c d,boundaryTree (factor c d)⟩

theorem regularRows [IsDomain R] {b : Substitution69} (leaf : Leaf c d A b) (z : Axis → R)
    (pat : PatchOK c (b z 0) (b z 1) (b z 2) (b z 3) (b z 4))
    (e : R) (ep : pointIdeal c (b z 0) (b z 1) (b z 2) (b z 4) = Ideal.span {e})
    (ne : e ≠ 0) (nz : ∀ i, z i ≠ 0) :
    ∃ (k : Col) (W : List R), (∀ l i, A i k ≤ A i l) ∧ W.length = 4 ∧
      W.map (fun w => (e * mono A z k)*w) = sections c d (b z 0) (b z 1) (b z 2) (b z 3) (b z 4) ∧
      Ideal.span {u | u ∈ W} = ⊤ := by
  obtain ⟨_,k,lo,all⟩ := leaf
  have ng : e * mono A z k ≠ 0 := mul_ne_zero ne (Finset.prod_ne_zero_iff.mpr
    fun i _ => pow_ne_zero _ (nz i))
  obtain ⟨W,hW,hg⟩ := normalizeRows _ _ ng ((all z).2.2 pat e ep)
  exact ⟨k,W,lo,by simpa [sections] using congrArg List.length hW,hW,hg⟩

theorem prepared [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (c : Bool) (hg : readP α (graphP q) = cuspPoly K c) : Prepared α q c := by
  obtain ⟨step,pow,free,ext,_⟩ := firstStep hi.isolated hd c
  obtain ⟨eq,tree⟩ := localLaw c (degreeP (graphP q))
  exact ⟨degreeBound c hg,frame K hd c,eq,tree,step,pow,free,ext⟩
end Subdivide

section Terminal
open R31Repair67 (entryAt ratio)

/-- Zero denominators have no chart, including on compatible alternative presentations. -/
theorem noChart [NumberField K] (hi : InputData σ α q) (W : Rows K q) (τ : RingP K →+* F)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (v : Pivot)
    (hv : v.1 < W.length) (hj : v.2 < dimQ q+1)
    (hz : τ (entryAt (W.map inc) (dimQ q) (slot q v)) = 0)
    (I : Ideal (RingP K)) (im : ImageIdeal α q W v I) : (1 : RingP K) ∈ I := by
  obtain ⟨h,_,eq,e,cl⟩ := one_encoding hi W
  let s : Spec := ((h,e),[],0)
  have len : h.length = W.length := by simpa using congrArg List.length eq
  have pv : v ∈ pivots q s := List.mem_flatMap.mpr ⟨v.1,List.mem_range.mpr (len.symm ▸ hv),
    List.mem_map.mpr ⟨v.2,List.mem_range.mpr hj,rfl⟩⟩
  rw [uniqueImage im (imageIdeal (s := s) hi eq cl pv)]
  have lt : slot q v < widthQ q s := by simpa only [embed_len] using at_slot pv
  have zero : U τ α q s (slot q v) = 0 := by
    have he : s.1.1.map (readP α) = W.map inc := eq
    rw [U,atT,R31Repair67.entry_read hi.isolated lt,he,hz]
  exact (empty_pivot hi.isolated ht cl pv zero).1

/-- No lift of the ordered sections is chosen. Transfer their exact finite kernels. -/
theorem orderedFibres [NumberField K] (hi : InputData σ α q) (charts : OrderedCharts α q H) :
    Fibres α q H := by
  obtain ⟨E,fld,τ,ht⟩ := torus_field hi.isolated
  refine ⟨E,fld,τ,ht,?_⟩
  obtain ⟨t,inj,ev⟩ := R31Image68.torusEmbed ht
  let L := H.map (Ideal.Quotient.mk (rel α q))
  have norm := R31Image68.sectionValue (W := H) (H := L) ev rfl
  intro v ha hj hn m r
  have nz : t (sectionAt L (slot q v)) ≠ 0 := by rw [norm];exact hn
  have ne : sectionAt L (slot q v) ≠ 0 := fun h => nz (by rw [h,map_zero])
  obtain ⟨I,res,geom⟩ := charts v ha hj ne
  have ker : RingHom.ker (finiteMap r m) = I := by
    apply R31Image68.denseKernel res t inj nz
    · intro x
      rw [RingHom.comp_apply,ev]
      simp [r,finiteMap,R31Repair67.ratio,inc]
    intro i
    rw [norm,norm]
    simp [r,finiteMap,R31Repair67.ratio,div_mul_cancel₀ _ hn]
  refine ⟨_,R31Image68.trimmedBoundary hi H ha hj,?_⟩
  rw [ker]
  exact R31Image68.fibres (R31Image68.multiplicities geom)
end Terminal

/- The literal first two columns of J are Th² and TXY. They conflict at
   (h,X) with signed orders 2 and -1. Pairs asks for one pair at a time.
   The tree above compares all columns, with both children at every node. -/
def pairHX : Col × Col := (0,1)

theorem initialConflict (c : Bool) (d : ℕ) : (conflicts pairHX (initialTable c d)).Nonempty := by
  refine ⟨(tag (initialTable c d) 0,tag (initialTable c d) 1),
    (edgeIff _).mpr ⟨⟨0,rfl⟩,⟨1,rfl⟩,?_,?_⟩⟩ <;> norm_num [diff,pairHX,tag,initialTable]

theorem pairTower (c : Bool) (d : ℕ) (ext : Extend q H G) (fib : Fibres α q G) :
    Pairs α q H := by
  let E := conflicts pairHX
  let W := fun A : Table => if E A = ∅ then G else H
  let orders := fun t : Tag => (t.2 pairHX.1,t.2 pairHX.2)
  refine ⟨Table,Tag,orders,E,W,initialTable c d,?_,?_,?_,?_⟩
  · exact ite_eq_right (initialConflict c d).ne_empty
  · intro A e he
    obtain ⟨a,b⟩ := signs _ _ _ he
    simp only [diff] at a b
    dsimp only [orders]
    omega
  · intro A e he
    obtain ⟨i,j,rfl⟩ := decomposeEdge e he
    refine ⟨fork A i j,?_,starBoth he (Or.inl ⟨rfl,rfl⟩)⟩
    have hn : E A ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨_,he⟩
    rw [show W A = H from ite_eq_right hn]
    unfold W
    split
    · exact ext
    exact .inl rfl
  intro A ha
  rw [show W A = G from ite_eq_left ha]
  exact fib

theorem finishedPairs (fib : Fibres α q H) : Pairs α q H := by
  refine ⟨Unit,Unit,fun _ => (0,0),fun _ => ∅,fun _ => H,(),rfl,?_,?_,fun _ _ => fib⟩
  · simp
  simp

/- Numerical stages. The infinity calculation is in the Y-h frame.
   The quartic factor h^4 remaining for the sextic produces the 4,2,2
   sequence. The additive padding mu is carried through each substitution. -/
theorem infinitySteps (u v w z : R) :
    (u*v)^4 - (u^2+(u*v)^2)^3 = u^4*(v^4-u^2*(1+v^2)^3) ∧
    v^4-(v*w)^2*(1+v^2)^3 = v^2*(v^2-w^2*(1+v^2)^3) ∧
    v^2-(v*z)^2*(1+v^2)^3 = v^2*(1-z^2*(1+v^2)^3) ∧
    (u*v)-(u-u*v)^3 = u*(v-u^2*(1-v)^3) ∧
    (u*w)-u^2*(1-u*w)^3 = u*(w-u*(1-u*w)^3) ∧
    (u*z)-u*(1-u*(u*z))^3 = u*(z-(1-u^2*z)^3) ∧
    (u*v-1)^2 - (u^2+1)^3 = u*(u*v^2-2*v-u*(3+3*u^2+u^4)) ∧
    u*(u*w)^2-2*(u*w)-u*(3+3*u^2+u^4) = u*(u^2*w^2-2*w-(3+3*u^2+u^4)) := by
  repeat' apply And.intro
  all_goals ring

theorem splitMove :
    Move (before true) (.plane 1 32 (-16)) ∧
    Move (.plane 1 32 (-16)) (after true) :=
  ⟨.singular 1 1 2 36 (-18) (by decide) (by decide) (by decide),
   .singular 1 1 2 32 (-16) (by decide) (by decide) (by decide)⟩

def residualOrders (c split : Bool) (d : ℕ) : List ℕ :=
  if c then
    let m := d-6
    [1,m,m+3,2*m+4,3*m+8,0,0,1,1,2] ++ (if split then [1,1,2] else [])
  else
    let m := d-3
    [1,m,1,1,2,m,2*m,3*m]

theorem stripAll (L : List ℕ) : Relation.ReflTransGen Move (.monomial L) .done := by
  suffices go : ∀ V Z : List ℕ, Z.sum = 0 →
      Relation.ReflTransGen Move (.monomial (Z ++ V)) .done by
    exact go L [] rfl
  intro V
  induction V with
  | nil =>
    intro Z hz
    rw [List.append_nil]
    exact .single (.finished Z hz)
  | cons m V ih =>
    intro Z hz
    induction m with
    | zero =>
      have step := ih (Z ++ [0]) (by simp [hz])
      rw [List.append_assoc] at step
      exact step
    | succ m sub => exact .head (.strip Z V m) sub

theorem route (c split : Bool) (d : ℕ) :
    Relation.ReflTransGen Move (after c) (.monomial (residualOrders c split d)) := by
  cases c
  · refine .head (.smooth 1 5 (-7) 13) ?_
    refine .head (.tangent 8 1 2 (by decide) (by decide)) ?_
    refine .head (.ordinary 8 1 (by decide)) ?_
    refine .head (.crossing 0 1 3 (by decide) (by decide)) ?_
    refine .head (.crossing 0 1 2 (by decide) (by decide)) ?_
    exact .head (.ordinary 0 1 (by decide)) (.single (.adapted _))
  refine .head (.singular 1 1 4 28 (-14) (by decide) (by decide) (by decide)) ?_
  norm_num
  refine .head (.singular 1 1 2 12 (-10) (by decide) (by decide) (by decide)) ?_
  norm_num
  refine .head (.singular 1 1 2 8 (-8) (by decide) (by decide) (by decide)) ?_
  norm_num
  refine .head (.smooth 1 4 (-6) 16) ?_
  have rest : Relation.ReflTransGen Move (.contacts 6) (.monomial (residualOrders true split d)) :=
    .head (.crossing 0 1 2 (by decide) (by decide))
      (.head (.ordinary 0 1 (by decide)) (.single (.adapted _)))
  cases split
  · exact .head (.tangent 6 2 2 (by decide) (by decide)) (.head (.ordinary 6 2 (by decide)) rest)
  exact .head (.tangent 11 1 2 (by decide) (by decide))
    (.head (.ordinary 11 1 (by decide)) (.head (.tangent 6 1 2 (by decide) (by decide))
      (.head (.ordinary 6 1 (by decide)) rest)))

def splitsOver (K : Type) [Field K] : Bool := by
  classical
  exact decide (∃ i : K, i^2+1 = 0)

theorem schedulePath (K : Type) [Field K] (c : Bool) (d : ℕ) :
    Relation.ReflTransGen Move (after c) .done :=
  (route c (splitsOver K) d).trans (stripAll _)

/-- Keep the whole ordered H through every numerical stage. A single ordered
    G suffices at the edge-free end of the correction. -/
inductive Carry (α : K) (q : Request) : Stage → Rows K q → Prop
  | point (c : Bool) (i : Stage) (stress : readP α (graphP q) = cuspPoly K c)
      (geometry : Prepared α q c) (charts : FinishWith α q (pointRows K q c))
      (reached : Relation.ReflTransGen Move (after c) i)
      (path : Relation.ReflTransGen Move i .done) :
      Carry α q i (pointRows K q c)
  | other (W : Rows K q) (miss : ∀ c, readP α (graphP q) ≠ cuspPoly K c)
      (pw : PowerRow q W) (charts : OrderedCharts α q W) : Carry α q .done W

theorem startRows [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (hm : Missing α q) : Initial α q (Carry α q) := by
  constructor
  · intro c hg
    have g := prepared hi hd c hg
    exact .point c _ hg g (hm.1 c hg g) .refl (schedulePath K c (degreeP (graphP q)))
  intro miss
  obtain ⟨W,pw,h⟩ := hm.2 miss
  exact ⟨.done,W,pw,.other W miss pw h⟩

theorem nextRows (α : K) (q : Request) : Successors q (Carry α q) := by
  intro i W h ne
  cases h with
  | other => exact (ne rfl).elim
  | point c i hg g f hit path =>
    rcases path.cases_head with eq|⟨j,m,u⟩
    · exact (ne eq).elim
    exact ⟨j,_,m,.inl rfl,.point c j hg g f (hit.tail m) u⟩

theorem endRows [NumberField K] (hi : InputData σ α q) (W : Rows K q)
    (h : Carry α q .done W) : Pairs α q W := by
  cases h with
  | other _ _ _ chart => exact finishedPairs (orderedFibres hi chart)
  | point c _ _ _ f _ _ =>
    obtain ⟨G,pw,chart⟩ := f
    exact pairTower c (degreeP (graphP q)) (.inr ⟨G,pw,rfl⟩) (orderedFibres hi chart)

theorem schedule [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (hm : Missing α q) : Surface α q :=
  ⟨Carry α q,startRows hi hd hm,nextRows α q,endRows hi⟩

theorem stress [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3) (c : Bool)
    (hg : readP α (graphP q) = cuspPoly K c) :
    Prepared α q c ∧ (FinishWith α q (pointRows K q c) →
      Tower α q (pointRows K q c) ∧ ProjectiveData α q ∧ Simultaneous α q ∧ LocalProblem α q) := by
  have g := prepared hi hd c hg
  refine ⟨g,?_⟩
  intro ch
  have ini : Carry α q (after c) (pointRows K q c) :=
    .point c _ hg g ch .refl (schedulePath K c (degreeP (graphP q)))
  have tower := realizeChain (inductChain hi (nextRows α q) (endRows hi) ini)
  obtain ⟨_,pr,sim,loc⟩ := towerLaw hi _ g.2.2.2.2.2.1 tower
  exact ⟨tower,(projectionLaw hi).1.mp pr,sim,loc⟩

theorem assemble (h : Need) : SurfaceInput ∧ Outside := by
  have g : SurfaceInput := by
    intro f a aw st req bad hd ns nb o act nz
    let := o.fld
    let := o.nf
    exact schedule o.input hd (h f a aw st req bad hd ns nb act nz)
  exact ⟨g,planeIff.mpr (fromSurface g)⟩

theorem applyOutside (out : Outside) (sp : SplitFallback) (ro : HighRoots)
    (ch : HighChildren) (hs : solveSpec) : R31ShiftFreeze66.Full ∧ SkolemPositivity.Statement :=
  let full := R31Plane68.strongest out sp (R31Faces66.criterion R31NewtonJoin68.newton) ro ch hs
  ⟨full,full.1.2.2.2⟩

theorem applyRows (h : Need) (sp : SplitFallback) (ro : HighRoots)
    (ch : HighChildren) (hs : solveSpec) : R31ShiftFreeze66.Full ∧ SkolemPositivity.Statement :=
  applyOutside (assemble h).2 sp ro ch hs

end R31Rows69
end
