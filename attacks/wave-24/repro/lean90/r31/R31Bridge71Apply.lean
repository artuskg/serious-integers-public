import R31Bridge71
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Bridge71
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
open R31Refine70
section Recovery
open scoped Classical
variable {K F : Type} [Field K] [Field F] {q : R31Query57.Request} {α : K}
  {t : RingP K →+* F} {A : Subring F} {l B : List (RingP K)} {b : RingP K}

def RawPivot (q : R31Query57.Request) (t : RingP K →+* F)
    (A : Subring F) (B : List (RingP K)) :=
  ∃ a ∈ raw q B, t a ≠ 0 ∧ ∀ c ∈ raw q B, t c / t a ∈ A

theorem readAnchor (sl : splitList α q l) (sub : B ⊆ axes K (dimQ q-1) ++ l)
    (h : Anchor (valRow q (packet q B) t) (packet q B).length A) : RawPivot q t A B := by
  obtain ⟨i,hi,nz,div⟩ := h
  have eq (j) (hj : j < (packet q B).length) :
      valRow q (packet q B) t j = t (inc (packet q B)[j]) := by
    simp only [valRow,atRow,List.getElem?_eq_getElem hj,Option.getD_some]
  rw [eq _ hi] at nz
  unfold RawPivot
  rw [← packetExact sl sub]
  refine ⟨_,List.mem_map_of_mem (List.getElem_mem hi),nz,?_⟩
  intro c hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
  rw [← eq _ hi,← eq _ hj]
  exact div j hj

theorem dressFibre (q : R31Query57.Request) (B : List (RingP K))
    {w : RingP K} (hw : w ∈ wordsOf (axes K (dimQ q-1)) (dimQ q-1)) :
    fibreX K q * w ∈ raw q B :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,List.mem_map.mpr ⟨_,hw,rfl⟩⟩)

theorem basePivot (ac : R31Centres67.Actual α q) (p : RawPivot q t A []) :
    ∃ b ∈ axes K (dimQ q-1), t b ≠ 0 ∧ ∀ a ∈ axes K (dimQ q-1), t a / t b ∈ A := by
  obtain ⟨x,hx,nz,div⟩ := p
  let n := dimQ q-1
  have dim : 0 < dimQ q := by have := ac.1;omega
  obtain ⟨w,hw,rfl⟩ : ∃ w ∈ wordsOf (axes K n) n, x = fibreX K q * w := by
    rcases List.mem_cons.mp hx with rfl|h
    · exact ⟨_,groundWord K n,by rw [productEq K dim,mul_comm];rfl⟩
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    have e : u = X (dimQ q-1) := by simpa using hu
    exact ⟨w,hw,by rw [e];rfl⟩
  have pos : 0 < n := by unfold n;have := ac.1;omega
  have parts : ∃ b ∈ axes K n, ∃ a : RingP K, w = b*a ∧
      ∀ c ∈ axes K n, c*a ∈ wordsOf (axes K n) n := by
    generalize n = m at hw pos ⊢
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨b,hb,s⟩ := List.mem_flatMap.mp hw
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp s
      exact ⟨b,hb,a,rfl,fun c hc => List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨a,ha,rfl⟩⟩⟩
  obtain ⟨b,hb,a,rfl,all⟩ := parts
  rw [map_mul,map_mul] at nz
  refine ⟨b,hb,left_ne_zero_of_mul (right_ne_zero_of_mul nz),?_⟩
  intro c hc
  have y := div _ (dressFibre q [] (all c hc))
  rwa [map_mul,map_mul,map_mul,map_mul,mul_div_mul_left _ _ (left_ne_zero_of_mul nz),
    mul_div_mul_right _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul nz))] at y

def traces (q : R31Query57.Request) (t : RingP K →+* F) (b : RingP K) (B : List (RingP K)) :=
  insert (t (fibreX K q) / (t b)^degreeP (graphP q)) {x | ∃ a ∈ B, t a / t b = x}

theorem dressedChoice (ac : R31Centres67.Actual α q) (hb : b ∈ axes K (dimQ q-1))
    (nb : t b ≠ 0) (axis : ∀ a ∈ axes K (dimQ q-1), t a / t b ∈ A)
    (p : RawPivot q t A B) :
    ∃ u ∈ traces q t b B, u ≠ 0 ∧ ∀ w ∈ traces q t b B, w / u ∈ A := by
  let n := dimQ q-1
  let D := degreeP (graphP q)
  let d := t b ^ D * t b ^ n
  have nd : d ≠ 0 := mul_ne_zero (pow_ne_zero _ nb) (pow_ne_zero _ nb)
  have deg : D-1+1 = D := Nat.sub_add_cancel ac.2.1
  have word (m) (w : RingP K) (hw : w ∈ wordsOf (axes K n) m) :
      t w / t b^m ∈ A := by
    induction m generalizing w with
    | zero =>
      obtain rfl := List.mem_singleton.mp hw
      simp
    | succ m ih =>
      obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hw
      obtain ⟨w,hw',rfl⟩ := List.mem_map.mp h
      rw [map_mul,pow_succ',mul_div_mul_comm]
      exact A.mul_mem (axis _ ha) (ih _ hw')
  have pull (u : F) (hu : u ∈ traces q t b B) : ∃ a ∈ raw q B, t a = u*d := by
    rcases hu with rfl|⟨c,hc,rfl⟩
    · refine ⟨_,dressFibre q B (pureWord hb n),?_⟩
      rw [map_mul,map_pow,show d = t b ^ D * t b ^ n from rfl,
        ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero D nb)]
    refine ⟨c * b^(D-1) * b^n,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨_,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hc,List.mem_map.mpr
        ⟨_,pureWord hb (D-1),rfl⟩⟩),List.mem_map.mpr ⟨_,pureWord hb n,rfl⟩⟩),?_⟩
    have pow : t b ^ D = t b * t b ^ (D-1) := by rw [← pow_succ',deg]
    unfold d
    rw [map_mul,map_mul,map_pow,map_pow,pow,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ nb]
  let Hit := fun x : RingP K => ∃ u ∈ traces q t b B, ∃ r ∈ A, t x = u*d*r
  have fibre (w : RingP K) (hw : w ∈ wordsOf (axes K n) n) : Hit (fibreX K q*w) := by
    refine ⟨_,.inl rfl,_,word _ w hw,?_⟩
    unfold d
    rw [map_mul,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero D nb),mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero n nb)]
  obtain ⟨x,hx,nz,div⟩ := p
  have hit : Hit x := by
    rcases List.mem_cons.mp hx with rfl|s
    · rw [productEq K (by have := ac.1;omega : 0 < dimQ q),mul_comm]
      exact fibre _ (groundWord K n)
    obtain ⟨a,ha,m⟩ := List.mem_flatMap.mp s
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
    rcases List.mem_cons.mp ha with rfl|u
    · exact fibre _ hw
    obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp u
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    refine ⟨_,.inr ⟨c,hc,rfl⟩,_,A.mul_mem (word _ y hy) (word _ w hw),?_⟩
    have pow : t b ^ D = t b * t b ^ (D-1) := by rw [← pow_succ',deg]
    unfold d
    rw [map_mul,map_mul,pow,← mul_assoc (t c/t b),← mul_assoc (t c/t b),div_mul_cancel₀ _ nb,
      mul_mul_mul_comm (t c * _),mul_assoc (t c) (t b^(D-1)),mul_div_cancel₀ _ (pow_ne_zero (D-1) nb),
      mul_div_cancel₀ _ (pow_ne_zero n nb)]
  obtain ⟨u,hu,c,hc,e⟩ := hit
  rw [e] at nz
  refine ⟨u,hu,left_ne_zero_of_mul (left_ne_zero_of_mul nz),?_⟩
  intro w hw
  obtain ⟨a,ha,eq⟩ := pull w hw
  have ok := A.mul_mem (div _ ha) hc
  rwa [eq,e,div_mul_eq_mul_div,mul_div_mul_right _ _ (right_ne_zero_of_mul nz),
    mul_div_mul_right _ _ nd] at ok

/-- No chart coordinates are supplied here. A retained pivot alone gives one
axis for all packets and a least trace in each sublist, including the empty
sublist. The singleton of the chosen axis selects a finite or infinite fibre. -/
theorem recoverCharts (ac : R31Centres67.Actual α q) (sl : splitList α q l)
    {L : Ray → Label K q} {E : Cover} {T : List (Rows K q)}
    (atlas : Atlas (arrangement q l) L (initial q l) E T)
    (anchor : Anchor (valRow q (grow q (startRows q l) T) t) (grow q (startRows q l) T).length A) :
    ∃ b ∈ axes K (dimQ q-1), t b ≠ 0 ∧ (∀ a ∈ axes K (dimQ q-1), t a / t b ∈ A) ∧
      (t (fibreX K q) / t b ^ degreeP (graphP q) ∈ A ∨
       (t (fibreX K q) / t b ^ degreeP (graphP q))⁻¹ ∈ A) ∧
      ∀ B ∈ (axes K (dimQ q-1) ++ l).sublists,
        ∃ u ∈ traces q t b B, u ≠ 0 ∧ ∀ w ∈ traces q t b B, w / u ∈ A := by
  obtain ⟨j,hj,nz,div⟩ := anchor
  have rows := (anchorsOfGrow (H := startRows q l) (B := T) (t := t) (A := A)
    (j := j) ⟨hj,nz⟩ div).2
  obtain ⟨_,built,_⟩ := atlas
  have pivots (B) (hB : B ∈ (axes K (dimQ q-1) ++ l).sublists) : RawPivot q t A B :=
    readAnchor sl (List.mem_sublists.mp hB).subset (rows _
      (containsStart built (List.mem_map_of_mem hB)))
  obtain ⟨b,hb,nb,axis⟩ := basePivot ac (pivots [] (by simp))
  have all := fun B hB => dressedChoice ac hb nb axis (pivots B hB)
  refine ⟨b,hb,nb,axis,?_,all⟩
  obtain ⟨u,hu,_,d⟩ := all [b] (List.mem_sublists.mpr (List.singleton_sublist.mpr (List.mem_append_left _ hb)))
  rcases hu with rfl|⟨a,ha,rfl⟩
  · right
    simpa only [div_self nb,one_div] using d _ (.inr ⟨b,List.mem_cons_self,rfl⟩)
  obtain rfl := List.mem_singleton.mp ha
  left
  simpa only [div_self nb,div_one] using d _ (.inl rfl)

theorem gatherRows {H : Rows K q} {T : List (Rows K q)}
    (h : Anchor (valRow q H t) H.length A)
    (rows : ∀ G ∈ T, Anchor (valRow q G t) G.length A) :
    Anchor (valRow q (grow q H T) t) (grow q H T).length A := by
  induction T generalizing H with
  | nil => exact h
  | cons G T ih =>
    apply ih _ (fun Z m => rows Z (List.mem_cons_of_mem _ m))
    obtain ⟨i,hi,ni,xi⟩ := h
    obtain ⟨j,hj,nj,xj⟩ := rows G List.mem_cons_self
    have a : R31Refine70.valid q H i t := ⟨hi,ni⟩
    have b : R31Refine70.valid q G j t := ⟨hj,nj⟩
    exact ⟨_,(prodValid a b).1,(prodValid a b).2,(prodIn a b).mpr ⟨xi,xj⟩⟩

/-- Work inside the finite range itself. No prior local subring or
normalized parameter is assumed. This applies even before comparability. -/
theorem fromRange (ac : R31Centres67.Actual α q) (sl : splitList α q l)
    {L : Ray → Label K q} {E : Cover} {T : List (Rows K q)}
    (atlas : Atlas (arrangement q l) L (initial q l) E T)
    (ker : RingHom.ker t = ideal α [torusEq q]) (S : List (List (RingP K))) :
    let H := grow q (grow q (startRows q l) (S.map (packet q))) (strips q l ++ T)
    let V := tensorRows q H (block q l.prod)
    ∀ v : Pivot, v.1 < H.length → v.2 < dimQ q+1 → ∀ k < 2,
    ∀ J, ImageIdeal α q V (joined 2 v k) J → (1 : RingP K) ∉ J →
      let ρ := finiteRatios q V (joined 2 v k) t
      let A := ρ.range
      Ideal.comap (SmallInc K (sizeQ q V)) J = RingHom.ker ρ ∧
      Anchor (valRow q (grow q (startRows q l) T) t) (grow q (startRows q l) T).length A ∧
      ∃ b ∈ axes K (dimQ q-1), t b ≠ 0 ∧ (∀ a ∈ axes K (dimQ q-1), t a / t b ∈ A) ∧
      (t (fibreX K q) / t b ^ degreeP (graphP q) ∈ A ∨
       (t (fibreX K q) / t b ^ degreeP (graphP q))⁻¹ ∈ A) ∧
      ∀ B ∈ (axes K (dimQ q-1) ++ l).sublists,
        ∃ u ∈ traces q t b B, u ≠ 0 ∧ ∀ w ∈ traces q t b B, w / u ∈ A := by
  intro H V v hi hj k hk J im proper ρ A
  let w := joined 2 v k
  have bd : w.1 < V.length := by unfold V;rw [tensorLength];exact indexBound hi hk
  have nz := (properIff ker im).mp proper
  have co (b : K) : t (C b) ∈ A := by
    refine ⟨C b,?_⟩
    simp [ρ,finiteRatios,SmallInc,fullRatios]
  have rows := ((rangeAt bd hj nz co).mp le_rfl).1
  have vv : R31Refine70.valid q V w.1 t := by
    change t (entry q V (slot q (w.1,v.2))) ≠ 0 at nz
    rw [atSlot bd hj,map_mul] at nz
    exact ⟨bd,left_ne_zero_of_mul nz⟩
  let R := startRows q l
  let M := S.map (packet q)
  have full : V = grow q R (M ++ (strips q l ++ T) ++ [block q l.prod]) := by
    simp only [V,H,grow,List.foldl_append,List.foldl_cons,List.foldl_nil,R,M]
  change InRows q V w.1 t A at rows
  rw [full] at vv rows
  obtain ⟨a,g⟩ := anchorsOfGrow vv rows
  have anc := gatherRows (T := T) a (fun G hG => g G
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hG))))
  exact ⟨(comparison ker im proper).1,anc,recoverCharts ac sl atlas anc⟩

end Recovery


section Filtration
open scoped Classical
variable {K F : Type} [Field K] [Field F] {q : R31Query57.Request} {α : K}
  {t : RingP K →+* F} {A : Subring F} {l : List (RingP K)} {n : ℕ} {p : RingP K}

def linearSpace (K : Type) [Field K] (n : ℕ) :=
  Submodule.span K {p : RingP K | p ∈ axes K n}

theorem toSpace (d : p.totalDegree ≤ 1) (vars : ∀ i ∈ p.vars, i < n) :
    p ∈ linearSpace K n := by
  rw [p.as_sum]
  apply Submodule.sum_mem
  intro e he
  by_cases zero : e = 0
  · rw [zero,monomial_zero']
    have h : (1 : RingP K) ∈ linearSpace K n :=
      Submodule.subset_span (show 1 ∈ axes K n from List.mem_cons_self)
    simpa only [smul_eq_C_mul,mul_one] using (linearSpace K n).smul_mem (p.coeff 0) h
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr zero
  have a : Finsupp.single i 1 ≤ e :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  have deg : Finsupp.degree e ≤ 1 := (le_totalDegree he).trans d
  obtain ⟨w,eq⟩ := exists_add_of_le a
  rw [eq,map_add,Finsupp.degree_single] at deg
  have h : X i ∈ linearSpace K n :=
    Submodule.subset_span (show X i ∈ axes K n from List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨i,List.mem_range.mpr (vars i ((mem_vars_iff_mem_support i).mpr ⟨e,he,hi⟩)),rfl⟩))
  rw [eq,(Finsupp.degree_eq_zero_iff w).mp (by omega),add_zero,← C_mul_X_eq_monomial]
  rw [← smul_eq_C_mul]
  exact (linearSpace K n).smul_mem _ h

theorem allForms (sl : splitList α q l) (hp : p ∈ axes K (dimQ q-1) ++ l) :
    p ∈ linearSpace K (dimQ q-1) := by
  rcases List.mem_append.mp hp with a|b
  · exact Submodule.subset_span a
  exact toSpace (sl.2 p b).1 (sl.2 p b).2

/-- No algebraic closure assumption on the observed field. Separate a
nonzero vector in the quotient by taking one basis coordinate over K. -/
theorem separateForm {R : Type} [CommRing R] [Algebra K R] (s : RingP K → R)
    (sz : s 0 = 0)
    (sa : ∀ a ∈ linearSpace K n, ∀ b ∈ linearSpace K n, s (a+b) = s a + s b)
    (sm : ∀ (c : K) (a), a ∈ linearSpace K n → s (c • a) = c • s a)
    (I : Ideal R) {B : List (RingP K)}
    (kill : ∀ a ∈ B, a ∈ linearSpace K n ∧ s a ∈ I)
    (hp : p ∈ linearSpace K n) (ne : s p ∉ I) :
    ∃ z ∈ locus n B, z ∉ locus n [p] := by
  let b := Module.Free.chooseBasis K (R ⧸ I)
  let π := Ideal.Quotient.mkₐ K I
  obtain ⟨i,hi⟩ : ∃ i, b.repr (π (s p)) i ≠ 0 := by
    by_contra! all
    exact ne (Ideal.Quotient.eq_zero_iff_mem.mp (b.ext_elem (fun i => by simp [all]) : π (s p) = 0))
  let f := (b.coord i).comp π.toLinearMap
  have nz : f (s p) ≠ 0 := hi
  let h := f (s 1)
  let x := fun i : ℕ => f (s (X i))
  have evals (a : RingP K) (ha : a ∈ linearSpace K n) : lin a h x = f (s a) := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      rcases List.mem_cons.mp ha with rfl|hx
      · simp [lin,h]
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      simp [lin,x]
    | zero => simp [lin,sz]
    | add a a' ha ha' u w =>
      rw [sa _ ha _ ha',map_add,← u,← w]
      simp only [lin,map_add];ring
    | smul c a ha ih =>
      rw [sm _ _ ha,map_smul,← ih,smul_eq_C_mul]
      simp only [lin,map_mul,eval_C,smul_eq_mul];ring
  have live : h ≠ 0 ∨ ∃ i < n, x i ≠ 0 := by
    by_contra! dead
    apply nz
    clear nz ne hi
    induction hp using Submodule.span_induction with
    | mem a ha =>
      rcases List.mem_cons.mp ha with rfl|hx
      · exact dead.1
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact dead.2 j (List.mem_range.mp hj)
    | zero => rw [sz,map_zero]
    | add a b ha hb u w => rw [sa _ ha _ hb,map_add,u,w,add_zero]
    | smul c a ha ih => rw [sm _ _ ha,map_smul,ih,smul_zero]
  refine ⟨(h,x),⟨live,?_⟩,fun no => nz ((evals _ hp).symm.trans (no.2 _ List.mem_cons_self))⟩
  intro a ha
  rw [evals _ (kill a ha).1]
  have zero : π (s a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (kill a ha).2
  change b.coord i (π (s a)) = 0
  rw [zero,map_zero]

theorem properForms (sl : splitList α q l) (ne : l.prod ≠ 0)
    (hp : p ∈ axes K (dimQ q-1) ++ l) :
    ¬ locus (dimQ q-1) [] ⊆ locus (dimQ q-1) [p] := by
  have nz : p ≠ 0 := by
    rcases List.mem_append.mp hp with a|a
    · rcases List.mem_cons.mp a with rfl|g
      · exact one_ne_zero
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp g
      exact X_ne_zero _
    exact fun h => ne (List.prod_eq_zero (h ▸ a))
  obtain ⟨z,hz,miss⟩ := separateForm (K := K) id rfl (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) ⊥ (B := []) (by simp) (allForms sl hp) nz
  exact fun sub => miss (sub hz)

theorem normalizedForms (t : RingP K →+* F) (co : ∀ c, t (C c) ∈ A)
    (b : RingP K) (axis : ∀ a ∈ axes K n, t a / t b ∈ A) :
    ∃ s : RingP K → A, ∀ a ∈ linearSpace K n, (s a:F) = t a / t b := by
  have inside (a) (ha : a ∈ linearSpace K n) : t a / t b ∈ A := by
    induction ha using Submodule.span_induction with
    | mem a ha => exact axis _ ha
    | zero => simp
    | add a a' _ _ h k => rw [map_add,add_div];exact A.add_mem h k
    | smul c a _ h => rw [smul_eq_C_mul,map_mul,mul_div_assoc];exact A.mul_mem (co c) h
  refine ⟨fun a => if h : a ∈ linearSpace K n then ⟨_,inside a h⟩ else 0,?_⟩
  intro a ha
  simp only [dite_eq_left ha]
end Filtration


section FactorChain
open scoped Classical
variable {R : Type} [CommRing R]

/-- Divide successive principal ideals in decreasing order. This is over
the given ring itself, without passing to its normalization. -/
theorem chainFactors (τ : R) (nt : τ ≠ 0) (T : Finset (Ideal R))
    (chain : ∀ I ∈ T, ∀ J ∈ T, I ≤ J ∨ J ≤ I)
    (principal : ∀ I ∈ T, τ ∈ I ∧ ∃ x, Ideal.span ({x} : Set R) = I) :
    ∃ z : Ideal R → R, (∀ I ∈ T, z I ≠ 0) ∧ (∏ I ∈ T, z I) ∣ τ ∧
      ∀ I ∈ T, Ideal.span ({∏ J ∈ T, if I ≤ J then z J else 1} : Set R) = I := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ne : T.Nonempty
    · obtain ⟨I,hi,min⟩ := T.exists_minimal ne
      let S := T.erase I
      have le (J) (hj : J ∈ T) : I ≤ J := (chain I hi J hj).elim id (min hj)
      have sub : S ⊆ T := Finset.erase_subset _ _
      obtain ⟨z,nz,_,eq⟩ := ih S (Finset.erase_ssubset hi)
        (fun a ha b hb => chain a (sub ha) b (sub hb)) (fun a ha => principal a (sub ha))
      obtain ⟨ti,x,g⟩ := principal I hi
      have dx : (∏ J ∈ S, z J) ∣ x := by
        by_cases h : S.Nonempty
        · obtain ⟨J,hj,m⟩ := S.exists_minimal h
          have lt (K) (hk : K ∈ S) : J ≤ K := (chain J (sub hj) K (sub hk)).elim id (m hk)
          apply Ideal.mem_span_singleton.mp
          have e := eq J hj
          have all : (∏ K ∈ S, if J ≤ K then z K else 1) = ∏ K ∈ S, z K :=
            Finset.prod_congr rfl fun a ha => ite_eq_left (lt a ha)
          rw [all] at e
          rw [e]
          exact le J (sub hj) (g ▸ Ideal.subset_span (Set.mem_singleton x))
        simp [Finset.not_nonempty_iff_eq_empty.mp h]
      obtain ⟨y,ey⟩ := dx
      have dt : x ∣ τ := Ideal.mem_span_singleton.mp (g.symm ▸ ti)
      have ny : y ≠ 0 := right_ne_zero_of_mul (show (∏ J ∈ S, z J) * y ≠ 0 from by
        rw [← ey];intro h;rw [h,zero_dvd_iff] at dt;exact nt dt)
      let u := fun J : Ideal R => if J = I then y else z J
      have same (J) (hj : J ∈ S) : u J = z J := ite_eq_right (Finset.mem_erase.mp hj).1
      have tot : ∏ J ∈ T, u J = x := by
        rw [← Finset.insert_erase hi,Finset.prod_insert (by simp),show u I = y by simp [u],
          Finset.prod_congr rfl same,mul_comm,← ey]
      refine ⟨u,?_,by rw [tot];exact dt,?_⟩
      · intro J hj
        by_cases e : J = I
        · simpa only [u,e,ite_true] using ny
        rw [same _ (Finset.mem_erase.mpr ⟨e,hj⟩)]
        exact nz _ (Finset.mem_erase.mpr ⟨e,hj⟩)
      intro J hj
      by_cases e : J = I
      · subst J
        have all : (∏ K ∈ T, if I ≤ K then u K else 1) = ∏ K ∈ T, u K :=
          Finset.prod_congr rfl fun K hk => ite_eq_left (le K hk)
        rw [all,tot,g]
      have no : ¬ J ≤ I := fun h => e (le_antisymm h (le _ hj))
      have m : J ∈ S := Finset.mem_erase.mpr ⟨e,hj⟩
      rw [← Finset.insert_erase hi,Finset.prod_insert (by simp),ite_eq_right no,one_mul]
      have ev : (∏ K ∈ S, if J ≤ K then u K else 1) = ∏ K ∈ S, if J ≤ K then z K else 1 :=
        Finset.prod_congr rfl fun K hK => by rw [same K hK]
      rw [ev,eq J m]
    rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    exact ⟨fun _ => 1,by simp⟩

theorem orderedSpan {K F : Type} [Field K] [Field F] {A : Subring F}
    (τ : A) (s : RingP K → A) (B : List (RingP K))
    (least : ∃ u ∈ insert (τ:F) {x | ∃ a ∈ B, (s a:F) = x}, u ≠ 0 ∧
      ∀ w ∈ insert (τ:F) {x | ∃ a ∈ B, (s a:F) = x}, w / u ∈ A) :
    ∃ w ∈ insert τ {x | ∃ a ∈ B, s a = x},
      Ideal.span (insert τ {x | ∃ a ∈ B, s a = x}) = Ideal.span {w} := by
  obtain ⟨u,hu,nu,div⟩ := least
  obtain ⟨w,hw,rfl⟩ : ∃ w ∈ insert τ {x | ∃ a ∈ B, s a = x}, (w:F) = u := by
    rcases hu with rfl|⟨a,ha,rfl⟩
    · exact ⟨_,.inl rfl,rfl⟩
    exact ⟨_,.inr ⟨a,ha,rfl⟩,rfl⟩
  refine ⟨w,hw,le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (Set.singleton_subset_iff.mpr hw))⟩
  intro y hy
  have m : (y:F) ∈ insert (τ:F) {x | ∃ a ∈ B, (s a:F) = x} := by
    rcases hy with rfl|⟨a,ha,rfl⟩
    · exact .inl rfl
    exact .inr ⟨a,ha,rfl⟩
  exact Ideal.mem_span_singleton.mpr ⟨⟨_,div _ m⟩,Subtype.ext (mul_div_cancel₀ _ nu).symm⟩
end FactorChain


section Ideals
open scoped Classical
variable {K F : Type} [Field K] [Field F] {q : R31Query57.Request} {α : K}
  {t : RingP K →+* F} {A : Subring F} {l : List (RingP K)} {n : ℕ} {p : RingP K}

def oneTrace (τ : A) (s : RingP K → A) (p : RingP K) := Ideal.span ({τ,s p} : Set A)

theorem pairOrder (τ : A) (s : RingP K → A) (W : List (RingP K))
    (law : ∀ B ∈ W.sublists, ∃ w ∈ insert τ {x | ∃ a ∈ B, s a = x},
      Ideal.span (insert τ {x | ∃ a ∈ B, s a = x}) = Ideal.span {w}) :
    (∀ p ∈ W, ∃ x, Ideal.span ({x} : Set A) = oneTrace τ s p) ∧
    ∀ p ∈ W, ∀ r ∈ W, oneTrace τ s p ≤ oneTrace τ s r ∨ oneTrace τ s r ≤ oneTrace τ s p := by
  constructor
  · intro p hp
    obtain ⟨w,_,eq⟩ := law [p] (List.mem_sublists.mpr (List.singleton_sublist.mpr hp))
    refine ⟨w,eq.symm.trans ?_⟩
    have e : {x | ∃ a ∈ [p], s a = x} = ({s p} : Set A) := by ext; simp [eq_comm]
    rw [e];rfl
  intro p hp r hr
  let D := W.filter (fun x => decide (x = p ∨ x = r))
  have a : p ∈ D := by simp [D,hp]
  have b : r ∈ D := by simp [D,hr]
  obtain ⟨w,hw,eq⟩ := law D (List.mem_sublists.mpr List.filter_sublist)
  have le (u) (hu : u ∈ D) : oneTrace τ s u ≤ Ideal.span {w} := by
    rw [← eq]
    apply Ideal.span_mono
    rintro x (rfl|hx)
    · exact .inl rfl
    exact .inr ⟨u,hu,(Set.mem_singleton_iff.mp hx).symm⟩
  rcases hw with rfl|⟨u,hu,rfl⟩
  · exact .inl ((le p a).trans (Ideal.span_mono (by simp)))
  rcases of_decide_eq_true (List.mem_filter.mp hu).2 with rfl|rfl
  · exact .inr ((le r b).trans (Ideal.span_mono (by simp)))
  exact .inl ((le p a).trans (Ideal.span_mono (by simp)))

theorem incidenceLaw (sl : splitList α q l) (co : ∀ c, t (C c) ∈ A)
    {b : RingP K} {s : RingP K → A}
    (scale : ∀ a ∈ linearSpace K (dimQ q-1), (s a:F) = t a / t b) (I : Ideal A) :
    let W := axes K (dimQ q-1) ++ l
    let B := W.filter (fun a => decide (s a ∈ I))
    ∀ p ∈ W, s p ∉ I → ∃ z ∈ locus (dimQ q-1) B, z ∉ locus (dimQ q-1) [p] := by
  intro W B p hp ne
  let φ := (t.comp C).codRestrict A co
  let _ : Algebra K A := φ.toAlgebra
  refine separateForm s ?_ ?_ ?_ I ?_ (allForms sl hp) ne
  · apply Subtype.ext
    rw [scale 0 (zero_mem _),map_zero,zero_div,Subring.coe_zero]
  · intro a ha v hv
    apply Subtype.ext
    rw [scale _ (add_mem ha hv),map_add,add_div,Subring.coe_add,scale _ ha,scale _ hv]
  · intro c a ha
    apply Subtype.ext
    rw [scale _ ((linearSpace K (dimQ q-1)).smul_mem c ha),smul_eq_C_mul,map_mul,
      mul_div_assoc,Algebra.smul_def,Subring.coe_mul,scale _ ha]
    rfl
  intro a ha
  obtain ⟨m,e⟩ := List.mem_filter.mp ha
  exact ⟨allForms sl m,of_decide_eq_true e⟩
end Ideals


section CoordinatesFromPackets
open scoped Classical
variable {K F : Type} [Field K] [Field F] {q : R31Query57.Request} {α : K}
  {t : RingP K →+* F} {A : Subring F} {l : List (RingP K)}

/-- Build actual rays by filtering the original list by membership in
each distinct proper pencil ideal. Different levels give different flats. -/
theorem realizeChain (sl : splitList α q l) (ne : l.prod ≠ 0)
    (τ : A) (nt : τ ≠ 0) (s : RingP K → A)
    (pureAxis : ∃ b ∈ axes K (dimQ q-1), s b = 1)
    (law : ∀ B ∈ (axes K (dimQ q-1) ++ l).sublists, ∃ w ∈ insert τ {x | ∃ a ∈ B, s a = x},
      Ideal.span (insert τ {x | ∃ a ∈ B, s a = x}) = Ideal.span {w})
    (sep : ∀ I : Ideal A, ∀ p ∈ axes K (dimQ q-1) ++ l, s p ∉ I →
      ∃ z ∈ locus (dimQ q-1) ((axes K (dimQ q-1) ++ l).filter (fun a => decide (s a ∈ I))),
        z ∉ locus (dimQ q-1) [p]) :
    ∃ U ∈ arrangement q l, ∃ (z : Ray → A) (pass : Ray → RingP K → Prop),
      (∀ r ∉ U, z r = 1) ∧ (∀ r, (z r:F) ≠ 0) ∧
      (∀ r ∈ U, (r = (0,fun _ => 1) ∧ ∀ p, ¬ pass r p) ∨
        ∃ Z ∈ flats (dimQ q-1) l, r = ((flats (dimQ q-1) l).toList.idxOf Z + 1,ordersAt q l Z) ∧
          ∀ p, pass r p ↔ Z ⊆ locus (dimQ q-1) [p]) ∧
      Ideal.span ({τ} : Set A) = Ideal.span {mon U (fun _ => 1) z} ∧
      ∀ p ∈ axes K (dimQ q-1) ++ l, oneTrace τ s p =
        Ideal.span {τ,mon U (R31Bridge71.multiplicity pass [p]) z} := by
  let n := dimQ q-1
  let W := axes K n ++ l
  let J := oneTrace τ s
  let T := (W.toFinset.image J).erase ⊤
  let Y := fun I : Ideal A => locus n (W.filter (fun a => decide (s a ∈ I)))
  have rep (I) (h : I ∈ T) : ∃ p ∈ W, J p = I := by
    obtain ⟨p,hp,e⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
    exact ⟨p,List.mem_toFinset.mp hp,e⟩
  have top (I) (h : I ∈ T) : I ≠ ⊤ := (Finset.mem_erase.mp h).1
  have mem (I) (hi : I ∈ T) : τ ∈ I := by
    obtain ⟨p,_,rfl⟩ := rep I hi
    exact Ideal.subset_span (Set.mem_insert _ _)
  have inc (I) (hi : I ∈ T) (p) (hp : p ∈ W) : Y I ⊆ locus n [p] ↔ J p ≤ I := by
    constructor
    · intro sub
      have h : s p ∈ I := by
        by_contra no
        obtain ⟨z,hz,ex⟩ := sep I p hp no
        exact ex (sub hz)
      apply Ideal.span_le.mpr
      rintro _ (rfl|e)
      · exact mem I hi
      obtain rfl := Set.mem_singleton_iff.mp e
      exact h
    intro sub z hz
    refine ⟨hz.1,?_⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact hz.2 a (List.mem_filter.mpr ⟨hp,decide_eq_true (sub (Ideal.subset_span (by simp)))⟩)
  have rev (I D : Ideal A) (le : I ≤ D) : Y D ⊆ Y I := by
    intro z hz
    refine ⟨hz.1,?_⟩
    intro p hp
    obtain ⟨m,g⟩ := List.mem_filter.mp hp
    exact hz.2 p (List.mem_filter.mpr ⟨m,decide_eq_true (le (of_decide_eq_true g))⟩)
  have reflects (I) (hi : I ∈ T) (D) (hd : D ∈ T) (sub : Y D ⊆ Y I) : I ≤ D := by
    obtain ⟨p,hp,rfl⟩ := rep I hi
    exact (inc D hd p hp).mp (sub.trans ((inc _ hi p hp).mpr le_rfl))
  have flat (I) (hi : I ∈ T) : Y I ∈ flats n l := by
    obtain ⟨b,hb,one⟩ := pureAxis
    have no : s b ∉ I := by rw [one];exact fun e => top _ hi ((Ideal.eq_top_iff_one I).mpr e)
    obtain ⟨z,hz,_⟩ := sep I b (List.mem_append_left _ hb) no
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨_,List.mem_toFinset.mpr (List.mem_sublists.mpr List.filter_sublist),rfl⟩,⟨z,hz⟩,?_⟩
    intro eq
    obtain ⟨p,hp,e⟩ := rep I hi
    exact properForms sl ne hp (eq.ge.trans ((inc I hi p hp).mpr e.le))
  obtain ⟨pr,pairs⟩ := pairOrder τ s W law
  have chain (I) (hi : I ∈ T) (D) (hd : D ∈ T) : I ≤ D ∨ D ≤ I := by
    obtain ⟨p,hp,rfl⟩ := rep I hi
    obtain ⟨a,ha,rfl⟩ := rep D hd
    exact pairs p hp a ha
  obtain ⟨u,nu,⟨w,eq⟩,factor⟩ := chainFactors τ nt T chain (by
    intro I hi
    refine ⟨mem _ hi,?_⟩
    obtain ⟨p,hp,rfl⟩ := rep I hi
    exact pr p hp)
  have nw : w ≠ 0 := right_ne_zero_of_mul (show (∏ I ∈ T, u I) * w ≠ 0 from eq ▸ nt)
  let r₀ : Ray := (0,fun _ => 1)
  let r := fun I => labelOf q l (Y I)
  have tag (I) (hi : I ∈ T) :
      r I = ((flats n l).toList.idxOf (Y I)+1,ordersAt q l (Y I)) :=
    ite_eq_right (Finset.mem_filter.mp (flat I hi)).2.2
  have diff (I) (hi : I ∈ T) : r I ≠ r₀ := by rw [tag I hi];simp [r₀]
  have inj : Set.InjOn r ↑T := by
    intro I hi D hd e
    have same := injectLabel q l (Finset.mem_insert_of_mem (flat I hi))
      (Finset.mem_insert_of_mem (flat D hd)) e
    exact le_antisymm (reflects I hi D hd same.ge) (reflects D hd I hi same.le)
  let U := insert r₀ (T.image r)
  have cell : U ∈ arrangement q l := by
    refine Finset.mem_image.mpr ⟨T.image Y,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ?_,?_⟩,?_⟩
    · intro Z hZ
      obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp hZ
      exact flat I hi
    · intro Z hZ V hV
      obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp hZ
      obtain ⟨D,hd,rfl⟩ := Finset.mem_image.mp hV
      exact (chain I hi D hd).symm.imp (rev D I) (rev I D)
    rw [Finset.image_image]
    apply congrArg (insert r₀)
    exact Finset.image_congr (fun I hi => (tag I hi).symm)
  let inv := Function.invFunOn r (↑T : Set (Ideal A))
  have ai (I) (hi : I ∈ T) : inv (r I) = I := inj.leftInvOn_invFunOn hi
  let z := fun a => if a = r₀ then w else if a ∈ T.image r then u (inv a) else 1
  let pass := fun a (p : RingP K) => a ≠ r₀ ∧ Y (inv a) ⊆ locus n [p]
  have on (I) (hi : I ∈ T) : z (r I) = u I := by
    simp only [z,ite_eq_right (diff I hi),ite_eq_left (Finset.mem_image_of_mem r hi),ai I hi]
  have front : r₀ ∉ T.image r := by
    intro h
    obtain ⟨I,hi,e⟩ := Finset.mem_image.mp h
    exact diff I hi e
  refine ⟨U,cell,z,pass,?_,?_,?_,?_,?_⟩
  · intro a ha
    simp only [U,Finset.mem_insert,not_or] at ha
    simp only [z,ite_eq_right ha.1,ite_eq_right ha.2]
  · intro a
    have pos : z a ≠ 0 := by
      by_cases h : a = r₀
      · simpa only [h,z,ite_true] using nw
      by_cases m : a ∈ T.image r
      · obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp m
        rw [on I hi];exact nu I hi
      simp only [z,ite_eq_right h,ite_eq_right m,ne_eq,one_ne_zero,not_false_eq_true]
    exact fun e => pos (Subtype.ext e)
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|m
    · exact .inl ⟨rfl,fun _ h => h.1 rfl⟩
    obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp m
    exact .inr ⟨Y I,flat I hi,tag I hi,fun p => by simp only [pass,diff I hi,ne_eq,
      not_false_eq_true,ai I hi,true_and,n]⟩
  · have first : mon U (fun _ => 1) z = τ := by
      simp only [U,R31Refine70.mon,pow_one,Finset.prod_insert front,Finset.prod_image inj,
        show z r₀ = w from ite_eq_left rfl,Finset.prod_congr (s₂ := T) rfl on,← eq,mul_comm w]
    rw [first]
  intro p hp
  have m : mon U (R31Bridge71.multiplicity pass [p]) z =
      ∏ I ∈ T, if J p ≤ I then u I else 1 := by
    rw [R31Refine70.mon,Finset.prod_insert front,Finset.prod_image inj,
      show R31Bridge71.multiplicity pass [p] r₀ = 0 by simp [R31Bridge71.multiplicity,pass],
      pow_zero,one_mul]
    apply Finset.prod_congr rfl
    intro I hi
    by_cases e : J p ≤ I
    · have yes : pass (r I) p := ⟨diff I hi,by rw [ai I hi];exact (inc I hi p hp).mpr e⟩
      simp [R31Bridge71.multiplicity,yes,e,on I hi]
    have no : ¬ pass (r I) p := fun a => e ((inc I hi p hp).mp (by rw [← ai I hi]; exact a.2))
    simp [R31Bridge71.multiplicity,no,e]
  have span : Ideal.span {mon U (R31Bridge71.multiplicity pass [p]) z} = J p := by
    rw [m]
    by_cases e : J p = ⊤
    · have all : (∏ I ∈ T, if J p ≤ I then u I else 1) = 1 := by
        apply Finset.prod_eq_one
        intro I hi
        exact ite_eq_right (fun le => top I hi (top_unique (e ▸ le)))
      rw [all,Ideal.span_singleton_eq_top.mpr isUnit_one,e]
    exact factor _ (Finset.mem_erase.mpr ⟨e,Finset.mem_image_of_mem J (List.mem_toFinset.mpr hp)⟩)
  rw [Ideal.span_insert,span,sup_eq_right.mpr (Ideal.span_singleton_le_iff_mem _ |>.mpr
    (show τ ∈ J p from Ideal.subset_span (Set.mem_insert _ _)))]
end CoordinatesFromPackets


section Covering
open scoped Classical
variable {K F : Type} [Field K] [Field F] {q : R31Query57.Request} {α : K} {σ : K →+* ℂ}
  {t : RingP K →+* F} {A : Subring F} {l : List (RingP K)} {b : RingP K}

theorem finitePatch (sl : splitList α q l) (ne : l.prod ≠ 0)
    (co : ∀ c, t (C c) ∈ A) (live : t (ground K q) ≠ 0) (nz : t (fibreX K q) ≠ 0)
    (hb : b ∈ axes K (dimQ q-1)) (nb : t b ≠ 0) (axis : ∀ a ∈ axes K (dimQ q-1), t a / t b ∈ A)
    (finite : t (fibreX K q) / t b ^ degreeP (graphP q) ∈ A)
    (choice : ∀ B ∈ (axes K (dimQ q-1) ++ l).sublists,
      ∃ u ∈ traces q t b B, u ≠ 0 ∧ ∀ w ∈ traces q t b B, w / u ∈ A) :
    ∃ U ∈ arrangement q l, ∃ z : Ray → A, Nonempty (LinearPatch q l t U z) := by
  obtain ⟨s,scale⟩ := normalizedForms t co b axis
  let τ : A := ⟨_,finite⟩
  have nt : τ ≠ 0 := fun e => div_ne_zero nz (pow_ne_zero _ nb) (congrArg Subtype.val e)
  have pureAxis : ∃ a ∈ axes K (dimQ q-1), s a = 1 := by
    refine ⟨b,hb,Subtype.ext ?_⟩
    rw [scale _ (Submodule.subset_span hb),div_self nb,Subring.coe_one]
  have law (B) (hB : B ∈ (axes K (dimQ q-1) ++ l).sublists) :
      ∃ w ∈ insert τ {x | ∃ a ∈ B, s a = x},
        Ideal.span (insert τ {x | ∃ a ∈ B, s a = x}) = Ideal.span {w} := by
    apply orderedSpan
    have e : insert (τ:F) {x | ∃ a ∈ B, (s a:F) = x} = traces q t b B := by
      apply congrArg (insert (τ:F))
      ext x
      apply exists_congr
      intro a
      exact and_congr_right fun ha => by rw [scale _ (allForms sl ((List.mem_sublists.mp hB).subset ha))]
    rw [e]
    exact choice B hB
  obtain ⟨U,hu,z,pass,off,nonzero,inc,first,trace⟩ :=
    realizeChain sl ne τ nt s pureAxis law (incidenceLaw sl co scale)
  have hmem := axis 1 List.mem_cons_self
  rw [map_one,one_div] at hmem
  let h : A := ⟨_,hmem⟩
  refine ⟨U,hu,z,⟨⟨h,inv_ne_zero nb,τ,?_,live,s,?_,pureAxis,?_,pass,inc,first,trace,off,
    nonzero,fun _ hp => properForms sl ne hp,hu⟩⟩⟩
  · change _ / _ = _ * (t b)⁻¹ ^ _
    rw [inv_pow,div_eq_mul_inv]
  · intro p hp
    rw [scale _ (allForms sl hp),div_eq_mul_inv]
  intro p hp zero
  have nc : p.coeff 0 ≠ 0 := by
    intro e
    have eq := totalDegree_eq_zero_iff_eq_C.mp zero
    rw [e,map_zero] at eq
    exact ne (List.prod_eq_zero (eq ▸ hp))
  let k := p.coeff 0
  let u : A := ⟨_,co k⟩
  let v : A := ⟨_,co k⁻¹⟩
  have e : u*v = 1 := by
    apply Subtype.ext
    change t (C k) * t (C k⁻¹) = 1
    rw [← map_mul,← map_mul,mul_inv_cancel₀ nc,map_one,map_one]
  exact ⟨u,IsUnit.of_mul_eq_one v e,congrArg t (totalDegree_eq_zero_iff_eq_C.mp zero).symm⟩

/-- Bound an arbitrary base polynomial, including every prefix, with
the syntactic twist. This is inside the given subring. -/
theorem baseBound (co : ∀ c, t (C c) ∈ A)
    (axis : ∀ a ∈ axes K (dimQ q-1), t a / t b ∈ A)
    {p : RingP K} (hp : ∀ i ∈ p.vars, i < dimQ q-1)
    {D : ℕ} (bd : p.totalDegree ≤ D) : t p / (t b)^D ∈ A := by
  have h := axis 1 List.mem_cons_self
  rw [map_one,one_div] at h
  rw [p.as_sum,map_sum,Finset.sum_div]
  apply A.sum_mem
  intro e he
  have le : Finsupp.degree e ≤ D := (le_totalDegree he).trans bd
  have term (i) (hi : i ∈ e.support) : (t (X i)/t b)^e i ∈ A :=
    A.pow_mem (axis (X i) (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨i,List.mem_range.mpr (hp _ ((mem_vars_iff_mem_support _).mpr ⟨e,he,hi⟩)),rfl⟩))) _
  have reg := A.mul_mem (A.mul_mem (co (p.coeff e)) (A.prod_mem term)) (A.pow_mem h (D-Finsupp.degree e))
  simp only [monomial_eq,map_mul,Finsupp.prod,map_prod,map_pow]
  simp only [div_pow,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,inv_pow] at reg
  change t (C (p.coeff e)) * ((∏ i ∈ e.support, t (X i) ^ e i) / t b ^ Finsupp.degree e) *
    (t b^(D-Finsupp.degree e))⁻¹ ∈ A at reg
  rwa [← mul_div_assoc,← div_eq_mul_inv,div_div,← pow_add,Nat.add_sub_of_le le] at reg
end Covering


section Infinity
open scoped Classical
variable {K F : Type} [Field K] [Field F] {q : R31Query57.Request} {α : K}
  {t : RingP K →+* F} {A : Subring F} {l : List (RingP K)} {b : RingP K}

def zeroRay : Ray := (0,fun _ => 1)

theorem unitJob {u : ℕ → F} {m : ℕ} (a : Anchor u m A) (i : ℕ) :
    Job {zeroRay} (fun _ => (1:A)) i u m := by
  obtain ⟨j,hj,nj,d⟩ := a
  let s := fun k => if h : k < m then (⟨_,d k h⟩ : A) else 0
  have one : s j = 1 := Subtype.ext (by simp [s,hj,div_self nj])
  refine ⟨fun _ => 1,fun _ => 0,s,u j,?_,nj,?_,?_⟩
  · intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    simp [ordAt,zeroRay]
  · intro k hk
    simp only [s,dite_eq_left hk,mul_div_cancel₀ _ nj]
  simp only [R31Refine70.mon,one_pow,Finset.prod_const_one,Set.pair_eq_singleton,
    Ideal.span_singleton_eq_top.mpr isUnit_one]
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨j,hj,one⟩

theorem infinityPacket (ac : R31Centres67.Actual α q) (sl : splitList α q l)
    (co : ∀ c, t (C c) ∈ A) (nz : t (fibreX K q) ≠ 0)
    (hb : b ∈ axes K (dimQ q-1)) (nb : t b ≠ 0) (axis : ∀ a ∈ axes K (dimQ q-1), t a / t b ∈ A)
    (inf : (t (fibreX K q) / t b ^ degreeP (graphP q))⁻¹ ∈ A)
    {B : List (RingP K)} (sub : B ⊆ axes K (dimQ q-1) ++ l) :
    Generates t A (packet q B) (t (fibreX K q) * t b^(dimQ q-1)) := by
  let n := dimQ q-1
  let D := degreeP (graphP q)
  have deg : D-1+1 = D := Nat.sub_add_cancel ac.2.1
  have word (m) (w : RingP K) (hw : w ∈ wordsOf (axes K n) m) :
      t w / t b^m ∈ A := by
    induction m generalizing w with
    | zero =>
      obtain rfl := List.mem_singleton.mp hw
      simp
    | succ m ih =>
      obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hw
      obtain ⟨w,hw',rfl⟩ := List.mem_map.mp h
      rw [map_mul,pow_succ',mul_div_mul_comm]
      exact A.mul_mem (axis _ ha) (ih _ hw')
  have all (a) (ha : a ∈ raw q B) :
      t a / (t (fibreX K q) * t b^n) ∈ A := by
    rcases List.mem_cons.mp ha with rfl|m
    · rw [productEq K (by have := ac.1;omega : 0 < dimQ q),mul_comm (ground K q),
        map_mul,mul_div_mul_left _ _ nz]
      exact word _ _ (groundWord K n)
    obtain ⟨u,hu,m⟩ := List.mem_flatMap.mp m
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
    rw [map_mul,mul_div_mul_comm]
    refine A.mul_mem ?_ (word _ _ hw)
    rcases List.mem_cons.mp hu with rfl|g
    · change t (fibreX K q) / t (fibreX K q) ∈ A
      rw [div_self nz];exact A.one_mem
    obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp g
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    obtain ⟨s,scale⟩ := normalizedForms t co b axis
    have h : t p / t b ∈ A := (scale p (allForms sl (sub hp))) ▸ (s p).property
    have ok := A.mul_mem (A.mul_mem h (word _ _ hy)) inf
    change t p / t b * (t y / t b ^ (D-1)) * (t (fibreX K q) / t b ^ D)⁻¹ ∈ A at ok
    rw [div_mul_div_comm,← pow_succ',deg,inv_div,div_mul_div_cancel₀ (pow_ne_zero D nb)] at ok
    rw [map_mul];exact ok
  let g := fibreX K q * b^n
  have mem : g ∈ (packet q B).map inc := by
    rw [packetExact sl sub]
    exact dressFibre _ _ (pureWord hb _)
  obtain ⟨p,hp,eg⟩ := List.mem_map.mp mem
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
  have pivot : valRow q (packet q B) t i = t (fibreX K q) * t b^(dimQ q-1) := by
    simp only [valRow,atRow,List.getElem?_eq_getElem hi,Option.getD_some,eg,g,map_mul,map_pow,n]
  rw [← pivot]
  apply fromAnchor
  · exact ⟨hi,show valRow q (packet q B) t i ≠ 0 by rw [pivot];exact mul_ne_zero nz (pow_ne_zero _ nb)⟩
  intro j hj
  rw [pivot]
  have m : atRow q (packet q B) j ∈ (packet q B).map inc := by
    simp only [atRow,List.getElem?_eq_getElem hj,Option.getD_some]
    exact List.mem_map_of_mem (List.getElem_mem hj)
  rw [packetExact sl sub] at m
  exact all _ m

theorem infinityCover (ac : R31Centres67.Actual α q) (sl : splitList α q l) (ne : l.prod ≠ 0)
    (co : ∀ c, t (C c) ∈ A) (live : t (ground K q) ≠ 0) (nz : t (fibreX K q) ≠ 0)
    (hb : b ∈ axes K (dimQ q-1)) (nb : t b ≠ 0) (axis : ∀ a ∈ axes K (dimQ q-1), t a / t b ∈ A)
    (inf : (t (fibreX K q) / t b ^ degreeP (graphP q))⁻¹ ∈ A) :
    ({zeroRay} : Cell) ∈ arrangement q l ∧
      ChainChart q l t {zeroRay} (fun _ => (1:A)) := by
  let D := degreeP (graphP q)
  have dim : dimQ q-1+1 = dimQ q := Nat.sub_add_cancel (by have := ac.1;omega)
  have pivot : colVal t (dimQ q) = t (fibreX K q) := by
    rw [colVal,← dim,coordP,fibreX]
  have carry (x : F) (reg : x / t b^D ∈ A) : x / t (fibreX K q) ∈ A := by
    have r := A.mul_mem reg inf
    rwa [inv_div,div_mul_div_cancel₀ (pow_ne_zero D nb)] at r
  refine ⟨Finset.mem_image.mpr ⟨∅,by simp,by simp [zeroRay]⟩,⟨fun _ _ => rfl,?_⟩,unitJob ?_ _,?_⟩
  · intro B hB _
    have use := infinityPacket ac sl co nz hb nb axis inf (List.mem_sublists.mp hB).subset
    have start := infinityPacket ac sl co nz hb nb axis inf (B := axes K (dimQ q-1) ++ l) (fun _ h => h)
    simp only [Subring.coe_one,Finset.prod_const_one]
    exact ⟨_,by rw [one_mul];exact use,start⟩
  · refine ⟨dimQ q,Nat.lt_succ_self _,by rw [pivot];exact nz,?_⟩
    intro j hj
    rw [pivot]
    by_cases e : j = dimQ q
    · rw [e,pivot,div_self nz];exact A.one_mem
    have mem : coordP K j ∈ axes K (dimQ q-1) := by
      cases j with
      | zero => exact List.mem_cons_self
      | succ j =>
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)
    have h := axis 1 List.mem_cons_self
    rw [map_one,one_div] at h
    have reg := A.mul_mem (axis _ mem) (A.pow_mem h (D-1))
    rw [inv_pow,← div_eq_mul_inv,div_div,← pow_succ',Nat.sub_add_cancel ac.2.1] at reg
    exact carry _ reg
  intro i _ _
  apply unitJob
  let B := l.take i
  have bound : l.prod.totalDegree ≤ D := by
    rw [← sl.1]
    exact (true_degree α _).trans (degreeAppend _ (shiftP q))
  have prod : B.prod * (l.drop i).prod ≠ 0 := by rw [List.prod_take_mul_prod_drop];exact ne
  have small : B.prod.totalDegree ≤ D := by
    rw [← List.prod_take_mul_prod_drop l i,totalDegree_mul_of_isDomain
      (left_ne_zero_of_mul prod) (right_ne_zero_of_mul prod)] at bound
    exact le_trans (Nat.le_add_right _ _) bound
  have support : ∀ j ∈ B.prod.vars, j < dimQ q-1 := by
    suffices ∀ W ⊆ l, ∀ j ∈ (W : List (RingP K)).prod.vars, j < dimQ q-1 from
      this B (List.take_subset _ _)
    intro W
    induction W with
    | nil => simp
    | cons a W ih =>
      intro sub j hj
      rw [List.prod_cons] at hj
      rcases Finset.mem_union.mp (vars_mul a W.prod hj) with u|v
      · exact (sl.2 a (sub List.mem_cons_self)).2 _ u
      exact ih (fun _ h => sub (List.mem_cons_of_mem _ h)) _ v
  have en := blockEntries (by have := ac.1;omega : 0 < dimQ q) (splitShort sl (List.take_subset i l))
  have e : valRow q (block q (l.take i).prod) t 0 = t (ground K q) * t (fibreX K q) := by
    rw [valRow,en.1,map_mul]
  have ni := mul_ne_zero live nz
  refine ⟨0,by decide,by rw [e];exact ni,?_⟩
  intro j hj
  interval_cases j
  · rw [e,div_self ni];exact A.one_mem
  rw [e,valRow,en.2,map_mul,mul_div_mul_left _ _ live]
  exact carry _ (baseBound co axis support small)
end Infinity


section Projected
open scoped Classical
variable {K F : Type} [Field K] [Field F] {q : R31Query57.Request} {α : K} {σ : K →+* ℂ}
  {t : RingP K →+* F} {A : Subring F} {l : List (RingP K)}
  {L : Ray → Label K q} {E : Cover} {B : List (Rows K q)}

/-- Every retained pivot algebra admits a chain presentation in the
subring itself. This includes the original start, before any steps. -/
theorem retainedCover (hc : Isolates (fieldQ q) (σ α))
    (ac : R31Centres67.Actual α q) (sl : splitList α q l) (ne : l.prod ≠ 0)
    (atlas : Atlas (arrangement q l) L (initial q l) E B)
    (ker : RingHom.ker t = ideal α [torusEq q]) (co : ∀ c, t (C c) ∈ A)
    (anc : Anchor (valRow q (grow q (startRows q l) B) t) (grow q (startRows q l) B).length A) :
    ∃ U ∈ arrangement q l, ∃ z : Ray → A, ChainChart q l t U z := by
  obtain ⟨b,hb,nb,axis,side,choice⟩ := recoverCharts ac sl atlas anc
  have m := RingHom.mem_ker.mp (ker.symm ▸ gen α List.mem_cons_self :
    readP α (torusEq q) ∈ RingHom.ker t)
  rw [torus_read hc,productEq K (by have := ac.1;omega : 0 < dimQ q),
    map_sub,map_mul,map_mul,map_one,sub_eq_zero] at m
  have nz := left_ne_zero_of_mul_eq_one m
  rcases side with f|g
  · obtain ⟨U,hu,z,⟨p⟩⟩ := finitePatch sl ne co (left_ne_zero_of_mul nz)
      (right_ne_zero_of_mul nz) hb nb axis f choice
    exact ⟨U,hu,z,linearToChain p ac sl ne⟩
  have w := infinityCover ac sl ne co (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz) hb nb axis g
  exact ⟨_,w.1,_,w.2⟩

/-- Coefficient ring plus precisely the projected row ratios. -/
def retained (q : R31Query57.Request) (W : Rows K q) (j : ℕ) (t : RingP K →+* F) :=
  Subring.closure (Set.range (fun a : K => t (C a)) ∪
    {x | ∃ i < W.length, valRow q W t i / valRow q W t j = x})

theorem retainedLe {W : Rows K q} {j : ℕ} :
    retained q W j t ≤ A ↔ (∀ c, t (C c) ∈ A) ∧ InRows q W j t A := by
  rw [retained,Subring.closure_le]
  constructor
  · intro h
    exact ⟨fun c => h (.inl ⟨c,rfl⟩),fun i hi => h (.inr ⟨i,hi,rfl⟩)⟩
  rintro ⟨co,all⟩ _ (⟨c,rfl⟩|⟨i,hi,rfl⟩)
  · exact co c
  exact all i hi

/-- Projected row j is fixed before every local ring over its *own*
ratio algebra. The local chart and generating entries are outputs. -/
def ProjectedImages (α : K) (q : R31Query57.Request) (l : List (RingP K))
    (S : List (List (RingP K))) (B : List (Rows K q)) : Prop :=
  let R := startRows q l
  let W := grow q R B
  let H := grow q (grow q R (S.map (packet q))) (strips q l ++ B)
  let V := tensorRows q H (block q l.prod)
  let m := sizeQ q V
  ∀ {F : Type} [Field F] (t : RingP K →+* F), RingHom.ker t = ideal α [torusEq q] →
  ∀ v : Pivot, v.1 < H.length → v.2 < dimQ q+1 → ∀ k < 2,
  ∀ J, ImageIdeal α q V (joined 2 v k) J → (1 : RingP K) ∉ J →
    let ρ := finiteRatios q V (joined 2 v k) t
    Ideal.comap (SmallInc K m) J = RingHom.ker ρ ∧
    Nonempty ((Small K m ⧸ Ideal.comap (SmallInc K m) J) ≃+* ↥ρ.range) ∧
    ∃ j, R31Refine70.valid q W j t ∧ retained q W j t ≤ ρ.range ∧
      (∃ U ∈ arrangement q l, ∃ z : Ray → retained q W j t, ChainChart q l t U z) ∧
      ∀ A : Subring F, ∀ [IsLocalRing A], retained q W j t ≤ A →
        ∃ e ∈ A, e ≠ 0 ∧ A ⊔ ρ.range = A ⊔ Subring.closure {e⁻¹}

theorem projectedImages (hc : Isolates (fieldQ q) (σ α)) (ac : R31Centres67.Actual α q)
    (sl : splitList α q l) (ne : l.prod ≠ 0) (atlas : Atlas (arrangement q l) L (initial q l) E B)
    {S : List (List (RingP K))} (law : LocalImages α q l S B) :
    ProjectedImages α q l S B := by
  intro F _ t ker v hv hj k bk J im proper ρ
  let R := startRows q l
  let W := grow q R B
  let P := S.map (packet q)
  let H := grow q (grow q R P) (strips q l ++ B)
  let V := tensorRows q H (block q l.prod)
  let w := joined 2 v k
  obtain ⟨h,iso,j,ok,proj⟩ := endProjection ker l S B v hv hj k bk J im proper
  have co (c : K) : t (C c) ∈ ρ.range := by
    refine ⟨C c,?_⟩
    simp [ρ,finiteRatios,SmallInc,fullRatios]
  have bd : w.1 < V.length := by unfold V;rw [tensorLength];exact indexBound hv bk
  have nz := (properIff ker im).mp proper
  obtain ⟨rows,cols⟩ := (rangeAt bd hj nz co).mp le_rfl
  change t (entry q V (slot q (w.1,v.2))) ≠ 0 at nz
  rw [atSlot bd hj,map_mul] at nz
  have vv : R31Refine70.valid q V w.1 t := ⟨bd,left_ne_zero_of_mul nz⟩
  have acols : Anchor (colVal t) (dimQ q+1) ρ.range := ⟨_,hj,right_ne_zero_of_mul nz,cols⟩
  have full : V = grow q R (P ++ (strips q l ++ B) ++ [block q l.prod]) := by
    simp only [V,H,grow,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change InRows q V w.1 t ρ.range at rows
  rw [full] at vv rows
  have entries := (anchorsOfGrow vv rows).2
  have aux : ∀ G ∈ P ++ strips q l ++ [block q l.prod], Anchor (valRow q G t) G.length ρ.range := by
    intro G hG
    apply entries
    simp only [List.mem_append] at hG ⊢
    tauto
  obtain ⟨_,_,_,test⟩ := proj _ co aux acols
  have sub : retained q W j t ≤ ρ.range :=
    retainedLe.mpr ⟨co,((test ρ.range le_rfl).mp le_rfl).1⟩
  obtain ⟨co',on⟩ := (retainedLe (q := q) (W := W) (j := j) (t := t) (A := retained q W j t)).mp le_rfl
  refine ⟨h,iso,j,ok,sub,retainedCover hc ac sl ne atlas ker co' ⟨j,ok.1,ok.2,on⟩,?_⟩
  intro A _ le
  obtain ⟨c,r⟩ := retainedLe.mp le
  have a : Anchor (valRow q W t) W.length A := ⟨j,ok.1,ok.2,r⟩
  obtain ⟨U,hu,z,chart⟩ := retainedCover hc ac sl ne atlas ker c a
  obtain ⟨e,he,en,g⟩ := (law t ker v hv hj k bk J im proper).2.2 A c a U hu z chart
  refine ⟨e,he,en,le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)⟩
  · exact (g _ le_sup_left).mpr ((show Subring.closure {e⁻¹} ≤ A ⊔ Subring.closure {e⁻¹}
        from le_sup_right) (Subring.subset_closure (Set.mem_singleton _)))
  apply Subring.closure_le.mpr
  exact Set.singleton_subset_iff.mpr ((g _ le_sup_left).mp le_sup_right)

theorem realizedInvariant (hc : Isolates (fieldQ q) (σ α)) (ac : R31Centres67.Actual α q)
    (sl : splitList α q l) (bad : R31Faces66.Singular (readP α (graphP q))) :
    ∃ L : Ray → Label K q, Seed q l L ∧
      let I := Atlas (arrangement q l) L (initial q l)
      (∃ B, PowerList q B ∧ I (arrangement q l) B) ∧
      (∀ E B, I E B → ∀ i e, highest E i e →
        ∃ G, PowerRow q G ∧ I (subdivide E e) (B ++ [G])) ∧
      ∀ E B, I E B → (∀ i ∈ jobs K l, Comparable E i) →
        ∀ S, Schedule (dimQ q-1) l S → ProjectedImages α q l S B := by
  obtain ⟨M,seed,start,step,law⟩ := invariant ac sl bad
  exact ⟨M,seed,start,step,fun E B a done S sch =>
    projectedImages hc ac sl (nonconstant ac sl bad).2.2 a (law E B a done S sch)⟩
end Projected


section LocalEquality
variable {K F : Type} [Field K] [Field F] {m : ℕ}
  {R S : Subring F} {M : Ideal S}

/-- Localize the smaller ring at the contraction of a prime of the
larger one. Both fraction rings here are subrings of the same field. -/
def atContraction (R : Subring F) {S : Subring F} (M : Ideal S) [pr : M.IsPrime] : Subring F where
  carrier := {x | ∃ d : S, (d:F) ∈ R ∧ d ∉ M ∧ x*(d:F) ∈ R}
  zero_mem' := ⟨1,R.one_mem,pr.one_notMem,by simp⟩
  one_mem' := ⟨1,R.one_mem,pr.one_notMem,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,na,u⟩ ⟨b,hb,nb,v⟩
    refine ⟨a*b,R.mul_mem ha hb,pr.mul_notMem na nb,?_⟩
    change (x+y)*((a*b:S):F) ∈ R
    rw [Subring.coe_mul,add_mul,← mul_assoc,mul_comm (a:F) (b:F),← mul_assoc]
    exact R.add_mem (R.mul_mem u hb) (R.mul_mem v ha)
  neg_mem' := by
    rintro x ⟨a,ha,na,u⟩
    refine ⟨a,ha,na,?_⟩
    change -x*(a:F) ∈ R
    rw [neg_mul];exact R.neg_mem u
  mul_mem' := by
    rintro x y ⟨a,ha,na,u⟩ ⟨b,hb,nb,v⟩
    refine ⟨a*b,R.mul_mem ha hb,pr.mul_notMem na nb,?_⟩
    change x*y*((a*b:S):F) ∈ R
    rw [Subring.coe_mul,mul_mul_mul_comm]
    exact R.mul_mem u v

variable [pr : M.IsPrime]

theorem enterAt (R : Subring F) (M : Ideal S) [p : M.IsPrime] : R ≤ atContraction R M :=
  fun _ h => ⟨1,R.one_mem,p.one_notMem,by simpa using h⟩

omit pr in
theorem nzOutside {d : S} (h : d ∉ M) : (d:F) ≠ 0 :=
  fun e => h ((show d = 0 from Subtype.ext e).symm ▸ M.zero_mem)

theorem invertAt {x : F} {a d : S} (ha : (a:F) ∈ R) (na : a ∉ M)
    (hd : (d:F) ∈ R) (e : x*d = (a:F)) : x⁻¹ ∈ atContraction R M := by
  refine ⟨a,ha,na,?_⟩
  have n := left_ne_zero_of_mul (show x*(d:F) ≠ 0 by rw [e];exact nzOutside na)
  rwa [← e,inv_mul_cancel_left₀ n]

theorem localAt (sub : R ≤ S) (M : Ideal S) [p : M.IsPrime] : IsLocalRing (atContraction R M) := by
  let A := atContraction R M
  have unit (x : A) (a d : S) (ha : (a:F) ∈ R) (na : a ∉ M) (hd : (d:F) ∈ R)
      (e : (x:F)*d = (a:F)) : IsUnit x := by
    let y : A := ⟨_,invertAt ha na hd e⟩
    have n : (x:F) ≠ 0 := left_ne_zero_of_mul (show (x:F)*(d:F) ≠ 0 by rw [e];exact nzOutside na)
    exact IsUnit.of_mul_eq_one y (show x * y = 1 from Subtype.ext (mul_inv_cancel₀ n))
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  obtain ⟨d,hd,nd,h⟩ := x.property
  let a : S := ⟨_,sub h⟩
  by_cases e : a ∈ M
  · have no : d-a ∉ M := by
      intro hit
      exact nd (by simpa using M.add_mem hit e)
    right
    refine unit (1-x) (d-a) d (R.sub_mem hd h) no hd ?_
    change (1-(x:F))*(d:F) = (d:F) - (x:F)*(d:F)
    rw [sub_mul,one_mul]
  exact .inl (unit x a d h e hd rfl)

theorem reflectInverse (sub : R ≤ S) {e : F} (he : e ∈ atContraction R M)
    (ne : e ≠ 0) (back : e⁻¹ ∈ atContraction S M) : e⁻¹ ∈ atContraction R M := by
  obtain ⟨d,hd,nd,h⟩ := he
  obtain ⟨b,_,nb,w⟩ := back
  let a : S := ⟨_,sub h⟩
  let c : S := ⟨_,w⟩
  have eq : a*c = d*b := by
    apply Subtype.ext
    change e*(d:F)*(e⁻¹*(b:F)) = (d:F)*(b:F)
    rw [mul_mul_mul_comm,mul_inv_cancel₀ ne,one_mul]
  have na : a ∉ M := by
    intro hit
    have both := M.mul_mem_right c hit
    rw [eq] at both
    exact pr.mul_notMem nd nb both
  exact invertAt (a := a) (d := d) h na hd rfl

/-- A one-inverse description after adjoining each local overring is
enough for equality of the local rings at *every* prime of the image. -/
theorem equalAt (sub : R ≤ S)
    (law : ∀ A : Subring F, ∀ [IsLocalRing A], R ≤ A →
      ∃ e ∈ A, e ≠ 0 ∧ A ⊔ S = A ⊔ Subring.closure {e⁻¹})
    (M : Ideal S) [p : M.IsPrime] : atContraction R M = atContraction S M := by
  let A := atContraction R M
  let D := atContraction S M
  have le : A ≤ D := by
    rintro x ⟨d,hd,nd,hx⟩
    exact ⟨d,sub hd,nd,sub hx⟩
  let _ : IsLocalRing A := localAt sub M
  obtain ⟨e,he,ne,eq⟩ := law A (enterAt _ _)
  have big : A ⊔ Subring.closure {e⁻¹} ≤ D := eq ▸ sup_le le (enterAt _ _)
  have mem : e⁻¹ ∈ D := big ((show Subring.closure {e⁻¹} ≤ A ⊔ Subring.closure {e⁻¹}
    from le_sup_right) (Subring.subset_closure (Set.mem_singleton _)))
  have small : Subring.closure {e⁻¹} ≤ A :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (reflectInverse sub he ne mem))
  have SA : S ≤ A := le_sup_right.trans (eq.le.trans (sup_le le_rfl small))
  refine le_antisymm le ?_
  rintro x ⟨d,_,nd,hx⟩
  have inv : (d:F)⁻¹ ∈ A := reflectInverse sub (SA d.property) (nzOutside nd)
    ⟨d,d.property,nd,by rw [inv_mul_cancel₀ (nzOutside nd)];exact S.one_mem⟩
  simpa only [mul_inv_cancel_right₀ (nzOutside nd)] using A.mul_mem (SA hx) inv
end LocalEquality


section Neighborhoods
variable {K F : Type} [Field K] [Field F] {m : ℕ} {R : Subring F}

/-- A single nonvanishing element of the retained algebra serves all
ambient coordinates, with the actual prime and presentation fixed. -/
theorem commonDenominator (ρ : Small K m →+* F)
    (sub : R ≤ ρ.range) (co : ∀ c, ρ (C c) ∈ R)
    (M : Ideal ρ.range) [pr : M.IsPrime]
    (eq : atContraction R M = atContraction ρ.range M) :
    ∃ d : ρ.range, (d:F) ∈ R ∧ d ∉ M ∧ (d:F) ≠ 0 ∧
      R ⊔ Subring.closure {(d:F)⁻¹} = ρ.range ⊔ Subring.closure {(d:F)⁻¹} := by
  have each (i : Fin m) : ∃ d : ρ.range, (d:F) ∈ R ∧ d ∉ M ∧ ρ (X i)*(d:F) ∈ R := by
    change ρ (X i) ∈ atContraction R M
    rw [eq]
    exact enterAt _ _ (show ρ (X i) ∈ ρ.range from ⟨_,rfl⟩)
  have mult (T : Finset (Fin m)) :
      ∃ d : ρ.range, (d:F) ∈ R ∧ d ∉ M ∧ ∀ i ∈ T, ρ (X i)*(d:F) ∈ R := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,R.one_mem,pr.one_notMem,by simp⟩
    | @insert i T _ ih =>
      obtain ⟨a,ha,na,ai⟩ := each i
      obtain ⟨b,hb,nb,all⟩ := ih
      refine ⟨a*b,R.mul_mem ha hb,pr.mul_notMem na nb,?_⟩
      intro j hj
      rw [Subring.coe_mul]
      rcases Finset.mem_insert.mp hj with rfl|h
      · rw [← mul_assoc];exact R.mul_mem ai hb
      rw [mul_comm (a:F),← mul_assoc]
      exact R.mul_mem (all _ h) ha
  obtain ⟨d,hd,nd,h⟩ := mult Finset.univ
  let U := R ⊔ Subring.closure {(d:F)⁻¹}
  have small : R ≤ U := le_sup_left
  have inv : (d:F)⁻¹ ∈ U := (show Subring.closure {(d:F)⁻¹} ≤ U from le_sup_right)
    (Subring.subset_closure (Set.mem_singleton _))
  refine ⟨d,hd,nd,nzOutside nd,le_antisymm (sup_le_sup_right sub _) (sup_le ?_ le_sup_right)⟩
  rintro _ ⟨p,rfl⟩
  change ρ p ∈ U
  induction p using MvPolynomial.induction_on with
  | C c => exact small (co c)
  | add a b u v => rw [map_add];exact U.add_mem u v
  | mul_X p i a =>
    rw [map_mul]
    apply U.mul_mem a
    simpa only [mul_inv_cancel_right₀ (nzOutside nd)] using
      U.mul_mem (small (h i (Finset.mem_univ i))) inv

variable {q : R31Query57.Request} {α : K} {σ : K →+* ℂ}
  {l : List (RingP K)} {S : List (List (RingP K))} {B : List (Rows K q)}

def CoveredImages (α : K) (q : R31Query57.Request) (l : List (RingP K))
    (S : List (List (RingP K))) (B : List (Rows K q)) : Prop :=
  let R := startRows q l
  let W := grow q R B
  let H := grow q (grow q R (S.map (packet q))) (strips q l ++ B)
  let V := tensorRows q H (block q l.prod)
  let m := sizeQ q V
  ∀ {F : Type} [Field F] (t : RingP K →+* F), RingHom.ker t = ideal α [torusEq q] →
    ∀ v : Pivot, v.1 < H.length → v.2 < dimQ q+1 → ∀ k < 2,
    ∀ J, ImageIdeal α q V (joined 2 v k) J → (1 : RingP K) ∉ J →
      let ρ := finiteRatios q V (joined 2 v k) t
      Ideal.comap (SmallInc K m) J = RingHom.ker ρ ∧
      Nonempty ((Small K m ⧸ Ideal.comap (SmallInc K m) J) ≃+* ↥ρ.range) ∧
      ∃ j, R31Refine70.valid q W j t ∧
        let D := retained q W j t
        D ≤ ρ.range ∧ (∃ U ∈ arrangement q l, ∃ z : Ray → D, ChainChart q l t U z) ∧
        ∀ M : Ideal ρ.range, ∀ [M.IsPrime],
          atContraction D M = atContraction ρ.range M ∧
          ∃ d : ρ.range, (d:F) ∈ D ∧ d ∉ M ∧ (d:F) ≠ 0 ∧
            D ⊔ Subring.closure {(d:F)⁻¹} = ρ.range ⊔ Subring.closure {(d:F)⁻¹}

theorem sameNeighborhoods (images : ProjectedImages α q l S B) : CoveredImages α q l S B := by
  intro F _ t ker v hv hj k hk J im pr ρ
  obtain ⟨h,iso,j,ok,sub,charts,law⟩ := images t ker v hv hj k hk J im pr
  refine ⟨h,iso,j,ok,sub,charts,?_⟩
  intro M _
  have eq := equalAt sub law M
  refine ⟨eq,commonDenominator ρ sub ?_ M eq⟩
  intro c
  have e : ρ (C c) = t (C c) := by simp [ρ,finiteRatios,SmallInc,fullRatios]
  rw [e]
  exact Subring.subset_closure (.inl ⟨c,rfl⟩)

theorem coveredInvariant (hc : Isolates (fieldQ q) (σ α)) (ac : R31Centres67.Actual α q)
    (sl : splitList α q l) (bad : R31Faces66.Singular (readP α (graphP q))) :
    ∃ L : Ray → Label K q, Seed q l L ∧
      let I := Atlas (arrangement q l) L (initial q l)
      (∃ B, PowerList q B ∧ I (arrangement q l) B) ∧
      (∀ E B, I E B → ∀ i e, highest E i e →
        ∃ G, PowerRow q G ∧ I (subdivide E e) (B ++ [G])) ∧
      ∀ E B, I E B → (∀ i ∈ jobs K l, Comparable E i) →
        ∀ S, Schedule (dimQ q-1) l S → CoveredImages α q l S B := by
  obtain ⟨M,seed,start,step,law⟩ := realizedInvariant hc ac sl bad
  exact ⟨M,seed,start,step,fun E B a done S sch => sameNeighborhoods (law E B a done S sch)⟩

theorem coveredRows (hc : Isolates (fieldQ q) (σ α)) (ac : R31Centres67.Actual α q)
    (sl : splitList α q l) (bad : R31Faces66.Singular (readP α (graphP q))) :
    ∃ (L : Ray → Label K q) (E : Cover) (T : List (Rows K q)),
      let B := initial q l ++ T
      Seed q l L ∧ PowerList q B ∧ Relation.ReflTransGen Step (arrangement q l) E ∧
      (∀ i ≤ l.length, Comparable E i) ∧ Atlas (arrangement q l) L (initial q l) E B ∧
      ∀ S, Schedule (dimQ q-1) l S → CoveredImages α q l S B := by
  obtain ⟨L,E,T,seed,pow,path,done,atlas,img⟩ := globalRows ac sl bad
  exact ⟨L,E,T,seed,pow,path,done,atlas,fun S sch =>
    sameNeighborhoods (projectedImages hc ac sl (nonconstant ac sl bad).2.2 atlas (img S sch))⟩
end Neighborhoods


/-- What the construction supplies unconditionally at the original events.
The same auxiliary list even precedes S. -/
def AtGuards : Prop :=
  ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
    ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
      let r := observed req
      letI := r.fld
      ∀ l, splitList r.α (ask a) l →
        ∃ (L : Ray → Label r.K (ask a)) (E : Cover) (T : List (Rows r.K (ask a))),
          let q := ask a
          let B := initial q l ++ T
          Seed q l L ∧ PowerList q B ∧ Relation.ReflTransGen Step (arrangement q l) E ∧
          (∀ i ≤ l.length, Comparable E i) ∧ Atlas (arrangement q l) L (initial q l) E B ∧
          ∀ S, Schedule (dimQ q-1) l S → CoveredImages r.α q l S B

theorem atGuards : AtGuards := by
  intro g a _ _ req bad _ _ r
  let := r.fld
  let := r.nf
  intro l sl
  exact coveredRows (σ := r.σ) r.input.isolated (R31Centres67.actual r.input) sl bad



section BoundaryFamily
open scoped Classical
open R31Finsect62
variable {K F : Type} [Field K] [Field F] {source q : R31Query57.Request}
  {α : K} {σ : K →+* ℂ} {t : RingP K →+* F}
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

/-- In a valuation ring a maximum entry supplies the anchor, including
for every new row, since a power of the torus product survives. -/
theorem valAnchor (hc : Isolates (fieldQ q) (σ α))
    (ker : RingHom.ker t = ideal α [torusEq q]) (v : Valuation F Γ)
    {H : Rows K q} (p : PowerRow q H) :
    Anchor (valRow q H t) H.length v.valuationSubring.toSubring := by
  obtain ⟨a,ha,n,hn⟩ := p
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  have prod : t (productX K (dimQ q)) ≠ 0 := by
    have m := RingHom.mem_ker.mp (ker.symm ▸ gen α List.mem_cons_self :
      readP α (torusEq q) ∈ RingHom.ker t)
    rw [torus_read hc,map_sub,map_mul,map_one,sub_eq_zero] at m
    exact left_ne_zero_of_mul (by rw [m];exact one_ne_zero)
  have nz : valRow q H t i ≠ 0 := by
    simp only [valRow,atRow,List.getElem?_eq_getElem hi,Option.getD_some,hn,map_pow]
    exact pow_ne_zero n prod
  obtain ⟨j,hj,le⟩ := (Finset.range H.length).exists_max_image (fun j => v (valRow q H t j))
    ⟨i,Finset.mem_range.mpr hi⟩
  have pos : 0 < v (valRow q H t j) :=
    lt_of_lt_of_le (by exact pos_iff_ne_zero.mpr (by simpa using nz))
      (le i (Finset.mem_range.mpr hi))
  refine ⟨j,Finset.mem_range.mp hj,fun h => pos.ne' (by rw [h,map_zero]),?_⟩
  intro k hk
  change v (_ / _) ≤ 1
  rw [map_div₀,div_le_one₀ pos]
  exact le k (Finset.mem_range.mpr hk)

theorem smallNonunit {v : Valuation F Γ} (x : v.valuationSubring.toSubring)
    (lt : v (x : F) < 1) : ¬ IsUnit x := by
  rintro ⟨u,hu⟩
  have le : v ((↑u⁻¹ : v.valuationSubring.toSubring) : F) ≤ 1 := (↑u⁻¹ : v.valuationSubring.toSubring).property
  have h : x * ↑u⁻¹ = 1 := by rw [← hu];simp
  have z := congrArg (fun a : v.valuationSubring.toSubring => v (a:F)) h
  simp only [Subring.coe_mul,map_mul,Subring.coe_one,map_one] at z
  exact (lt_of_le_of_lt (mul_le_of_le_one_right zero_le le) lt).ne z

theorem valueUnit {v : Valuation F Γ} (x : v.valuationSubring.toSubring)
    (eq : v (x : F) = 1) : IsUnit x := by
  have nz : (x : F) ≠ 0 := by intro h; rw [h,map_zero] at eq; exact zero_ne_one eq
  let y : v.valuationSubring.toSubring := ⟨(x : F)⁻¹,show v ((x : F)⁻¹) ≤ 1 by
    rw [map_inv₀,eq,inv_one]⟩
  exact IsUnit.of_mul_eq_one y (show x * y = 1 from Subtype.ext (mul_inv_cancel₀ nz))

/-- The actual torus function field with all four variables of equal pole order.
The extra polynomial slot is sent to the prescribed reciprocal. -/
theorem poleField (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4) :
    ∃ (E : Type) (_ : Field E) (s : RingP K →+* E)
      (v : Valuation E (WithZero (Multiplicative ℤ))),
      RingHom.ker s = ideal α [torusEq q] ∧
      (∀ b, s (C b) ∈ v.valuationSubring.toSubring) ∧
      1 < v (s (X 0)) ∧ (∀ i < 4, v (s (X i)) = v (s (X 0))) := by
  let E := FractionRing (RingP K)
  let j := algebraMap (RingP K) E
  let D := productX K 4
  let s := ins j 4 D
  let v := infinity K ℕ
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hn : j D ≠ 0 := (map_ne_zero_iff j hj).mpr (by
    simp [D,productX,show List.range 4 = [0,1,2,3] by decide])
  have hf : s D = j D := by
    simp [s,D,productX,show List.range 4 = [0,1,2,3] by decide,ins_X]
  have w (i : ℕ) (hi : i < 4) : v (s (X i)) = WithZero.exp (1:ℤ) := by
    rw [show s (X i) = j (X i) from by simp [s,ins_X,hi.ne]]
    exact infinity_X i
  refine ⟨E,inferInstance,s,v,le_antisymm ?_ ?_,?_,?_,fun i h => (w i h).trans (w 0 (by decide)).symm⟩
  · apply inverse_kernel j 4 D hn
    · intro a ha
      rw [RingHom.mem_ker,map_eq_zero_iff _ hj] at ha
      rw [ha];exact zero_mem _
    rw [show D * X 4 - 1 = readP α (torusEq q) from by rw [torus_read hc,hd]]
    exact gen α List.mem_cons_self
  · apply (below_ideal _ _ _).mpr
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [RingHom.mem_ker,torus_read hc,hd]
    change s (D * X 4 - 1) = 0
    rw [map_sub,map_mul,map_one,hf,show s (X 4) = _ from ins_X j 4 _ 4,ite_eq_left rfl,
      mul_inv_cancel₀ hn,sub_self]
  · intro b
    rw [show s (C b) = j (C b) from ins_C j 4 _ b]
    have h := infinity_base (ι := ℕ) b
    rw [IsScalarTower.algebraMap_apply K (RingP K) E] at h
    exact h
  rw [w 0 (by decide),← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
  decide

def originRay : Ray := (0,fun _ => 1)
def sky (K : Type) [Field K] := locus 3 ([1] : List (RingP K))
def skyRay (K : Type) [Field K] (q : R31Query57.Request) (n : ℕ) : Ray :=
  ((flats 3 (repeatP K n)).toList.idxOf (sky K)+1, ordersAt q (repeatP K n) (sky K))

theorem skyIncidence {p : RingP K} (hp : p ∈ Allowed K) :
    (sky K ⊆ locus 3 [p] ↔ p = 1) ∧ ¬ locus 3 [] ⊆ locus 3 [p] := by
  have proper : ¬ locus 3 [] ⊆ locus 3 [p] := by
    intro sub
    have a := sub (show ((1:K),fun _ : ℕ => (1:K)) ∈ locus 3 [] by simp [locus])
    have b := sub (show ((1:K),fun _ : ℕ => (0:K)) ∈ locus 3 [] by simp [locus])
    rcases choices hp with rfl|rfl|rfl|rfl|rfl <;> simp [locus,lin,linP] at a b
  refine ⟨⟨?_,fun h => by rw [h]; exact Set.Subset.rfl⟩,proper⟩
  intro sub
  have h := sub (show ((0:K),fun _ : ℕ => (1:K)) ∈ sky K by
    simp [sky,locus,lin];exact ⟨0,by decide⟩)
  rcases choices hp with rfl|rfl|rfl|rfl|rfl <;> first | rfl | simp [locus,lin,linP] at h

theorem skyCell (K : Type) [Field K] (source : R31Query57.Request) {n : ℕ} (hn : 0 < n) :
    let q := familyQ source n
    let l := repeatP K n
    let r := skyRay K q n
    sky K ∈ flats 3 l ∧ r ≠ originRay ∧
    ({originRay,r} : Cell) ∈ arrangement q l ∧ ordAt 0 r = -(n:ℤ) ∧
    ¬ Comparable (arrangement q l) 0 := by
  intro q l r
  have mem : sky K ∈ flats 3 l := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨[1],List.mem_toFinset.mpr (List.mem_sublists.mpr ?_),rfl⟩,
      ⟨(0,fun _ => 1),by simp [sky,locus,lin];exact ⟨0,by decide⟩⟩,?_⟩
    · simp [axes]
    intro h
    exact (skyIncidence (K := K) (p := 1) (by simp [Allowed,axes])).2 h.ge
  have diff : r ≠ originRay := by simp [r,skyRay,originRay]
  have cell : ({originRay,r} : Cell) ∈ arrangement q l := by
    refine Finset.mem_image.mpr ⟨{sky K},by simp;exact mem,?_⟩
    simp only [Finset.image_singleton]; rfl
  have neg : ordAt 0 r = -(n:ℤ) := by
    have hit : sky K ⊆ locus (dimQ q-1) [1] := Set.Subset.rfl
    have fil : ((pencils q l 0).filter (fun b => decide (sky K ⊆ locus (dimQ q-1) [b]))) =
        pencils q l 0 := by
      apply List.filter_eq_self.mpr
      intro b hb
      rw [pencils,ite_eq_left rfl] at hb
      rw [(List.mem_replicate.mp hb).2,decide_eq_true hit]
    change 1 - ((((pencils q l 0).filter (fun b => decide (sky K ⊆ locus (dimQ q-1) [b]))).length) : ℤ) = _
    rw [fil,pencils,ite_eq_left rfl,List.length_replicate,syntaxDegree]
    omega
  refine ⟨mem,diff,cell,neg,?_⟩
  intro h
  rcases h _ cell with a|b
  · have m := a r (by simp)
    rw [neg] at m
    omega
  exact (show (0:ℤ) < ordAt 0 originRay by decide).not_ge (b originRay (by simp))


theorem skyPatch (src : R31Query57.Request) {n : ℕ} (hn : 0 < n)
    (v : Valuation F Γ) (pole : 1 < v (t (X 0)))
    (same : ∀ i < 4, v (t (X i)) = v (t (X 0))) (nz : Nonzero t) :
    let q := familyQ src n
    let r := skyRay K q n
    let A := v.valuationSubring.toSubring
    ∃ z : Ray → A, ¬ IsUnit (z originRay) ∧ ¬ IsUnit (z r) ∧
      Nonempty (LinearPatch q (repeatP K n) t {originRay,r} z) := by
  intro q r A
  obtain ⟨mem,diff,cell,_,_⟩ := skyCell K src hn
  change r ≠ originRay at diff
  let a := t (X 0)
  have na : a ≠ 0 := nz.x
  have va : v a ≠ 0 := (lt_trans zero_lt_one pole).ne'
  have ht : v a⁻¹ < 1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ pole
  let h : A := ⟨a⁻¹,ht.le⟩
  have nh : (h:F) ≠ 0 := inv_ne_zero na
  have ht' : v (h:F) < 1 := ht
  have regular (j : ℕ) (hj : j < 4) : v (t (X j) * (h:F)) = 1 := by
    change v (t (X j) * a⁻¹) = 1
    rw [map_mul,map_inv₀,same j hj,mul_inv_cancel₀ va]
  have forms (p : RingP K) (hp : p ∈ Allowed K) (ne : p ≠ 1) :
      v (t p * (h:F)) = 1 := by
    rcases choices hp with rfl|rfl|rfl|rfl|rfl
    · exact False.elim (ne rfl)
    · exact regular 0 (by decide)
    · exact regular 1 (by decide)
    · exact regular 2 (by decide)
    have e : t (linP K) * (h:F) = 1 - (h:F) := by
      rw [linP,map_sub,map_one,sub_mul,one_mul]
      exact congrArg (· - (h:F)) (mul_inv_cancel₀ na)
    rw [e]
    apply le_antisymm
    · exact (v.map_sub _ _).trans (max_le (map_one v).le ht.le)
    have w := v.map_add (1-(h:F)) (h:F)
    rw [sub_add_cancel,map_one] at w
    exact (le_max_iff.mp w).resolve_right ht'.not_ge
  have belongs (p : RingP K) (hp : p ∈ Allowed K) : t p * (h:F) ∈ A := by
    by_cases e : p = 1
    · rw [e,map_one,one_mul];exact h.property
    exact (forms p hp e).le
  let s : RingP K → A := fun p => if hp : p ∈ Allowed K then
    ⟨t p * (h:F),belongs p hp⟩ else 0
  have scale (p : RingP K) (hp : p ∈ axes K (dimQ q-1) ++ repeatP K n) :
      (s p:F) = t p * (h:F) := by
    simp only [s,dite_eq_left (allSub n hp)]
  let u : A := ⟨t (X 3) * (h:F),(regular 3 (by decide)).le⟩
  let w := u * h^n
  let z := fun j : Ray => if j = originRay then w else if j = r then h else 1
  let tau := w*h
  let pass := fun j : Ray => fun p : RingP K => j = r ∧ sky K ⊆ locus 3 [p]
  have nw : (w:F) ≠ 0 := mul_ne_zero (mul_ne_zero nz.t0 nh) (pow_ne_zero _ nh)
  have lt : v (w:F) < 1 := by
    change v (↑(u*h^n):F) < 1
    rw [Subring.coe_mul,Subring.coe_pow,map_mul,map_pow,show v (u:F) = 1 from regular 3 (by decide),one_mul]
    exact pow_lt_one₀ zero_le ht' hn.ne'
  have xmem : (X 0 : RingP K) ∈ axes K 3 := by simp [axes]
  have gh : t (ground K q) ≠ 0 := by
    have e : ground K q = X 0 * X 1 * X 2 := by
      change productX K 3 = _
      simp [productX,show List.range 3 = [0,1,2] by decide,mul_assoc]
    rw [e,map_mul,map_mul]
    exact mul_ne_zero (mul_ne_zero nz.x nz.y) nz.b
  refine ⟨z,by rw [show z originRay = w by simp [z]];exact smallNonunit (v := v) _ lt,
    by rw [show z r = h by simp [z,diff]];exact smallNonunit (v := v) _ ht',
    ⟨⟨h,nh,tau,?_,gh,s,scale,⟨_,xmem,?_⟩,?_,pass,?_,?_,?_,?_,?_,?_,cell⟩⟩⟩
  · change ((↑((u*h^n)*h)):F) = t (X 3) * (h:F) ^ degreeP (graphP (familyQ src n))
    rw [Subring.coe_mul,Subring.coe_mul,Subring.coe_pow,syntaxDegree,
      show (u:F) = t (X 3)*(h:F) from rfl]
    ring
  · apply Subtype.ext
    rw [scale _ (List.mem_append_left _ xmem),Subring.coe_one]
    exact mul_inv_cancel₀ na
  · intro p hp h0
    obtain rfl := (List.mem_replicate.mp hp).2
    have bad := totalDegree_add (linP K) 1
    rw [h0,totalDegree_one,show linP K + 1 = X 0 by simp [linP],totalDegree_X] at bad
    omega
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|m
    · exact .inl ⟨rfl,fun _ h => diff h.1.symm⟩
    obtain rfl := Finset.mem_singleton.mp m
    exact .inr ⟨sky K,mem,rfl,fun _ => ⟨fun a => a.2,fun a => ⟨rfl,a⟩⟩⟩
  · simp [R31Refine70.mon,diff.symm,z,diff,tau]
  · intro p hp
    have inc := (skyIncidence (allSub n hp)).1
    by_cases e : p = 1
    · subst p
      have h1 : s 1 = h := Subtype.ext (by rw [scale _ hp,map_one,one_mul])
      simp [h1,R31Refine70.mon,R31Bridge71.multiplicity,pass,diff,diff.symm,inc,z]
    have unit : IsUnit (s p) := valueUnit (v := v) _ (by rw [scale p hp];exact forms p (allSub n hp) e)
    have mon1 : mon {originRay,r} (R31Bridge71.multiplicity pass [p]) z = 1 := by
      simp [R31Refine70.mon,R31Bridge71.multiplicity,pass,inc,e]
    rw [mon1,Ideal.span_insert,Ideal.span_singleton_eq_top.mpr unit,
      Ideal.span_insert,Ideal.span_singleton_eq_top.mpr isUnit_one]
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [z,hj.1,hj.2]
  · intro j
    dsimp only [z];split
    · exact nw
    split
    · exact nh
    simp
  exact fun p hp => (skyIncidence (allSub n hp)).2


theorem bothProper (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4)
    (ker : RingHom.ker t = ideal α [torusEq q]) (v : Valuation F Γ) (n : ℕ)
    {B : List (Rows K q)} (pb : PowerList q B) (S : List (List (RingP K))) :
    let l := repeatP K n
    let H := grow q (grow q (startRows q l) (S.map (packet q))) (strips q l ++ B)
    let V := tensorRows q H (block q l.prod)
    ∃ i < H.length, ∀ k < 2, ∃ J, ImageIdeal α q V (joined 2 (i,0) k) J ∧ (1 : RingP K) ∉ J := by
  intro l H V
  have nz := nzBase hc hd ker
  have p : PowerRow q H := by
    apply growPower (growPower (powerPacket _ _) ?_)
    · intro G h
      exact planPower (L := l) pb G (List.mem_append_left _ h)
    intro G h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact powerPacket _ _
  obtain ⟨i,hi,ne,_⟩ := valAnchor hc ker v p
  refine ⟨i,hi,?_⟩
  intro k hk
  obtain ⟨J,im,_⟩ := (kernelLaw α q V V).2 (joined 2 (i,0) k)
  refine ⟨J,im,(properIff ker im).mpr ?_⟩
  have good : R31Refine70.valid q (block q l.prod) k t := by
    refine ⟨hk,?_⟩
    change valRow q (block q (repeatP K n).prod) t k ≠ 0
    rw [repeatP,List.prod_replicate]
    obtain ⟨e₀,e₁⟩ := readBlock (τ := t) hd (keepPow hd (n+2))
    have prod := mul_ne_zero (mul_ne_zero nz.x nz.y) nz.b
    interval_cases k
    · rw [e₀]; exact mul_ne_zero prod nz.t0
    rw [e₁,map_pow,linP,map_sub,map_one]
    exact mul_ne_zero prod (pow_ne_zero _ nz.p)
  have ok : R31Refine70.valid q V (i*2+k) t := prodValid (H := H) (i := i) ⟨hi,ne⟩ good
  exact (point ker ok).2.1

/-- The terminal law on one actual two-divisor boundary valuation,
simultaneously over every schedule and every proper finite pivot.
Both orientations of the final ratio have proper images.
The prime-local equality is independent of the chosen valuation. -/
def FamilyLaw (α : K) (src : R31Query57.Request) (n : ℕ) : Prop :=
  let q := familyQ src n
  let l := repeatP K n
  let r := skyRay K q n
  R31Centres67.Actual α q ∧ splitList α q l ∧ R31Faces66.Singular (readP α (graphP q)) ∧
  (∃ S, Schedule 3 l S) ∧ ¬ Comparable (arrangement q l) 0 ∧
  ∃ (L : Ray → Label K q) (E : Cover) (T : List (Rows K q)),
    let B := initial q l ++ T
    Seed q l L ∧ PowerList q B ∧ Relation.ReflTransGen Step (arrangement q l) E ∧
    (∀ i ≤ l.length, Comparable E i) ∧ Atlas (arrangement q l) L (initial q l) E B ∧
    ∃ (F : Type) (_ : Field F) (t : RingP K →+* F) (A : Subring F) (_ : IsLocalRing A)
      (z : Ray → A), RingHom.ker t = ideal α [torusEq q] ∧ (∀ b, t (C b) ∈ A) ∧
      ¬ IsUnit (z originRay) ∧ ¬ IsUnit (z r) ∧
      Nonempty (LinearPatch q l t {originRay,r} z) ∧ ChainChart q l t {originRay,r} z ∧
      Anchor (valRow q (grow q (startRows q l) B) t) (grow q (startRows q l) B).length A ∧
      ∀ S, Schedule 3 l S → CoveredImages α q l S B ∧
        let H := grow q (grow q (startRows q l) (S.map (packet q))) (strips q l ++ B)
        let V := tensorRows q H (block q l.prod)
        (∃ i < H.length, ∀ k < 2, ∃ J, ImageIdeal α q V (joined 2 (i,0) k) J ∧ (1 : RingP K) ∉ J) ∧
        ∀ v : Pivot, v.1 < H.length → v.2 < dimQ q+1 → ∀ k < 2,
        ∀ J, ImageIdeal α q V (joined 2 v k) J → (1 : RingP K) ∉ J →
          let ρ := finiteRatios q V (joined 2 v k) t
          Ideal.comap (SmallInc K (sizeQ q V)) J = RingHom.ker ρ ∧
          ∃ e ∈ A, e ≠ 0 ∧ A ⊔ ρ.range = A ⊔ Subring.closure {e⁻¹}

theorem familyLaw (hc : Isolates (fieldQ source) (σ α)) {n : ℕ} (hn : 0 < n) :
    FamilyLaw α source n := by
  let q := familyQ source n
  let l := repeatP K n
  have iso : Isolates (fieldQ q) (σ α) := hc
  have hd : dimQ q = 4 := rfl
  obtain ⟨a,sl,_,bad⟩ := actualFamily hc n
  obtain ⟨L,E,T,seed,pb,path,done,atlas,law⟩ := globalRows a sl bad
  obtain ⟨F,fld,t,v,ker,co,gt,same⟩ := poleField iso hd
  obtain ⟨z,nu,nv,⟨p⟩⟩ := skyPatch source hn v gt same (nzBase iso hd ker)
  have ne := (nonconstant a sl bad).2.2
  let A := v.valuationSubring.toSubring
  let : IsLocalRing A := inferInstanceAs (IsLocalRing v.valuationSubring)
  have aw := valAnchor iso ker v (growPower (H := startRows q l) (powerPacket _ _) pb)
  refine ⟨a,sl,bad,R31Arrangement68.schedule _ _,(skyCell K source hn).2.2.2.2,
    L,E,T,seed,pb,path,done,atlas,F,fld,t,A,inferInstance,z,ker,co,nu,nv,⟨p⟩,
    linearToChain p a sl ne,aw,?_⟩
  intro S sch
  exact ⟨sameNeighborhoods (projectedImages iso a sl ne atlas (law S sch)),bothProper iso hd ker v n pb S,patchImage (law S sch) a sl ne ker co p aw⟩

theorem observedBoundary (n : ℕ) :
    let r := observed (live_request (fun _ => Part.none) 1)
    letI := r.fld
    FamilyLaw r.α (movingQ 1) (n+1) := by
  intro r
  let := r.fld
  let := r.nf
  exact familyLaw (source := movingQ 1) (σ := r.σ) r.input.isolated (Nat.succ_pos _)
end BoundaryFamily


/-- The missing input, restricted to histories generated from a single
choice of packet labels. No arbitrary extra row is quantified here. -/
def Frames : Prop :=
  ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
    ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
      let r := observed req
      letI := r.fld
      ∀ l S, splitList r.α (ask a) l → Schedule (dimQ (ask a)-1) l S →
        let q := ask a
        ∃ (L : Ray → Label r.K q) (F : Type) (_ : Field F) (t : RingP r.K →+* F),
          Seed q l L ∧ RingHom.ker t = ideal r.α [torusEq q] ∧
          ∀ E B, Atlas (arrangement q l) L (initial q l) E B →
            (∀ i ∈ jobs r.K l, Comparable E i) → CoveredImages r.α q l S B →
            GenericFrames r.α q (grow q (grow q (startRows q l) (S.map (packet q)))
              (strips q l ++ B)) l.prod t

theorem toBridge (h : Frames) : R31Refine70.Bridge := by
  intro g a aw st req bad large sp r
  let := r.fld
  let := r.nf
  intro l S sl sch
  obtain ⟨L,F,fld,t,seed,ker,frames⟩ := h g a aw st req bad large sp l S sl sch
  have ac := R31Centres67.actual r.input
  refine R31Bridge71.finish ac sl bad sch seed ker ?_
  intro E B atlas done law
  exact frames E B atlas done (sameNeighborhoods (projectedImages (σ := r.σ)
    r.input.isolated ac sl (nonconstant ac sl bad).2.2 atlas law))

theorem original (h : R31Refine70.Bridge) :
    Supply ∧ Freeze69.SimultaneousGoal ∧ R31Arrangement68.Remaining ∧
    R31Arrangement68.Strong ∧ SplitFallback ∧ Freeze69.EndType ∧ Combined := R31Bridge71.consume h

theorem application (h : Frames) :
    Supply ∧ Freeze69.SimultaneousGoal ∧ R31Arrangement68.Remaining ∧
    R31Arrangement68.Strong ∧ SplitFallback ∧ Freeze69.EndType ∧ Combined := R31Bridge71.consume (toBridge h)

theorem endpoint (h : Frames)
    (r : R31Image68.OnRoots @R31Model69.AtModification)
    (c : R31Image68.OnChildren @R31Model69.AtModification)
    (p : R31Rows69.Need) (spec : solveSpec) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  (application h).2.2.2.2.2.2 r c p spec

end R31Bridge71
end
