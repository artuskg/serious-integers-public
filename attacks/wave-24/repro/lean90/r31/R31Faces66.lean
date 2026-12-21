import R31FacesFreeze66
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Faces66
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Assembly64 (OtherRequests)
open R31General64 (spanOne)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : R31Query57.Request}
  {s : Spec} {v : Pivot} {f : Solver} {a : State}

/- Finite lists, with repetitions retained all the way to the ratios. -/
theorem simple {g : RingP K} (h : Independent g) : ¬ Singular g := by
  rintro ⟨w,c,S,⟨e,he⟩,sub,_,_,E,k,φ,x,hx,dep⟩
  have hz := h E φ S sub _ dep e he
  have hn : g.coeff e ≠ 0 := mem_support_iff.mp (sub he)
  exact mul_ne_zero ((map_ne_zero φ).mpr hn)
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hx i))) hz

theorem monNonzero {A : Type} [CommRing A] [IsDomain A] (φ : RingP K →+* A)
    (n : ℕ) (hx : ∀ i < n, φ (X i) ≠ 0) (w : Words) (hw : ∀ i ∈ w, i < n) :
    φ (monW K w) ≠ 0 := by
  rw [monW,map_list_prod,List.map_map]
  apply List.prod_ne_zero
  intro he
  obtain ⟨i,hi,hz⟩ := List.mem_map.mp he
  exact hx i (hw _ hi) hz

theorem spanWords (hc : Isolates (fieldQ q) (σ α)) {W : List Words} (hw : Legal q W)
    {H : List (Small K (dimQ q+1))} (eq : H.map inc = W.map (monW K)) : spanOne α q H := by
  apply unit_of_avoid
  intro J hj sub
  have ht := sub (Ideal.subset_span (Set.mem_insert (readP α (torusEq q)) _))
  rw [torus_read hc] at ht
  let π := Ideal.Quotient.mk J
  have hn (i) (hi : i < dimQ q) : π (X i) ≠ 0 := by
    intro hz
    apply avoid_factor hj ht
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π _ = 0
    rw [productX,map_list_prod,List.map_map]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,hz⟩)
  obtain ⟨w,hm⟩ := List.exists_mem_of_ne_nil _ hw.1
  apply monNonzero π _ hn w (hw.2 w hm)
  have h : monW K w ∈ H.map inc := by rw [eq]; exact List.mem_map_of_mem hm
  obtain ⟨x,hx,ex⟩ := List.mem_map.mp h
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (sub (Ideal.subset_span (.inr ⟨i,(congrArg inc hi).trans ex⟩)))

theorem allColumns (hc : Isolates (fieldQ q) (σ α)) {W : List Words}
    (eq : s.1.1.map (readP α) = W.map (monW K)) :
    (embedP q s).map (readP α) = (columns q W).map (monW K) := by
  let c := fun a : RingP K => a :: (List.range (dimQ q)).map (fun i => a * X i)
  trans (s.1.1.map (readP α)).flatMap c
  · rw [embedP,crossP,List.map_flatMap,List.flatMap_map]
    apply congrArg (fun g : Poly → List (RingP K) => s.1.1.flatMap g)
    funext a
    simp [c,errorPlus,read_mul hc,read_one,read_atom,Function.comp_def]
  rw [eq,columns,List.flatMap_map,List.map_flatMap]
  apply congrArg (fun g : Words → List (RingP K) => W.flatMap g)
  funext a
  simp [c,Function.comp_def,monW]

theorem normalized [NumberField K] (hi : InputData σ α q) {W : List Words}
    (hw : Legal q W) (eq : (embedP q s).map (readP α) = (columns q W).map (monW K))
    (cl : Closure α q s) : Normal α q s := by
  obtain ⟨E,k,τ,ht,hp⟩ := independent_base hi
  have hn (j) (hj : j < widthQ q s) : U τ α q s j ≠ 0 := by
    rw [← embed_len] at hj
    have hem : readP α (getP (embedP q s) j) ∈ (columns q W).map (monW K) := by
      rw [← eq,getP,List.getElem?_eq_getElem hj]
      exact List.mem_map_of_mem (List.getElem_mem hj)
    obtain ⟨z,hz,ex⟩ := List.mem_map.mp hem
    rw [U,atT,← ex]
    apply monNonzero τ _ (tor_nonzero hi.isolated ht)
    obtain ⟨w,hm,h⟩ := List.mem_flatMap.mp hz
    rcases List.mem_cons.mp h with rfl | h
    · exact hw.2 _ hm
    obtain ⟨i,hj',rfl⟩ := List.mem_map.mp h
    intro b hb
    rcases List.mem_append.mp hb with h'|h'
    · exact hw.2 w hm _ h'
    obtain rfl := List.mem_singleton.mp h'
    exact List.mem_range.mp hj'
  refine ⟨E,k,τ,ht,hn,?_⟩
  intro v hv
  have h := at_slot hv
  rw [embed_len] at h
  have hu := hn _ h
  rcases hp s cl v hv with hm | ⟨ρ,hc,hx,_,hk⟩
  · let r := eval₂Hom (τ.comp C) (fun i => U τ α q s i / U τ α q s (slot q v))
    have sub := (saturated hi ht cl hv hu (r := r) (by intro a; simp [r])
      (by intro i _; simp [r,div_mul_cancel₀ _ hu])).1
    exact (one_ne_zero (by simpa using (RingHom.mem_ker.mp (sub hm)) : (1:E) = 0)).elim
  exact ⟨ρ,hc,fun j hj => (eq_div_iff hu).mpr (hx j hj),hk⟩

theorem menu [NumberField K] (hi : InputData σ α q) (W : List Words) (hw : Legal q W) :
    Menu α q W := by
  let H : List (Small K (dimQ q+1)) :=
    W.map fun w => (w.map fun i => X (⟨min i (dimQ q),by omega⟩ : Fin (dimQ q+1))).prod
  have eq : H.map inc = W.map (monW K) := by
    rw [show H = _ from rfl,List.map_map]
    apply List.map_congr_left
    intro w h
    simp only [Function.comp_apply,inc,map_list_prod,List.map_map,monW]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i hi'
    simp [min_eq_left (hw.2 _ h _ hi').le]
  obtain ⟨h,fit,enc,e,cl⟩ := one_encoding hi H
  let s : Spec := ((h,e),[],0)
  have hc : s.1.1.map (readP α) = W.map (monW K) := enc.trans eq
  have len : s.1.1.length = W.length := by simpa using congrArg List.length hc
  have col := allColumns hi.isolated hc
  refine ⟨H,by simpa [H] using hw.1,spanWords hi.isolated hw eq,eq,h,e,fit,hc,cl,?_,?_,col,
    normalized hi hw col cl⟩
  · change widthQ q s = _
    rw [widthQ,len]
  change (pivots q s).length = widthQ q s
  rw [pivots,widthQ]
  induction s.1.1.length with
  | zero => simp
  | succ n ih => rw [@List.range_succ n,List.flatMap_append,List.length_append,ih]; simp [Nat.succ_mul]

/- The proof works over arbitrary normalized pivot kernels. No code,
   comparison inverse, or local section is required in LocalData. -/
theorem encodeList [NumberField K] (hi : InputData σ α q) {m : ℕ} (R : List (RingP K))
    (h : ∀ p ∈ R, ∃ z : Small K m, inc z = p) :
    ∃ r : Polys, (∀ p ∈ r, Fits m p) ∧ r.map (readP α) = R := by
  induction R with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons b R ih =>
    obtain ⟨z,hz⟩ := h _ List.mem_cons_self
    obtain ⟨p,hp,he⟩ := write_small hi.isolated hi.primitive.2 z
    obtain ⟨r,hr,er⟩ := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    exact ⟨p::r,by simp [hp]; exact hr,by rw [List.map_cons,he,hz,er]⟩

theorem cancelLocal {I : Ideal (RingP K)} {D Z p : RingP K}
    (h : D * Z - 1 ∈ I) {n : ℕ} (hp : D^n * p ∈ I) : p ∈ I := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    apply ih
    have sub := I.sub_mem (I.mul_mem_left Z hp) (I.mul_mem_right (D^n*p) h)
    convert sub using 1
    ring

theorem codeSite [NumberField K] (hi : InputData σ α q)
    (data : LocalData (ideal α (baseI q s v)) (widthQ q s) (dimQ q) (readP α (boundary q v))) :
    Avoid α (baseI q s v) (Frame α q s v) := by
  intro J hj sub
  obtain ⟨D,R,L,T,nd,nr,np,bound,inside,generate,rigid,⟨n,u,hd⟩,⟨m,k,w,hs⟩⟩ := data J hj sub
  obtain ⟨z,hz⟩ := bound _ List.mem_cons_self
  obtain ⟨d,fd,ed⟩ := write_small hi.isolated hi.primitive.2 z
  rw [hz] at ed
  obtain ⟨r,fr,er⟩ := encodeList hi R (m := widthQ q s)
    (fun _ h => bound _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
  obtain ⟨l,fl,el⟩ := encodeList hi L (m := widthQ q s) (fun _ h =>
    bound _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ h))))
  obtain ⟨t,ft,et⟩ := encodeList hi T (m := widthQ q s) (fun _ h =>
    bound _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ h))))
  let b : Site := ((d,r),(l,t),[])
  let I := ideal α (baseI q s v)
  let A := ideal α (siteI q s v b)
  let inv := inverseEq (fieldQ q) d (widthQ q s)
  have ei : readP α inv = D * X (widthQ q s) - 1 := by
    unfold inv
    rw [inverseEq,read_sub,read_mul hi.isolated,ed,read_atom,read_one]
  have base : I ≤ A := (below_ideal _ _ _).mpr
    (fun p hp => gen α (List.mem_cons_of_mem _ hp))
  have unit : D * X (widthQ q s) - 1 ∈ A := ei ▸ (show readP α inv ∈ A from gen α List.mem_cons_self)
  have eL : readP α (reducedP q b) = L.prod := by
    change readP α (prodP (fieldQ q) l) = _
    rw [read_prod hi.isolated,el]
  have lr : r.length + dimQ q = widthQ q s := by simpa only [← er,List.length_map] using nr
  have lp : (l ++ t).length = dimQ q := by simpa only [← el,← et,List.length_append,List.length_map] using np
  refine ⟨b,⟨lr,lp,?_,?_,?_,?_,?_,?_⟩,show readP α d ∉ J by rwa [ed]⟩
  · change ∀ p ∈ d :: (r ++ (l ++ t)), Fits (widthQ q s) p
    simp [fd]
    exact fun a h => h.elim (fr a) (fun hh => hh.elim (fl a) (ft a))
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply base
    exact inside _ (by rw [← er]; exact List.mem_map_of_mem hp)
  · let V := ideal α (inv :: r)
    have subR : Ideal.span {p | p ∈ R} ≤ V := by
      apply Ideal.span_le.mpr
      intro p hp
      change p ∈ R at hp
      rw [← er] at hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact gen α (List.mem_cons_of_mem _ hx)
    have vunit : D * X (widthQ q s) - 1 ∈ V := ei ▸ (show readP α inv ∈ V from gen α List.mem_cons_self)
    intro p hp
    obtain ⟨j,h⟩ := generate _ (gen α hp)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (cancelLocal vunit (subR h))
  · intro P hP subP
    have hu := avoid_factor hP (subP unit)
    refine ⟨_,List.mem_cons_self,?_⟩
    intro hdet
    let π := Ideal.Quotient.mkₐ K P
    let x := fun i : ℕ => π (X i)
    have hπ : aeval x = π := by apply MvPolynomial.algHom_ext; intro i; rw [aeval_X]
    let U := r ++ (l ++ t)
    have hh : U.length = widthQ q s := by rw [show U = _ from rfl,List.length_append,lp,lr]
    have dz : R31Model59.ev α x (detP (fieldQ q) (U.map (jac (widthQ q s)))) = 0 := by
      rw [← Ar.word_map,hπ]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      simpa only [frameJ,List.append_assoc,b,U] using hdet
    obtain ⟨y,⟨i,hlt,ne⟩,hy⟩ := Ar.jac_zero hi.isolated x U hh dz
    apply ne
    apply rigid P hP (base.trans subP) hu y _ i hlt
    intro p hp
    have ee : U.map (readP α) = R ++ (L ++ T) := by simp only [U,List.map_append,er,el,et]
    rw [← ee] at hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    exact hy _ ha
  · let V := ideal α (reducedP q b :: siteI q s v b)
    have av : A ≤ V := (below_ideal _ _ _).mpr (fun p hp => gen α (List.mem_cons_of_mem _ hp))
    have lh : L.prod ∈ V := eL ▸ (show readP α (reducedP q b) ∈ V from gen α List.mem_cons_self)
    have dv := V.add_mem (av (base hd)) (V.mul_mem_left u lh)
    rw [sub_add_cancel] at dv
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (cancelLocal (av unit) dv)
  intro P hP subP
  have ap : A ≤ P := (below_ideal _ _ _).mpr (fun p hp => subP (gen α (List.mem_cons_of_mem _ hp)))
  have bh : readP α (boundary q v) ∈ P := subP (gen α List.mem_cons_self)
  have dv := P.add_mem (ap (base hs)) (P.mul_mem_left w bh)
  rw [sub_add_cancel] at dv
  rw [eL]
  exact hP.mem_of_pow_mem k (cancelLocal (ap unit) dv)

theorem siteStep : SiteStep := by
  intro L _ _ β ι u hi h
  obtain ⟨W,legal,localData⟩ := h
  obtain ⟨H,hn,span,eq,h,e,p⟩ := menu hi W legal
  apply (R31Lift65.local_iff hi).mp
  exact ⟨H,hn,span,h,p.1,p.2.1.trans eq.symm,e,p.2.2.1,
    fun v hv => codeSite hi (localData h e p v hv)⟩

/- Extend the integral calculation of R31Construct62.primitive_pair:
   retain the equality BEFORE taking powers. -/
open R31Successors57 R31Finite57 IntermediateField
theorem exactPair {s : ℕ} (h : s = 2) (g : Fin s → Kˣ)
    (b : Fin s) (hb : g b = 1) (u : Witness) (hf : FreeWords (lifted g u))
    (hr : u.1 = 1) {T : ℕ} (hp : 0 < T) (he : ∀ i, g i ^ T = rebuilt g u i ^ T) :
    ∃ j : Fin s, j ≠ b ∧ (∀ i : Fin s, i = b ∨ i = j) ∧
    (∀ i, g i = rebuilt g u i) ∧
    ∀ k : Fin u.1, matrix u.2.2 s u.1 b k = 0 ∧
      (matrix u.2.2 s u.1 j k).natAbs = 1 := by
  have hc : (Finset.univ.erase b).card = 1 := by simp [Finset.card_erase_of_mem,h]
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
  have hjb : j ≠ b := (Finset.mem_erase.mp (hj.symm ▸ Finset.mem_singleton_self j :
    j ∈ Finset.univ.erase b)).1
  have all (i : Fin s) : i = b ∨ i = j :=  or_iff_not_imp_left.mpr (fun hn =>
    Finset.mem_singleton.mp (hj ▸ Finset.mem_erase.mpr ⟨hn,Finset.mem_univ i⟩ :
      i ∈ ({j} : Finset (Fin s))))
  have key (k : Fin u.1) : (∀ i, g i = rebuilt g u i) ∧ matrix u.2.2 s u.1 b k = 0 ∧
      (matrix u.2.2 s u.1 j k).natAbs = 1 := by
    let a := lifted g u k
    let n := matrix u.2.1 u.1 s k j
    let w := fun i => matrix u.2.2 s u.1 i k
    have ha : a = g j ^ n := by
      unfold a lifted word
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b),hb,one_zpow,one_mul,hj,Finset.prod_singleton]
    have hw (i) : rebuilt g u i = a ^ w i := by
      unfold rebuilt word
      rw [Finset.prod_eq_single k]
      · intro l _ hl
        exact (hl (Fin.ext (by omega))).elim
      · simp
    have ht : (T : ℤ) ≠ 0 := by omega
    have h0 : w b = 0 := by
      have e := he b
      rw [hb,one_pow,hw,← zpow_natCast,← zpow_mul] at e
      exact (mul_eq_zero.mp (free_axis hf k _ e.symm)).resolve_right ht
    have h1 : n * w j = 1 := by
      have e := congrArg (fun x : Kˣ => x ^ n) (he j)
      change (g j ^ T) ^ n = (rebuilt g u j ^ T) ^ n at e
      rw [hw,← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,
        mul_comm (T : ℤ) n,zpow_mul,← ha,← zpow_mul] at e
      have hz : a ^ ((T : ℤ) - w j * (T : ℤ) * n) = 1 := by
        rw [zpow_sub,e,show w j * (n * (T:ℤ)) = w j * T * n by ring,mul_inv_cancel]
      have hc' := free_axis hf k _ hz
      apply mul_right_cancel₀ ht
      linear_combination -hc'
    refine ⟨?_,h0,?_⟩
    · intro i
      rcases all i with rfl|rfl
      · rw [hb,hw,h0,zpow_zero]
      · rw [hw,ha,← zpow_mul,h1,zpow_one]
    have hm := congrArg Int.natAbs h1
    rw [Int.natAbs_mul] at hm
    exact Nat.eq_one_of_dvd_one ⟨n.natAbs,by rw [mul_comm,hm];rfl⟩
  exact ⟨j,hjb,all,(key ⟨0,by omega⟩).1,fun k => (key k).2⟩

theorem translateRows {n : ℕ} (S : List ℕ) (t : Grid)
    (hh : ∃ b j : ℕ, b ≠ j ∧ S.toFinset = {b,j} ∧ atAxis t b 0 = 0 ∧
      (atAxis t j 0).natAbs = 1 ∧ (line t b).2.length = n ∧ (line t j).2.length = n) :
    let t' := translate S t 1
    ∃ i j : ℕ, i ≠ j ∧ S.toFinset = {i,j} ∧ letters t' 1 i = [] ∧
      letters t' 1 j = [1] ∧ (line t' i).2.length = n ∧ (line t' j).2.length = n := by
  intro t'
  obtain ⟨b,j,hne,hs,hb,hj,hl,hr⟩ := hh
  have bs : b ∈ S := List.mem_toFinset.mp (by rw [hs];simp)
  have js : j ∈ S := List.mem_toFinset.mp (by rw [hs];simp)
  obtain ⟨hn,k,hk,h0⟩ := lowest S t 0 ⟨b,List.mem_toFinset.mpr bs⟩
  have hbj : k = b ∨ k = j := by
    have := List.mem_toFinset.mpr hk
    simpa [hs] using this
  have le (i : ℕ) (hi : i ∈ S) :
      letters t' 1 i = List.replicate (shifted S t i 0).natAbs 1 := by
    simp [letters,t',atAxis,R31Successors57.translate,line_spec hi,coord,times_eq]
  have hb' := (line_translate S t 1 b bs).trans rfl
  have lj : (line t' j).2.length = n := by rw [show t' = _ from rfl,line_translate _ _ _ _ js,hr]
  have lb : (line t' b).2.length = n := by rw [show t' = _ from rfl,hb',hl]
  have hbn := hn _ bs
  have hjn := hn _ js
  unfold shifted at h0 hbn hjn
  rcases hbj with rfl|rfl
  · refine ⟨k,j,hne,hs,?_,?_,lb,lj⟩
    · rw [le _ bs,show shifted S t k 0 = 0 from h0];rfl
    · rw [le _ js,show (shifted S t j 0).natAbs = 1 by unfold shifted;omega];rfl
  · refine ⟨k,b,hne.symm,hs.trans (Finset.pair_comm _ _),?_,?_,lj,lb⟩
    · rw [le _ js,show shifted S t k 0 = 0 from h0];rfl
    · rw [le _ bs,show (shifted S t b 0).natAbs = 1 by unfold shifted;omega];rfl


variable {d : Datum} {N : ℕ} {P : Polynomial ℂ}

theorem requiredPair (h : Presented d (Example.bases N) (fun _ => P))
    (f : Solver) (k : ℕ) (hk : k < period56 d) : Required f (seedState d k) := by
  have hl := pair_live h (Example.shape _) rfl
  refine ⟨⟨_,.root d k hl hk,by rw [(open_root d k).1]; exact Part.mem_some _⟩,
    ?_,root_fixed hl k none (by simp)⟩
  obtain ⟨z,γ,R,hr⟩ := extracted hl
  obtain ⟨e,he⟩ := same_form h hr.1
  have hd (i : Fin 2) : (e i).val ∈ Encode.dom (obtainTicket d).1 := by
    have hh : i ∈ dominantIndices (Example.bases N) := by
      rw [Example.shape]
      simp
    rw [congrArg Encode.dom hr.2.1]
    apply (Encode.profile_dom γ R _).mpr
    simpa only [dominantIndices,Finset.mem_filter,Finset.mem_univ,(he i).1,
      same_radius h hr.1] using hh
  change alone (Encode.dom (obtainTicket d).1) = false
  by_contra hh
  have allEq (i : Fin 2) : (e i).val = R31Successors57.firstOf (Encode.dom (obtainTicket d).1) := by
    by_contra hne
    apply hh
    simp only [alone,Bool.not_eq_false',List.any_eq_true]
    exact ⟨_,hd i,by simp [same,hne]⟩
  exact (show (0 : Fin 2) ≠ 1 by decide) (e.injective (Fin.ext ((allEq 0).trans (allEq 1).symm)))


theorem pairRead [NumberField K] (hm : Presented d (Example.bases N) (fun _ => P))
    (k : ℕ) (hi : InputData σ α (ask (seedState d k))) :
    let q := ask (seedState d k)
    dimQ q = 3 ∧ ∃ z, Isolates (fieldQ q) z ∧ readP z q.2.2.2.1.1 =
      Polynomial.eval₂RingHom C (X 0) P * (1 + X 1) := by
  intro q
  let S := Encode.dom (obtainTicket d).1
  let t := (chart d k).2
  let c := (obtainTicket d).2.1
  have hl := pair_live hm (Example.shape _) rfl
  obtain ⟨z,β,Q,hr⟩ := extracted hl
  obtain ⟨e,he⟩ := same_form hm hr.1
  obtain ⟨b,hb,hp⟩ := live_pivot hl hr
  obtain ⟨hf,ha,_,_,_,ht,_⟩ := chart_spec hl hr b hb hp k
  have hs : (obtainTicket d).1.length = 2 := by simpa using (Fintype.card_congr e).symm
  let g := phaseUnit hr b hb
  have hu : g b = 1 := by
    apply Units.ext
    apply (place z).injective
    change phases β b b = place z 1
    rw [phases,ite_eq_left hb,div_self ((sampled hr.1).2.2.1 b),map_one]
  have rank : (chart d k).1.length ≤ 1 := ha.1.trans_le (two_phases hs _ b hu _ hf)
  have hd : dimQ q = 3 := (rank_one hi (Nat.add_le_add_right rank 2)).1
  have h1 : (chart d k).1.length = 1 := Nat.add_right_cancel (m := 2) hd
  let _ : FiniteDimensional ℚ ℚ⟮z⟯ := (acceptedField hr.2.2.1).2
  let _ : NumberField ℚ⟮z⟯ := NumberField.mk
  have hc := findBasis_cert hl
  rw [← hp] at hc
  have hx := (cert_iff (place z) _ hr.2.2.1 (ratio_based hr b hb)
    (field_interface hr.2.2.1).2.2 (period56 d) (findBasis d)).mp hc
  have hu1 := ha.1.symm.trans h1
  obtain ⟨j,hjb,hh,exactPhase,hpair⟩ := exactPair hs _ b hu _ hf hu1 (period_pos d) hx.2
  let a : Fin (findBasis d).1 := ⟨0,by omega⟩
  have row (i : Fin (obtainTicket d).1.length) :
      atAxis t i.val 0 = matrix (findBasis d).2.2 (obtainTicket d).1.length (findBasis d).1 i a ∧
      (line t i.val).2.length = d.1.1.length := by
    obtain ⟨r,hr',hw,hlen,_⟩ := ht i
    rw [atAxis,show line t i.val = r from line_get hr',hw]
    exact ⟨by simp [R31Finite57.coord,show 0 < (findBasis d).1 by omega,a],hlen⟩
  have dom (i : Fin (obtainTicket d).1.length) : i ∈ dominantIndices β := by
    obtain ⟨u,rfl⟩ := e.surjective i
    have hh' : u ∈ dominantIndices (Example.bases N) := by rw [Example.shape];simp
    simpa only [dominantIndices,Finset.mem_filter,Finset.mem_univ,(he u).1,
      same_radius hm hr.1] using hh'
  have ss : S.toFinset = {b.val,j.val} := by
    rw [show S.toFinset = _ from R31Roots57.selected_indices hr]
    ext i
    simp only [Finset.mem_image,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨u,_,rfl⟩
      rcases hh u with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rintro (rfl|rfl)
    · exact ⟨_,dom b,rfl⟩
    · exact ⟨_,dom j,rfl⟩
  have ev (u) (hsu : u ∈ S.toFinset) :
      readP z (termsAt c (translate S t 1) 1 u) =
        Polynomial.eval₂RingHom C (X 0) P * mon (letters (translate S t 1) 1 u) := by
    have hsel := List.mem_toFinset.mp hsu
    rw [show S.toFinset = _ from R31Roots57.selected_indices hr] at hsu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hsu
    obtain ⟨r,hrw,_,hlen,hcode⟩ := ht i
    have cor : phases β b i / imageWord z (lifted g (findBasis d))
        (matrix (findBasis d).2.2 (obtainTicket d).1.length (findBasis d).1 i) = 1 := by
      change place z (g i : ℚ⟮z⟯) / place z (rebuilt g (findBasis d) i : ℚ⟮z⟯) = 1
      rw [← exactPhase i, div_self ((map_ne_zero (place z)).mpr (g i).ne_zero)]
    have lineEq : (line (translate S t 1) i.val).2 = r.2 :=
      (line_translate S t 1 _ hsel).trans (congrArg Prod.snd (line_get hrw))
    have heq := (he (e.symm i)).2.symm
    rw [e.apply_symm_apply] at heq
    rw [← heq]
    apply actual_row hr.2.2.1
    · rw [lineEq,hlen]
      exact (Finset.single_le_sum (f := fun i => (Q i).natDegree+1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (sampled hr.1).2.2.2.2.1
    · rw [lineEq,hlen]
      dsimp only at hcode
      unfold g at cor
      rw [cor] at hcode
      simpa only [one_pow,map_one,one_mul] using hcode
  obtain ⟨i,u,ne,hset,lo,higher,_,_⟩ := translateRows (n := d.1.1.length) S t
    ⟨b.val,j.val,fun h => hjb (Fin.ext h.symm),ss,(row b).1.trans (hpair a).1,
      by rw [(row j).1,(hpair a).2],(row b).2,(row j).2⟩
  have hi' : i ∈ S.toFinset := by rw [hset];simp
  have hu' : u ∈ S.toFinset := by rw [hset];simp
  have code : q.2.2.2.1.1 = encodeGrid c S (translate S t 1) 1 := by
    change encodeGrid c S (translate S t (chart d k).1.length) (chart d k).1.length = _
    rw [h1]
  refine ⟨hd,z,hr.2.2.1,?_⟩
  rw [code,read_grid,hset,Finset.sum_pair ne,ev i hi',ev u hu',lo,higher,mul_add]
  simp only [R31Atlas59.mon,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]

theorem descend [NumberField K] (hm : Presented d (Example.bases N) (fun _ => P))
    (k : ℕ) (hi : InputData σ α (ask (seedState d k))) (A : RingP K)
    (ha : MvPolynomial.map σ A = Polynomial.eval₂RingHom C (X 0) P) :
    let q := ask (seedState d k)
    dimQ q = 3 ∧ readP α (graphP q) = A * (1+X 1) + X 2 ∧
      readP α q.2.2.2.1.2 = X 1 * pderiv 1 (A * (1+X 1)) := by
  intro q
  obtain ⟨hd,z,hz,h⟩ := pairRead hm k hi
  rw [hi.isolated.2.2 z hz.2.1] at h
  have hf : readP α q.2.2.2.1.1 = A * (1+X 1) := by
    apply MvPolynomial.map_injective σ σ.injective
    rw [cast_read,h,map_mul,ha,map_add,map_one,map_X]
  refine ⟨hd,?_,?_⟩
  · rw [graphP,shiftP,read_append,hf,read_atom,show dimQ q = 3 from hd]
  obtain ⟨_,r,_,_,_,_,_,_,_,he,_,_,_,_,_,j,hj,hh⟩ := hi.basis
  have : j = 0 := by omega
  subst j
  change readP α q.2.2.2.1.2 = X 1 * pderiv 1 (readP α q.2.2.2.1.1) at hh
  rw [hh,hf]

theorem fixedRead [NumberField K] (k : ℕ) (hi : InputData σ α (ask (seedState fixed k))) :
    let q := ask (seedState fixed k)
    dimQ q = 3 ∧ readP α (graphP q) = 1+X 1+X 2 ∧ readP α q.2.2.2.1.2 = X 1 := by
  have h := descend Example.presentation k hi 1 (by rw [map_one,map_one])
  simpa only [fixed,one_mul,map_add,pderiv_X_self,show pderiv (1:ℕ) (1:RingP K) = 0 by simp,
    zero_add,mul_one] using h

theorem zeroRead [NumberField K] (k : ℕ) (hi : InputData σ α (ask (seedState zeroD k))) :
    let q := ask (seedState zeroD k)
    dimQ q = 3 ∧ readP α (graphP q) = C (Moving.P : K) * X 0 * (1+X 1) + X 2 ∧
      readP α q.2.2.2.1.2 = C (Moving.P : K) * X 0 * X 1 := by
  have he : MvPolynomial.map σ (C (Moving.P : K) * X 0) =
      Polynomial.eval₂RingHom C (X 0) (Moving.polys Moving.P 0 0) := by
    rw [Moving.polys,Nat.mul_zero,Nat.cast_zero,map_zero,sub_zero,map_mul,map_mul,map_X,map_C,map_natCast]
    change _ = Polynomial.eval₂ C (X 0) (Polynomial.C (Moving.P : ℂ)) *
      Polynomial.eval₂ C (X 0) Polynomial.X
    rw [Polynomial.eval₂_C,Polynomial.eval₂_X]
  obtain ⟨hd,hg,hr⟩ := descend (P := Moving.polys Moving.P 0 0) (Moving.presentation 0) k hi _ he
  refine ⟨hd,hg,?_⟩
  rw [zeroD,hr]
  simp only [pderiv_mul,pderiv_C,pderiv_X_of_ne (show (0:ℕ) ≠ 1 by decide),map_add,
    pderiv_X_self,show pderiv (1:ℕ) (1:RingP K) = 0 by simp]
  ring

def linear : Polynomial ℂ := Polynomial.C (Moving.P : ℂ) * Polynomial.X - 1

theorem offClass (L : ℕ) (hL : 0 < L) : IsClassForm (Moving.seq 1 1) L 0 (Example.bases L)
    (fun _ => Polynomial.C (L : ℂ) * Polynomial.X - 1) := by
  obtain ⟨h1,h2,_⟩ := Moving.form L 0 hL
  refine ⟨h1,h2,?_,?_⟩
  · intro i he
    have hx := congrArg (fun p : Polynomial ℂ => p.coeff 0) he
    simp at hx
  intro m
  rw [Nat.add_zero,Moving.seq,Int.cast_mul,Example.trace,expPolySum,Fin.sum_univ_two,pow_mul,pow_mul]
  simp [Example.bases,mul_add]

theorem offForm : Presented offGrid (Example.bases Moving.P) (fun _ => linear) := by
  obtain ⟨H,h⟩ := Moving.recurrent 1 1
  exact ⟨4,H,Moving.coeffs,Moving.seq 1 1,0,h,Moving.pos,rfl,offClass Moving.P Moving.pos,by decide⟩

theorem offRead [NumberField K] (k : ℕ) (hi : InputData σ α (ask (seedState offGrid k))) :
    let q := ask (seedState offGrid k)
    dimQ q = 3 ∧ readP α (graphP q) = (C (Moving.P : K) * X 0 - 1) * (1+X 1) + X 2 := by
  have he : MvPolynomial.map σ (C (Moving.P : K) * X 0 - 1) =
      Polynomial.eval₂RingHom C (X 0) linear := by
    rw [linear,map_sub,map_sub,map_one,map_one,map_mul,map_mul,map_X,map_C,map_natCast]
    change _ = Polynomial.eval₂ C (X 0) (Polynomial.C (Moving.P : ℂ)) *
      Polynomial.eval₂ C (X 0) Polynomial.X - 1
    rw [Polynomial.eval₂_C,Polynomial.eval₂_X]
  have h := descend offForm k hi _ he
  exact ⟨h.1,h.2.1⟩

/- Work on the collected support, including the weight-zero face. -/
def bX : Power := Finsupp.single 0 1
def bY : Power := Finsupp.single 1 1
def bT : Power := Finsupp.single 2 1
def bXY : Power := bX + bY

theorem tripleIndependent (g : RingP K) (a b : Power)
    (h : ∀ e ∈ g.support, e = a ∨ e = b ∨ e = bT)
    (a1 : a 1 = 0) (a2 : a 2 = 0) (b1 : b 1 = 1) (b2 : b 2 = 0) :
    Independent g := by
  intro E _ _ S sub f dep
  have classify (e) (he : e ∈ S) := h e (sub he)
  have isolate (j : ℕ) (e : Power) (he : e ∈ S) (ee : e j = 1)
      (ho : ∀ i ∈ S, i ≠ e → i j = 0) : f e = 0 := by
    have hj := dep.2 j
    rw [Finset.sum_eq_single_of_mem e he (fun i hi ne => by rw [ho i hi ne];simp),
      ee,Nat.cast_one,mul_one] at hj
    exact hj
  have ht (he : bT ∈ S) : f bT = 0 := by
    apply isolate 2 bT he (by simp [bT])
    intro i hi ne
    rcases classify i hi with rfl|rfl|rfl
    · exact a2
    · exact b2
    · contradiction
  have hb (he : b ∈ S) : f b = 0 := by
    apply isolate 1 b he b1
    intro i hi ne
    rcases classify i hi with rfl|rfl|rfl
    · exact a1
    · contradiction
    · simp [bT]
  intro e he
  rcases classify e he with rfl|rfl|rfl
  · have hz := dep.1
    rw [Finset.sum_eq_single_of_mem _ he] at hz
    · exact hz
    intro i hi ne
    rcases classify i hi with eq|eq|eq
    · exact (ne eq).elim
    · exact eq.symm ▸ hb (eq ▸ hi)
    · exact eq.symm ▸ ht (eq ▸ hi)
  · exact hb he
  · exact ht he

theorem cadd (a b : RingP K) (e : Power) : (a + b).coeff e = a.coeff e + b.coeff e := by simp

theorem fixedIndependent (K : Type) [Field K] : Independent (1+X 1+X 2 : RingP K) := by
  apply tripleIndependent _ 0 bY _ rfl rfl (by simp [bY]) (by simp [bY])
  intro e h
  by_contra! hn
  apply mem_support_iff.mp h
  rw [show (1:RingP K) = monomial 0 1 by rw [← C_apply,map_one]]
  simp only [cadd,X,MvPolynomial.coeff_monomial]
  unfold bY bT at hn
  simp [Ne.symm hn.1,Ne.symm hn.2.1,Ne.symm hn.2.2]

theorem zeroIndependent (p : K) : Independent (C p * X 0 * (1 + X 1) + X 2 : RingP K) := by
  apply tripleIndependent _ bX bXY _ (by simp [bX]) (by simp [bX])
    (by simp [bXY,bX,bY]) (by simp [bXY,bX,bY])
  intro e h
  by_contra! hn
  apply mem_support_iff.mp h
  rw [mul_add,mul_one,mul_assoc]
  simp only [cadd,MvPolynomial.coeff_C_mul,X,monomial_mul_monomial,MvPolynomial.coeff_monomial]
  unfold bXY at hn
  unfold bX bY bT at hn
  simp [Ne.symm hn.1,Ne.symm hn.2.1,Ne.symm hn.2.2]

theorem offCoeff (p : K) (e : Power) :
    ((C p * X 0 - 1) * (1+X 1) + X 2 : RingP K).coeff e =
      (if bX = e then p else 0) - (if 0 = e then 1 else 0) +
      ((if bXY = e then p else 0) - (if bY = e then 1 else 0)) +
      (if bT = e then 1 else 0) := by
  rw [mul_add,mul_one,sub_mul,one_mul,mul_assoc]
  rw [show (1:RingP K) = monomial 0 1 by rw [← C_apply,map_one]]
  simp only [cadd,MvPolynomial.coeff_sub,MvPolynomial.coeff_C_mul,X,monomial_mul_monomial,MvPolynomial.coeff_monomial,
    bT,bXY,bX,bY,mul_one,mul_ite,mul_zero]
  rfl

/-- The primitive off-grid example realizes a singular exposed square over K itself. -/
theorem squareFace (p : K) (hp : p ≠ 0) :
    Singular ((C p * X 0 - 1) * (1+X 1) + X 2 : RingP K) := by
  let g : RingP K := (C p * X 0 - 1) * (1+X 1) + X 2
  let S : Finset Power := {0,bX,bY,bXY}
  let w : ℕ → ℤ := fun i => if i = 2 then 1 else 0
  have e01 : (0 : Power) ≠ bX := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : Power => t 0) h : False)
  have e02 : (0 : Power) ≠ bY := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : Power => t 1) h : False)
  have e03 : (0 : Power) ≠ bXY := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : Power => t 0) h : False)
  have e04 : (0 : Power) ≠ bT := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : Power => t 2) h : False)
  have e12 : bX ≠ bY := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : Power => t 0) h : False)
  have e13 : bX ≠ bXY := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : Power => t 1) h : False)
  have e14 : bX ≠ bT := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : Power => t 0) h : False)
  have e23 : bY ≠ bXY := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : Power => t 0) h : False)
  have e24 : bY ≠ bT := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : Power => t 1) h : False)
  have e34 : bXY ≠ bT := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : Power => t 0) h : False)
  have c0 : g.coeff 0 = -1 := by unfold g; rw [offCoeff]; simp [e01.symm,e02.symm,e03.symm,e04.symm]
  have c1 : g.coeff bX = p := by unfold g; rw [offCoeff]; simp [e01,e12.symm,e13.symm,e14.symm]
  have c2 : g.coeff bY = -1 := by unfold g; rw [offCoeff]; simp [e02,e12,e23.symm,e24.symm]
  have c3 : g.coeff bXY = p := by unfold g; rw [offCoeff]; simp [e03,e13,e23,e34.symm]
  have sw (e) (he : e ∈ S) : wt w e = 0 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · simp [wt]
    · simp [wt,bX,w]
    · simp [wt,bY,w]
    · unfold wt bXY
      rw [Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]
      simp [bX,bY,w]
  have support : ∀ e ∈ g.support, e ∈ S ∨ e = bT := by
    intro e he
    by_contra! h
    simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at h
    apply mem_support_iff.mp he
    rw [show g = _ from rfl,offCoeff]
    simp [Ne.symm h.1.1,Ne.symm h.1.2.1,Ne.symm h.1.2.2.1,Ne.symm h.1.2.2.2,Ne.symm h.2]
  let x : ℕ → K := fun i => if i = 0 then p⁻¹ else if i = 1 then -1 else 1
  change Singular g
  refine ⟨w,0,S,⟨0,by simp [S]⟩,?_,?_,sw,K,inferInstance,RingHom.id K,x,?_,?_⟩
  · intro e he
    apply mem_support_iff.mpr
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [c0]; simp
    · rw [c1]; exact hp
    · rw [c2]; simp
    · rw [c3]; exact hp
  · intro e he
    rcases support e he with h|rfl
    · exact ⟨(sw _ h).ge,fun _ => h⟩
    · simp [wt,bT,w]
  · intro i
    simp only [x]
    split_ifs <;> simp [hp]
  let f := fun e : Power => (RingHom.id K) (g.coeff e) * e.prod (fun i n => x i ^ n)
  have f0 : f 0 = -1 := by simp [f,c0]
  have f1 : f bX = 1 := by
    unfold f
    rw [c1]
    simp [bX,x,hp]
  have f2 : f bY = 1 := by
    unfold f
    rw [c2]
    simp [bY,x]
  have f3 : f bXY = -1 := by
    change (RingHom.id K) (g.coeff bXY) * bXY.prod (fun i n => x i ^ n) = _
    rw [c3,bXY,Finsupp.prod_add_index (by simp) (by intros; rw [pow_add])]
    simp [bX,bY,x,hp]
  have sum (u : Power → K) : ∑ e ∈ S, u e = u 0 + (u bX + (u bY + u bXY)) := by
    simp [S,e01,e02,e03,e12,e13,e23]
  change Dep S f
  constructor
  · rw [sum,f0,f1,f2,f3]; ring
  intro i
  rw [sum,f0,f1,f2,f3,bXY,Finsupp.add_apply,Finsupp.zero_apply,Nat.cast_zero,Nat.cast_add]
  ring

/- Discriminate raw states by a necessary equality after evaluation.
   No converse, even between different residues with identical readings. -/
theorem different [NumberField K] (hi : InputData σ α (ask a))
    (h : ∀ M : ℕ, 0 < M → MvPolynomial.eval (fun _ : ℕ => (0:K)) (readP α (graphP (ask a))) ≠
      -(Moving.P : K) * (M : K)) : Away a := by
  intro M hm he
  have e : ask a = movingQ M := congrArg ask he
  have hM : InputData σ α (movingQ M) := e ▸ hi
  apply h M hm
  rw [e,(moving_graph hM).2.1]
  simp only [map_add,map_sub,map_mul,map_one,eval_X,eval_C]
  ring

theorem large : 2 ≤ Moving.P :=
  show Nat.factorial 2 ≤ (torsionBound (Nat.factorial 4)).factorial from
    Nat.factorial_le (by decide)

theorem observeFixed : GoodSeed fixed List12 12 false := by
  refine ⟨Example.nonempty.2.1,?_⟩
  intro f k hk
  have h : Required f (seedState fixed k) := requiredPair Example.presentation f k hk
  refine ⟨h,?_,?_⟩
  · let r := observed h
    let := r.fld
    let := r.nf
    apply different r.input
    intro M _
    rw [(fixedRead k r.input).2.1]
    simp only [map_add,eval_X,map_one,add_zero,neg_mul]
    intro eq
    have hx : (↑(Moving.P * M + 1) : r.K) = ↑(0:ℕ) := by
      rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_zero,add_comm,eq,neg_add_cancel]
    exact Nat.succ_ne_zero _ (Nat.cast_injective (R := r.K) hx)
  intro req
  let r := observed req
  let := r.fld
  let := r.nf
  obtain ⟨hd,hg,hr⟩ := fixedRead k r.input
  have ind := fixedIndependent r.K
  rw [← hg] at ind
  refine ⟨hd,hg,hr,ind,simple ind,?_,menu r.input _ ?_⟩
  · rw [hd]; rfl
  simp [Legal,List12,hd]

theorem observeZero : GoodSeed zeroD List24 24 true := by
  refine ⟨(Moving.witness 0).1,?_⟩
  intro f k hk
  have h : Required f (seedState zeroD k) :=
    requiredPair (P := Moving.polys Moving.P 0 0) (Moving.presentation 0) f k hk
  refine ⟨h,?_,?_⟩
  · let r := observed h
    let := r.fld
    let := r.nf
    apply different r.input
    intro M hm
    rw [(zeroRead k r.input).2.1]
    simp only [map_add,map_mul,eval_X,mul_zero,zero_mul,add_zero]
    exact Ne.symm (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr Moving.pos.ne'))
      (Nat.cast_ne_zero.mpr hm.ne'))
  intro req
  let r := observed req
  let := r.fld
  let := r.nf
  obtain ⟨hd,hg,hr⟩ := zeroRead k r.input
  have ind := zeroIndependent (Moving.P : r.K)
  rw [← hg] at ind
  refine ⟨hd,hg,hr,ind,simple ind,?_,menu r.input _ ?_⟩
  · rw [hd]; rfl
  simp [Legal,List24,hd]

theorem observeOffGrid : Miss := by
  refine ⟨pair_live offForm (Example.shape _) rfl,?_⟩
  intro f k hk
  have h := requiredPair offForm f k hk
  refine ⟨h,?_,?_⟩
  · let r := observed h
    let := r.fld
    let := r.nf
    apply different r.input
    intro M hm
    rw [(offRead k r.input).2]
    simp only [map_add,map_mul,map_sub,map_one,eval_X,mul_zero,zero_sub,add_zero,
      mul_one,neg_mul,ne_eq,neg_inj]
    intro e
    have eq : (1:ℕ) = Moving.P * M := Nat.cast_injective (R := r.K) (by rw [Nat.cast_one,Nat.cast_mul,e])
    have le := Nat.mul_le_mul large hm
    rw [← eq] at le
    exact (by decide : ¬ 2 * 1 ≤ 1) le
  intro req
  let r := observed req
  let := r.fld
  let := r.nf
  obtain ⟨hd,hg⟩ := offRead k r.input
  refine ⟨hd,hg,?_⟩
  change Singular (readP r.α (graphP (ask (seedState offGrid k))))
  rw [hg]
  exact squareFace _ (Nat.cast_ne_zero.mpr Moving.pos.ne')

/- Termination on the actual conflicting edges. A maximal *difference*
   works, with no ordering of the two endpoint magnitudes. -/
section Fan
variable {Ray Model : Type}
abbrev Edge (R : Type) := R × R
def gap (valOf : Ray → ℤ) (e : Edge Ray) := (valOf e.1 - valOf e.2).toNat

/-- F and G contain only the oriented conflicting edges for this difference.
    The new ray is incident only to the endpoints and common cone neighbors. -/
def Star (valOf : Ray → ℤ) (F G : Finset (Edge Ray)) (e : Edge Ray) : Prop :=
  0 < valOf e.1 ∧ valOf e.2 < 0 ∧ ∀ a ∈ G,
    (a ∈ F ∧ a ≠ e) ∨
    (valOf a.1 = valOf e.1 + valOf e.2 ∧ 0 < valOf a.1 ∧ (e.1,a.2) ∈ F) ∨
    (valOf a.2 = valOf e.1 + valOf e.2 ∧ valOf a.2 < 0 ∧ (a.1,e.2) ∈ F)

def peak (valOf : Ray → ℤ) (F : Finset (Edge Ray)) (n : ℕ) :=
  F.filter (fun a => gap valOf a = n)

theorem dropPeak (valOf : Ray → ℤ) (F G : Finset (Edge Ray)) (e : Edge Ray) (n : ℕ)
    (posG : ∀ a ∈ G, 0 < valOf a.1 ∧ valOf a.2 < 0)
    (bd : ∀ a ∈ F, gap valOf a ≤ n) (he : e ∈ peak valOf F n) (h : Star valOf F G e) :
    (∀ a ∈ G, gap valOf a ≤ n) ∧ (peak valOf G n).card < (peak valOf F n).card := by
  obtain ⟨hp,hm,h⟩ := h
  have alt (a) (ha : a ∈ G) : (a ∈ F ∧ a ≠ e) ∨ gap valOf a < n := by
    obtain ⟨pl,pr⟩ := posG a ha
    rcases h a ha with old|⟨val,pos,edge⟩|⟨val,neg,edge⟩
    · exact Or.inl old
    · right
      have b : (valOf e.1 - valOf a.2).toNat ≤ n := bd _ edge
      unfold gap
      omega
    · right
      have b : (valOf a.1 - valOf e.2).toNat ≤ n := bd _ edge
      unfold gap
      omega
  constructor
  · intro a ha
    exact (alt a ha).elim (fun t => bd a t.1) le_of_lt
  apply Finset.card_lt_card
  constructor
  · intro a ha
    obtain ⟨ha,eq⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨((alt a ha).resolve_right (by omega)).1,eq⟩
  intro sub
  obtain ⟨a,eq⟩ := Finset.mem_filter.mp (sub he)
  exact ((alt e a).resolve_right (by omega)).2 rfl

/-- Model can carry the polytope and all previously fixed weak signs.
    Each step must be a genuine edge subdivision in the chosen relation. -/
theorem terminate (valOf : Ray → ℤ) (edges : Model → Finset (Edge Ray)) (step : Model → Model → Prop)
    (positive : ∀ x, ∀ a ∈ edges x, 0 < valOf a.1 ∧ valOf a.2 < 0)
    (move : ∀ x, ∀ a ∈ edges x, ∃ y, step x y ∧ Star valOf (edges x) (edges y) a)
    (x : Model) : ∃ y, Relation.ReflTransGen step x y ∧ edges y = ∅ := by
  suffices aux : ∀ n : ℕ, ∀ s, (∀ a ∈ edges s, gap valOf a ≤ n) →
      ∃ y, Relation.ReflTransGen step s y ∧ edges y = ∅ by
    exact aux ((edges x).sup (gap valOf)) x (fun _ ha => Finset.le_sup ha)
  intro n
  induction n with
  | zero =>
    intro s bd
    refine ⟨s,.refl,Finset.eq_empty_of_forall_notMem ?_⟩
    intro a h
    obtain ⟨hp,hm⟩ := positive s _ h
    have b := bd a h
    unfold gap at b
    omega
  | succ n ih =>
    intro s bd
    generalize he : (peak valOf (edges s) (n+1)).card = m
    induction m using Nat.strong_induction_on generalizing s with
    | h m sub =>
      by_cases empty : (peak valOf (edges s) (n+1)) = ∅
      · apply ih
        intro a ha
        have ne : gap valOf a ≠ n+1 := by
          intro h
          exact (Finset.notMem_empty a) (empty ▸ (show a ∈ peak valOf (edges s) (n+1)
            from Finset.mem_filter.mpr ⟨ha,h⟩))
        exact Nat.le_of_lt_succ ((bd a ha).lt_of_ne ne)
      obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨t,ht,hstar⟩ := move s a (Finset.mem_filter.mp ha).1
      obtain ⟨bd',lt⟩ := dropPeak valOf _ _ _ _ (positive t) bd ha hstar
      obtain ⟨y,path,done⟩ := sub _ (lt.trans_eq he) t bd' rfl
      exact ⟨y,.head ht path,done⟩
end Fan

/- The singular-face fallback allows nonmonomial projective coordinates.
   It asks for ordinary local equations on a normalized affine open.
   Empty opens require no equations. -/
def ProjectiveData (α : K) (q : R31Query57.Request) : Prop :=
  ∃ H : List (Small K (dimQ q+1)), H ≠ [] ∧ spanOne α q H ∧
    ∀ h e : Polys, h.map (readP α) = H.map inc →
      let s : Spec := ((h,e),[],0)
      Closure α q s → ∀ v ∈ pivots q s, (1 : RingP K) ∉ ideal α (baseI q s v) →
      LocalData (ideal α (baseI q s v)) (widthQ q s) (dimQ q) (readP α (boundary q v))

theorem projective [NumberField K] (hi : InputData σ α q) (x : ProjectiveData α q) :
    LocalProblem α q := by
  obtain ⟨H,ne,span,cover⟩ := x
  obtain ⟨h,fit,enc,e,cl⟩ := one_encoding hi H
  apply (R31Lift65.local_iff hi).mp
  refine ⟨H,ne,span,h,fit,enc,e,cl,?_⟩
  intro v hv J hj sub
  have proper : (1 : RingP K) ∉ ideal α (baseI q ((h,e),[],0) v) :=
    fun hm => (Ideal.ne_top_iff_one J).mp hj.ne_top (sub hm)
  apply codeSite (s := ((h,e),[],0)) (v := v) hi _ J hj sub
  exact cover h e enc cl v hv proper

def Fallback : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req →
    @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask a)

theorem criterion : NewtonStep → Criterion := by
  intro h f a away stuck req good
  let r := observed req
  let := r.fld
  let := r.nf
  exact siteStep r.input (h f a away stuck req good)

/-- Case removal happens after opening the very same child. -/
theorem residual (h : Criterion) :
    (Roots ↔ ResidualRoots) ∧ (Children ↔ ResidualChildren) ∧
    (OtherRequests ↔ OtherMoving ∧ ResidualRoots ∧ ResidualChildren) := by
  have ro : Roots ↔ ResidualRoots := by
    constructor
    · exact fun r f hf hp d k hl hk a st req _ => r f hf hp d k hl hk a st req
    intro r f hf hp d k hl hk a st req
    by_cases bad : Bad req
    · exact r f hf hp d k hl hk a st req bad
    exact h f _ a st req bad
  have ch : Children ↔ ResidualChildren := by
    constructor
    · exact fun c f hf hp t path j job i mem b op a st req _ =>
        c f hf hp t path j job i mem b op a st req
    intro c f hf hp t path j job i mem b op a st req
    by_cases bad : Bad req
    · exact c f hf hp t path j job i mem b op a st req bad
    exact h f _ a st req bad
  exact ⟨ro,ch,characterize.trans (and_congr_right' (and_congr ro ch))⟩

theorem stuckFace (h : Criterion) (hr : Partrec f) (hp : Positive f) (away : Away a)
    (st : ¬ ∃ j, j ∈ execute f (serve service) discriminant a) (req : Required f a) :
    Bad req := by
  by_contra good
  exact st ((execution_iff hr hp req).mpr (h f a away st req good))

theorem applyFaces : FinalUse := by
  intro geom n m roots children hs
  obtain ⟨ro,ch,_⟩ := residual (criterion geom)
  exact apply_reduced n m (ro.mpr roots) (ch.mpr children) hs

theorem applyStrong : StrongUse := by
  intro geom n m roots children hs
  exact apply_original n ((residual (criterion geom)).2.2.mpr ⟨m,roots,children⟩) hs

theorem target : Target :=
  ⟨fun h => simple h,fun hi => menu hi,observeFixed,observeZero,observeOffGrid,
    siteStep,criterion,residual,applyFaces,applyStrong⟩

theorem consume : Consume := fun proof => proof.2.2.2.2.2.2.2.2

theorem full (good : NewtonStep) (other : Fallback) : FullGoal := by
  have crit := criterion good
  have cases (f : Solver) (a : State) (away : Away a)
      (st : ¬ ∃ j, j ∈ execute f (serve service) discriminant a)
      (req : Required f a) (bad : Bad req) : Here req := by
    let r := observed req
    let := r.fld
    let := r.nf
    exact projective r.input (other f a away st req bad)
  refine ⟨crit,(residual crit).1.mpr ?_,(residual crit).2.1.mpr ?_⟩
  · intro f _ _ d k _ _ aw st req bad
    exact cases f (seedState d k) aw st req bad
  · intro f _ _ t _ j _ i _ a _ aw st req bad
    exact cases f a aw st req bad

theorem integrated (good : NewtonStep) (other : Fallback) (n : NineInput)
    (m : OtherMoving) (hs : solveSpec) :
    Result ∧ ∃ f : Solver, Partrec f ∧
      (∀ u (P : OAI.NumberTheory.EffectiveVojta.Solvers.Problem) (a : P.K), P.Encoded a u →
        ∃ e C, (e,C) ∈ f u ∧ 0 < C ∧ P.Solved a e C) ∧
      R31Assembly64.Assembly f ∧ AllAt f ∧ R31Assembly64.Remaining f ∧
      (let r := observed (live_request f 1)
       letI := r.fld
       LocalProblem r.α (movingQ 1) ∧ Relative r.α (movingQ 1)) ∧
      (∀ a, Required f a → ∃ r ∈ service (ask a), Equations (ask a) r) := by
  obtain ⟨_,ro,ch⟩ := full good other
  exact apply_original n (characterize.mpr ⟨m,ro,ch⟩) hs

end R31Faces66
end
