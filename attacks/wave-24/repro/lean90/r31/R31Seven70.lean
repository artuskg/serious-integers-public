import R31SevenData70

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Seven70
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Plane68 R31Rows69
open R31Repair67 (Sq)
open R31Image68 (rel Laurent sectionAt Restricts ReducedChart trim)
open R31Model69 (Strict scalar column poly)
variable {K F T A : Type} [Field K] [Field F] [CommRing T] [CommRing A]
  {q : Request} {α : K} {n m : ℕ}

variable {σ : K →+* ℂ} {H W G : Rows K q}

theorem canonical (c : K →+* T) (z : ℕ → T) (w : T) (I : Ideal (Small K m)) :
    Restricts c z w I ↔ I = RingHom.ker (normalized m c z w) := by
  let j := algebraMap T (Localization.Away w)
  let u : Localization.Away w := IsLocalization.Away.invSelf w
  have inv : j w * u = 1 := IsLocalization.Away.mul_invSelf w
  let e := normalized m c z w
  have ec (a) : e (C a) = j (c a) := by simp [e,normalized,j]
  have ex (i : Fin m) : e (X i) * j w = j (z i.val) := by
    rw [show e (X i) = j (z i.val) * u from eval₂Hom_X' _ _ _,mul_assoc,mul_comm u,inv,mul_one]
  constructor
  · rintro ⟨ι,inj,co,xx⟩
    have eq : ι.comp (Ideal.Quotient.mk I) = e := by
      apply MvPolynomial.ringHom_ext
      · intro a
        exact (co a).trans (ec a).symm
      intro i
      apply (show IsUnit (j w) from IsLocalization.Away.algebraMap_isUnit w).mul_right_cancel
      exact (xx i).trans (ex i).symm
    change I = RingHom.ker e
    rw [← eq]
    ext p
    rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ι inj,Ideal.Quotient.eq_zero_iff_mem]
  intro eq
  subst I
  exact ⟨RingHom.kerLift e,RingHom.kerLift_injective e,ec,ex⟩

theorem forgetExact (h : ExactCharts α q W) : OrderedCharts α q W := by
  intro v ha hj nz
  obtain ⟨r,s⟩ := h v ha hj nz
  exact ⟨_,r,s⟩

/-- Contract the literal equation by retracting the unused polynomial tail. -/
theorem torusPresentation (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3) :
    RingHom.ker (Ideal.Quotient.mk (rel α q)) = Ideal.span {R31Graph57.rel K (dimQ q)} := by
  have eq : inc (R31Graph57.rel K (dimQ q)) = readP α (torusEq q) := by
    rw [torus_read hc,hd]
    norm_num [inc,R31Graph57.rel,Fin.prod_univ_succ,productX,
      show List.range 3 = [0,1,2] from rfl]
    ring
  have sp : ideal α [torusEq q] = Ideal.span {readP α (torusEq q)} := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨p,hp,rfl⟩
      rw [List.mem_singleton.mp hp]
      exact Ideal.subset_span rfl
    exact (Ideal.span_singleton_le_iff_mem _).mpr (gen α List.mem_cons_self)
  ext p
  rw [RingHom.mem_ker,Ideal.Quotient.eq_zero_iff_mem]
  change inc p ∈ ideal α [torusEq q] ↔ _
  rw [sp,← eq,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  constructor
  · intro h
    simpa only [R31Image68.retract] using map_dvd (trim K (dimQ q+1)) h
  exact fun h => map_dvd (rename Fin.val) h

theorem commonExponent {S : Type} [CommRing S] [Algebra S T] (p : S)
    [IsLocalization.Away p T] (L : List T) :
    ∃ d : ℕ, ∃ V : List S, V.map (algebraMap S T) = L.map (fun x => algebraMap S T p ^ d * x) := by
  let f := algebraMap S T
  induction L with
  | nil => exact ⟨0,[],rfl⟩
  | cons x L ih =>
    obtain ⟨a,y,hy⟩ := IsLocalization.Away.surj p x
    obtain ⟨b,V,hV⟩ := ih
    refine ⟨a+b,p^b*y :: V.map (fun z => p^a*z),?_⟩
    rw [List.map_cons,List.map_cons,map_mul,map_pow,← hy,pow_add]
    congr 1
    · ring
    have scale : (V.map (fun z => p^a*z)).map f = (V.map f).map (fun t => f p ^ a * t) := by
      simp [List.map_map,Function.comp_def]
    change _ = _
    rw [show _ = _ from scale]
    unfold f
    rw [hV,List.map_map]
    simp [Function.comp_def,mul_assoc]

theorem clearing [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (β : Laurent α q) (L : List (Laurent α q)) (hb : IsUnit β) :
    ∃ G : Rows K q, G.length = L.length + 1 ∧ PowerRow q G ∧ Cleared α q β L G := by
  let S := Small K (dimQ q)
  let p := R31Dim62.den K (dimQ q)
  let f := poly α q
  let : Algebra S (Laurent α q) := f.toAlgebra
  have loc := R31Dim62.laurent _ Ideal.Quotient.mk_surjective (torusPresentation hi.isolated hd)
  have : IsLocalization.Away p (Laurent α q) := loc.2.2.1
  obtain ⟨b,rfl⟩ := hb
  let u : Laurent α q := ↑b⁻¹
  obtain ⟨d,V,hV⟩ := commonExponent p (L.map (fun x => u*x))
  let G : Rows K q := (p^d :: V).map (fun x => rename Fin.castSucc x)
  have eq : inc (rename Fin.castSucc (p^d) : Small K (dimQ q+1)) = productX K (dimQ q)^d := by
    simp only [inc,map_pow]
    congr 1
    unfold p
    rw [hd]
    norm_num [R31Dim62.den,Fin.prod_univ_succ,productX,show List.range 3 = [0,1,2] from rfl]
  have lv : V.length = L.length := by simpa using congrArg List.length hV
  have unit : IsUnit (f p ^ d * u) :=
    ((show IsUnit (f p) from IsLocalization.Away.algebraMap_isUnit p).pow d).mul (Units.isUnit _)
  refine ⟨G,by simp [G,lv],⟨_,List.mem_cons_self,d,eq⟩,d,p^d,V,_,unit,rfl,eq,?_⟩
  rw [show G.map (Ideal.Quotient.mk (rel α q)) = (p^d :: V).map f from by
    simp only [G,List.map_map];rfl,List.map_cons,List.map_cons,map_pow]
  change V.map f = (L.map (fun x => u*x)).map (fun x => f p ^ d * x) at hV
  rw [hV,List.map_map]
  simp [Function.comp_def,u,mul_assoc]

/-- Uniform evaluation of the selected projection row, including padding. -/
theorem projectionBoundary [NumberField K] [Algebra K A] (hi : InputData σ α q)
    {r : ℕ} {v : Pivot} (ha : v.1 < r) (R D : ℕ → A) (one : R v.1 = 1) :
    R31Model69.segre K r (dimQ q+1) R D
        (trim K (r*(dimQ q+1)) (readP α (boundary q v))) =
    aeval D (readP α (boundary q (0,0))) := by
  let l := dimQ q+1
  let e := (R31Model69.segre K r l R D).toRingHom.comp (trim K (r*l))
  let g := (aeval D : RingP K →ₐ[K] A).toRingHom
  have ec (a) : e (C a) = g (C a) := by simp [e,g,trim]
  have ex (j : ℕ) (hj : j < l) :
      e (X (slot q (v.1,j))) = g (X (slot q (0,j))) := by
    have lt : v.1*l+j < r*l := (Nat.add_lt_add_left hj _).trans_le
      (by rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ ha)
    have lp : 0 < l := Nat.succ_pos _
    change e (X (v.1*l+j)) = g (X (0*l+j))
    simp only [e,g,trim,RingHom.comp_apply,eval₂Hom_X',dite_eq_left lt,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,R31Model69.segre,aeval_X,Nat.zero_mul,Nat.zero_add]
    rw [Nat.mul_comm v.1 l,Nat.mul_add_div lp,Nat.div_eq_of_lt hj,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hj,one,one_mul]
  change e _ = g _
  rw [boundary,boundary,read_mul hi.isolated,read_mul hi.isolated,map_mul,map_mul]
  congr 1
  · rw [divisorP,divisorP,read_prod hi.isolated,read_prod hi.isolated,map_list_prod,map_list_prod]
    simp only [y0,tailY,List.map_cons,List.map_map,Function.comp_def,read_atom]
    congr 2
    · exact ex 0 (Nat.succ_pos _)
    apply List.map_congr_left
    intro i hi'
    exact ex (i+1) (Nat.succ_lt_succ (List.mem_range.mp hi'))
  rw [graphHom,graphHom,R31Atlas59.readP,R31Atlas59.readP,map_list_sum,map_list_sum]
  simp only [List.map_map,Function.comp_def,word_eval,map_mul,map_list_prod]
  congr 1
  apply List.map_congr_left
  intro z hz
  rw [ec]
  congr 2
  apply List.map_congr_left
  intro j hj
  apply ex
  rcases List.mem_append.mp hj with h|h
  · rw [(List.mem_replicate.mp h).2];exact Nat.succ_pos _
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  exact Nat.succ_lt_succ ((hi.boundedGraph z hz).1 k hk)

theorem blocksMap {β : Laurent α q} {L : List (Laurent α q)} (cl : Cleared α q β L G)
    (H : Rows K q) : ∃ u : Laurent α q, IsUnit u ∧
    (tensorRows q H G).map (Ideal.Quotient.mk (rel α q)) =
      (blocks α q H (β :: L)).map (fun x => u*x) := by
  obtain ⟨_,_,_,u,hu,_,_,eq⟩ := cl
  refine ⟨u,hu,?_⟩
  induction H with
  | nil => rfl
  | cons h H ih =>
    simp only [tensorRows,blocks,List.flatMap_cons,List.map_append] at ih ⊢
    rw [ih]
    congr 1
    have e := congrArg (List.map (fun t => Ideal.Quotient.mk (rel α q) h * t)) eq
    simpa only [List.map_map,Function.comp_def,map_mul,mul_left_comm] using e

theorem scaled {B : List (Laurent α q)} {u : Laurent α q}
    (he : W.map (Ideal.Quotient.mk (rel α q)) = B.map (fun x => u*x)) (i : ℕ) :
    sectionAt (W.map (Ideal.Quotient.mk (rel α q))) i = u * sectionAt B i := by
  rw [he,sectionAt,sectionAt,List.getElem?_map]
  cases B[i/(dimQ q+1)]? <;> simp [mul_assoc]

theorem slotValue (B : List (Laurent α q)) (v : Pivot) (hj : v.2 < dimQ q+1) :
    sectionAt B (slot q v) = B[v.1]?.getD 0 * column α q v.2 := by
  rw [sectionAt,slot,Nat.mul_comm,Nat.mul_add_div (Nat.succ_pos _),
    Nat.div_eq_of_lt hj,Nat.add_zero v.1,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  rfl

theorem exactFromCharts [NumberField K] (hi : InputData σ α q)
    {B : List (Laurent α q)} {u : Laurent α q}
    (he : W.map (Ideal.Quotient.mk (rel α q)) = B.map (fun x => u*x))
    (ch : Charts α q B (generated K)) : ExactCharts α q W := by
  obtain ⟨E,fld,t,it,all⟩ := ch
  have len : W.length = B.length := by simpa using congrArg List.length he
  unfold ExactCharts
  intro L z m v hv hj w nz
  have nw : sectionAt B (slot q v) ≠ 0 := by
    intro h
    apply nz
    exact (scaled he _).trans (by rw [h,mul_zero])
  obtain ⟨A,a,dom,alg,R,D,ι,rp,dp,gen,inj,co,rr,dd,strict⟩ := all v (hv.trans_eq len) hj nw
  let e := R31Model69.segre K W.length (dimQ q+1) R D
  have onto : Function.Surjective e := by
    apply R31Model69.finiteSurjection hv hj
    exact ⟨rp,dp,by rwa [len]⟩
  let I := RingHom.ker e.toRingHom
  have res : Restricts (scalar α q) z w I := by
    apply R31Model69.restriction e ι t _ _ _ inj it nz
    · intro a
      rw [show e (C a) = _ from e.commutes a]
      exact co a
    intro i
    have lo := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      (show i.val < B.length * (dimQ q+1) from by rw [← len]; exact i.isLt)
    have lt := Nat.mod_lt i.val (Nat.succ_pos (dimQ q))
    change ι (e (X i)) * t (sectionAt (W.map (Ideal.Quotient.mk (rel α q))) (slot q v)) = t (sectionAt (W.map (Ideal.Quotient.mk (rel α q))) i.val)
    rw [scaled he,scaled he,slotValue B v hj]
    rw [show sectionAt B i.val = B[i.val / (dimQ q+1)]?.getD 0 *
        column α q (i.val % (dimQ q+1)) from rfl]
    simp only [e,R31Model69.segre,aeval_X,map_mul]
    rw [mul_left_comm _ (t u),mul_mul_mul_comm (ι (R _)) (ι (D _)),rr _ lo,dd _ lt]
  have geom := R31Model69.smoothTransfer e onto
    (trim K (W.length*(dimQ q+1)) (readP α (boundary q v)))
    (by unfold e; rw [projectionBoundary hi hv R D rp];exact strict)
  intro J
  have eq : I = J := (canonical _ _ _ _).mp res
  rw [← eq]
  exact ⟨res,geom⟩

theorem allRows [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3) (H : Rows K q)
    (β : Laurent α q) (L : List (Laurent α q)) (hb : IsUnit β)
    (ch : Charts α q (blocks α q H (β :: L)) (generated K)) :
    ∃ G : Rows K q, G.length = L.length + 1 ∧ Cleared α q β L G ∧ Output α q H G := by
  obtain ⟨G,len,pow,cl⟩ := clearing hi hd β L hb
  obtain ⟨_,_,e⟩ := blocksMap cl H
  have ex := exactFromCharts hi e ch
  exact ⟨G,len,cl,pow,ex,forgetExact ex⟩

section Selection
variable [Infinite K]

/-- A single ground-field hyperplane avoiding the generic points of finitely
many components. Finitely many bad coefficients are removed simultaneously. -/
theorem genericForm (S : Finset (Ideal (Small K n)))
    (ok : ∀ P ∈ S, P.IsPrime ∧ ∃ i, X i ∉ P) :
    ∃ u : Fin n → K, ∀ P ∈ S, form u ∉ P := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert P S hn ih =>
    obtain ⟨u,hu⟩ := ih (fun Q h => ok Q (Finset.mem_insert_of_mem h))
    by_cases good : form u ∈ P
    · obtain ⟨hp,i,hi⟩ := ok P (Finset.mem_insert_self _ _)
      let v := fun a : K => fun j : Fin n => u j + if j = i then a else 0
      have formula (a : K) : form (v a) = form u + C a * X i := by
        simp [v,form,lin,add_mul,Finset.sum_add_distrib,apply_ite C,ite_mul]
      let bad := fun Q : Ideal (Small K n) => {a : K | form (v a) ∈ Q}
      have finite (Q) (hQ : Q ∈ insert P S) : (bad Q).Finite := by
        apply Set.Subsingleton.finite
        intro a ha b hb
        change form (v a) ∈ Q at ha
        change form (v b) ∈ Q at hb
        rw [formula] at ha hb
        by_contra ne
        have mem : C (a-b) * X i ∈ Q := by
          rw [map_sub,sub_mul]
          simpa only [add_sub_add_left_eq_sub] using Q.sub_mem ha hb
        have xmem : X i ∈ Q := by
          have h := Q.mul_mem_left (C (a-b)⁻¹) mem
          rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr ne),map_one,one_mul] at h
        rcases Finset.mem_insert.mp hQ with rfl|h
        · exact hi xmem
        exact hu Q h (by simpa using Q.sub_mem ha (Q.mul_mem_left (C a) xmem))
      obtain ⟨a,ha⟩ := ((insert P S).finite_toSet.biUnion (t := bad) finite).exists_notMem
      exact ⟨v a,fun Q h hv => ha (Set.mem_biUnion h hv)⟩
    refine ⟨u,?_⟩
    intro Q h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact good
    exact hu _ h

/-- At the j-th cut every surviving prime has rank at least j.
No dimension hypothesis on rational points alone suffices here. -/
theorem six (J : Ideal (Small K n)) (dim : Five J) :
    ∃ U : List (Fin n → K), U.length = 6 ∧ Avoid J U := by
  classical
  obtain ⟨rank,bound,mono⟩ := dim
  suffices cuts : ∀ j : ℕ, ∃ (U : List (Fin n → K)) (I : Ideal (Small K n)),
      U.length = j ∧ J ≤ I ∧ (∀ P, P.IsPrime → I ≤ P → j ≤ rank P) ∧
      ∀ P : Ideal (Small K n), J ≤ P → (∀ u ∈ U, form u ∈ P) → I ≤ P by
    obtain ⟨U,I,len,_,high,lift⟩ := cuts 6
    refine ⟨U,len,?_⟩
    intro P hp le
    by_contra! h
    exact (by decide : ¬ 6 ≤ 5) ((high P hp (lift P le h)).trans (bound P hp le).2)
  intro j
  induction j with
  | zero => exact ⟨[],J,rfl,le_rfl,fun _ _ _ => Nat.zero_le _,fun _ h _ => h⟩
  | succ j ih =>
    obtain ⟨U,I,len,sub,high,lift⟩ := ih
    have fin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
    have ok (P) (h : P ∈ fin.toFinset) : P.IsPrime ∧ ∃ i, X i ∉ P := by
      have hp := (fin.mem_toFinset.mp h).1
      exact ⟨hp.1,(bound P hp.1 (sub.trans hp.2)).1⟩
    obtain ⟨u,hu⟩ := genericForm _ ok
    refine ⟨u :: U,I ⊔ Ideal.span {form u},by simp [len],sub.trans le_sup_left,?_,?_⟩
    · intro Q hq le
      obtain ⟨P,hp,pq⟩ := Ideal.exists_minimalPrimes_le (show I ≤ Q from le_sup_left.trans le)
      have lt : P < Q := lt_of_le_of_ne pq (by
        rintro rfl
        exact hu P (fin.mem_toFinset.mpr hp) ((show Ideal.span {form u} ≤ P from le_sup_right.trans le) (Ideal.subset_span rfl)))
      exact (high P hp.1.1 hp.1.2).trans_lt (mono P Q hp.1.1 hq (sub.trans hp.1.2) lt)
    intro P le vanish
    exact sup_le (lift P le (fun x hx => vanish x (List.mem_cons_of_mem u hx)))
      ((Ideal.span_singleton_le_iff_mem _).mpr (vanish u List.mem_cons_self))
end Selection

section Finite
open scoped TensorProduct
variable {S B M : Type} [CommRing S] [CommRing B] [AddCommGroup M] [Module S M]

/-- A nonzero finite quotient has a nonzero simple quotient. Record its
functional with a preimage of 1, avoiding any algebraic closure choice. -/
theorem simpleTest [Module.Finite S M] (V : Submodule S M) (h : V ≠ ⊤) :
    ∃ I : Ideal S, I.IsMaximal ∧ ∃ f : M →ₗ[S] S ⧸ I,
      (∀ x ∈ V, f x = 0) ∧ ∃ y, f y = 1 := by
  classical
  obtain ⟨W,w,sub⟩ := (IsCoatomic.eq_top_or_exists_le_coatom V).resolve_left h
  obtain ⟨y,hy⟩ := not_forall.mp (fun a => w.1 (Submodule.eq_top_iff'.mpr a))
  have top : W ⊔ Submodule.span S {y} = ⊤ := w.2 _ (lt_of_le_of_ne le_sup_left (by
    intro e
    exact hy (show y ∈ W from (show Submodule.span S {y} ≤ W from e.symm ▸ le_sup_right)
      (Submodule.subset_span rfl))))
  have lift (x : M) : ∃ a : S, x - a • y ∈ W := by
    obtain ⟨b,hb,z,hz,eq⟩ := Submodule.mem_sup.mp (show x ∈ W ⊔ Submodule.span S {y} by
      rw [top];trivial)
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨a,by rw [← eq,add_sub_cancel_right];exact hb⟩
  choose g hg using lift
  let J : Ideal S := {
    carrier := {a | a • y ∈ W}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb => show (a+b) • y ∈ W by rw [add_smul];exact W.add_mem ha hb
    smul_mem' := fun a b hb => show (a*b) • y ∈ W by rw [mul_smul];exact W.smul_mem a hb }
  have proper : J ≠ ⊤ := (Ideal.ne_top_iff_one J).mpr fun a => hy (by
    simpa using (show (1:S) • y ∈ W from a))
  obtain ⟨I,hm,le⟩ := J.exists_le_maximal proper
  let π := Ideal.Quotient.mk I
  have val (x : M) (a : S) (ha : x - a • y ∈ W) : π (g x) = π a := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    apply le
    change (g x - a) • y ∈ W
    rw [sub_smul]
    simpa using W.sub_mem ha (hg x)
  let f : M →ₗ[S] S ⧸ I := {
    toFun := fun x => π (g x)
    map_add' := fun x z => by
      rw [← map_add]
      apply val
      rw [add_smul,add_sub_add_comm]
      exact W.add_mem (hg x) (hg z)
    map_smul' := fun a x => by
      change π (g (a • x)) = π a * π (g x)
      rw [← map_mul]
      apply val
      rw [mul_smul,← smul_sub]
      exact W.smul_mem a (hg x) }
  refine ⟨I,hm,f,fun x hx => (val x 0 (by simpa using sub hx)).trans (map_zero π),
    y,(val y 1 (by simp)).trans (map_one π)⟩

/-- With finite A over S, equality of the two tensor inclusions forces
surjectivity. A missing generator would be detected in a single fibre. -/
theorem ontoOfDiagonal [IsDomain A] [Algebra S A] [Module.Finite S A]
    (same : ∀ x : A, x ⊗ₜ[S] (1:A) = (1:A) ⊗ₜ[S] x) :
    Function.Surjective (algebraMap S A) := by
  let V := LinearMap.range (Algebra.linearMap S A)
  by_contra h
  have ne : V ≠ ⊤ := fun e => h (LinearMap.range_eq_top.mp e)
  obtain ⟨I,hm,f,van,y,one⟩ := simpleTest V ne
  have z : f 1 = 0 := van 1 ⟨1,map_one (algebraMap S A)⟩
  have ker : RingHom.ker (algebraMap S A) ≤ I := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have a : f (x • y) = 0 := by rw [Algebra.smul_def,RingHom.mem_ker.mp hx,zero_mul,map_zero]
    rw [map_smul,one,Algebra.smul_def,mul_one] at a
    exact a
  obtain ⟨Q,hq,hunder⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := A) I ker
  let π := Ideal.Quotient.mk Q
  let l := Ideal.Quotient.lift I (π.comp (algebraMap S A)) (fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (show x ∈ Q.under S by rw [hunder];exact hx))
  have scal (s : S) : l (algebraMap S (S ⧸ I) s) = π (algebraMap S A s) := rfl
  let b : A →ₗ[S] A →ₗ[S] A ⧸ Q := LinearMap.mk₂ S (fun a b => l (f a) * π b)
    (fun x y z => by rw [map_add,map_add,add_mul])
    (fun s x y => by rw [map_smul,Algebra.smul_def,map_mul,scal,Algebra.smul_def,mul_assoc];rfl)
    (fun x y z => by rw [map_add,mul_add])
    (fun s x y => by rw [Algebra.smul_def,map_mul,Algebra.smul_def,mul_left_comm];rfl)
  have wrong := congrArg (TensorProduct.lift b) (same y)
  rw [TensorProduct.lift.tmul,TensorProduct.lift.tmul] at wrong
  change l (f y) * π 1 = l (f 1) * π y at wrong
  simp [one,z] at wrong

/-- A finite affine map which separates field points and full tangent vectors
over every residue extension is a closed immersion. The conormal argument
uses the actual diagonal ideal, including its nilpotents. -/
theorem finiteClosed [IsNoetherianRing S] [IsDomain A] (e : S →+* A) (fin : e.Finite)
    (sep : ∀ (k : Type) [Field k] (s t : A →+* k), (∀ b, s (e b) = t (e b)) → s = t)
    (tan : ∀ (k : Type) [Field k] (s : A →+* k) (d : A → k),
      (∀ a b, d (a+b) = d a + d b) → (∀ a b, d (a*b) = s a * d b + s b * d a) →
      (∀ b, d (e b) = 0) → ∀ a, d a = 0) : Function.Surjective e := by
  let := e.toAlgebra
  have : Module.Finite S A := fin
  let B := A ⊗[S] A
  have : IsNoetherianRing B := IsNoetherianRing.of_finite S B
  let l : A →ₐ[S] B := Algebra.TensorProduct.includeLeft
  let r : A →ₐ[S] B := Algebra.TensorProduct.includeRight
  have same (b : S) : l (e b) = r (e b) := (l.commutes b).trans (r.commutes b).symm
  let I := Ideal.span (Set.range (fun a => l a - r a))
  let d : A → I := fun a => ⟨l a - r a,Ideal.subset_span ⟨a,rfl⟩⟩
  have scal (b : S) : d (e b) = 0 := Subtype.ext (sub_eq_zero.mpr (same b))
  have add (a b : A) : d (a+b) = d a + d b := by
    apply Subtype.ext
    change l (a+b) - r (a+b) = (l a-r a)+(l b-r b)
    rw [map_add,map_add,add_sub_add_comm]
  have mul (a b : A) : d (a*b) = l a • d b + r b • d a := by
    apply Subtype.ext
    change l (a*b) - r (a*b) = l a * (l b-r b) + r b * (l a-r a)
    rw [map_mul,map_mul]
    ring
  apply ontoOfDiagonal (S := S)
  intro x
  change l x = r x
  by_contra ne
  have pos : (⊥ : Submodule B I) ≠ ⊤ := fun h => ne (sub_eq_zero.mp
    (congrArg Subtype.val (show d x = 0 from
      (Submodule.mem_bot B).mp (by rw [h];trivial))))
  obtain ⟨P,hp,f,_,y,one⟩ := simpleTest _ pos
  let := Ideal.Quotient.field P
  let π := Ideal.Quotient.mk P
  let s := π.comp l.toRingHom
  let t := π.comp r.toRingHom
  have st : s = t := sep _ s t (fun b => congrArg π (same b))
  have lf (b : B) (z : I) : f (b • z) = π b * f z := by rw [map_smul];rfl
  have vanish (a : A) : f (d a) = 0 := by
    apply tan _ s (fun z => f (d z)) _ _ _ a
    · intro b c;rw [add,map_add]
    · intro b c
      rw [mul,map_add,lf,lf]
      change s b * _ + t c * _ = _
      rw [st]
    intro b;rw [scal,map_zero]
  have all (z : B) (hz : z ∈ I) : f ⟨z,hz⟩ = 0 := by
    induction hz using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨a,rfl⟩ := hb
      exact vanish a
    | zero => exact map_zero f
    | add a b ha hb ia ib =>
      exact (map_add f ⟨a,ha⟩ ⟨b,hb⟩).trans (by rw [ia,ib,add_zero])
    | smul a b hb ih => exact (lf a ⟨b,hb⟩).trans (by rw [ih,mul_zero])
  exact one_ne_zero (one.symm.trans (all y y.property))
end Finite

section Compression
variable [Algebra K A] {J : Ideal (Small K n)} {U : List (Fin n → K)}

theorem detected (av : Avoid J U) {c : K →+* F} {v : Fin n → F} (h : Hits J c v) :
    ∃ u ∈ U, lin c v u ≠ 0 := by
  obtain ⟨P,hp,le,map⟩ := h
  obtain ⟨u,hu,out⟩ := av P hp le
  exact ⟨u,hu,fun zero => out (map u zero)⟩

theorem immersion [IsDomain A] (av : Avoid J U) (r l : ℕ) (R D : ℕ → A)
    (proj : finiteProjection J U A r l R D) : generated K A r l R D := by
  obtain ⟨fin,Y,rows,sec,tan⟩ := proj
  let e := pairMap K r l R D
  have er (i : ℕ) (h : i < r) : e (X (.inl ⟨i,h⟩)) = R i := by simp [e,pairMap]
  have ed (j : ℕ) (h : j < l) : e (X (.inr ⟨j,h⟩)) = D j := by simp [e,pairMap]
  apply finiteClosed e.toRingHom fin
  · intro k fld s t agree
    change ∀ p, s (e p) = t (e p) at agree
    have co (a : K) : s (algebraMap K A a) = t (algebraMap K A a) := by
      rw [← e.commutes];exact agree _
    have cols (j) (hj : j < l) : s (D j) = t (D j) := by rw [← ed j hj];exact agree _
    by_contra ne
    obtain ⟨u,hu,nz⟩ := detected av (sec k s t ne co cols)
    obtain ⟨i,hi,eq⟩ := rows u hu
    have id : s (lin (algebraMap K A) Y u) = t (lin (algebraMap K A) Y u) := by
      rw [← eq,← er i hi];exact agree _
    apply nz
    simpa only [lin,mul_sub,Finset.sum_sub_distrib,RingHom.comp_apply,map_sum,map_mul,co]
      using sub_eq_zero.mpr id
  intro k fld s δ add mul zero a
  change ∀ p, δ (e p) = 0 at zero
  have co (b : K) : δ (algebraMap K A b) = 0 := by rw [← e.commutes];exact zero _
  have cols (j) (hj : j < l) : δ (D j) = 0 := by rw [← ed j hj];exact zero _
  by_contra ne
  obtain ⟨u,hu,nz⟩ := detected av (tan k s δ ⟨a,ne⟩ add mul co cols)
  obtain ⟨i,hi,eq⟩ := rows u hu
  let g : A →+ k := { toFun := δ, map_add' := add, map_zero' := by simpa using co 0 }
  have id : g (lin (algebraMap K A) Y u) = 0 := by rw [← eq,← er i hi];exact zero _
  apply nz
  rw [lin,map_sum] at id
  simpa only [lin,g,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul,co,mul_zero,add_zero,
    RingHom.comp_apply] using id
end Compression

/-- The choice is made once in the original field. All nonzero affine
charts, including all non-rational fibres, use exactly this list. -/
theorem compress [Infinite K] (h : Incidence α q H) :
    ∃ (β : Laurent α q) (L : List (Laurent α q)), L.length = 6 ∧ IsUnit β ∧
      Charts α q (blocks α q H (β :: L)) (generated K) := by
  obtain ⟨n,J,β,Y,dim,unit,charts⟩ := h
  obtain ⟨U,len,av⟩ := six J dim
  obtain ⟨E,fld,t,inj,all⟩ := charts U len av
  refine ⟨β,U.map (lin (scalar α q) Y),by rw [List.length_map,len],unit,E,fld,t,inj,?_⟩
  intro v ha hj nw
  obtain ⟨A,a,dom,alg,R,D,ι,ra,dj,projection,more⟩ := all v ha hj nw
  exact ⟨A,a,dom,alg,R,D,ι,ra,dj,immersion av _ _ _ _ projection,more⟩

theorem seven [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3) (H : Rows K q)
    (h : Incidence α q H) : ∃ G : Rows K q, G.length = 7 ∧ Output α q H G := by
  obtain ⟨β,L,len,hb,ch⟩ := compress h
  obtain ⟨G,lg,_,out⟩ := allRows hi hd H β L hb ch
  exact ⟨G,by rw [lg,len],out⟩

theorem trivialPrefix (G : Rows K q) : tensorRows q [1] G = G := by
  simp [tensorRows]

theorem transfer : Guarded @Embedded → Need := by
  intro h f a aw st req bad hd ns nb o act nz
  let := o.fld
  let := o.nf
  obtain ⟨stress,other⟩ := h f a aw st req bad hd ns nb act nz
  constructor
  · intro c eq prep
    obtain ⟨β,L,hb,ch⟩ := stress c eq prep
    obtain ⟨G,_,_,pow,_,ord⟩ := allRows o.input hd _ β L hb ch
    exact ⟨G,pow,ord⟩
  intro miss
  obtain ⟨β,L,hb,ch⟩ := other miss
  obtain ⟨G,_,_,pow,_,ord⟩ := allRows o.input hd _ β L hb ch
  rw [trivialPrefix] at ord
  exact ⟨G,pow,ord⟩

theorem bounded : Guarded @Incidence → Bounded := by
  intro h f a aw st req bad hd ns nb o act nz
  let := o.fld
  let := o.nf
  obtain ⟨stress,other⟩ := h f a aw st req bad hd ns nb act nz
  constructor
  · intro c eq prep
    obtain ⟨G,len,out⟩ := seven o.input hd _ (stress c eq prep)
    refine ⟨G,len,out,?_⟩
    rw [R31Arrangement68.tensorLength,len,show (pointRows o.K (ask a) c).length = 4 from rfl,hd]
  intro miss
  obtain ⟨W,len,pow,ex,ord⟩ := seven o.input hd _ (other miss)
  rw [trivialPrefix] at ex ord
  exact ⟨W,len,pow,ex,ord,by rw [len,hd]⟩

theorem need (h : Bounded) : Need := by
  intro f a aw st req bad hd ns nb o act nz
  let := o.fld
  obtain ⟨stress,other⟩ := h f a aw st req bad hd ns nb act nz
  constructor
  · intro c eq prep
    obtain ⟨G,_,⟨pow,_,ord⟩,_⟩ := stress c eq prep
    exact ⟨G,pow,ord⟩
  intro miss
  obtain ⟨W,_,pow,_,ord,_⟩ := other miss
  exact ⟨W,pow,ord⟩

theorem compression (g : Guarded @Incidence) : Bounded ∧ Need :=
  let b := bounded g
  ⟨b,need b⟩

theorem assembled (g : Guarded @Incidence) : Bounded ∧ Need ∧ SurfaceInput ∧ Outside :=
  let both := compression g
  ⟨both.1,both.2,R31Rows69.assemble both.2⟩

section Dimension
open scoped ENat

/-- It suffices to dominate each irreducible affine slice at its generic point.
L is the field of the boundary pair or of one boundary point. F includes a
point on the line or in the full projective tangent space, respectively. -/
theorem fiveFromFamilies (J : Ideal (Small K n))
    (origin : ∀ P : Ideal (Small K n), P.IsPrime → J ≤ P → ∃ i, X i ∉ P)
    (families : ∀ P ∈ J.minimalPrimes,
      ∃ (L F : Type) (_ : Field L) (_ : Field F) (_ : Algebra K L) (_ : Algebra K F)
        (_ : Algebra L F) (_ : IsScalarTower K L F) (g : (Small K n ⧸ P) →ₐ[K] F),
        Function.Injective g ∧
        ((Algebra.trdeg K L ≤ 4 ∧ Algebra.trdeg L F ≤ 1) ∨
         (Algebra.trdeg K L ≤ 2 ∧ Algebra.trdeg L F ≤ 3))) : Five J := by
  classical
  have bound (P : Ideal (Small K n)) (hp : P.IsPrime) (le : J ≤ P) :
      Order.coheight (⟨P,hp⟩ : PrimeSpectrum (Small K n)) ≤ ((5 : ℕ) : ℕ∞) := by
    obtain ⟨M,hm,sub⟩ := Ideal.exists_minimalPrimes_le le
    obtain ⟨L,F,fl,ff,kl,kf,lf,tower,g,inj,dim⟩ := families M hm
    have tr : Algebra.trdeg K F ≤ ((5:ℕ) : Cardinal) := by
      rw [← trdeg_add_eq K L (A := F)]
      rcases dim with ⟨a,b⟩|⟨a,b⟩
      · exact (add_le_add a b).trans (by norm_num)
      exact (add_le_add a b).trans (by norm_num)
    have td := (trdeg_le_of_surjective (Ideal.Quotient.factorₐ K sub)
      (Ideal.Quotient.factor_surjective sub)).trans ((trdeg_le_of_injective g inj).trans tr)
    have num := Cardinal.toNat_le_toNat td Cardinal.natCast_lt_aleph0
    rw [Cardinal.toNat_natCast] at num
    let x : PrimeSpectrum (Small K n) := ⟨P,hp⟩
    have eq : Set.Ici x = PrimeSpectrum.zeroLocus (P : Set (Small K n)) := by
      ext y
      rw [PrimeSpectrum.mem_zeroLocus,Set.mem_Ici,← PrimeSpectrum.asIdeal_le_asIdeal]
      rfl
    apply WithBot.coe_le_coe.mp
    rw [Order.coheight_eq_krullDim_Ici,eq,← ringKrullDim_quotient,R31Dim62.affine_formula K]
    exact WithBot.coe_le_coe.mpr (by exact_mod_cast num)
  let rank := fun P : Ideal (Small K n) => if h : P.IsPrime then
    5 - (Order.coheight (⟨P,h⟩ : PrimeSpectrum (Small K n))).toNat else 0
  refine ⟨rank,fun P hp le => ⟨origin P hp le,by simp [rank,hp]⟩,?_⟩
  intro P Q hp hq le lt
  let x : PrimeSpectrum (Small K n) := ⟨P,hp⟩
  let y : PrimeSpectrum (Small K n) := ⟨Q,hq⟩
  have xx := bound P hp le
  have yy := bound Q hq (le.trans lt.le)
  have strict := Order.coheight_add_one_le ((PrimeSpectrum.asIdeal_lt_asIdeal x y).mp lt)
  have a := ENat.toNat_le_toNat strict (ne_of_lt (xx.trans_lt (ENat.natCast_lt_top 5)))
  rw [ENat.toNat_add (ne_of_lt (yy.trans_lt (ENat.natCast_lt_top 5))) (by simp)] at a
  have b := ENat.toNat_le_toNat xx (ENat.natCast_lt_top 5).ne
  simp only [rank,dite_eq_left hp,dite_eq_left hq]
  simp only [x,ENat.toNat_one,ENat.toNat_natCast] at a b
  omega
end Dimension

theorem zeroKernel (c : K →+* T) (z : ℕ → T) (m : ℕ) :
    RingHom.ker (normalized m c z 0) = ⊤ := by
  have u := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (0:T)) (0:T)
  apply top_unique
  intro p _
  rw [RingHom.mem_ker]
  apply u.mul_right_cancel
  rw [map_zero,mul_zero,mul_zero]

/-- A legal stress input retains the exact four sections. Both the quantified
encoding comparison and every ordered pivot refer to this one terminal W. -/
theorem stressTerminal [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (c : Bool) (hg : readP α (graphP q) = cuspPoly K c) (prep : Prepared α q c)
    (geo : Incidence α q (pointRows K q c)) :
    (∃ G : Rows K q, G.length = 7 ∧ Output α q (pointRows K q c) G ∧
      let W := tensorRows q (pointRows K q c) G
      W.length * (dimQ q+1) = 112 ∧ PowerRow q W ∧ NoBase α q W ∧
        Fibres α q W ∧ OnImages α q W ∧ AllEnc α q W) ∧
    FinishWith α q (pointRows K q c) ∧ Tower α q (pointRows K q c) ∧
      R31Faces66.ProjectiveData α q ∧ Simultaneous α q ∧ LocalProblem α q := by
  obtain ⟨G,len,out⟩ := seven hi hd _ geo
  have pw := powerTensor prep.2.2.2.2.2.1 out.1
  have fib := orderedFibres hi out.2.2
  have finish : FinishWith α q (pointRows K q c) := ⟨G,out.1,out.2.2⟩
  refine ⟨⟨G,len,out,?_,pw,(powerFree hi.isolated pw).2,fib,terminal hi fib⟩,finish,
    (R31Rows69.stress hi hd c hg).2 finish⟩
  rw [R31Arrangement68.tensorLength,len,show (pointRows K q c).length = 4 from rfl,hd]
end R31Seven70
end
