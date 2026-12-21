import R31ImageFreeze68
/-! From reduced affine charts of an embedded model to the original image consumer. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Image68
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31General64 (spanOne)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad Singular Criterion)
open R31Repair67 (AtImage Image Sq CrossingFibers entryAt ratio grad stack SmallInc)
open R31Centres67 (Split HighRoots HighChildren)
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {m d : ℕ} {v : Pivot} {f : Solver} {a : State}

section Multiplicity
variable {A : Type} [CommRing A] (j : Small K m →+* A)

/-- Increase one order without changing the order or number of passing branches. -/
theorem bump (B : List (Small K m × ℕ)) (x : Small K m) (hx : x ∈ axes B) :
    ∃ D, axes D = axes B ∧ (divisorPowers D).prod = x * (divisorPowers B).prod := by
  induction B with
  | nil => simp [axes] at hx
  | cons a B ih =>
    rcases a with ⟨y,n⟩
    change x ∈ y :: axes B at hx
    rcases List.mem_cons.mp hx with rfl|hx
    · refine ⟨(x,n+1)::B,rfl,?_⟩
      simp only [divisorPowers,List.map_cons,List.prod_cons]
      rw [pow_succ x (n+1)]
      ring
    obtain ⟨D,hd,e⟩ := ih hx
    refine ⟨(y,n)::D,congrArg (List.cons y) hd,?_⟩
    change y^(n+1) * (divisorPowers D).prod = x * (y^(n+1) * (divisorPowers B).prod)
    rw [e,mul_left_comm]

theorem countFactors [IsDomain A] (L : List (Small K m)) (hp : ∀ x ∈ L, Prime (j x))
    (D : List (Small K m)) (hd : ∀ x ∈ D, x ∈ L) (c : A) (hc : c ∣ j D.prod) :
    ∃ B, axes B = L ∧ ∃ e : A, IsUnit e ∧
      c * j L.prod = e * j (divisorPowers B).prod := by
  induction D generalizing c with
  | nil =>
    rw [List.prod_nil,map_one] at hc
    refine ⟨L.map (fun x => (x,0)),by simp [axes,Function.comp_def],c,isUnit_of_dvd_one hc,?_⟩
    simp [divisorPowers,Function.comp_def]
  | cons x D ih =>
    have hx := hd x List.mem_cons_self
    have hy (y) (h : y ∈ D) := hd y (List.mem_cons_of_mem _ h)
    obtain ⟨w,hw⟩ := hc
    rw [List.prod_cons,map_mul] at hw
    rcases (hp x hx).dvd_or_dvd (show j x ∣ c*w by rw [← hw];exact dvd_mul_right _ _) with h|h
    · obtain ⟨a,rfl⟩ := h
      rw [mul_assoc] at hw
      obtain ⟨B,hB,e,he,eq⟩ := ih hy a ⟨w,mul_left_cancel₀ (hp x hx).ne_zero hw⟩
      obtain ⟨C,hC,k⟩ := bump B x (hB.symm ▸ hx)
      refine ⟨C,hC.trans hB,e,he,?_⟩
      rw [k,map_mul,mul_assoc,eq,mul_left_comm]
    obtain ⟨a,rfl⟩ := h
    rw [mul_left_comm c] at hw
    exact ih hy c ⟨a,mul_left_cancel₀ (hp x hx).ne_zero hw⟩

theorem recover {b : Small K m} {L : List (Small K m)} (hs : PrimeSupport j b L) :
    ∃ B, axes B = L ∧ ∃ e : A, IsUnit e ∧ j b = e * j (divisorPowers B).prod := by
  obtain ⟨dom,hp,h⟩ := hs
  have h1 : j b ∈ Ideal.span {j L.prod} := by
    rw [← h]
    exact Ideal.le_radical (Ideal.subset_span rfl)
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp h1
  obtain ⟨n,hn⟩ : j L.prod ∈ (Ideal.span {j b}).radical := by rw [h]; exact Ideal.subset_span rfl
  have div : c ∣ j L.prod ^ n :=
    dvd_trans (show c ∣ j b by rw [hc]; exact dvd_mul_left _ _) (Ideal.mem_span_singleton.mp hn)
  have expand : ∃ D : List (Small K m), (∀ x ∈ D, x ∈ L) ∧ D.prod = L.prod ^ n := by
    clear div hn
    induction n with
    | zero => exact ⟨[],by simp,by simp⟩
    | succ n ih =>
      obtain ⟨D,hD,e⟩ := ih
      exact ⟨D ++ L,fun x hx => (List.mem_append.mp hx).elim (hD x) id,
        by rw [List.prod_append,e,pow_succ]⟩
  obtain ⟨D,hD,e⟩ := expand
  rw [hc,mul_comm]
  exact countFactors j L hp D hD c (by rw [e,map_pow]; exact div)

theorem multiplicities : Multiplicities := by
  intro K k m d I b h
  refine ⟨h.1,?_⟩
  intro M hm hle
  obtain ⟨r,L,hL,lin,loc⟩ := h.2 M hle
  obtain ⟨B,hB,e,he,eq⟩ := recover _ loc
  exact ⟨r,B,by rw [hB]; exact hL,by rw [hB]; exact lin,e,he,eq⟩
end Multiplicity

section Conormal
variable {I M : Ideal (Small K m)}

/-- Lift the identity across the square-zero extension S/MI → S/I. -/
theorem deform (smooth : Algebra.FormallySmooth K (Small K m ⧸ I)) (le : I ≤ M) :
    let J := M * I
    let π := Ideal.Quotient.mk J
    ∃ h : Small K m →ₐ[K] (Small K m ⧸ J),
      (∀ p ∈ I, h p = 0) ∧ ∀ p, π p - h p ∈ I.map π := by
  intro J π
  let D := I.map π
  have sq : D ^ 2 = ⊥ := by
    unfold D
    rw [pow_two,← Ideal.map_mul,Ideal.map_eq_bot_iff_le_ker,Ideal.mk_ker]
    exact mul_le_mul_left le I
  let ψ := Ideal.Quotient.liftₐ I
    ((Ideal.Quotient.mkₐ K D).comp (Ideal.Quotient.mkₐ K J))
    (fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_comap_map hp))
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.comp_surjective K (Small K m ⧸ I) D sq ψ
  refine ⟨g.comp (Ideal.Quotient.mkₐ K I),?_,?_⟩
  · intro p hp
    change g (Ideal.Quotient.mk I p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]
  intro p
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun hg (Ideal.Quotient.mk I p)).symm

/-- The derivative map on I has zero kernel modulo MI. No K-rational point
or rational lift of a residue scalar is used. -/
theorem detect (smooth : Algebra.FormallySmooth K (Small K m ⧸ I)) (le : I ≤ M)
    (p : Small K m) (hp : p ∈ I) (hz : jet M p = 0) : p ∈ M * I := by
  let J := M * I
  let π := Ideal.Quotient.mk J
  obtain ⟨h,hI,hh⟩ := deform smooth le
  let ε := fun i : Fin m => π (X i) - h (X i)
  have kill (x) (hx : x ∈ M) (y) (hy : y ∈ I.map π) : π x * y = 0 := by
    obtain ⟨t,ht,rfl⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hy
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul hx ht)
  have prod (a b) : (π a - h a) * (π b - h b) = 0 := by
    obtain ⟨x,hx,ex⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp (hh a)
    change π x = π a - h a at ex
    rw [← ex]
    exact kill x (le hx) _ (hh b)
  have lin (r : Small K m) : π r - h r = ∑ i, π (pderiv i r) * ε i := by
    induction r using MvPolynomial.induction_on with
    | C a =>
      have ha : h (C a) = π (C a) := h.commutes a
      simp [ha]
    | add r s hr hs =>
      simp only [map_add,add_mul,Finset.sum_add_distrib,← hr,← hs]
      ring
    | mul_X r i hr =>
      have hx (j : Fin m) : π (pderiv j (X i)) = if j = i then 1 else 0 := by
        by_cases he : j = i
        · subst j; simp
        simp [pderiv_X_of_ne (Ne.symm he),he]
      simp only [map_mul,pderiv_mul,map_add,hx,add_mul,ite_mul,mul_ite,mul_zero,
        zero_mul,mul_one,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      have factor : (∑ j, π (pderiv j r) * π (X i) * ε j) = (π r - h r) * π (X i) := by
        rw [hr,Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ => mul_right_comm _ _ _)
      rw [factor]
      unfold ε
      linear_combination -(prod r (X i))
  have hc (i : Fin m) : π (pderiv i p) * ε i = 0 :=
    kill _ (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hz i)) _ (hh (X i))
  have he := lin p
  rw [hI p hp,sub_zero,Finset.sum_eq_zero (fun i _ => hc i)] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

theorem generate (smooth : Algebra.FormallySmooth K (Small K m ⧸ I)) (le : I ≤ M)
    (R : List (Small K m)) (inside : ∀ x ∈ R, x ∈ I)
    (full : rowsAt M {p | p ∈ R} = rowsAt M (I : Set (Small K m))) :
    I ≤ Ideal.span {p | p ∈ R} ⊔ M * I := by
  let A := Ideal.span {p | p ∈ R}
  have sub : A ≤ I := Ideal.span_le.mpr (fun x hx => inside x hx)
  have lift : ∀ z ∈ rowsAt M {p | p ∈ R}, ∃ y ∈ A, jet M y = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y,hy,rfl⟩ := hx
      exact ⟨y,Ideal.subset_span hy,rfl⟩
    | zero => exact ⟨0,A.zero_mem,by ext i; simp [jet]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      exact ⟨a+b,A.add_mem ha hb,by ext i; simp [jet]⟩
    | smul c x _ hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨b*a,A.mul_mem_left b ha,?_⟩
      funext i
      simp [jet,Ideal.Quotient.eq_zero_iff_mem.mpr (le (sub ha))]
  intro p hp
  obtain ⟨a,ha,eq⟩ := lift (jet M p) (by rw [full]; exact Submodule.subset_span ⟨p,hp,rfl⟩)
  have hn : p-a ∈ M * I := detect smooth le _ (I.sub_mem hp (sub ha)) (by
    funext i
    change Ideal.Quotient.mk M (pderiv i (p-a)) = 0
    rw [map_sub,map_sub,sub_eq_zero]
    exact (congrFun eq i).symm)
  exact Submodule.mem_sup.mpr ⟨a,ha,p-a,hn,by abel⟩
end Conormal

section Linear
open Module
/-- Choose a complement from a prescribed family, not arbitrary residue vectors. -/
theorem extendRows {k V Z : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (v : Z → V) (D : Set Z) (P N : Submodule k V)
    (span : N ⊔ Submodule.span k (v '' D) = P) :
    ∃ R : List Z, (∀ x ∈ R, x ∈ D) ∧ finrank k N + R.length = finrank k P ∧
      N ⊔ Submodule.span k (v '' {x | x ∈ R}) = P := by
  suffices h : ∀ n, finrank k P ≤ finrank k N + n →
      ∃ R : List Z, (∀ x ∈ R, x ∈ D) ∧ finrank k N + R.length = finrank k P ∧
      N ⊔ Submodule.span k (v '' {x | x ∈ R}) = P from h _ (Nat.le_add_left _ _)
  intro n hn
  induction n generalizing N with
  | zero =>
    have le : N ≤ P := le_sup_left.trans span.le
    have e := Submodule.eq_of_le_of_finrank_eq le (le_antisymm (Submodule.finrank_mono le) hn)
    subst N; exact ⟨[],by simp,by simp,by simp⟩
  | succ n ih =>
    by_cases eq : N = P
    · subst N; exact ⟨[],by simp,by simp,by simp⟩
    have miss : ∃ x ∈ D, v x ∉ N := by
      by_contra! he
      have s : Submodule.span k (v '' D) ≤ N :=
        Submodule.span_le.mpr (by rintro _ ⟨z,hz,rfl⟩; exact he z hz)
      exact eq ((sup_eq_left.mpr s).symm.trans span)
    obtain ⟨x,hx,avoid⟩ := miss
    have sub : Submodule.span k {v x} ≤ Submodule.span k (v '' D) :=
      Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨x,hx,rfl⟩)
    have dim := Submodule.finrank_sup_span_singleton avoid
    obtain ⟨R,hR,r,s⟩ := ih (N ⊔ Submodule.span k {v x})
      (by rw [sup_assoc,sup_eq_right.mpr sub,span]) (by omega)
    refine ⟨x::R,?_,by rw [List.length_cons]; omega,?_⟩
    · intro y hy; exact (List.mem_cons.mp hy).elim (fun e => e.symm ▸ hx) (hR y)
    rw [show {y | y ∈ x::R} = insert x {y | y ∈ R} by ext; simp,
      Set.image_insert_eq,Submodule.span_insert,← sup_assoc,s]

variable (M : Ideal (Small K m))

theorem jetX (i j : Fin m) :
    jet M (X i) j = if j = i then 1 else 0 := by
  by_cases e : j = i
  · subst j; simp [jet]
  simp [jet,pderiv_X_of_ne (Ne.symm e),e]

theorem allJets : rowsAt M Set.univ = ⊤ := by
  apply top_unique
  intro v _
  have he : (∑ i, v i • jet M (X i)) = v := by
    funext j
    simp [Finset.sum_apply,jetX]
  rw [← he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨X i,Set.mem_univ _,rfl⟩))

theorem joinRows (A B : List (Small K m)) :
    rowsAt M {x | x ∈ A ++ B} = rowsAt M {x | x ∈ A} ⊔ rowsAt M {x | x ∈ B} := by
  unfold rowsAt
  rw [show {x | x ∈ A ++ B} = {x | x ∈ A} ∪ {x | x ∈ B} by ext; simp,
    Set.image_union,Submodule.span_union]

theorem gradFinite (p : Small K m) (j : Fin m) : inc (pderiv j p) = grad j (inc p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [inc,R31Repair67.gradC]
  | add a b ha hb =>
    simp only [inc,map_add,R31Repair67.gradAdd] at *
    rw [ha,hb]
  | mul_X a i ha =>
    simp only [inc,pderiv_mul,map_add,map_mul,rename_X,R31Repair67.gradMul,R31Repair67.gradX] at *
    rw [ha,add_comm]
    by_cases h : i = j
    · subst i; simp
    simp [pderiv_X_of_ne h,show i.val ≠ j.val from fun e => h (Fin.ext e)]

theorem signedMinor [M.IsMaximal] (P : List (Small K m)) (len : P.length = m)
    (sp : rowsAt M {x | x ∈ P} = ⊤) :
    ∃ δ : Small K m, δ ∉ M ∧ inc δ = (stack m (P.map inc)).det := by
  let J : Matrix (Fin m) (Fin m) (Small K m) :=
    Matrix.of fun i j => pderiv j (P[i.val]?.getD 0)
  refine ⟨J.det,?_,?_⟩
  · let π := Ideal.Quotient.mk M
    intro h
    have hz : (π.mapMatrix J).det = 0 := by
      rw [← RingHom.map_det]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h
    obtain ⟨v,ne,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have kill : ∀ z ∈ rowsAt M {x | x ∈ P}, dotProduct z v = 0 := by
      intro z hz'
      induction hz' using Submodule.span_induction with
      | mem z h =>
        obtain ⟨p,hp,rfl⟩ := h
        obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
        have lt : i < m := by
          rw [← len]
          by_contra! e
          rw [List.getElem?_eq_none e] at hi
          contradiction
        have eq : (π.mapMatrix J) ⟨i,lt⟩ = jet M p := by
          funext j
          change π (pderiv j (P[i]?.getD 0)) = _
          rw [hi]; rfl
        rw [← eq]
        exact congrFun hv ⟨i,lt⟩
      | zero => simp
      | add x y _ _ hx hy => rw [add_dotProduct,hx,hy,add_zero]
      | smul a x _ hx => rw [smul_dotProduct,hx,smul_zero]
    apply ne
    funext i
    have e := kill (jet M (X i)) (by rw [sp]; trivial)
    simpa [dotProduct,jetX] using e
  · change SmallInc K m J.det = _
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    have hi : i.val < P.length := len.symm ▸ i.isLt
    change inc (pderiv j (P[i.val]?.getD 0)) =
      grad j ((P.map inc)[i.val]?.getD 0)
    rw [List.getElem?_map,List.getElem?_eq_getElem hi]
    exact gradFinite _ _
end Linear

section Local
variable {I M : Ideal (Small K m)} [M.IsMaximal]

theorem clearUnit (le : I ≤ M) {b w : Small K m} (h : LocallyAssociated I M b w) :
    ∃ s u : Small K m, s ∉ M ∧ u ∉ M ∧ s*b-u*w ∈ I := by
  let := Ideal.Quotient.field M
  let π := Ideal.Quotient.mk I
  let U := M.primeCompl.map π
  let A := Localization U
  let j := algebraMap (Small K m ⧸ I) A
  let f := Ideal.Quotient.factor le
  have unit (y : U) : IsUnit (f y) := by
    obtain ⟨s,hs,eq⟩ := Submonoid.mem_map.mp y.property
    rw [← eq]
    exact isUnit_iff_ne_zero.mpr (fun e => hs (Ideal.Quotient.eq_zero_iff_mem.mp e))
  let g : A →+* (Small K m ⧸ M) := IsLocalization.lift (S := A) unit
  obtain ⟨e,he,eq⟩ := h
  obtain ⟨⟨a,t⟩,ht⟩ := IsLocalization.surj U e
  obtain ⟨s,hs,es⟩ := Submonoid.mem_map.mp t.property
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
  change e * j t = j (π u) at ht
  have nu : u ∉ M := by
    have v : IsUnit (j (π u)) := ht ▸ he.mul (IsLocalization.map_units A t)
    have k := (v.map g).ne_zero
    change IsLocalization.lift (S := A) unit (algebraMap _ A (π u)) ≠ 0 at k
    rw [IsLocalization.lift_eq] at k
    exact fun hm => k (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  have val : j (π (s*b)) = j (π (u*w)) := by
    rw [map_mul,map_mul,map_mul,map_mul,eq,es,← ht]
    exact (mul_left_comm (j t) e (j (π w))).trans (mul_assoc e (j t) (j (π w))).symm
  obtain ⟨r,hr⟩ := (IsLocalization.eq_iff_exists U A).mp val
  obtain ⟨a,ha,ea⟩ := Submonoid.mem_map.mp r.property
  have pr := (inferInstance : M.IsMaximal).isPrime
  refine ⟨a*s,a*u,pr.mul_notMem ha hs,pr.mul_notMem ha nu,Ideal.Quotient.eq.mp ?_⟩
  rw [mul_assoc,mul_assoc, map_mul (Ideal.Quotient.mk I) a,map_mul (Ideal.Quotient.mk I) a]
  rw [← ea] at hr
  exact hr

theorem paired (B : List (Small K m × ℕ)) :
    List.Forall₂ (fun x y => ∃ n : ℕ, y = x^(n+1)) (axes B) (divisorPowers B) := by
  induction B with
  | nil => exact .nil
  | cons a B h => exact .cons ⟨a.2,rfl⟩ h

theorem fibres : Fibres := by
  intro L k n r J b h N hn le
  let := Ideal.Quotient.field N
  obtain ⟨dim,B,_,lin,loc⟩ := h.2 N le
  let V := rowsAt N (J : Set (Small L n))
  obtain ⟨R,hR,rR,eR⟩ := extendRows (jet N) (J : Set (Small L n)) V ⊥ (bot_sup_eq _)
  rw [bot_sup_eq] at eR
  simp only [finrank_bot,zero_add] at rR
  let W := V ⊔ rowsAt N {x | x ∈ axes B}
  have top : W ⊔ rowsAt N Set.univ = ⊤ := by rw [allJets,sup_top_eq]
  obtain ⟨T,_,len,eq⟩ := extendRows (jet N) Set.univ ⊤ W top
  rw [finrank_top,Module.finrank_pi,Fintype.card_fin] at len
  change Module.finrank (Small L n ⧸ N) W = Module.finrank (Small L n ⧸ N) V + (axes B).length at lin
  change Module.finrank _ V + r = n at dim
  change R.length = Module.finrank _ V at rR
  change rowsAt N {p | p ∈ R} = V at eR
  have lr : R.length + r = n := by omega
  have lt : (axes B ++ T).length = r := by
    rw [List.length_append]
    rw [lin,add_assoc] at len
    exact Nat.add_left_cancel (len.trans dim.symm)
  have sp : rowsAt N {x | x ∈ R ++ (axes B ++ T)} = ⊤ := by
    rw [joinRows,joinRows,eR,← sup_assoc]
    exact eq
  obtain ⟨s,u,hs,hu,q⟩ := clearUnit le loc
  exact ⟨R,axes B,T,lr,lt,hR,generate h.1 le R hR eR,
    signedMinor N _ (by rw [List.length_append,lt,lr]) sp,divisorPowers B,s,u,hs,hu,paired B,q⟩
end Local

section Torus

theorem retract (p : Small K m) : trim K m (inc p) = p := by
  have h : (trim K m).comp (SmallInc K m) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [SmallInc,trim]
    intro i
    simp [SmallInc,trim,i.isLt]
  exact DFunLike.congr_fun h p

/-- A dense restriction into the actual torus open gives the exact ideal,
including all nilpotent information. -/
theorem denseKernel {T : Type} [CommRing T] {c : K →+* T} {z : ℕ → T}
    {w : T} {I : Ideal (Small K m)} (chart : Restricts c z w I)
    (t : T →+* F) (inj : Function.Injective t) (nw : t w ≠ 0)
    (r : Small K m →+* F) (co : ∀ a, r (C a) = t (c a))
    (norm : ∀ i : Fin m, r (X i) * t w = t (z i.val)) : RingHom.ker r = I := by
  let A := Localization.Away w
  let j := algebraMap T A
  let h := isUnit_iff_ne_zero.mpr nw
  let g := IsLocalization.Away.lift (S := A) w h
  have gj (a) : g (j a) = t a := IsLocalization.Away.lift_eq w h a
  have gi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro p hp
    obtain ⟨⟨a,u⟩,hu⟩ := IsLocalization.surj (Submonoid.powers w) p
    change p * j u = j a at hu
    have ha : a = 0 := inj (by rw [← gj,← hu,map_mul,hp,zero_mul,map_zero])
    apply (IsLocalization.map_units A u).mul_right_cancel
    rw [zero_mul,hu,ha,map_zero]
  obtain ⟨ι,hi,cc,xx⟩ := chart
  let π := Ideal.Quotient.mk I
  have he : r = (g.comp ι).comp π := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,RingHom.comp_apply,cc,gj,co]
    intro i
    apply mul_right_cancel₀ nw
    rw [norm,RingHom.comp_apply,RingHom.comp_apply,← gj w,← map_mul,xx,gj]
  ext p
  rw [RingHom.mem_ker,he,RingHom.comp_apply]
  exact ((map_eq_zero_iff (g.comp ι) (gi.comp hi))).trans Ideal.Quotient.eq_zero_iff_mem

theorem liftSections (H : List (Laurent α q)) :
    ∃ W : List (Small K (dimQ q+1)), W.map (Ideal.Quotient.mk (rel α q)) = H := by
  choose p hp using (Ideal.Quotient.mk_surjective (I := rel α q))
  exact ⟨H.map p,by simp [List.map_map,Function.comp_def,hp]⟩

theorem generating (H : List (Laurent α q)) (span : Ideal.span {x | x ∈ H} = ⊤)
    (W : List (Small K (dimQ q+1))) (eq : W.map (Ideal.Quotient.mk (rel α q)) = H) :
    R31Centres67.NoBase α q W := by
  intro J hj htor
  by_contra! h
  let π := (Ideal.Quotient.mk J).comp (SmallInc K (dimQ q+1))
  have incl : ideal α [torusEq q] ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    rw [List.mem_singleton.mp hp]
    exact htor
  let g := Ideal.Quotient.lift (rel α q) π (fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (incl hx))
  have bad : Ideal.span {x | x ∈ H} ≤ RingHom.ker g := by
    apply Ideal.span_le.mpr
    intro x hx
    change x ∈ H at hx
    rw [← eq] at hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h a ha)
  have e : (1 : Laurent α q) ∈ RingHom.ker g := bad (by rw [span];trivial)
  rw [RingHom.mem_ker,map_one] at e
  exact one_ne_zero e

theorem torusEmbed {τ : RingP K →+* F} (ht : RingHom.ker τ = ideal α [torusEq q]) :
    ∃ t : Laurent α q →+* F, Function.Injective t ∧
      ∀ p, t (Ideal.Quotient.mk (rel α q) p) = τ (inc p) := by
  let r := finiteMap τ (dimQ q+1)
  have ker : RingHom.ker r = rel α q := by
    unfold rel
    rw [← ht]; rfl
  let t := Ideal.Quotient.lift (rel α q) r (fun x hx => RingHom.mem_ker.mp (ker.symm ▸ hx))
  refine ⟨t,(injective_iff_map_eq_zero t).mpr ?_,fun _ => rfl⟩
  intro x hx
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (ker ▸ (show y ∈ RingHom.ker r from hx))

theorem sectionValue {τ : RingP K →+* F} {t : Laurent α q →+* F}
    (ev : ∀ p, t (Ideal.Quotient.mk (rel α q) p) = τ (inc p))
    {H : List (Laurent α q)} {W : List (Small K (dimQ q+1))}
    (e : W.map (Ideal.Quotient.mk (rel α q)) = H) (i : ℕ) :
    t (sectionAt H i) = τ (entryAt (W.map inc) (dimQ q) i) := by
  have coord (k : ℕ) (hk : k < dimQ q+1) :
      inc (trim K (dimQ q+1) (coordP K k)) = coordP K k := by
    cases k with
    | zero => simp [coordP,inc]
    | succ n => simp [inc,trim,coordP,show n ≤ dimQ q by omega]
  rw [sectionAt,entryAt,map_mul,map_mul,ev,coord _ (Nat.mod_lt _ (Nat.succ_pos _)),← e,
    List.getElem?_map,List.getElem?_map]
  cases W[i/(dimQ q+1)]? with
  | none => simp
  | some p => simp [ev]

theorem trimmedBoundary [NumberField K] (hi : InputData σ α q) (W : List (Small K (dimQ q+1)))
    (ha : v.1 < W.length) (hj : v.2 < dimQ q+1) :
    inc (trim K (W.length * (dimQ q+1)) (readP α (boundary q v))) = readP α (boundary q v) := by
  obtain ⟨h,_,enc,e,_⟩ := one_encoding hi W
  let s : Spec := ((h,e),[],0)
  have len : h.length = W.length := by simpa using congrArg List.length enc
  have hv : v ∈ pivots q s := List.mem_flatMap.mpr ⟨v.1,List.mem_range.mpr (len.symm ▸ ha),
    List.mem_map.mpr ⟨v.2,List.mem_range.mpr hj,rfl⟩⟩
  have width : widthQ q s = W.length * (dimQ q+1) := congrArg (· * (dimQ q+1)) len
  obtain ⟨b,hb⟩ := R31Repair67.boundaryFit hi hv
  rw [← width,← hb,retract]

theorem comparison : Comparison := by
  intro L k nf σ β u hi model
  obtain ⟨H,span,charts⟩ := model
  obtain ⟨W,eq⟩ := liftSections H
  have free := generating H span W eq
  have len : W.length = H.length := by simpa using congrArg List.length eq
  obtain ⟨E,field,τ,ht⟩ := torus_field hi.isolated
  have pr : (RingHom.ker τ).IsPrime := RingHom.ker_isPrime τ
  have tor : readP β (torusEq u) ∈ RingHom.ker τ := by rw [ht];exact gen β List.mem_cons_self
  obtain ⟨x,hx,_⟩ := free _ pr tor
  refine ⟨W,List.ne_nil_of_mem hx,R31Centres67.spanIff.mp free,E,field,τ,ht,?_⟩
  obtain ⟨t,inj,ev⟩ := torusEmbed ht
  have norm := sectionValue ev eq
  intro v ha hj hn m r
  have nz : t (sectionAt H (slot u v)) ≠ 0 := by rw [norm];exact hn
  have ne : sectionAt H (slot u v) ≠ 0 := fun h => nz (by rw [h,map_zero])
  have hc := charts v (len ▸ ha) hj ne
  dsimp only at hc
  rw [← len] at hc
  obtain ⟨I,res,geom⟩ := hc
  have ker : RingHom.ker (finiteMap r m) = I := by
    apply denseKernel res t inj nz
    · intro c
      rw [RingHom.comp_apply,ev]
      simp [r,finiteMap,R31Repair67.ratio,inc]
    intro i
    rw [norm,norm]
    simp [r,finiteMap,R31Repair67.ratio,div_mul_cancel₀ _ hn]
  refine ⟨_,trimmedBoundary hi W ha hj,?_⟩
  rw [ker]
  exact fibres (multiplicities geom)
end Torus

theorem atRequest (req : Required f a) (h : AtModel req) : AtImage req := by
  let r := observed req
  let := r.fld
  let := r.nf
  exact comparison r.input h

theorem roots : OnRoots @AtModel → OnRoots @AtImage := by
  intro h g hr hp d k live hk aw st req bad sq dim ns
  exact atRequest req (h g hr hp d k live hk aw st req bad sq dim ns)

theorem children : OnChildren @AtModel → OnChildren @AtImage := by
  intro h g hr hp t path j job i mem a op aw st req bad sq dim ns
  exact atRequest req (h g hr hp t path j job i mem a op aw st req bad sq dim ns)

theorem hereRoots : OnRoots @AtImage → HighRoots := by
  intro h g hr hp d k live hk aw st req bad dim ns
  exact (R31Repair67.atImage req (h g hr hp d k live hk aw st req bad
    (fun sq => by have := sq.1; omega) dim ns)).2

theorem hereChildren : OnChildren @AtImage → HighChildren := by
  intro h g hr hp t path j job i mem a op aw st req bad dim ns
  exact (R31Repair67.atImage req (h g hr hp t path j job i mem a op aw st req bad
    (fun sq => by have := sq.1; omega) dim ns)).2

theorem target : Target := ⟨⟨multiplicities,fibres⟩,comparison,roots,children,hereRoots,hereChildren⟩
theorem application : Endpoint := Freeze.UseTarget target

theorem direct : Freeze.Direct := fun h good p s hs =>
  R31Centres67.application ⟨R31Centres67.roots p s,R31Centres67.children p s⟩
    good (hereRoots h.1) (hereChildren h.2) hs

end R31Image68
end
