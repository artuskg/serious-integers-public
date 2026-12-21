import R31ModelData69
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Model69
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Image68
variable {K A B k : Type} [Field K] [CommRing A] [CommRing B] [Field k]
  {m n d : ℕ} {α : K} {q : Request}

section Polynomial
variable {S T : Type} [CommRing S] [UniqueFactorizationMonoid S] [CommRing T]

/-- Cancel a common prime, descending on one fixed nonzero coordinate. -/
theorem primitiveTuple (n i : ℕ) (hi : i < n) (G : ℕ → S) (hne : G i ≠ 0) :
    ∃ (g : S) (H : ℕ → S), (∀ j < n, G j = g * H j) ∧
      ∀ p : S, Prime p → ¬ ∀ j < n, p ∣ H j := by
  generalize he : G i = a at *
  induction a using (wellFounded_dvdNotUnit (α := S)).induction generalizing G with
  | h a ih =>
    by_cases pr : ∀ p : S, Prime p → ¬ ∀ j < n, p ∣ G j
    · exact ⟨1,G,fun _ _ => (one_mul _).symm,pr⟩
    push Not at pr
    obtain ⟨p,hp,hd⟩ := pr
    have div (j : ℕ) : ∃ z, j < n → G j = p * z := by
      by_cases hj : j < n
      · obtain ⟨z,hz⟩ := hd j hj
        exact ⟨z,fun _ => hz⟩
      exact ⟨0,fun h => (hj h).elim⟩
    choose U eq using div
    have ha : a = p * U i := he.symm.trans (eq i hi)
    have hn : U i ≠ 0 := fun h => hne (by rw [ha,h,mul_zero])
    obtain ⟨g,H,hH,fresh⟩ := ih (U i) ⟨hn,p,hp.not_isUnit,ha.trans (mul_comm p (U i))⟩ U rfl hn
    exact ⟨p*g,H,fun j hj => by rw [eq j hj,hH j hj,mul_assoc],fresh⟩

theorem primeIn (J : Ideal S) [h : J.IsPrime] (a : S) (ha : a ≠ 0) (mem : a ∈ J) :
    ∃ p ∈ J, Prime p ∧ p ∣ a := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (ha rfl).elim
  | h₂ x u => exact ((J.ne_top_iff_one.mp h.ne_top) (J.mem_of_dvd u.dvd mem)).elim
  | h₃ a p ne hp ih =>
    rcases h.mem_or_mem mem with h|h
    · exact ⟨p,h,hp,dvd_mul_right _ _⟩
    obtain ⟨q,hq,pq,qd⟩ := ih ne h
    exact ⟨q,hq,pq,qd.trans (dvd_mul_left _ _)⟩

theorem normalize : Normalize := by
  intro S T s dom uf t φ n G h
  obtain ⟨⟨i,hi,ne⟩,regular⟩ := h
  obtain ⟨g,H,eq,pr⟩ := primitiveTuple n i hi G (fun e => ne (by rw [e,map_zero]))
  rw [eq i hi,map_mul] at ne
  have ng : φ g ≠ 0 := left_ne_zero_of_mul ne
  have nz : g ≠ 0 := fun h => ng (by rw [h,map_zero])
  refine ⟨g,H,ng,eq,?_⟩
  by_contra proper
  obtain ⟨M,hm,le⟩ := Ideal.exists_le_maximal _ proper
  obtain ⟨a,ha,na,all⟩ := regular M
  have mem : H a ∈ M.comap φ := le (Ideal.subset_span (show φ (H a) ∈ ordered φ n H from
    List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩))
  obtain ⟨p,pm,hp,pd⟩ := primeIn _ _ (fun z => na (by rw [eq a ha,z,mul_zero])) mem
  apply pr p hp
  intro j hj
  obtain ⟨u,nu,r,hr⟩ := all j hj
  rw [eq a ha,eq j hj,mul_left_comm u,mul_assoc] at hr
  have dv : H a ∣ u * H j := ⟨r,mul_left_cancel₀ nz hr⟩
  exact (hp.dvd_or_dvd (pd.trans dv)).resolve_left fun pu => nu ((M.comap φ).mem_of_dvd pu pm)
end Polynomial

/-- Recover the generators from the pivot column and row in their original order. -/
theorem finiteSurjection : FiniteSurjection := by
  intro K A k a alg n l v R C' ha hj chart y
  obtain ⟨ra,cj,onto⟩ := chart
  let e := segre K n l R C'
  have lp : 0 < l := by omega
  have lift (i j : ℕ) (hi : i < n) (h : j < l) : ∃ p, e p = R i * C' j := by
    have lt : i*l+j < n*l := (Nat.add_lt_add_left h _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)
    refine ⟨X ⟨i*l+j,lt⟩,?_⟩
    simp only [e,segre,aeval_X,Nat.mul_comm i l,Nat.mul_add_div lp,Nat.div_eq_of_lt h,
      Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  obtain ⟨p,rfl⟩ := onto y
  induction p using MvPolynomial.induction_on with
  | C x => exact ⟨C x, by simp [segre]⟩
  | add p q hp hq =>
    obtain ⟨b,hb⟩ := hp
    obtain ⟨c,hc⟩ := hq
    exact ⟨b+c,by rw [map_add,hb,hc,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨b,hb⟩ := hp
    cases i with
    | inl i =>
      obtain ⟨x,hx⟩ := lift i v.2 i.isLt hj
      rw [cj,mul_one] at hx
      exact ⟨b*x, by rw [map_mul,hb,map_mul,aeval_X]; exact congrArg (_ * ·) hx⟩
    | inr j =>
      obtain ⟨x,hx⟩ := lift v.1 j ha j.isLt
      rw [ra,one_mul] at hx
      exact ⟨b*x, by rw [map_mul,hb,map_mul,aeval_X]; exact congrArg (_ * ·) hx⟩

/-- The ratio evaluation in the pivot localization has exactly the finite chart kernel. -/
theorem restriction : Restriction := by
  intro K A F T k a alg f t m e ι τ c z w inj it nw cc xx
  let L := Localization.Away w
  let j := algebraMap T L
  let u : L := IsLocalization.Away.invSelf w
  have ju : j w * u = 1 := IsLocalization.Away.mul_invSelf w
  let r : Small K m →+* L := eval₂Hom (j.comp c) fun i => j (z i.val) * u
  have rx (i : Fin m) : r (X i) * j w = j (z i.val) := by
    rw [show r (X i) = _ from eval₂Hom_X' _ _ _,mul_assoc,mul_comm u,ju,mul_one]
  have nt := (map_ne_zero_iff _ it).mpr nw
  let h := isUnit_iff_ne_zero.mpr nt
  let g := IsLocalization.Away.lift (S := L) w h
  have gj (a) : g (j a) = τ a := IsLocalization.Away.lift_eq w h a
  have gi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro p hp
    obtain ⟨⟨b,s⟩,hs⟩ := IsLocalization.surj (Submonoid.powers w) p
    change p * j s = j b at hs
    have zero : b = 0 := it (by rw [← gj,← hs,map_mul,hp,zero_mul,map_zero])
    apply (IsLocalization.map_units L s).mul_right_cancel
    rw [zero_mul,hs,zero,map_zero]
  have eq : g.comp r = ι.comp e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change g (r (C b)) = ι (e (C b))
      rw [cc,← gj]
      simp [r]
    intro i
    change g (r (X i)) = ι (e (X i))
    apply mul_right_cancel₀ nt
    rw [xx,← gj w,← map_mul,rx,gj]
  have ker : RingHom.ker r = RingHom.ker e.toRingHom := by
    ext p
    rw [RingHom.mem_ker,RingHom.mem_ker,← map_eq_zero_iff g gi,← map_eq_zero_iff ι inj]
    exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun eq p))
  rw [← ker]
  exact ⟨RingHom.kerLift r,RingHom.kerLift_injective r,fun x => by
    change r (C x) = j (c x)
    simp [r],rx⟩

section Differential
attribute [local instance] Ideal.Quotient.field
variable [Algebra K A] (e : Small K m →ₐ[K] A) (M : Ideal (Small K m)) [M.IsMaximal]

/-- The coordinate matrix takes polynomial jets to intrinsic differentials. -/
def matrixD (w : Fin m → Fin d → k) : (Fin m → k) →ₗ[k] (Fin d → k) where
  toFun x := ∑ i, x i • w i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,smul_smul]

omit [M.IsMaximal] in
theorem jetMul (a b : Small K m) :
    jet M (a*b) = Ideal.Quotient.mk M a • jet M b + Ideal.Quotient.mk M b • jet M a := by
  funext i
  simp [jet]

theorem quotientJets (onto : Function.Surjective e) (ρ : A →+* (Small K m ⧸ M))
    (ev : ∀ x, ρ (e x) = Ideal.Quotient.mk M x) :
    let N := rowsAt M (RingHom.ker e.toRingHom : Set (Small K m))
    ∃ δ : A → ((Fin m → Small K m ⧸ M) ⧸ N),
      DerivAt (K := K) ρ δ ∧ ∀ x, δ (e x) = N.mkQ (jet M x) := by
  intro N
  let lift := Function.surjInv onto
  let δ := fun a => N.mkQ (jet M (lift a))
  have eq (x) : δ (e x) = N.mkQ (jet M x) := by
    apply sub_eq_zero.mp
    unfold δ
    rw [← map_sub,show jet M (lift (e x)) - jet M x = jet M (lift (e x) - x) by
      ext i; simp [jet],Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    apply Submodule.subset_span
    refine ⟨_,?_,rfl⟩
    change e (lift (e x) - x) = 0
    rw [map_sub,show e (lift (e x)) = e x from Function.surjInv_eq onto _,sub_self]
  refine ⟨δ,⟨?_,?_,?_⟩,eq⟩
  · intro a
    rw [← e.commutes,eq,show jet M (algebraMap K (Small K m) a) = 0 by
      change jet M (C a) = 0
      ext i; simp [jet],map_zero]
  · intro a b
    obtain ⟨x,rfl⟩ := onto a
    obtain ⟨y,rfl⟩ := onto b
    rw [← map_add,eq,eq,eq,show jet M (x+y) = jet M x + jet M y by ext i; simp [jet],map_add]
  intro a b
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨y,rfl⟩ := onto b
  rw [← map_mul,eq,eq,eq,ev,ev,jetMul,map_add,map_smul,map_smul]

theorem exactJets (onto : Function.Surjective e) (ρ : A →+* (Small K m ⧸ M))
    (ev : ∀ x, ρ (e x) = Ideal.Quotient.mk M x) (D : A → Fin d → Small K m ⧸ M)
    (cot : Cotangent K ρ D) :
    let N := rowsAt M (RingHom.ker e.toRingHom : Set (Small K m))
    Module.finrank (Small K m ⧸ M) N + d = m ∧
    ∃ L : (Fin m → Small K m ⧸ M) →ₗ[Small K m ⧸ M] (Fin d → Small K m ⧸ M),
      LinearMap.ker L = N ∧ ∀ p, L (jet M p) = D (e p) := by
  intro N
  let L := matrixD (fun i => D (e (X i)))
  obtain ⟨⟨dc,da,dm⟩,full,univ⟩ := cot
  have eq (p) : L (jet M p) = D (e p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [show jet M (C a) = 0 by ext i; simp [jet],map_zero,show e (C a) = _ from e.commutes a,dc]
    | add a b ha hb =>
      rw [show jet M (a+b) = jet M a + jet M b by ext i; simp [jet],map_add,ha,hb,map_add,da]
    | mul_X a i ha =>
      have val : L (jet M (X i)) = D (e (X i)) := by
        change ∑ j, jet M (X i) j • D (e (X j)) = _
        rw [Finset.sum_eq_single i]
        · rw [jetX,ite_eq_left rfl,one_smul]
        · intro b _ h
          rw [jetX,ite_eq_right h]
          funext t
          exact zero_mul _
        simp
      rw [jetMul,map_add,map_smul,map_smul,ha,val,map_mul,dm,ev,ev]
  have range : LinearMap.range L = ⊤ := by
    apply top_unique
    rw [← full]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨p,rfl⟩ := onto a
    exact ⟨_,eq p⟩
  obtain ⟨δ,der,dq⟩ := quotientJets e M onto ρ ev
  obtain ⟨F,hF⟩ := univ _ δ der
  have comp : F.comp L = N.mkQ := by
    apply LinearMap.ext
    intro v
    have hall : v ∈ rowsAt M Set.univ := by rw [allJets];trivial
    induction hall using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p,_,rfl⟩ := hx
      rw [LinearMap.comp_apply,eq,hF,dq]
    | zero => rw [map_zero,map_zero]
    | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
    | smul c x _ hx => rw [map_smul,map_smul,hx]
  have ker : LinearMap.ker L = N := by
    apply le_antisymm
    · intro v hv
      apply (Submodule.Quotient.mk_eq_zero N).mp
      change N.mkQ v = 0
      rw [← comp,LinearMap.comp_apply,LinearMap.mem_ker.mp hv,map_zero]
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    change e p = 0 at hp
    rw [SetLike.mem_coe,LinearMap.mem_ker,eq,hp]
    simpa only [map_zero] using dc 0
  refine ⟨?_,L,ker,eq⟩
  have rank := L.finrank_range_add_finrank_ker
  rw [ker,range,finrank_top,Module.finrank_pi,Module.finrank_pi,
    Fintype.card_fin,Fintype.card_fin,Nat.add_comm] at rank
  exact rank
end Differential

section Local
attribute [local instance] Ideal.Quotient.field
variable (M : Ideal (Small K m)) [M.IsMaximal]
local notation "κ" => Small K m ⧸ M

/-- Lift one numerator for each strict prime, keeping the same ordered list
for the dimension argument and the local product. -/
theorem liftBranches (e : Small K m →+* A) (onto : Function.Surjective e)
    (ρ : A →+* κ) (ev : ∀ p, ρ (e p) = Ideal.Quotient.mk M p)
    (j : A →+* B) (unit : ∀ u, ρ u ≠ 0 → IsUnit (j u))
    (D : A → Fin d → κ) (F : (Fin m → κ) →ₗ[κ] (Fin d → κ))
    (eq : ∀ p, F (jet M p) = D (e p))
    (E : List (B × (Fin d → κ)))
    (branches : ∀ z ∈ E, Prime z.1 ∧ ∃ a u, ρ u ≠ 0 ∧ j a = z.1 * j u ∧
      ρ a = 0 ∧ D a = ρ u • z.2)
    (distinct : E.Pairwise (fun x y => ¬ y.1 ∣ x.1)) (free : Free E) :
    let N := LinearMap.ker F
    ∃ L : List (Small K m), (∀ p ∈ L, p ∈ M ∧ Prime (j (e p))) ∧
      (∀ p ∈ L, F (jet M p) ∈ Submodule.span κ (Prod.snd '' {z | z ∈ E})) ∧
      Module.finrank κ (N ⊔ rowsAt M {p | p ∈ L} : Submodule κ (Fin m → κ)) =
        Module.finrank κ N + L.length ∧
      ∀ y, j (e L.prod) ∣ y ↔ ∀ z ∈ E, z.1 ∣ y := by
  intro N
  induction E with
  | nil =>
    refine ⟨[],by simp,by simp,?_,by simp⟩
    rw [show rowsAt M {p | p ∈ ([] : List (Small K m))} = ⊥ by simp [R31Image68.rowsAt]]
    rw [sup_bot_eq,List.length_nil,Nat.add_zero]
  | cons x E ih =>
    obtain ⟨px,a,u,nu,ja,va,da⟩ := branches x List.mem_cons_self
    obtain ⟨p,rfl⟩ := onto a
    have assoc : Associated x.1 (j (e p)) := by
      rw [ja]
      exact associated_mul_unit_right _ _ (unit _ nu)
    have pm := Ideal.Quotient.eq_zero_iff_mem.mp ((ev p).symm.trans va)
    obtain ⟨nd,dist⟩ := List.pairwise_cons.mp distinct
    obtain ⟨avoid,indep⟩ := (show _ ∧ Free E from free)
    have br := fun z (hz : z ∈ E) => branches z (List.mem_cons_of_mem x hz)
    obtain ⟨L,pl,sub,rank,prod⟩ := ih br dist indep
    let U := Submodule.span κ (Prod.snd '' {z | z ∈ E})
    let W := N ⊔ rowsAt M {r | r ∈ L}
    have miss : jet M p ∉ W := by
      have incl : W ≤ U.comap F := by
        apply sup_le
        · intro v hv
          rw [Submodule.mem_comap,LinearMap.mem_ker.mp hv]
          exact U.zero_mem
        apply Submodule.span_le.mpr
        rintro _ ⟨r,hr,rfl⟩
        exact sub r hr
      intro h
      have h1 := Submodule.mem_comap.mp (incl h)
      rw [eq,da] at h1
      exact avoid ((U.smul_mem_iff nu).mp h1)
    refine ⟨p::L,?_,?_,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨pm,assoc.prime_iff.mp px⟩
      exact pl y hy
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · rw [eq,da]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,List.mem_cons_self,rfl⟩)
      exact Submodule.span_mono (Set.image_mono (show {z | z ∈ E} ⊆ {z | z ∈ x::E}
        from fun _ hz => List.mem_cons_of_mem _ hz)) (sub r hr)
    · have rows : rowsAt M {r | r ∈ p::L} = rowsAt M {r | r ∈ L} ⊔
          Submodule.span κ {jet M p} := by
        unfold rowsAt
        rw [show {r | r ∈ p::L} = insert p {r | r ∈ L} by ext; simp,Set.image_insert_eq,
          Submodule.span_insert,sup_comm]
      rw [rows,← sup_assoc,Submodule.finrank_sup_span_singleton miss,rank,List.length_cons,
        Nat.add_assoc]
    intro y
    rw [List.prod_cons,map_mul,map_mul]
    constructor
    · intro div z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact assoc.dvd_iff_dvd_left.mpr ((dvd_mul_right _ _).trans div)
      exact (prod y).mp ((dvd_mul_left _ _).trans div) z hz
    intro all
    obtain ⟨w,rfl⟩ := assoc.dvd_iff_dvd_left.mp (all x List.mem_cons_self)
    apply mul_dvd_mul_left
    apply (prod w).mpr
    intro z hz
    exact ((br z hz).1.dvd_or_dvd (all z (List.mem_cons_of_mem _ hz))).resolve_left
      (fun dv => nd z hz (assoc.dvd_iff_dvd_right.mpr dv))

omit [Field k] in
theorem radicalProduct {E : List (B × (Fin d → k))} {b c : B}
    (prime : ∀ z ∈ E, Prime z.1)
    (support : ∀ (P : Ideal B) [P.IsPrime], b ∈ P ↔ ∃ z ∈ E, z.1 ∈ P)
    (product : ∀ y, c ∣ y ↔ ∀ z ∈ E, z.1 ∣ y) :
    (Ideal.span {b}).radical = Ideal.span {c} := by
  apply le_antisymm
  · rintro y ⟨r,hr⟩
    apply Ideal.mem_span_singleton.mpr
    apply (product y).mpr
    intro z hz
    have p := prime z hz
    let J := Ideal.span {z.1}
    have : J.IsPrime := (Ideal.span_singleton_prime p.ne_zero).mpr p
    have h : b ∈ J := (support J).mpr ⟨z,hz,Ideal.subset_span rfl⟩
    exact p.dvd_of_dvd_pow ((Ideal.mem_span_singleton.mp h).trans (Ideal.mem_span_singleton.mp hr))
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  intro J hj
  have := hj.2
  obtain ⟨z,hz,mem⟩ := (support J).mp (hj.1 (Ideal.subset_span rfl))
  exact J.mem_of_dvd ((product c).mp dvd_rfl z hz) mem
end Local

theorem smoothTransfer : SmoothTransfer := by
  intro K A k a dom alg m d e onto b smooth
  let I := RingHom.ker e.toRingHom
  let π := Ideal.Quotient.mk I
  let h : (Small K m ⧸ I) ≃ₐ[K] A := Ideal.quotientKerAlgEquivOfSurjective onto
  have val (p) : h (π p) = e p := rfl
  have rev (p) : h.symm (e p) = π p := by rw [← val,h.symm_apply_apply]
  have sm := smooth.1
  refine ⟨Algebra.FormallySmooth.of_equiv h.symm,?_⟩
  intro M hm le
  let := Ideal.Quotient.field M
  let U := M.primeCompl.map π
  let B := Localization U
  let inc := algebraMap (Small K m ⧸ I) B
  let f := Ideal.Quotient.factor le
  let ρ := f.comp h.symm.toRingEquiv.toRingHom
  let j := inc.comp h.symm.toRingEquiv.toRingHom
  have ev (p) : ρ (e p) = Ideal.Quotient.mk M p := by
    change f (h.symm (e p)) = _
    rw [rev];rfl
  have loc (p) : j (e p) = inc (π p) := by
    change inc (h.symm (e p)) = _
    rw [rev]
  have ontoρ : Function.Surjective ρ := by
    intro y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨e p,ev p⟩
  have unit (y : U) : IsUnit (f y) := by
    obtain ⟨s,hs,eq⟩ := Submonoid.mem_map.mp y.property
    rw [← eq]
    exact isUnit_iff_ne_zero.mpr fun hz => hs (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have sub : U ≤ nonZeroDivisors (Small K m ⧸ I) := by
    have := Function.Injective.isDomain h h.injective
    intro x hx
    exact mem_nonZeroDivisors_of_ne_zero (fun hz => (unit ⟨x,hx⟩).ne_zero (by
      change f x = 0
      rw [hz,map_zero]))
  have aDom := Function.Injective.isDomain h h.injective
  have bDom : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B sub
  have ji : Function.Injective j := (IsLocalization.injective B sub).comp h.symm.injective
  let r : B →+* (Small K m ⧸ M) := IsLocalization.lift (S := B) unit
  have res (z) : r (j z) = ρ z := IsLocalization.lift_eq unit _
  have units (u) (hu : ρ u ≠ 0) : IsUnit (j u) := by
    obtain ⟨p,rfl⟩ := onto u
    rw [ev] at hu
    rw [loc]
    exact IsLocalization.map_units B (⟨π p,Submonoid.mem_map.mpr
      ⟨p,fun hp => hu (Ideal.Quotient.eq_zero_iff_mem.mpr hp),rfl⟩⟩ : U)
  have frac (x : B) : ∃ a u, ρ u ≠ 0 ∧ x * j u = j a := by
    obtain ⟨⟨z,y⟩,hy⟩ := IsLocalization.surj U x
    obtain ⟨s,hs,eq⟩ := Submonoid.mem_map.mp y.property
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨e p,e s,?_,?_⟩
    · rw [ev]; exact fun hz => hs (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    rw [loc,loc,eq]; exact hy
  obtain ⟨D,cot,all⟩ := smooth.2 _ ρ ontoρ
  obtain ⟨rank,F,ker,eq⟩ := exactJets e M onto ρ ev D cot
  obtain ⟨E,br,dist,free,supp⟩ := all B j r ji res units frac
  obtain ⟨L,lift,_,len,dvd⟩ := liftBranches M e.toRingHom onto ρ ev j units D F eq E br dist free
  rw [ker] at len
  refine ⟨rank,L,fun p hp => (lift p hp).1,len,bDom,?_,?_⟩
  · intro p hp
    change Prime (inc (π p))
    rw [← loc]
    exact (lift p hp).2
  have rp := radicalProduct (fun z hz => (br z hz).1) supp dvd
  rw [loc,show j (e.toRingHom L.prod) = inc (π L.prod) from loc L.prod] at rp
  exact rp

section ModelConstruction
variable (n : ℕ) (H : ℕ → Small K (dimQ q))

theorem sectionValue69 (i : ℕ) (hi : i / (dimQ q + 1) < n) :
    sectionAt (ordered (poly α q) n H) i =
      poly α q (H (i / (dimQ q + 1))) * column α q (i % (dimQ q + 1)) := by
  rw [sectionAt,ordered,List.getElem?_map,List.getElem?_range hi]
  rfl

theorem pivotValue (v : Pivot) (ha : v.1 < n) (hj : v.2 < dimQ q + 1) :
    sectionAt (ordered (poly α q) n H) (slot q v) =
      poly α q (H v.1) * column α q v.2 := by
  have hd : slot q v / (dimQ q + 1) = v.1 := by
    rw [slot,Nat.mul_comm,Nat.mul_add_div (Nat.succ_pos _),Nat.div_eq_of_lt hj,Nat.add_zero]
  rw [sectionValue69 n H _ (hd.symm ▸ ha),hd,slot,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

/-- Cancel in the common generic field. The cancelled factor need not be
a unit everywhere, so the localization is taken only on the primitive tuple. -/
theorem realization : Realization := by
  intro K k α q modif
  obtain ⟨n,G,regular,F,f,t,inj,charts⟩ := modif
  obtain ⟨g,H,ng,eq,span⟩ := normalize _ _ _ regular
  let L := ordered (poly α q) n H
  have len : L.length = n := by simp [L,ordered]
  have nz : t (poly α q g) ≠ 0 := (map_ne_zero_iff _ inj).mpr ng
  refine ⟨L,span,?_⟩
  intro v ha hj nw
  change v.1 < L.length at ha
  rw [len] at ha
  have pw := pivotValue (α := α) n H v ha hj
  change sectionAt L (slot q v) = _ at pw
  have raw : poly α q (G v.1) * column α q v.2 ≠ 0 := by
    apply (map_ne_zero_iff t inj).mp
    rw [eq _ ha,map_mul (poly α q),mul_assoc,← pw,map_mul]
    exact mul_ne_zero nz ((map_ne_zero_iff _ inj).mpr nw)
  obtain ⟨A,a,dom,alg,R,C',ι,pair,ii,co,row,col,strict⟩ := charts v ha hj raw
  let e := segre K n (dimQ q+1) R C'
  have onto := finiteSurjection ha hj pair
  have norm (i) (hi : i < n) :
      ι (R i) * t (poly α q (H v.1)) = t (poly α q (H i)) := by
    have r := row i hi
    rw [eq _ ha,eq i hi,map_mul,map_mul,map_mul,map_mul,mul_left_comm] at r
    exact mul_left_cancel₀ nz r
  dsimp only
  rw [len]
  refine ⟨RingHom.ker e.toRingHom,?_,smoothTransfer e onto _ strict⟩
  apply restriction e ι t _ _ _ ii inj nw
  · intro x
    rw [show e (C x) = _ from e.commutes x]
    exact co x
  intro i
  have lo := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr i.isLt
  have hi := Nat.mod_lt i.val (Nat.succ_pos (dimQ q))
  rw [pw,sectionValue69 n H _ lo]
  simp only [e,segre,aeval_X,map_mul]
  rw [mul_mul_mul_comm,norm _ lo,col _ hi]
end ModelConstruction

theorem transport : Transport := by
  intro r c
  constructor
  · intro g hr hp d k hl hk aw st req bad ns dim sp
    let o := observed req
    let := o.fld
    exact realization (r g hr hp d k hl hk aw st req bad ns dim sp)
  intro g hr hp t path j job i mem a op aw st req bad ns dim sp
  let o := observed req
  let := o.fld
  exact realization (c g hr hp t path j job i mem a op aw st req bad ns dim sp)

theorem target : Target :=
  ⟨normalize,finiteSurjection,restriction,smoothTransfer,realization,transport⟩

end R31Model69
end
