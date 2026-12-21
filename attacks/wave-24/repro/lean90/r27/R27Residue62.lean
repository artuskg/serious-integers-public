import R27Successor62
/-! Residue lifts, actual cutoffs and all finite jet algebras at a closed centre. -/
noncomputable section
namespace Origin62
namespace Residue
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Blowup60 IsLocalRing
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance] FiniteRing.ring FiniteRing.alg FiniteRing.fin Centre.field Centre.alg Centre.fin
set_option maxHeartbeats 1000000

variable {K A B : Type} [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
  [CommRing A] [CommRing B]

theorem lift [Algebra ℚ A] [Algebra ℚ B] (π : A →+* B)
    (onto : Function.Surjective π) (nil : IsNilpotent (RingHom.ker π)) (r : K →+* B) :
    ∃! s : K →+* A, π.comp s = r := by
  have := Algebra.FormallyEtale.of_isSeparable ℚ K
  let e := RingHom.quotientKerEquivOfSurjective onto
  let f := (e.symm.toRingHom.comp r).toRatAlgHom
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_lift _ nil f
  have eq : π.comp g.toRingHom = r := by
    ext z
    have h : Ideal.Quotient.mk _ (g z) = e.symm (r z) := DFunLike.congr_fun hg z
    exact (RingHom.quotientKerEquivOfSurjective_apply_mk onto (g z)).symm.trans
      ((congrArg e h).trans (e.apply_symm_apply _))
  refine ⟨_,eq,?_⟩
  intro t ht
  have same : t.toRatAlgHom = g := by
    apply Algebra.FormallyUnramified.ext _ nil
    intro z
    apply Ideal.Quotient.eq.mpr
    change π (t z - g z) = 0
    rw [map_sub,sub_eq_zero]
    exact DFunLike.congr_fun (ht.trans eq.symm) z
  exact congrArg AlgHom.toRingHom same

theorem cutoff [IsLocalRing A] (I : Ideal A) (h : I ≠ ⊤) [IsArtinianRing (A ⧸ I)] (k : ℕ) :
    ∃ L : ℕ, k ≤ L ∧ maximalIdeal A ^ L ≤ I := by
  obtain ⟨n,hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A ⧸ I)
  have e : (maximalIdeal A).map (Ideal.Quotient.mk I) = Ideal.jacobson ⊥ := by
    rw [← jacobson_eq_maximalIdeal I h, Ideal.map_jacobson_of_surjective
      Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]),Ideal.map_quotient_self]
  have m : (maximalIdeal A ^ n).map (Ideal.Quotient.mk I) = ⊥ := by
    rw [Ideal.map_pow,e]; exact hn
  refine ⟨max n k,le_max_right _ _,(Ideal.pow_le_pow_right (le_max_left n k)).trans ?_⟩
  have u := (Ideal.map_eq_bot_iff_le_ker _).mp m
  rwa [Ideal.mk_ker] at u

variable {f : BinaryPolynomial} {x : State f} (a : Centre x)

abbrev M := maximalIdeal (O a.pt)
abbrev I := idealAt x.Z a.pt

theorem actualCut : ∃ L : ℕ, a.k ≤ L ∧ M a ^ L ≤ I a := by
  have art : IsArtinianRing (O a.pt ⧸ I a) :=
    IsArtinianRing.of_finite ℚ (Successor.original a).A
  exact cutoff _ ((inMax x a.pt a.mem).trans_lt (maximalIdeal.isMaximal _).lt_top).ne _

def rational : ℚ →+* O a.pt :=
  (x.G.X.presheaf.germ ⊤ a.pt trivial).hom.comp
    (x.G.π.appTop.hom.comp (Scheme.ΓSpecIso (.of ℚ)).inv.hom)

abbrev reduction {J : Ideal (O a.pt)} (le : J ≤ M a) := Ideal.Quotient.factor le
abbrev specified : a.K →+* (O a.pt ⧸ M a) := a.residue.toRingHom

theorem localLift {J : Ideal (O a.pt)} (le : J ≤ M a) {D : ℕ} (lo : M a ^ D ≤ J) :
    ∃! s : a.K →+* (O a.pt ⧸ J), (reduction a le).comp s = specified a := by
  let := (rational a).toAlgebra
  refine lift _ (Ideal.Quotient.factor_surjective le) ?_ _
  exact ⟨D,show RingHom.ker (Ideal.Quotient.factor le) ^ D = ⊥ by
    rw [Ideal.Quotient.factor_ker,← Ideal.map_pow,Ideal.map_eq_bot_iff_le_ker,Ideal.mk_ker]
    exact lo⟩

theorem compatible {J T : Ideal (O a.pt)} (p : J ≤ T) (le : T ≤ M a)
    {D : ℕ} (lo : M a ^ D ≤ J) {u : a.K →+* (O a.pt ⧸ J)} {v : a.K →+* (O a.pt ⧸ T)}
    (hu : (reduction a (p.trans le)).comp u = specified a)
    (hv : (reduction a le).comp v = specified a) :
    (Ideal.Quotient.factor p).comp u = v := by
  apply (localLift a le (lo.trans p)).unique _ hv
  rw [← RingHom.comp_assoc,reduction,Ideal.Quotient.factor_comp]
  exact hu

theorem coefficients (D : ℕ) (h : 0 < D) :
    ∃! s : a.K →+* (O a.pt ⧸ M a ^ D),
      (reduction a (Ideal.pow_le_self h.ne')).comp s = a.residue.toRingHom :=
  localLift a _ le_rfl

theorem common :
    ∃ L : ℕ, a.k ≤ L ∧ M a ^ L ≤ I a ∧
      ∃! s : a.K →+* (O a.pt ⧸ I a),
        (reduction a (inMax x a.pt a.mem)).comp s = a.residue.toRingHom := by
  obtain ⟨L,k,lo⟩ := actualCut a
  exact ⟨L,k,lo,localLift a _ lo⟩

/-- Approximate coefficients, leaving only terms of degree at least n. -/
theorem approximate {ι : Type} [Finite ι] (J : Ideal B) (π : A →+* B) (z : ι → A)
    (span : J = Ideal.span (Set.range (π ∘ z)))
    (base : ∀ b : B, ∃ a, b - π a ∈ J) (n : ℕ) (b : B) : ∃ a, b - π a ∈ J^n := by
  classical
  let _ := Fintype.ofFinite ι
  induction n generalizing b with
  | zero => exact ⟨0,by simp [Ideal.one_eq_top]⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := base b
    rw [span] at ha
    obtain ⟨r,hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
    choose s hs using fun i => ih (r i)
    refine ⟨a + ∑ i, s i * z i,?_⟩
    rw [map_add,sub_add_eq_sub_sub,← hr,map_sum,← Finset.sum_sub_distrib,pow_succ]
    apply Ideal.sum_mem
    intro i _
    rw [map_mul,Function.comp_apply,← sub_mul]
    exact Ideal.mul_mem_mul (hs i) (show π (z i) ∈ J by
      rw [span]; exact Ideal.subset_span ⟨i,rfl⟩)

theorem onto {ι : Type} [Finite ι] (J : Ideal B) (π : A →+* B) (z : ι → A)
    (span : J = Ideal.span (Set.range (π ∘ z)))
    (base : ∀ b : B, ∃ a, b - π a ∈ J) (nil : IsNilpotent J) : Function.Surjective π := by
  obtain ⟨n,h⟩ := nil
  intro b
  obtain ⟨a,ha⟩ := approximate J π z span base n b
  rw [h] at ha
  exact ⟨a,(sub_eq_zero.mp ha).symm⟩

variable {ι : Type} [Finite ι]
open MvPolynomial

abbrev vars (K ι : Type) [Field K] := Ideal.span (Set.range (X : ι → MvPolynomial ι K))

theorem expansion (z : ι → O a.pt) (hz : M a = Ideal.span (Set.range z))
    (D : ℕ) (h : 0 < D) {s : a.K →+* (O a.pt ⧸ M a ^ D)}
    (hs : (reduction a (Ideal.pow_le_self h.ne')).comp s = a.residue.toRingHom) :
    let e := eval₂Hom s (Ideal.Quotient.mk (M a ^ D) ∘ z)
    Function.Surjective e ∧ vars a.K ι ^ D ≤ RingHom.ker e := by
  intro e
  let r := reduction a (Ideal.pow_le_self h.ne')
  let J := RingHom.ker r
  have nil : J^D = ⊥ := by
    unfold J r reduction
    rw [Ideal.Quotient.factor_ker,← Ideal.map_pow,Ideal.map_quotient_self]
  have eg : e ∘ X = Ideal.Quotient.mk (M a ^ D) ∘ z := funext (eval₂Hom_X' _ _)
  have sp : J = (vars a.K ι).map e := by
    unfold J r reduction vars
    rw [Ideal.Quotient.factor_ker,Ideal.map_span,← Set.range_comp,eg,Set.range_comp]
    exact congrArg (Ideal.map _) hz |>.trans (Ideal.map_span _ _)
  refine ⟨onto J e X ?_ ?_ ⟨D,nil⟩,?_⟩
  · rw [sp,vars,Ideal.map_span,Set.range_comp]
  · intro b
    obtain ⟨k,hk⟩ := a.residue.surjective (r b)
    refine ⟨C k,show r (b - e (C k)) = 0 from ?_⟩
    rw [map_sub,sub_eq_zero,show e (C k) = s k from eval₂Hom_C ..]
    exact hk.symm.trans (DFunLike.congr_fun hs k).symm
  · rw [← Ideal.map_eq_bot_iff_le_ker,Ideal.map_pow,← sp,nil]

variable [IsLocalRing A]

omit [Finite ι] in
theorem independent (z : ι → maximalIdeal A) (li : LinearIndependent (ResidueField A)
    (fun i => (maximalIdeal A).toCotangent (z i))) [Fintype ι]
    (c : ι → A) (h : ∑ i, c i * (z i : A) ∈ maximalIdeal A ^ 2) (i : ι) :
    c i ∈ maximalIdeal A := by
  have t : (maximalIdeal A).toCotangent (∑ i, c i • z i) = 0 := by
    rw [Ideal.toCotangent_eq_zero,Submodule.coe_sum]
    exact h
  rw [map_sum] at t
  apply (residue_eq_zero_iff _).mp
  apply (Fintype.linearIndependent_iff.mp li (fun j => residue A (c j)) _ i)
  simp only [map_smul] at t
  exact t

theorem small (z : ι → maximalIdeal A) (li : LinearIndependent (ResidueField A)
    (fun i => (maximalIdeal A).toCotangent (z i)))
    {D : ℕ} (h : 0 < D) (y : ι → B) (N : Ideal B) (sp : N = Ideal.span (Set.range y))
    (nil : N^D = ⊥) (π : B →+* (A ⧸ maximalIdeal A ^ D))
    (py : ∀ i, π (y i) = Ideal.Quotient.mk _ (z i : A))
    (hn : RingHom.ker ((Ideal.Quotient.factor (Ideal.pow_le_self h.ne')).comp π) = N) :
    RingHom.ker π ≤ N^2 := by
  classical
  let _ := Fintype.ofFinite ι
  intro b hb
  have bn : b ∈ N := by
    rw [← hn,RingHom.mem_ker,RingHom.comp_apply,show π b = 0 from hb,map_zero]
  by_cases hd : D = 1
  · rw [hd,pow_one] at nil
    rw [nil] at bn
    exact (show b = 0 from bn) ▸ (Ideal.zero_mem _)
  rw [sp] at bn
  obtain ⟨u,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp bn
  choose c hc using fun i => Ideal.Quotient.mk_surjective (π (u i))
  have hh : ∑ i, c i * (z i : A) ∈ maximalIdeal A ^ 2 := by
    apply Ideal.pow_le_pow_right (by omega : 2 ≤ D)
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sum]
    rw [RingHom.mem_ker,map_sum] at hb
    simpa only [map_mul,hc,py] using hb
  rw [sq]
  apply Ideal.sum_mem
  intro i _
  refine Ideal.mul_mem_mul ?_ (show y i ∈ N by rw [sp]; exact Ideal.subset_span ⟨i,rfl⟩)
  rw [← hn,RingHom.mem_ker,RingHom.comp_apply,← hc,Ideal.Quotient.factor_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (independent z li c hh i)

/-- Smooth lifting splits the presentation. Its kernel in degree one vanishes by
    cotangent independence. Nakayama then forces the lift to be onto. -/
theorem split [Algebra ℚ A] [Algebra ℚ B] [Algebra.FormallySmooth ℚ A]
    (z : ι → maximalIdeal A) (hz : maximalIdeal A = Ideal.span (Set.range fun i => (z i : A)))
    (li : LinearIndependent (ResidueField A) (fun i => (maximalIdeal A).toCotangent (z i)))
    {D : ℕ} (h : 0 < D) (y : ι → B) (N : Ideal B) (sp : N = Ideal.span (Set.range y))
    (nil : N^D = ⊥) (π : B →+* (A ⧸ maximalIdeal A ^ D)) (sur : Function.Surjective π)
    (py : ∀ i, π (y i) = Ideal.Quotient.mk _ (z i : A))
    (hn : RingHom.ker ((Ideal.Quotient.factor (Ideal.pow_le_self h.ne')).comp π) = N) :
    Function.Injective π := by
  let m := maximalIdeal A
  let q := Ideal.Quotient.mk (m ^ D)
  let r := (Ideal.Quotient.factor (show m ^ D ≤ m from Ideal.pow_le_self h.ne')).comp π
  have kn := small z li h y N sp nil π py hn
  have nk : IsNilpotent (RingHom.ker π) :=
    ⟨D,bot_unique ((pow_le_pow_left' (kn.trans (Ideal.pow_le_self (by decide))) D).trans nil.le)⟩
  let l := Algebra.FormallySmooth.liftOfSurjective q.toRatAlgHom π.toRatAlgHom sur nk
  let t := l.toRingHom
  have put (v : A) : π (t v) = q v :=
    DFunLike.congr_fun (Algebra.FormallySmooth.comp_liftOfSurjective
      q.toRatAlgHom π.toRatAlgHom sur nk) v
  have eq (v : A) : r (t v) = Ideal.Quotient.mk m v := by
    rw [show r (t v) = _ from RingHom.comp_apply _ _ _,put]
    exact Ideal.Quotient.factor_mk _ _
  have loc : m.map t ≤ N := by
    rw [← hn,Ideal.map_le_iff_le_comap]
    intro v hv
    exact (RingHom.mem_ker).mpr ((eq v).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hv))
  have gen : N = m.map t := by
    refine le_antisymm ?_ loc
    have fg : N.FG := sp.symm ▸ (Submodule.fg_span (Set.finite_range y))
    have rad : N ≤ (⊥ : Ideal B).jacobson := by
      apply le_trans _ Ideal.radical_le_jacobson
      exact fun b hb => ⟨D,nil ▸ Ideal.pow_mem_pow hb D⟩
    apply Submodule.le_of_le_smul_of_le_jacobson_bot fg rad
    rw [sp]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have mem : y i - t (z i) ∈ N^2 := kn (RingHom.mem_ker.mpr (by rw [map_sub,py,put]; exact sub_self _))
    rw [sq,sp] at mem
    exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_map_of_mem _ (z i).property,_,mem,by abel⟩
  have all : Function.Surjective t := by
    apply onto N t (fun i => (z i : A)) _ _ ⟨D,nil⟩
    · rw [gen,show m = _ from hz,Ideal.map_span,Set.range_comp]
    intro b
    obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (r b)
    refine ⟨v,?_⟩
    rw [← hn,RingHom.mem_ker]
    change r (b - t v) = 0
    rw [map_sub,eq,hv,sub_self]
  have zero : m^D ≤ RingHom.ker t := by
    rw [← Ideal.map_eq_bot_iff_le_ker,Ideal.map_pow,← gen,nil]
  rintro b c he
  obtain ⟨u,rfl⟩ := all b
  obtain ⟨v,rfl⟩ := all c
  rw [put,put] at he
  rw [← sub_eq_zero,← map_sub]
  exact zero (Ideal.Quotient.eq.mp he)

theorem smooth : ∃ u : ℚ →+* O a.pt, u.FormallySmooth := by
  obtain ⟨U,hU,hp,_⟩ := exists_isAffineOpen_mem_and_subset
    (show a.pt ∈ (⊤ : x.G.X.Opens) from trivial)
  let _ := x.G.smooth
  let f := (Scheme.ΓSpecIso (.of ℚ)).inv.hom
  have hf : f.FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.bijective
  have hg := (Smooth.smooth_appLE x.G.π (isAffineOpen_top _) hU (by simp)).formallySmooth
  let w : ↥U := ⟨a.pt,hp⟩
  let _ := (x.G.X.presheaf.germ U w.val w.property).hom.toAlgebra
  let _ := hU.isLocalization_stalk w
  have h : (algebraMap Γ(x.G.X,U) (O w.val)).FormallySmooth :=
    RingHom.formallySmooth_algebraMap.mpr
      (Algebra.FormallySmooth.of_isLocalization (hU.primeIdealOf w).asIdeal.primeCompl)
  exact ⟨_,(hf.comp hg).comp h⟩

omit [Finite ι] [Algebra ℚ K] [Module.Finite ℚ K] in
theorem varIdeal {R : Type} [CommRing R] (w : MvPolynomial ι K →+* B) (hw : Function.Surjective w)
    (v : B →+* R) (zero : ∀ i, v (w (X i)) = 0)
    (faith : ∀ k : K, v (w (C k)) = 0 → k = 0) :
    RingHom.ker v = (vars K ι).map w := by
  let N := (vars K ι).map w
  have le : N ≤ RingHom.ker v := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact zero i
  refine le_antisymm ?_ le
  intro r hr
  obtain ⟨p,rfl⟩ := hw r
  have hf (p : MvPolynomial ι K) : ∃ k, w p - w (C k) ∈ N := by
    induction p using MvPolynomial.induction_on with
    | C k => exact ⟨k,by rw [sub_self]; exact N.zero_mem⟩
    | add p q hp hq =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hq
      exact ⟨a+b,by rw [map_add,map_add,map_add,add_sub_add_comm]; exact N.add_mem ha hb⟩
    | mul_X p i _ =>
      refine ⟨0,?_⟩
      rw [map_zero,map_zero,sub_zero,map_mul]
      exact N.mul_mem_left _ (Ideal.mem_map_of_mem w (Ideal.subset_span ⟨i,rfl⟩))
  obtain ⟨k,hk⟩ := hf p
  have e := RingHom.mem_ker.mp (le hk)
  rw [map_sub,sub_eq_zero,RingHom.mem_ker.mp hr] at e
  rw [faith k e.symm,map_zero,map_zero,sub_zero] at hk
  exact hk

theorem exactExpansion (z : ι → M a) (hz : M a = Ideal.span (Set.range fun i => (z i : O a.pt)))
    (li : LinearIndependent (ResidueField (O a.pt)) (fun i => (M a).toCotangent (z i)))
    (D : ℕ) (h : 0 < D) {s : a.K →+* (O a.pt ⧸ M a ^ D)}
    (hs : (reduction a (Ideal.pow_le_self h.ne')).comp s = a.residue.toRingHom) :
    let e := eval₂Hom s (Ideal.Quotient.mk (M a ^ D) ∘ fun i => (z i : O a.pt))
    Function.Surjective e ∧ RingHom.ker e = vars a.K ι ^ D := by
  intro e
  obtain ⟨sur,le⟩ := expansion a _ hz D h hs
  let T := vars a.K ι
  let w := Ideal.Quotient.mk (T ^ D)
  let y : ι → MvPolynomial ι a.K ⧸ T ^ D := w ∘ X
  let N := T.map w
  let π := Ideal.Quotient.lift (T ^ D) e le
  have eq (p : MvPolynomial ι a.K) : π (w p) = e p := Ideal.Quotient.lift_mk _ _ _
  have py (i : ι) : π (y i) = Ideal.Quotient.mk _ (z i : O a.pt) :=
    (eq (X i)).trans (eval₂Hom_X' _ _ i)
  have sp : N = Ideal.span (Set.range y) := by
    rw [show N = _ from Ideal.map_span w (Set.range X),Set.range_comp]
  have nil : N ^ D = ⊥ := by
    rw [show N = _ from rfl,← Ideal.map_pow]; exact Ideal.map_quotient_self _
  have ontoπ : Function.Surjective π := by
    intro t
    obtain ⟨b,rfl⟩ := sur t
    exact ⟨w b,eq b⟩
  let r := reduction a (Ideal.pow_le_self h.ne')
  have hn : RingHom.ker (r.comp π) = N := by
    apply varIdeal w Ideal.Quotient.mk_surjective
    · intro i
      rw [RingHom.comp_apply,show π (w (X i)) = _ from py i]
      exact (Ideal.Quotient.factor_mk _ _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (z i).property)
    · intro k hk
      rw [RingHom.comp_apply,eq,show e (C k) = _ from eval₂Hom_C ..] at hk
      exact a.residue.injective ((DFunLike.congr_fun hs k).symm.trans (hk.trans (map_zero _).symm))
  obtain ⟨u,hu⟩ := smooth a
  let _ := u.toAlgebra
  let _ := hu.toAlgebra
  have inj := split z hz li h y N sp nil π ontoπ py hn
  refine ⟨sur,le_antisymm ?_ le⟩
  intro b hb
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact inj ((eq b).trans ((RingHom.mem_ker.mp hb).trans (map_zero π).symm))

theorem tangent [IsNoetherianRing A] (z : ι → maximalIdeal A)
    (hz : maximalIdeal A = Ideal.span (Set.range fun i => (z i : A)))
    (d : ringKrullDim A = (Nat.card ι : WithBot ℕ∞)) :
    LinearIndependent (ResidueField A) (fun i => (maximalIdeal A).toCotangent (z i)) := by
  classical
  let _ := Fintype.ofFinite ι
  apply linearIndependent_of_top_le_span_of_card_le_finrank
  · have h : Submodule.span A (Set.range z) = ⊤ := by
      apply Submodule.map_injective_of_injective (maximalIdeal A).subtype_injective
      rw [Submodule.map_span,Submodule.map_subtype_top,← Set.range_comp]
      exact hz.symm
    exact (CotangentSpace.span_image_eq_top_iff.mpr h |>.symm.le).trans
      (by rw [← Set.range_comp]; exact le_rfl)
  have l := ringKrullDim_le_spanFinrank_maximalIdeal A
  rw [d,Nat.card_eq_fintype_card,spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at l
  exact_mod_cast l

def coeff (D : ℕ) (h : 0 < D) := Classical.choose (coefficients a D h)
theorem coeffSpec (D : ℕ) (h : 0 < D) :
    (reduction a (Ideal.pow_le_self h.ne')).comp (coeff a D h) = a.residue.toRingHom :=
  (Classical.choose_spec (coefficients a D h)).1

abbrev evaluate (z : ι → O a.pt) (D : ℕ) (h : 0 < D) :=
  eval₂Hom (coeff a D h) (Ideal.Quotient.mk (M a ^ D) ∘ z)

omit [Finite ι] in
theorem restrict (z : ι → O a.pt) {D E : ℕ} (h : 0 < E) (p : E ≤ D) :
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right p)).comp (evaluate a z D (h.trans_le p)) =
      evaluate a z E h := by
  have eq := compatible a (Ideal.pow_le_pow_right p) (Ideal.pow_le_self h.ne')
    le_rfl (coeffSpec a D (h.trans_le p)) (coeffSpec a E h)
  apply MvPolynomial.ringHom_ext
  · intro k
    simp only [RingHom.comp_apply,evaluate,eval₂Hom_C]
    exact DFunLike.congr_fun eq k
  intro i
  simp only [RingHom.comp_apply,evaluate,eval₂Hom_X',Function.comp_apply,Ideal.Quotient.factor_mk]

theorem coordinates :
    ∃ (ι : Type) (_ : Finite ι) (z : ι → O a.pt), Function.Injective z ∧
      M a = Ideal.span (Set.range z) ∧ ringKrullDim (O a.pt) = (Nat.card ι : WithBot ℕ∞) ∧
      (∃ (n : ℕ) (i : Fin n → ι), Function.Injective i ∧
       idealAt (vanishing (Set.range x.G.base.ι)ᶜ) a.pt = Ideal.span {∏ j, z (i j)}) ∧
      ∀ (D : ℕ) (h : 0 < D),
        (Function.Surjective (evaluate a z D h) ∧ RingHom.ker (evaluate a z D h) = vars a.K ι ^ D) ∧
        ∃ e : (MvPolynomial ι a.K ⧸ vars a.K ι ^ D) ≃+* (O a.pt ⧸ M a ^ D),
          ∀ p, e (Ideal.Quotient.mk _ p) = evaluate a z D h p := by
  have := x.G.proper
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  obtain ⟨ι,fin,z,hi,hz,d,b⟩ := x.snc a.pt
  refine ⟨ι,fin,z,hi,hz,d,b,?_⟩
  intro D h
  let w : ι → M a := fun i => ⟨z i,hz.ge (Ideal.subset_span ⟨i,rfl⟩)⟩
  have li := tangent w hz d
  obtain ⟨sur,eq⟩ := exactExpansion a w hz li D h (coeffSpec a D h)
  refine ⟨⟨sur,eq⟩,(Ideal.quotEquivOfEq eq.symm).trans (RingHom.quotientKerEquivOfSurjective sur),?_⟩
  intro p
  rw [RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,RingHom.quotientKerEquivOfSurjective_apply_mk]

end Residue
end Origin62
