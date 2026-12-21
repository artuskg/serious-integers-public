import R27Residue62
/-! Dimension at the actual closed centre, two-parameter jets and the full old block. -/
noncomputable section
namespace Origin62
namespace Point
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Blowup60 MvPolynomial
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Centre.field Centre.alg Centre.fin
set_option maxHeartbeats 1600000

variable {n : ℕ}
abbrev P (n : ℕ) := MvPolynomial (Fin n) ℚ

theorem openVariable {K : Type} [Field K] [Algebra ℚ K]
    (i : Fin n) (f : P n →ₐ[ℚ] Polynomial K) (h : f (X i) = Polynomial.X)
    (p : Polynomial ℚ) (hp : p ≠ 0) :
    f (Polynomial.aeval (X i) p) ≠ 0 := by
  rw [← Polynomial.aeval_algHom_apply,h,← Polynomial.aeval_map_algebraMap K,Polynomial.aeval_X_left_apply]
  exact (Polynomial.map_ne_zero hp)

/-- Let one variable vary over the residue field while the others are held fixed.
    A second variable gives a nonzero relation in the intermediate prime. -/
theorem height (hn : 2 ≤ n) (J : Ideal (P n)) [J.IsMaximal] : 2 ≤ J.height := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : j ≠ i := by intro h; have := congrArg Fin.val h; contradiction
  let K := P n ⧸ J
  let _ := Ideal.Quotient.field J
  let r : P n →ₐ[ℚ] K := Ideal.Quotient.mkₐ ℚ J
  have fin : Module.Finite ℚ K :=
    RingHom.finite_algebraMap.mp (RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr
      (RingHom.finiteType_algebraMap.mpr (inferInstanceAs (Algebra.FiniteType ℚ K))))
  let g : P n →ₐ[ℚ] Polynomial K :=
    aeval fun t => if t = i then Polynomial.X else Polynomial.C (r (X t))
  have gi : g (X i) = Polynomial.X := by simp [g]
  have gj : g (X j) = Polynomial.C (r (X j)) := by simp [g,ne]
  let e := Polynomial.aeval (R := K) (r (X i))
  have ev : (e.restrictScalars ℚ).comp g = r := by
    ext t
    by_cases ht : t = i
    · subst t; simp [gi,e]
    simp [g,ht,e]
  let Q := RingHom.ker g
  have prime : Q.IsPrime := RingHom.ker_isPrime _
  let p (l : Fin n) := minpoly ℚ (r (X l))
  have hp (l : Fin n) : p l ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  have mp (l : Fin n) : Polynomial.aeval (X l) (p l) ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change r _ = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact minpoly.aeval _ _
  have hj : ⊥ < Q := by
    apply bot_lt_iff_ne_bot.mpr
    intro he
    have mem : Polynomial.aeval (X j) (p j) ∈ Q := by
      apply RingHom.mem_ker.mpr
      change g _ = 0
      rw [← Polynomial.aeval_algHom_apply,gj]
      have z := Polynomial.aeval_algHom_apply (Polynomial.CAlgHom (R := K) |>.restrictScalars ℚ)
        (r (X j)) (p j)
      exact z.trans (by rw [show Polynomial.aeval (r (X j)) (p j) = 0 from minpoly.aeval _ _,map_zero])
    let u : P n →ₐ[ℚ] Polynomial K := aeval fun _ => Polynomial.X
    rw [he] at mem
    exact openVariable j u (aeval_X _ _) _ (hp j) ((congrArg u (show _ = 0 from mem)).trans (map_zero _))
  have hi : Q < J := by
    apply lt_of_le_not_ge
    · intro t ht
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change r t = 0
      rw [← ev,AlgHom.comp_apply,show g t = 0 from ht,map_zero]
    intro h
    exact openVariable i g gi _ (hp i) (h (mp i))
  have a := Ideal.height_add_one_le_of_lt_of_isPrime hj
  have b := Ideal.height_add_one_le_of_lt_of_isPrime hi
  exact (show (2 : ℕ∞) ≤ (⊥ : Ideal (P n)).height + 1 + 1 by rw [Ideal.height_bot]; norm_num).trans
    ((add_le_add_left a _).trans b)

variable {R F : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]
  [Field F] [Algebra R F] [IsFractionRing R F]

theorem number (j : BinaryPolynomial →+* F) (hj : Function.Injective j)
    (g : P n →ₐ[ℚ] R) (inj : Function.Injective g) (fin : g.Finite) : 2 ≤ n := by
  let a : Algebra ℚ F := ((algebraMap R F).comp (algebraMap ℚ R)).toAlgebra
  have tw : IsScalarTower ℚ R F := IsScalarTower.of_algebraMap_eq' rfl
  let t : P n →ₐ[ℚ] F := (IsScalarTower.toAlgHom ℚ R F).comp g
  let v := t ∘ X
  let S := Algebra.adjoin ℚ (Set.range v)
  have mem (p : P n) : t p ∈ S := by
    unfold S v
    rw [Algebra.adjoin_range_eq_range_aeval,← MvPolynomial.aeval_unique t]
    exact ⟨p,rfl⟩
  let b := g.toRingHom.toAlgebra
  let c := t.toRingHom.toAlgebra
  have tt : IsScalarTower (P n) R F := IsScalarTower.of_algebraMap_eq' rfl
  have mf : Module.Finite (P n) R := fin
  have ig := Algebra.IsIntegral.of_finite (P n) R
  have af := IsLocalization.isAlgebraic F (nonZeroDivisors R)
  have ag := Algebra.IsAlgebraic.trans (P n) R F
  let q := t.codRestrict S mem
  let d := q.toRingHom.toAlgebra
  have ts : IsScalarTower (P n) S F := IsScalarTower.of_algebraMap_eq' rfl
  have hq : Function.Injective (algebraMap (P n) S) :=
    fun _ _ h => inj (IsFractionRing.injective R F (congrArg Subtype.val h))
  have alg : Algebra.IsAlgebraic S F := Algebra.isAlgebraic_def.mpr fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := P n) x).extendScalars hq
  let w := j.toRatAlgHom
  have he := (trdeg_le_of_injective w hj).trans
    ((Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ (Set.range v)).trans Cardinal.mk_range_le)
  simpa [BinaryPolynomial,MvPolynomial.trdeg_of_isDomain] using he

theorem goingDown [IsNoetherianRing R] [Algebra.FiniteType ℚ R] (j : BinaryPolynomial →+* F)
    (hj : Function.Injective j) (J : Ideal R) [J.IsMaximal] : 2 ≤ J.height := by
  obtain ⟨s,g,inj,fin⟩ := exists_finite_inj_algHom_of_fg ℚ R
  have hn : 2 ≤ s := number j hj g inj fin
  let a := g.toRingHom.toAlgebra
  have mf : Module.Finite (P s) R := fin
  have ig := Algebra.IsIntegral.of_finite (P s) R
  have faith : FaithfulSMul (P s) R := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  let I := J.under (P s)
  have mx : I.IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap (P s) R)
      (fun x => Algebra.IsIntegral.isIntegral x) J
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown I J]
  exact (height hn I).trans le_self_add

variable {f : BinaryPolynomial} {x : State f} (a : Centre x)

attribute [local instance] Seat59.IntegralPlane.integral

theorem plane : ∃ j : BinaryPolynomial →+* x.G.X.functionField, Function.Injective j := by
  let _ := x.G.integral
  let i : sp BinaryPolynomial ⟶ x.G.X := x.G.base.ι
  have hi : IsOpenImmersion i := x.G.base.openPlane
  let U := i ''ᵁ ⊤
  have ne : Nonempty U := by
    obtain ⟨z⟩ := (inferInstance : Nonempty (PrimeSpectrum BinaryPolynomial))
    exact ⟨⟨i z,z,trivial,rfl⟩⟩
  let e := (Scheme.ΓSpecIso (.of BinaryPolynomial)).symm.commRingCatIsoToRingEquiv.trans
    (i.appIso ⊤).symm.commRingCatIsoToRingEquiv
  exact ⟨(x.G.X.germToFunctionField U).hom.comp e.toRingHom,
    (x.G.X.germToFunctionField_injective U).comp e.injective⟩

theorem dimension : ringKrullDim (O a.pt) = 2 := by
  have dim := x.dim
  rw [dimStalk] at dim
  refine le_antisymm (le_iSup_of_le a.pt le_rfl |>.trans dim.le) ?_
  let _ := x.G.integral
  let _ := x.G.proper
  obtain ⟨U,hU,hp,_⟩ := exists_isAffineOpen_mem_and_subset
    (show a.pt ∈ (⊤ : x.G.X.Opens) from trivial)
  let y : ↥U := ⟨a.pt,hp⟩
  have ne : Nonempty U := ⟨y⟩
  have frac := functionField_isFractionRing_of_isAffineOpen x.G.X U hU
  let t := (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv
  have ft := (LocallyOfFiniteType.finiteType_appLE x.G.π
    (isAffineOpen_top _) hU (by simp)).comp (RingHom.FiniteType.of_surjective t.toRingHom t.surjective)
  let _ := ((x.G.π.appLE ⊤ U (by simp)).hom.comp t.toRingHom).toAlgebra
  have fg : Algebra.FiniteType ℚ Γ(x.G.X,U) := ft
  have cl : IsClosed ({hU.primeIdealOf y} : Set (PrimeSpectrum Γ(x.G.X,U))) := by
    have e : hU.fromSpec ⁻¹' {a.pt} = {hU.primeIdealOf y} := by
      ext u
      change hU.fromSpec u = a.pt ↔ u = hU.primeIdealOf y
      exact ⟨fun m => hU.fromSpec.isOpenEmbedding.injective (m.trans (hU.fromSpec_primeIdealOf y).symm),
        fun m => (congrArg (⇑hU.fromSpec) m).trans (hU.fromSpec_primeIdealOf y)⟩
    change IsClosed ({hU.primeIdealOf y} : Set ↥(Spec Γ(x.G.X,U)))
    rw [← e]
    exact (x.closed a.pt a.mem).preimage hU.fromSpec.continuous
  have mx := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp cl
  obtain ⟨j,hj⟩ := plane (x := x)
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  have noeth : IsNoetherianRing Γ(x.G.X,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  have low := goingDown j hj (hU.primeIdealOf y).asIdeal
  let _ := (x.G.X.presheaf.germ U y.val y.property).hom.toAlgebra
  have _ := hU.isLocalization_stalk y
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf y).asIdeal (O y.val)]
  exact WithBot.coe_le_coe.mpr low

open Residue

theorem system :
    ∃ z : Fin 2 → O a.pt, Function.Injective z ∧ M a = Ideal.span (Set.range z) ∧
      (∃ (n : ℕ) (i : Fin n → Fin 2), Function.Injective i ∧
        idealAt (vanishing (Set.range x.G.base.ι)ᶜ) a.pt = Ideal.span {∏ j, z (i j)}) ∧
      ∀ (D : ℕ) (h : 0 < D),
        (Function.Surjective (evaluate a z D h) ∧ RingHom.ker (evaluate a z D h) = vars a.K (Fin 2) ^ D) ∧
        ∃ e : (Bi a.K ⧸ vars a.K (Fin 2) ^ D) ≃+* (O a.pt ⧸ M a ^ D),
          ∀ p, e (Ideal.Quotient.mk _ p) = evaluate a z D h p := by
  classical
  have := x.G.proper
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  obtain ⟨ι,fin,u,hi,hu,d,n,i,ii,bd⟩ := x.snc a.pt
  let _ := Fintype.ofFinite ι
  have card : Fintype.card ι = 2 := by
    have eq : (Nat.card ι : WithBot ℕ∞) = 2 := d.symm.trans (dimension a)
    rw [Nat.card_eq_fintype_card] at eq
    exact_mod_cast eq
  let e := Fintype.equivFinOfCardEq card
  let z : Fin 2 → O a.pt := fun i => u (e.symm i)
  have hz : M a = Ideal.span (Set.range z) :=
    hu.trans (congrArg Ideal.span (e.symm.surjective.range_comp u).symm)
  refine ⟨z,hi.comp e.symm.injective,hz,⟨n,e ∘ i,e.injective.comp ii,?_⟩,?_⟩
  · simp only [Function.comp_apply,z,Equiv.symm_apply_apply]; exact bd
  intro D h
  let w : Fin 2 → M a := fun i => ⟨z i,hz.ge (Ideal.subset_span ⟨i,rfl⟩)⟩
  have di : ringKrullDim (O a.pt) = (Nat.card (Fin 2) : WithBot ℕ∞) := by
    rw [dimension a]; norm_num
  obtain ⟨sur,eq⟩ := exactExpansion a w hz (tangent w hz di) D h (coeffSpec a D h)
  refine ⟨⟨sur,eq⟩,(Ideal.quotEquivOfEq eq.symm).trans (RingHom.quotientKerEquivOfSurjective sur),?_⟩
  intro p
  rw [RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,RingHom.quotientKerEquivOfSurjective_apply_mk]

attribute [local instance] FiniteRing.ring FiniteRing.alg FiniteRing.fin

abbrev jetIdeal (L : ℕ) (p : Fin 2 → Bi a.K) :=
  vars a.K (Fin 2) ^ (L+1) ⊔ Ideal.span (Set.range p)

theorem affected :
    ∃ (L : ℕ) (z : Fin 2 → O a.pt),
      a.k ≤ L ∧ M a ^ L ≤ I a ∧ M a = Ideal.span (Set.range z) ∧
      (∃ (n : ℕ) (i : Fin n → Fin 2), Function.Injective i ∧
        idealAt (vanishing (Set.range x.G.base.ι)ᶜ) a.pt = Ideal.span {∏ j, z (i j)}) ∧
      ∀ b : stalk x.L a.pt ≃ₗ[O a.pt] O a.pt,
      ∃ p : Fin 2 → Bi a.K,
        let e := evaluate a z (L+1) (Nat.succ_pos _)
        (∀ i, e (p i) = Ideal.Quotient.mk _ (b (germ x.L (x.s i) _ trivial))) ∧
        ∃ l : Bi a.K →+* (O a.pt ⧸ I a),
          (∀ t r, e t = Ideal.Quotient.mk _ r → l t = Ideal.Quotient.mk _ r) ∧
          Function.Surjective l ∧ RingHom.ker l = jetIdeal a L p ∧
          Nonempty (x.base.A ≃ₐ[ℚ] (Bi a.K ⧸ jetIdeal a L p) × (Successor.untouched a).A) := by
  obtain ⟨L,k,cut⟩ := actualCut a
  obtain ⟨z,_,hz,bd,all⟩ := system a
  refine ⟨L,z,k,cut,hz,bd,?_⟩
  intro b
  let e := evaluate a z (L+1) (Nat.succ_pos _)
  obtain ⟨sur,ker⟩ := (all (L+1) (Nat.succ_pos _)).1
  let r := fun i => b (germ x.L (x.s i) a.pt trivial)
  let q := Ideal.Quotient.mk (M a ^ (L+1))
  choose p hp using fun i => sur (q (r i))
  have h : M a ^ (L+1) ≤ I a := (Ideal.pow_le_pow_right (Nat.le_succ L)).trans cut
  let l := (Ideal.Quotient.factor h).comp e
  have hl : Function.Surjective l := (Ideal.Quotient.factor_surjective h).comp sur
  have eq : RingHom.ker l = jetIdeal a L p := by
    change Ideal.comap e (RingHom.ker (Ideal.Quotient.factor h)) = _
    have gi : I a = Ideal.span (Set.range r) := Successor.allFrames x a.pt b
    have img : (I a).map q = (Ideal.span (Set.range p)).map e := by
      rw [gi,Ideal.map_span,Ideal.map_span,← Set.range_comp,← Set.range_comp,
        show e ∘ p = q ∘ r from funext hp]
    rw [Ideal.Quotient.factor_ker,img,Ideal.comap_map_of_surjective e sur,← RingHom.ker_eq_comap_bot]
    exact (sup_comm _ _).trans (congrArg (· ⊔ Ideal.span (Set.range p)) ker)
  refine ⟨p,hp,l,?_,hl,eq,?_⟩
  · intro t r hr
    change Ideal.Quotient.factor h (e t) = _
    rw [hr,Ideal.Quotient.factor_mk]
  let w := (Ideal.quotEquivOfEq eq.symm).trans (RingHom.quotientKerEquivOfSurjective hl)
  have u : (Successor.original a).A ≃ₐ[ℚ] (Bi a.K ⧸ jetIdeal a L p) :=
    RingEquiv.toRatAlgEquiv w.symm
  exact ⟨(Successor.before a).trans (AlgEquiv.prodCongr u AlgEquiv.refl)⟩
end Point
end Origin62
