import R27Model68
import R27Step66
/-! Whole reduced level, closed point charts and finite-dimensionality on the chosen plane. -/
noncomputable section
namespace R27Refine69
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter
open R27Lists67 R27Model68 EndCharts64
open scoped Topology Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
attribute [local instance] Seat59.IntegralPlane.smooth Seat59.IntegralPlane.proper
  Seat59.IntegralPlane.integral Seat59.IntegralPlane.project Seat59.IntegralPlane.op
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 5500
local instance : NumberField ground := ⟨⟩
variable {f : BinaryPolynomial}

/-- The data preserved by further closed point blowups. -/
structure Stage (f : BinaryPolynomial) where
  G : Seat59.IntegralPlane
  r : ℕ
  genuine : f - (r : BinaryPolynomial) ≠ 0
  dim : topologicalKrullDim G.X = 2
  crossing : HasSimpleNormalCrossings (Seat59.divisor G.base f r)

abbrev Stage.bundle (Y : Stage f) := Seat59.logLine Y.G f Y.r
abbrev initial (Y : Seat59.Fixed f) : Stage f := ⟨Y.G,Y.r,Y.genuine,Y.C.dim,Y.C.crossing⟩

namespace Closed
open Origin62 Origin62.Residue Successor63 IsLocalRing Blowup60
/- The centre need not be a remaining base point of the old pencil.
Generalize the jet calculation in Residue62 and Successor63 to the
actual residue field of an arbitrary closed point. -/
section Jets
open MvPolynomial
attribute [local instance] Successor63.rightK Successor63.centralK
variable {A : Type} [CommRing A] [IsLocalRing A] {ι : Type} [Finite ι]
  {K : Type} [Field K] (η : K ≃+* ResidueField A)

theorem spanJets (z : ι → A) (hz : maximalIdeal A = Ideal.span (Set.range z))
    (D : ℕ) (h : 0 < D) {s : K →+* (A ⧸ maximalIdeal A ^ D)}
    (hs : (Ideal.Quotient.factor (Ideal.pow_le_self h.ne')).comp s = η.toRingHom) :
    let e := eval₂Hom s (Ideal.Quotient.mk (maximalIdeal A ^ D) ∘ z)
    Function.Surjective e ∧ vars K ι ^ D ≤ RingHom.ker e := by
  intro e
  let r := Ideal.Quotient.factor (show maximalIdeal A ^ D ≤ maximalIdeal A from Ideal.pow_le_self h.ne')
  let J := RingHom.ker r
  have nil : J^D = ⊥ := by
    unfold J r
    rw [Ideal.Quotient.factor_ker,← Ideal.map_pow,Ideal.map_quotient_self]
  have eg : e ∘ X = Ideal.Quotient.mk (maximalIdeal A ^ D) ∘ z := funext (eval₂Hom_X' _ _)
  have sp : J = (vars K ι).map e := by
    unfold J r Residue.vars
    rw [Ideal.Quotient.factor_ker,Ideal.map_span,← Set.range_comp,eg,Set.range_comp]
    exact congrArg (Ideal.map _) hz |>.trans (Ideal.map_span _ _)
  refine ⟨onto J e X ?_ ?_ ⟨D,nil⟩,?_⟩
  · rw [sp,Residue.vars,Ideal.map_span,Set.range_comp]
  · intro b
    obtain ⟨k,hk⟩ := η.surjective (r b)
    refine ⟨C k,show r (b - e (C k)) = 0 from ?_⟩
    rw [map_sub,sub_eq_zero,show e (C k) = s k from eval₂Hom_C ..]
    exact hk.symm.trans (DFunLike.congr_fun hs k).symm
  · rw [← Ideal.map_eq_bot_iff_le_ker,Ideal.map_pow,← sp,nil]

variable [Algebra ℚ A] [Algebra.FormallySmooth ℚ A]
theorem regularJets [Algebra ℚ K] (z : ι → maximalIdeal A) (hz : maximalIdeal A = Ideal.span (Set.range fun i => (z i : A)))
    (li : LinearIndependent (ResidueField (A)) (fun i => (maximalIdeal A).toCotangent (z i)))
    (D : ℕ) (h : 0 < D) {s : K →+* (A ⧸ maximalIdeal A ^ D)}
    (hs : (Ideal.Quotient.factor (Ideal.pow_le_self h.ne')).comp s = η.toRingHom) :
    let e := eval₂Hom s (Ideal.Quotient.mk (maximalIdeal A ^ D) ∘ fun i => (z i : A))
    Function.Surjective e ∧ RingHom.ker e = vars K ι ^ D := by
  intro e
  obtain ⟨sur,le⟩ := spanJets η _ hz D h hs
  let T := vars K ι
  let w := Ideal.Quotient.mk (T ^ D)
  let y : ι → MvPolynomial ι K ⧸ T ^ D := w ∘ X
  let N := T.map w
  let π := Ideal.Quotient.lift (T ^ D) e le
  have eq (p : MvPolynomial ι K) : π (w p) = e p := Ideal.Quotient.lift_mk _ _ _
  have py (i : ι) : π (y i) = Ideal.Quotient.mk _ (z i : A) :=
    (eq (X i)).trans (eval₂Hom_X' _ _ i)
  have sp : N = Ideal.span (Set.range y) := by
    rw [show N = _ from Ideal.map_span w (Set.range X),Set.range_comp]
  have nil : N ^ D = ⊥ := by
    rw [show N = _ from rfl,← Ideal.map_pow]; exact Ideal.map_quotient_self _
  have ontoπ : Function.Surjective π := by
    intro t
    obtain ⟨b,rfl⟩ := sur t
    exact ⟨w b,eq b⟩
  let r := Ideal.Quotient.factor (show maximalIdeal A ^ D ≤ maximalIdeal A from Ideal.pow_le_self h.ne')
  have hn : RingHom.ker (r.comp π) = N := by
    apply varIdeal w Ideal.Quotient.mk_surjective
    · intro i
      rw [RingHom.comp_apply,show π (w (X i)) = _ from py i]
      exact (Ideal.Quotient.factor_mk _ _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (z i).property)
    · intro k hk
      rw [RingHom.comp_apply,eq,show e (C k) = _ from eval₂Hom_C ..] at hk
      exact η.injective ((DFunLike.congr_fun hs k).symm.trans (hk.trans (map_zero _).symm))
  have inj := Origin62.Residue.split z hz li h y N sp nil π ontoπ py hn
  refine ⟨sur,le_antisymm ?_ le⟩
  intro b hb
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact inj ((eq b).trans ((RingHom.mem_ker.mp hb).trans (map_zero π).symm))


variable [Algebra ℚ K] [Module.Finite ℚ K] [IsNoetherianRing A]

include η in
theorem firstJet (z : Fin 2 → A) (gen : maximalIdeal A = Ideal.span (Set.range z))
    (dim : ringKrullDim A = 2) (i : Fin 2) :
    ∃ h : A →+* D1 A, (∀ x, (h x).fst = x) ∧
      ∀ j, (h (z j)).snd = if j = i then 1 else 0 := by
  let m := maximalIdeal A
  let u := Ideal.Quotient.factor (show m^2 ≤ m from Ideal.pow_le_self (by decide))
  have nilpotent : IsNilpotent (RingHom.ker u) := by
    refine ⟨2,?_⟩
    change RingHom.ker u ^ 2 = ⊥
    unfold u
    rw [Ideal.Quotient.factor_ker,← Ideal.map_pow,Ideal.map_quotient_self]
  obtain ⟨c,hc,_⟩ := Origin62.Residue.lift u (Ideal.Quotient.factor_surjective _) nilpotent η.toRingHom
  let vars' : Fin 2 → m := fun j => ⟨z j,gen.ge (Ideal.subset_span ⟨j,rfl⟩)⟩
  have di : ringKrullDim A = (Nat.card (Fin 2) : WithBot ℕ∞) := by rw [dim]; norm_num
  let e := eval₂Hom c (Ideal.Quotient.mk (m^2) ∘ z)
  have h : Function.Surjective e ∧ RingHom.ker e = Residue.vars K (Fin 2) ^ 2 :=
    regularJets η vars' gen (Residue.tangent vars' gen di) 2 (by decide) hc
  let k := ResidueField (A)
  let w : Fin 2 → DualNumber k := fun j => ⟨0,if j = i then 1 else 0⟩
  let r : Bi K →+* DualNumber k := eval₂Hom
    ((TrivSqZeroExt.inlHom k k).comp η.toRingHom) w
  let p : (A ⧸ maximalIdeal A ^ 2) ≃+* (Bi K ⧸ RingHom.ker e) :=
    (RingHom.quotientKerEquivOfSurjective h.1).symm
  have nil : RingHom.ker e ≤ RingHom.ker r := by
    rw [h.2,sq,Residue.vars,Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨j,rfl⟩,_,⟨l,rfl⟩,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,map_mul]
    rw [show r (X j) = w j from eval₂Hom_X' ..,show r (X l) = w l from eval₂Hom_X' ..]
    exact TrivSqZeroExt.inr_mul_inr k (if j = i then 1 else (0:k)) (if l = i then 1 else 0)
  let l := (Ideal.Quotient.lift _ r nil).comp p.toRingHom
  have eq (b : Bi K) : l (e b) = r b := by
    have q : p (e b) = Ideal.Quotient.mk _ b :=
      (congrArg p (RingHom.quotientKerEquivOfSurjective_apply_mk h.1 b).symm).trans (p.apply_symm_apply _)
    exact (congrArg (Ideal.Quotient.lift _ r nil) q).trans (Ideal.Quotient.lift_mk ..)
  let q := Ideal.Quotient.mk (maximalIdeal A ^ 2)
  let t := l.comp q
  have tv (j : Fin 2) : t (z j) = w j := by
    have ex : e (X j) = q (z j) := eval₂Hom_X' ..
    rw [show t (z j) = _ from RingHom.comp_apply l q _,← ex,eq]
    exact eval₂Hom_X' ..
  have fst (b : A) : (t b).fst = residue (A) b := by
    have er : (TrivSqZeroExt.fstHom k k k).toRingHom.comp r = u.comp e := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change (r (C c)).fst = u (e (C c))
        erw [show r (C c) = _ from eval₂Hom_C ..,show e (C c) = _ from eval₂Hom_C ..]
        exact (DFunLike.congr_fun hc c).symm
      intro j
      change (r (X j)).fst = u (e (X j))
      erw [show r (X j) = w j from eval₂Hom_X' ..,show e (X j) = q (z j) from eval₂Hom_X' ..]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (show z j ∈ maximalIdeal A from by
        rw [gen]; exact Ideal.subset_span ⟨j,rfl⟩)).symm
    obtain ⟨b',hb'⟩ := h.1 (q b)
    change (l (q b)).fst = u (q b)
    rw [← hb',eq]
    exact DFunLike.congr_fun er b'
  let out : A →+* D1 (A) := {
    toFun := fun b => ⟨b,(t b).snd⟩
    map_one' := by ext <;> simp
    map_zero' := by ext <;> simp
    map_add' := by
      intro b c
      apply TrivSqZeroExt.ext
      · rfl
      change (t (b+c)).snd = (t b).snd + (t c).snd
      rw [map_add]; rfl
    map_mul' := by
      intro b c
      apply TrivSqZeroExt.ext
      · rfl
      change (t (b*c)).snd = residue _ b * (t c).snd + residue _ c * (t b).snd
      rw [map_mul,← fst,← fst]; exact congrArg (_ + ·) (mul_comm _ _) }
  refine ⟨out,fun _ => rfl,fun j => ?_⟩
  exact congrArg TrivSqZeroExt.snd (tv j)

include η in
theorem adaptedDirections (z : Fin 2 → A) (gen : maximalIdeal A = Ideal.span (Set.range z))
    (dim : ringKrullDim A = 2) : Successor63.Parameters A := by
  obtain ⟨p,ep,dp⟩ := firstJet η z gen dim 0
  obtain ⟨q,eq,dq⟩ := firstJet η z gen dim 1
  obtain ⟨P,pa,pm,pd⟩ := liftD p ep
  obtain ⟨Q,qa,qm,qd⟩ := liftD q eq
  have p0 : residue _ (P (z 0)) = 1 := by rw [pd,dp]; rfl
  have p1 : residue _ (P (z 1)) = 0 := by rw [pd,dp]; rfl
  have q0 : residue _ (Q (z 0)) = 0 := by rw [qd,dq]; rfl
  have q1 : residue _ (Q (z 1)) = 1 := by rw [qd,dq]; rfl
  refine ⟨z 0,z 1,gen.trans ?_,invertD P Q pa pm qa qm p0 p1 q0 q1,
    invertD Q P qa qm pa pm q1 q0 p1 p0⟩
  congr 1
  ext r
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  rintro (rfl|hr)
  · exact ⟨0,rfl⟩
  exact ⟨1,hr.symm⟩


end Jets

variable (Y : Stage f)
open Origin62.Point
/- The dimension calculation uses the plane inclusion and closedness,
without asking the reached (already free) state for a Centre. -/
theorem planeEmbedding : ∃ j : BinaryPolynomial →+* Y.G.X.functionField, Function.Injective j := by
  let _ := Y.G.integral
  let i : sp BinaryPolynomial ⟶ Y.G.X := Y.G.base.ι
  have hi : IsOpenImmersion i := Y.G.base.openPlane
  let U := i ''ᵁ ⊤
  have ne : Nonempty U := by
    obtain ⟨z⟩ := (inferInstance : Nonempty (PrimeSpectrum BinaryPolynomial))
    exact ⟨⟨i z,z,trivial,rfl⟩⟩
  let e := (Scheme.ΓSpecIso (.of BinaryPolynomial)).symm.commRingCatIsoToRingEquiv.trans
    (i.appIso ⊤).symm.commRingCatIsoToRingEquiv
  exact ⟨(Y.G.X.germToFunctionField U).hom.comp e.toRingHom,
    (Y.G.X.germToFunctionField_injective U).comp e.injective⟩
theorem atClosed (p : Y.G.X) (closed : IsClosed ({p} : Set Y.G.X)) : ringKrullDim (O p) = 2 := by
  have dim := Y.dim
  rw [dimStalk] at dim
  refine le_antisymm (le_iSup_of_le p le_rfl |>.trans dim.le) ?_
  let _ := Y.G.integral
  let _ := Y.G.proper
  obtain ⟨U,hU,hp,_⟩ := exists_isAffineOpen_mem_and_subset
    (show p ∈ (⊤ : Y.G.X.Opens) from trivial)
  let y : ↥U := ⟨p,hp⟩
  have ne : Nonempty U := ⟨y⟩
  have frac := functionField_isFractionRing_of_isAffineOpen Y.G.X U hU
  let t := (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv
  have ft := (LocallyOfFiniteType.finiteType_appLE Y.G.π
    (isAffineOpen_top _) hU (by simp)).comp (RingHom.FiniteType.of_surjective t.toRingHom t.surjective)
  let _ := ((Y.G.π.appLE ⊤ U (by simp)).hom.comp t.toRingHom).toAlgebra
  have fg : Algebra.FiniteType ℚ Γ(Y.G.X,U) := ft
  have cl : IsClosed ({hU.primeIdealOf y} : Set (PrimeSpectrum Γ(Y.G.X,U))) := by
    have e : hU.fromSpec ⁻¹' {p} = {hU.primeIdealOf y} := by
      ext u
      change hU.fromSpec u = p ↔ u = hU.primeIdealOf y
      exact ⟨fun m => hU.fromSpec.isOpenEmbedding.injective (m.trans (hU.fromSpec_primeIdealOf y).symm),
        fun m => (congrArg (⇑hU.fromSpec) m).trans (hU.fromSpec_primeIdealOf y)⟩
    change IsClosed ({hU.primeIdealOf y} : Set ↥(Spec Γ(Y.G.X,U)))
    rw [← e]
    exact closed.preimage hU.fromSpec.continuous
  have mx := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp cl
  obtain ⟨j,hj⟩ := planeEmbedding Y
  have := LocallyOfFiniteType.isLocallyNoetherian Y.G.π
  have noeth : IsNoetherianRing Γ(Y.G.X,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  have low := goingDown j hj (hU.primeIdealOf y).asIdeal
  let _ := (Y.G.X.presheaf.germ U y.val y.property).hom.toAlgebra
  have _ := hU.isLocalization_stalk y
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf y).asIdeal (O y.val)]
  exact WithBot.coe_le_coe.mpr low

theorem finite (p : Y.G.X) (cl : IsClosed ({p} : Set Y.G.X)) :
    ∃ a : Algebra ℚ (Y.G.X.residueField p),
      @Module.Finite ℚ (Y.G.X.residueField p) _ _ a.toModule := by
  have := LocallyOfFiniteType.jacobsonSpace Y.G.π
  have := isClosed_singleton_iff_locallyOfFiniteType.mp cl
  have e : IsFinite (Y.G.X.fromSpecResidueField p ≫ Y.G.π) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  let φ := Spec.preimage (Y.G.X.fromSpecResidueField p ≫ Y.G.π)
  let := φ.hom.toAlgebra
  have ff : φ.hom.Finite := (IsFinite.SpecMap_iff φ).mp (by unfold φ; rwa [Spec.map_preimage])
  exact ⟨φ.hom.toAlgebra,ff⟩

theorem regular (p : Y.G.X) (closed : IsClosed ({p} : Set Y.G.X)) :
    Successor63.Parameters (O p) := by
  obtain ⟨ι,fi,z,_,gen,d,_⟩ := Y.crossing p
  have dim := atClosed Y p closed
  have card : Nat.card ι = 2 := by exact_mod_cast d.symm.trans dim
  let e := (Finite.equivFin ι).trans (finCongr card)
  let w : Fin 2 → O p := z ∘ e.symm
  have hw : maximalIdeal (O p) = Ideal.span (Set.range w) :=
    gen.trans (congrArg Ideal.span (e.symm.surjective.range_comp z).symm)
  obtain ⟨alg,fin⟩ := finite Y p closed
  let r := R27Smooth62.baseIso ℚ (Y.G.π p)
  have sm : (Y.G.π.stalkMap p).hom.FormallySmooth := by
    apply Scheme.Hom.mem_smoothLocus.mp
    rw [Scheme.Hom.smoothLocus_eq_top_iff.mpr Y.G.smooth]
    trivial
  have base : r.hom.hom.FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso r.hom)
  let _ := ((Y.G.π.stalkMap p).hom.comp r.hom.hom).toAlgebra
  let _ := (base.comp sm).toAlgebra
  have := LocallyOfFiniteType.isLocallyNoetherian Y.G.π
  exact adaptedDirections (RingEquiv.refl (Y.G.X.residueField p)) w hw dim

abbrev levelD : Y.G.X.IdealSheafData := Seat59.divisor Y.G.base f Y.r

theorem pullBoundary {I : Y.G.X.IdealSheafData} (M : Joint Y.G I) :
    M.boundary f Y.r = ((Seat59.divisor Y.G.base f Y.r).comap M.a).radical := by
  have := M.openQ
  change M.boundary f Y.r = ((levelD Y).comap M.a).radical
  rw [← Scheme.IdealSheafData.vanishingIdeal_support,Scheme.IdealSheafData.support_comap]
  unfold Joint.boundary
  apply congrArg Scheme.IdealSheafData.vanishingIdeal
  apply SetLike.coe_injective
  let U := (PrimeSpectrum.basicOpen (f - Y.r) : Set (PrimeSpectrum BinaryPolynomial))
  change (M.w '' U)ᶜ = M.a ⁻¹' ((levelD Y).support : Set Y.G.X)
  erw [levelD,Seat59.support,Set.preimage_compl]
  apply congrArg (fun s : Set M.S => sᶜ)
  ext z
  constructor
  · rintro ⟨w,h,rfl⟩
    refine ⟨w,h,?_⟩
    rw [← Scheme.Hom.comp_apply,M.plane]; rfl
  rintro ⟨w,h,eq⟩
  obtain ⟨q,hq,hz⟩ := Scheme.exists_preimage_of_isPullback M.rational w z eq
  change q = w at hq
  exact ⟨q,hq.symm ▸ h,hz⟩

theorem support (p : Y.G.X) (closed : IsClosed ({p} : Set Y.G.X)) :
    ((vanishing {p}).support : Set Y.G.X) = {p} := by
  rw [vanishing,Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact closed.closure_eq

theorem away (p : Y.G.X) (closed : IsClosed ({p} : Set Y.G.X)) (z : Y.G.X) (h : z ≠ p) :
    idealAt (vanishing {p}) z = ⊤ := by
  apply offSupport
  change z ∉ ((vanishing {p}).support : Set Y.G.X)
  rw [support Y p closed]
  exact h

theorem smooth (p : Y.G.X) (closed : IsClosed ({p} : Set Y.G.X))
    (M : Joint Y.G (vanishing {p})) : Smooth (M.a ≫ Y.G.π) := by
  have := M.proper
  have := LocallyOfFiniteType.isLocallyNoetherian Y.G.π
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  apply top_unique
  intro y _
  apply Scheme.Hom.mem_smoothLocus.mpr
  let t := M.a ≫ Y.G.π
  let e := R27Smooth62.baseIso ℚ (t y)
  have old : (Y.G.π.stalkMap (M.a y)).hom.FormallySmooth := by
    apply Scheme.Hom.mem_smoothLocus.mp
    rw [Scheme.Hom.smoothLocus_eq_top_iff.mpr Y.G.smooth]
    trivial
  have hs : e.hom.hom.FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso e.hom)
  have hyp (z : Y.G.X) : idealAt (vanishing {p}) z = ⊤ ∨
      (idealAt (vanishing {p}) z = maximalIdeal (O z) ∧
        ringKrullDim (O z) = 2 ∧ Successor63.Parameters (O z)) := by
    by_cases h : z = p
    · subst z
      exact .inr ⟨Division.atClosed p closed,atClosed Y p closed,regular Y p closed⟩
    exact .inl (away Y p closed z h)
  obtain ⟨u,hu⟩ := smooth_stalk M.generic y ⟨_,hs.comp old⟩ (hyp _)
  have back : e.inv.hom.FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso e.inv)
  have eq : u.comp e.inv.hom = (t.stalkMap y).hom := by
    rw [RingHom.ext_rat u (e.hom ≫ t.stalkMap y).hom]
    exact congrArg CommRingCat.Hom.hom (e.inv_hom_id_assoc (t.stalkMap y))
  rw [← eq]
  exact back.comp hu



def Branches {A : Type} [CommRing A] (D : Ideal A) (u v : A) (e : ℕ) : Prop :=
  (e = 1 ∧ (D = Ideal.span {u} ∨ D = Ideal.span {v})) ∨ (e = 2 ∧ D = Ideal.span {u*v})

theorem whole (p : Y.G.X) (closed : IsClosed ({p} : Set Y.G.X))
    (out : p ∉ Set.range Y.G.base.ι) :
    ∃ u v : O p, maximalIdeal (O p) = Ideal.span {u,v} ∧
      ∃ e, Branches (idealAt (levelD Y) p) u v e := by
  obtain ⟨ι,fi,w,_,gen,d,n,i,ii,bd⟩ := Y.crossing p
  have card : Nat.card ι = 2 := by exact_mod_cast d.symm.trans (atClosed Y p closed)
  let a := (Finite.equivFin ι).trans (finCongr card)
  let z : Fin 2 → O p := w ∘ a.symm
  let k := a ∘ i
  have ik := a.injective.comp ii
  have hz : maximalIdeal (O p) = Ideal.span (Set.range z) :=
    gen.trans (congrArg Ideal.span (a.symm.surjective.range_comp w).symm)
  have eq : idealAt (levelD Y) p = Ideal.span {∏ j, z (k j)} := by
    refine bd.trans (congrArg (fun r => Ideal.span {r}) (Finset.prod_congr rfl ?_))
    intro j _
    exact congrArg w (a.symm_apply_apply _).symm
  refine ⟨z 0,z 1,hz.trans ?_,n,?_⟩
  · congr 1
    ext r
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp
    rintro (rfl|hr)
    · exact ⟨0,rfl⟩
    exact ⟨1,hr.symm⟩
  have bound := Fintype.card_le_of_injective k ik
  simp only [Fintype.card_fin] at bound
  interval_cases n
  · have mem : p ∈ (levelD Y).support := by
      change p ∈ ((levelD Y).support : Set Y.G.X)
      erw [levelD,Seat59.support]
      exact fun ⟨q,_,h⟩ => out ⟨q,h⟩
    have le : idealAt (levelD Y) p ≤ maximalIdeal (O p) := by
      refine iSup_le fun U => iSup_le fun hU => Ideal.map_le_iff_le_comap.mpr ?_
      intro r hr
      have q := (Scheme.IdealSheafData.mem_support_iff.mp mem) U
      have u := (Y.G.X.mem_zeroLocus_iff _ _).mp q r hr
      exact fun hu => u ((Y.G.X.mem_basicOpen r _ hU).mpr hu)
    rw [eq,Fin.prod_univ_zero,Ideal.span_singleton_one] at le
    exact ((maximalIdeal.isMaximal _).ne_top (top_unique le)).elim
  · refine .inl ⟨rfl,?_⟩
    rw [eq,Fin.prod_univ_one]
    have h : k 0 = 0 ∨ k 0 = 1 := by omega
    rcases h with h|h
    · exact .inl (by rw [h])
    exact .inr (by rw [h])
  refine .inr ⟨rfl,?_⟩
  rw [eq]
  exact congrArg (fun b => Ideal.span {b}) (((Equiv.ofBijective k
    (Finite.injective_iff_bijective.mp ik)).prod_comp z).trans (Fin.prod_univ_two _))


section Chart
open R27Step66
variable {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  [IsNoetherianRing A] [IsDomain A] [IsNoetherianRing B] [IsDomain B]
  {u v : A} {D : Ideal A} {e : ℕ}

def Lift (r : A →+* B) : Prop :=
  ∀ {T : Type} [CommRing T] [IsLocalRing T] (i : A →+* T) (s : T →+* B)
    [IsLocalHom s], s.comp i = r → (∃ d ∈ T⁰, (maximalIdeal A).map i = Ideal.span {d}) →
    ∃ j : B →+* T, s.comp j = RingHom.id _ ∧ j.comp r = i

omit [IsLocalRing B] [IsNoetherianRing B] [IsDomain B] in
/-- The two patches are ordered as (u,t) and (v,s). In the swapped
patch the order of the original differential pair reverses. -/
theorem jac (J : Symbol B) (x t : B) :
    J.j x (x*t) = x * J.j x t ∧ J.j (x*t) x = -x * J.j x t := by
  constructor
  · rw [J.skew,J.mul,J.alt,mul_zero,add_zero,J.skew t, mul_neg,neg_neg]
  rw [J.mul,J.alt,mul_zero,add_zero,J.skew t,mul_neg,neg_mul]

theorem oneChart {K : Type} [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    (η : K ≃+* ResidueField A) (r : A →+* B) [IsLocalHom r] (dim : ringKrullDim A = 2)
    (lift : Lift r) (gen : maximalIdeal A = Ideal.span {u,v}) (bd : Branches D u v e)
    (t : B) (ht : r u * t = r v) (ne : r u ≠ 0) :
    Crossing (D.map r).radical ∧
      D.map r = (maximalIdeal A |>.map r)^(e-1) * (D.map r).radical ∧
      (∀ J : Symbol B, (∃ a b, IsUnit (J.j a b)) →
        IsUnit (J.j (r u) t) ∧ J.j (r u) (r v) = r u * J.j (r u) t ∧
          J.j (r v) (r u) = -r u * J.j (r u) t) := by
  have loc := chart_at r lift dim gen t ht
  have ex : (maximalIdeal A).map r = Ideal.span {r u} := by
    rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
      Ideal.span_pair_eq_span_left_iff_dvd.mpr ⟨t,ht.symm⟩]
  have pat : Pattern D u v := by
    rcases bd with ⟨_,h|h⟩|⟨_,h⟩
    · exact .inl h
    · exact .inr (.inl h)
    exact .inr (.inr h)
  have cr := on_patch gen r lift dim (show r u ∣ r v from ⟨t,ht.symm⟩)
    ⟨r u,mem_nonZeroDivisors_iff_ne_zero.mpr ne,ex⟩ pat
  refine ⟨cr,?_,fun J prim => ⟨unitJac (chartDetect η r gen t ht loc) J prim,?_⟩⟩
  · obtain ⟨_,pr,two⟩ := local_branches gen r t ht ne loc
    have reduced : (Ideal.span {r u*t}).radical = Ideal.span {r u*t} := by
      by_cases h : IsUnit t
      · rw [← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr h,
          Ideal.mul_top,pr.radical]
      exact (two h).2
    rw [ex]
    rcases bd with ⟨rfl,h|h⟩|⟨rfl,h⟩
    · rw [h,Ideal.map_span,Set.image_singleton,pr.radical]; simp
    · rw [h,Ideal.map_span,Set.image_singleton,← ht,reduced]; simp
    rw [h,Ideal.map_span,Set.image_singleton,map_mul,← ht]
    have rad : (Ideal.span {r u*(r u*t)}).radical = Ideal.span {r u*t} := by
      rw [← mul_assoc,← pow_two,← Ideal.span_singleton_mul_span_singleton,
        ← Ideal.span_singleton_pow,Ideal.radical_mul,Ideal.radical_pow _ (by decide : 2 ≠ 0),
        ← Ideal.radical_mul,Ideal.span_singleton_mul_span_singleton,reduced]
    rw [rad,show 2-1 = (1:ℕ) from rfl,pow_one,Ideal.span_singleton_mul_span_singleton]
  rw [← ht]
  exact jac J _ _

theorem bothCharts {K : Type} [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    (η : K ≃+* ResidueField A) (r : A →+* B) [IsLocalHom r] (dim : ringKrullDim A = 2)
    (lift : Lift r) (gen : maximalIdeal A = Ideal.span {u,v}) (bd : Branches D u v e)
    (reg : ∃ a ∈ B⁰, (maximalIdeal A).map r = Ideal.span {a}) :
    Crossing (D.map r).radical ∧ D.map r = (maximalIdeal A |>.map r)^(e-1) * (D.map r).radical ∧
      ∀ J : Symbol B, (∃ a b, IsUnit (J.j a b)) →
        Ideal.span {J.j (r u) (r v)} = (maximalIdeal A).map r := by
  obtain ⟨a,na,ha⟩ := reg
  have left {x y : A} (g : maximalIdeal A = Ideal.span {x,y}) (pat : Branches D x y e)
      (div : r x ∣ r y) :
      Crossing (D.map r).radical ∧ D.map r = (maximalIdeal A |>.map r)^(e-1) * (D.map r).radical ∧
        ∀ J : Symbol B, (∃ a b, IsUnit (J.j a b)) →
          Ideal.span {J.j (r x) (r y)} = (maximalIdeal A).map r := by
    have ex : (maximalIdeal A).map r = Ideal.span {r x} := by
      rw [g,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
        Ideal.span_pair_eq_span_left_iff_dvd.mpr div]
    have ne : r x ≠ 0 := by
      intro h
      rw [ex,h,Ideal.span_singleton_eq_bot.mpr rfl] at ha
      exact nonZeroDivisors.ne_zero na (Ideal.span_singleton_eq_bot.mp ha.symm)
    obtain ⟨t,ht⟩ := div
    obtain ⟨c,k,b⟩ := oneChart η r dim lift g pat t ht.symm ne
    refine ⟨c,k,fun J hj => ?_⟩
    obtain ⟨unit,eq,_⟩ := b J hj
    rw [eq,← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr unit,
      Ideal.mul_top,ex]
  rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton] at ha
  rcases choose_chart u v r na ha with h|h
  · exact left gen bd h
  have bv : Branches D v u e := by
    unfold Branches at bd ⊢
    rw [mul_comm v u]
    tauto
  obtain ⟨c,k,b⟩ := left (gen.trans Ideal.span_pair_comm) bv h
  refine ⟨c,k,fun J hj => ?_⟩
  rw [J.skew,Ideal.span_singleton_neg]
  exact b J hj
end Chart


/-- This identity is for the entire ideal. No genericity assumption on
the level is involved. The same exponent works above the closed point. -/
def Balance (p : Y.G.X) (M : Joint Y.G (vanishing {p})) (e : ℕ) : Prop :=
  ∀ z : M.S,
    let E := idealAt ((vanishing {p}).comap M.a) z
    let D := idealAt ((levelD Y).comap M.a) z
    let N := idealAt (M.boundary f Y.r) z
    D = E^(e-1) * N ∧ D * E^(2-e) = E * N

theorem comparison (p : Y.G.X) (closed : IsClosed ({p} : Set Y.G.X))
    (out : p ∉ Set.range Y.G.base.ι) (M : Joint Y.G (vanishing {p})) :
    HasSimpleNormalCrossings (M.boundary f Y.r) ∧
      ∃ e, (e = 1 ∨ e = 2) ∧ Balance Y p M e := by
  have := M.proper
  have := M.domain
  have := LocallyOfFiniteType.isLocallyNoetherian Y.G.π
  have := LocallyOfFiniteType.isLocallyNoetherian (M.a ≫ Y.G.π)
  obtain ⟨u,v,g,e,b⟩ := whole Y p closed out
  have he : e = 1 ∨ e = 2 := b.imp And.left And.left
  have all (z : M.S) :
      Crossing (idealAt (M.boundary f Y.r) z) ∧
      idealAt ((levelD Y).comap M.a) z =
        idealAt ((vanishing {p}).comap M.a) z ^ (e-1) * idealAt (M.boundary f Y.r) z := by
    have red : M.boundary f Y.r = ((levelD Y).comap M.a).radical := pullBoundary Y M
    rw [red,radical_stalk,pull_eq,pull_eq]
    let r := (M.a.stalkMap z).hom
    by_cases hz : M.a z = p
    swap
    · have off := away Y p closed _ hz
      obtain ⟨j,hj,ji⟩ := retract M.generic z (RingHom.id _) r (RingHom.comp_id _) (by
        refine ⟨1,one_mem _,?_⟩
        rw [off,Ideal.map_top,Ideal.span_singleton_one])
      let a : O (M.a z) ≃+* O z := RingEquiv.ofBijective r
        ⟨Function.LeftInverse.injective (g := j) (fun c => DFunLike.congr_fun ji c),
          fun c => ⟨j c,DFunLike.congr_fun hj c⟩⟩
      have rad : (idealAt (levelD Y) (M.a z)).radical = idealAt (levelD Y) (M.a z) := by
        rw [← radical_stalk]
        exact congrArg (fun H : Y.G.X.IdealSheafData => idealAt H (M.a z))
          (Seat59.reduced _ _ _)
      refine ⟨Successor63.transfer a _ rad (Y.crossing (M.a z)),?_⟩
      rw [off,Ideal.map_top,Ideal.top_pow,Ideal.top_mul]
      have ker := (RingHom.injective_iff_ker_eq_bot r).mp a.injective
      rw [← Ideal.map_radical_of_surjective a.surjective (by rw [ker]; exact bot_le),rad]
    have cen : idealAt (vanishing {p}) (M.a z) = maximalIdeal (O (M.a z)) := by
      rw [hz]; exact Division.atClosed _ closed
    have gen : ∃ x y : O (M.a z), maximalIdeal (O (M.a z)) = Ideal.span {x,y} ∧
        Branches (idealAt (levelD Y) (M.a z)) x y e := by
      rw [hz]; exact ⟨u,v,g,b⟩
    obtain ⟨x,y,hxy,pat⟩ := gen
    have reg : ∃ a ∈ (O z)⁰, (maximalIdeal (O (M.a z))).map r = Ideal.span {a} := by
      unfold r
      rw [← cen,← pull_eq]
      exact Division.generator _ M.generic.cartier z
    have lift : Lift r := by
      intro T _ _ i s _ h h'
      exact retract M.generic z i s h (by rw [cen]; exact h')
    obtain ⟨alg,fin⟩ := finite Y (M.a z) (hz.symm ▸ closed)
    obtain ⟨cr,eq,_⟩ := bothCharts (RingEquiv.refl (Y.G.X.residueField (M.a z))) r
      (atClosed Y _ (hz.symm ▸ closed)) lift hxy pat reg
    rw [cen]
    exact ⟨cr,eq⟩
  refine ⟨fun z => (all z).1,e,he,fun z => ⟨(all z).2,?_⟩⟩
  rw [(all z).2]
  rcases he with rfl|rfl <;> simp [mul_comm]

theorem step (total : AlgebraicGeometry.IsIntegral Y.G.Y) (p : Y.G.X)
    (closed : IsClosed ({p} : Set Y.G.X)) (out : p ∉ Set.range Y.G.base.ι) :
    ∃ M : Joint Y.G (vanishing {p}), Smooth (M.a ≫ Y.G.π) ∧
      HasSimpleNormalCrossings (M.boundary f Y.r) ∧
      M.boundary f Y.r = ((levelD Y).comap M.a).radical ∧
      ∃ e, (e = 1 ∨ e = 2) ∧ Balance Y p M e := by
  obtain ⟨M⟩ := joint Y.G total (vanishing {p}) (by
    intro w
    change Y.G.base.ι w ∉ ((vanishing {p}).support : Set Y.G.X)
    rw [support Y p closed]
    exact fun h => out ⟨w,h⟩)
  obtain ⟨nc,b⟩ := comparison Y p closed out M
  exact ⟨M,smooth Y p closed M,nc,pullBoundary Y M,b⟩
end Closed

namespace Degree
open Seat58 Seat59 R27Tail65 R27Terminal63
attribute [local instance high] ValuationRing.isLocalRing
def infinity : ValuationSubring Kxy where
  toSubring := Old.ringAt
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x = 0
    · exact .inl (hx.symm ▸ Old.ringAt.zero_mem)
    rcases le_total 0 (Old.v x) with h|h
    · exact .inl (.inr h)
    right
    rw [← one_div]
    exact (Old.line.quotient one_ne_zero hx).mpr (by rw [Old.line.one]; exact h)

def liftQ : ℚ →+* infinity :=
  (Seat58.inc.comp MvPolynomial.C).codRestrict infinity (fun a => by
    by_cases h : a = 0
    · rw [h,map_zero]; exact infinity.zero_mem
    exact .inr (Old.line.constant a h).ge)

variable {S : Scheme.{0}} (π : S ⟶ sp ℚ) (i : sp BinaryPolynomial ⟶ S)

theorem centre [IsProper π] :
    ∃ y : sp infinity ⟶ S, spMap infinity.subtype ≫ y = spMap Seat58.inc ≫ i := by
  let sq : ValuativeCommSq π :=
    ⟨infinity,Kxy,spMap Seat58.inc ≫ i,spMap liftQ,⟨Compact.unique _ _⟩⟩
  have hc := (inferInstance : IsProper π).toUniversallyClosed
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  let _ := hc.1 sq
  exact ⟨sq.commSq.lift,sq.commSq.fac_left⟩

variable [IsOpenImmersion i] (D : Net S) (plane : Affine.U i ≤ D.U D.o)
def reading (n : ℕ) : letI := globals π (D.pow n).L
    Γ((D.pow n).L,⊤) →ₗ[ℚ] BinaryPolynomial := by
  letI := globals π (D.pow n).L
  let coord := (LinearEquiv.ofBijective _ ((D.pow n).bij D.o plane)).symm
  let cut : Γ((D.pow n).L,⊤) →+ (D.pow n).M (Affine.U i) :=
    ((D.pow n).L.presheaf.map (homOfLE (le_top : Affine.U i ≤ ⊤)).op).hom
  exact ((Affine.sec i).symm.toAddMonoidHom.comp (coord.toAddMonoidHom.comp cut)).toRatLinearMap

include plane in
theorem coefficient (n : ℕ) (s : Γ((D.pow n).L,⊤)) (x : S) (hx : x ∈ Affine.U i) :
    (show (D.pow n).M ⊤ from s).val ⟨x,trivial⟩ =
      atO _ x hx (Affine.sec i (reading π i D plane n s)) * D.f D.o x ^ n := by
  let E := LinearEquiv.ofBijective _ ((D.pow n).bij D.o plane)
  let q := @Net.restrict _ (D.pow n) (Affine.U i) ⊤ le_top s
  have r : Affine.sec i (reading π i D plane n s) = E.symm q :=
    (Affine.sec i).apply_symm_apply _
  rw [r]
  exact congrArg (fun t : (D.pow n).M (Affine.U i) => t.val ⟨x,hx⟩) (E.apply_symm_apply q).symm

include plane in
theorem injective [AlgebraicGeometry.IsIntegral S] (n : ℕ) :
    Function.Injective (reading π i D plane n) := by
  intro s t eq
  apply Subtype.ext
  funext z
  obtain ⟨j,hj⟩ := D.cover z.val
  let U := (⊤ : S.Opens) ⊓ D.U j
  have hz : z.val ∈ U := ⟨trivial,hj⟩
  obtain ⟨a,ha⟩ := (show (D.pow n).M ⊤ from s).property j
  obtain ⟨b,hb⟩ := (show (D.pow n).M ⊤ from t).property j
  have dense : DenseRange i := i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  obtain ⟨w,hw⟩ := dense.exists_mem_open U.isOpen ⟨z.val,hz⟩
  have hp : i w ∈ Affine.U i := ⟨w,trivial,rfl⟩
  have e := coefficient π i D plane n s (i w) hp
  rw [eq,← coefficient π i D plane n t (i w) hp] at e
  have same : a = b := by
    apply germ_injective_of_isIntegral S (i w) hw
    apply ((D.pow n).unit j (i w) hw.2).mul_left_inj.mp
    exact (ha _ trivial hw.2).symm.trans (e.trans (hb _ trivial hw.2))
  exact (ha _ z.property hj).trans (by rw [same]; exact (hb _ z.property hj).symm)

/- A single lift of the degree valuation bounds every tensor power. -/
include plane in
theorem bounded [IsProper π] :
    ∃ d : ℕ, ∀ n : ℕ, ∀ s : Γ((D.pow n).L,⊤),
      (reading π i D plane n s).totalDegree ≤ d*n := by
  obtain ⟨y,eq⟩ := centre π i
  obtain ⟨j,hj⟩ := D.cover (supp y)
  let U := (⊤ : S.Opens) ⊓ D.U j
  have all : ∀ x, y x ∈ U := by
    intro x
    change x ∈ y ⁻¹ᵁ U
    rw [Scheme.preimage_eq_top_of_closedPoint_mem y (show supp y ∈ U from ⟨trivial,hj⟩)]
    trivial
  let p := spMap Seat58.inc ≫ i
  let x := supp p
  let k := (Scheme.stalkClosedPointTo p).hom
  have hx : x ∈ U := by
    unfold x p
    rw [← eq]
    exact all _
  have hp : x ∈ Affine.U i := ⟨_,trivial,rfl⟩
  let a := k (D.f D.o x)
  let b := k (D.f j x)
  have na : a ≠ 0 := ((D.unit _ _ (plane hp)).map k).ne_zero
  have nb : b ≠ 0 := ((D.unit _ _ hx.2).map k).ne_zero
  refine ⟨(Old.v a - Old.v b).toNat,fun n s => ?_⟩
  let P := reading π i D plane n s
  by_cases h : P = 0
  · change P.totalDegree ≤ _
    simp [h]
  obtain ⟨c,hc⟩ := (show (D.pow n).M ⊤ from s).property j
  have rel : Seat58.inc P * a ^ n = infinity.subtype (evalRing y all c) * b ^ n := by
    have ht := congrArg k ((coefficient π i D plane n s x hp).symm.trans (hc x trivial hx.2))
    change k (atO _ x hp (Affine.sec i P) * D.f D.o x ^ n) =
      k (atO U x hx c * D.f j x ^ n) at ht
    erw [map_mul,map_mul,map_pow,map_pow,evalComp y all infinity.subtype p eq.symm hx c] at ht
    have ev : k (atO _ x hp (Affine.sec i P)) = Seat58.inc P :=
      (Compact.evaluate i _ Seat58.inc hp).trans (congrArg Seat58.inc ((Affine.sec i).symm_apply_apply _))
    rw [ev] at ht
    exact ht
  have mem : (Seat58.inc P * a ^ n) / b ^ n ∈ Old.line.R := by
    rw [rel,mul_div_cancel_right₀ _ (pow_ne_zero _ nb)]
    exact (evalRing y all c).property
  have le := (Old.line.quotient (mul_ne_zero (inc_ne h) (pow_ne_zero _ na))
    (pow_ne_zero _ nb)).mp mem
  rw [Old.line.product (inc_ne h) (pow_ne_zero _ na),Old.line.power nb,Old.line.power na] at le
  change (n:ℤ) * Old.v b ≤ Old.v (Seat58.inc P) + (n:ℤ) * Old.v a at le
  rw [Old.polynomial P h] at le
  have bound : Old.v a - Old.v b ≤ ((Old.v a - Old.v b).toNat : ℤ) := by omega
  have q := mul_le_mul_of_nonneg_right bound (Int.natCast_nonneg n)
  change P.totalDegree ≤ _
  zify
  linarith


include plane in
theorem netPowers [IsProper π] [AlgebraicGeometry.IsIntegral S] (n : ℕ) :
    letI := globals π (D.pow n).L
    Module.Finite ℚ Γ((D.pow n).L,⊤) := by
  let _ := globals π (D.pow n).L
  obtain ⟨d,hd⟩ := bounded π i D plane
  have := boxFinite (d*n)
  have sub : ∀ s, reading π i D plane n s ∈ Box (d*n) :=
    fun s => (boxIff _ _).mpr fun j =>
      (MvPolynomial.degreeOf_le_totalDegree _ j).trans (hd n s)
  exact Module.Finite.of_injective ((reading π i D plane n).codRestrict _ sub)
    (fun _ _ h => injective π i D plane n (congrArg Subtype.val h))

include plane in
theorem finite [IsProper π] [AlgebraicGeometry.IsIntegral S] {L : S.Modules}
    (a : L ≅ D.L) (n : ℕ) :
    letI := globals π (tensorPow L n)
    Module.Finite ℚ Γ(tensorPow L n,⊤) := by
  let _ := globals π (tensorPow L n)
  let _ := globals π (D.pow n).L
  have := netPowers π i D plane n
  obtain ⟨F,_⟩ := Frames.localFrames L (isoLine D a)
  let e := fun x => (matching D a F.basis x).choose
  let s := fun j => a.inv.app _ (D.base j)
  have h : ∀ j x hx, e x (germ L (s j) x hx) = D.f j x :=
    fun j x => (matching D a F.basis x).choose_spec j
  obtain ⟨laws⟩ := R27Line65.lawsOfLine _ (isoLine D a)
  obtain ⟨B⟩ := laws.powers e n
  let g := pointIso (tensorPow L n) (D.pow n) B.β (fun j => powerSec L (s j) n)
    (fun j x hx => (B.pure _ (s j) x hx).trans (congrArg (· ^ n) (h j x hx)))
  let φ : Γ(tensorPow L n,⊤) →ₗ[ℚ] Γ((D.pow n).L,⊤) :=
    (g.hom.app ⊤).hom.toRatLinearMap
  exact Module.Finite.of_injective φ (iso_bij g ⊤).injective

theorem onJoint (Y : Seat59.Fixed f) {I : Y.G.X.IdealSheafData} (M : Joint Y.G I)
    (sm : Smooth (M.a ≫ Y.G.π)) (nc : HasNormalCrossings (M.boundary f Y.r))
    (pres : M.Present (Joint.log Y M)) :
    Pull.FinitePowers (Joint.surfaceBase Y M sm nc pres) := by
  have := M.proper
  have := M.domain
  have := M.openQ
  have := M.openZ
  obtain ⟨T,ht,⟨a⟩⟩ := pres
  have plane : Affine.U M.w ≤ (T.back M.j).U (T.back M.j).o := by
    rintro _ ⟨z,_,rfl⟩
    apply ht
    exact Scheme.Hom.mem_opensRange.mpr ⟨spMap (Seat58.genericPlane Y.G.pos) z,
      congrArg (fun g : sp BinaryPolynomial ⟶ M.T => g z) M.compare⟩
  exact finite (M.a ≫ Y.G.π) M.w (T.back M.j) plane a
end Degree

namespace Integral
open Seat58 Seat59 Seat57 Origin62 Blowup60 R27Terminal63 R27Line65

theorem backComp {X S T : Scheme.{0}} (D : Net X) (g : S ⟶ X) (j : T ⟶ S) :
    (D.back g).back j = D.back (j ≫ g) := by
  unfold Net.back
  congr 1
  funext i x
  rw [Scheme.Hom.stalkMap_comp]
  rfl

theorem backTwist {X S : Scheme.{0}} (D E : Net X) (n : ℕ) (j : S ⟶ X) :
    (D.prod (E.pow n)).back j = (D.back j).prod ((E.back j).pow n) := by
  unfold Net.back Net.prod Net.pow
  congr 1
  funext i x
  rw [map_mul,map_pow]

variable (Y : Seat59.Fixed f)

set_option maxHeartbeats 670000 in
theorem samePlane : Y.G.u.opensRange ≤ Y.C.whole.V := by
  let r := algebraMap ZPlane (OpenPlane Y.G.B)
  have inj : Function.Injective (genericPlane Y.G.pos) := Global.injectPlane _
  have dom : IsDomain (OpenPlane Y.G.B) := Function.Injective.isDomain _ inj
  have dominant : IsDominant (spMap (genericPlane Y.G.pos)) := by
    have b : PrimeSpectrum.comap (genericPlane Y.G.pos) ⊥ = ⊥ := by
      apply PrimeSpectrum.ext
      rw [PrimeSpectrum.comap_asIdeal,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.asIdeal_bot]
      exact Ideal.comap_bot_of_injective _ inj
    constructor
    intro x
    apply closure_mono (Set.singleton_subset_iff.mpr
      (show (⊥ : PrimeSpectrum (OpenPlane Y.G.B)) ∈ Set.range (spMap (genericPlane Y.G.pos))
        from ⟨(⊥ : PrimeSpectrum BinaryPolynomial),b⟩))
    change x ∈ closure ({⊥} : Set (PrimeSpectrum (OpenPlane Y.G.B)))
    rw [PrimeSpectrum.closure_singleton,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.zeroLocus_bot]
    trivial
  have sep : IsSeparated (Y.G.p ≫ terminal.from _) := inferInstance
  have same : Y.G.u = spMap r ≫ Y.C.whole.u := by
    apply ext_of_isDominant_of_isSeparated (Y.G.p ≫ terminal.from _)
      (Subsingleton.elim _ _) (spMap (genericPlane Y.G.pos))
    have sq : spMap (genericPlane Y.G.pos) ≫ Y.G.u = Y.G.base.ι ≫ Y.G.j := Y.G.base.square
    have h : (genericPlane Y.G.pos).comp r = toQ :=
      RingHom.ext fun a => by simp only [RingHom.comp_apply,genericPlane,r,IsLocalization.Away.lift_eq]
    erw [sq,← Category.assoc]
    have e : spMap (genericPlane Y.G.pos) ≫ spMap r = spMap toQ := by
      unfold spMap
      rw [← Spec.map_comp,← CommRingCat.ofHom_comp,h]
    rw [e]
    exact Y.C.whole.sq.symm
  intro z hz
  obtain ⟨x,rfl⟩ := Scheme.Hom.mem_opensRange.mp hz
  rw [same]
  exact Y.C.whole.inV (spMap r x)


/-- Extend the frame family by the actual distinguished integral section.
The length of the local frame index is unrestricted. -/
theorem anchor {X : Scheme.{0}} (L : X.Modules) (F : LocalFrames L)
    (W : X.Opens) (s : Γ(L,W)) (gen : ∀ x h, Generates L s x h) :
    ∃ D : Net X, W = D.U D.o ∧ Nonempty (L ≅ D.L) := by
  let U : Option X → X.Opens := fun i => Option.elim i W F.U
  let t : ∀ i : Option X, Γ(L,U i) := fun i =>
    match i with
    | none => s
    | some j => F.t j
  have generates (i : Option X) (x : X) (h : x ∈ U i) : Generates L (t i) x h := by
    cases i with
    | none => exact gen x h
    | some j => exact F.gen j x h
  let b := F.basis
  let f := fun (i : Option X) (x : X) => if hx : x ∈ U i then b x (germ L (t i) x hx) else 1
  have eq (i : Option X) (x : X) (h : x ∈ U i) : b x (germ L (t i) x h) = f i x := by
    simp only [f,dite_eq_left h]
  have unit (i : Option X) (x : X) (h : x ∈ U i) : IsUnit (f i x) := by
    rw [← eq i x h]
    exact (coordUnit b _ _ _).mp (generates i x h)
  have change (i j : Option X) : ∃ r : Γ(X,U i ⊓ U j), ∀ x (h : x ∈ U i ⊓ U j),
      f i x = atO _ x h r * f j x := by
    let U := U i ⊓ U j
    let z := fun x : ↥U => f i x.val * Ring.inverse (f j x.val)
    suffices sol : ∃ r : Γ(X,U), ∀ x (h : x ∈ U), atO U x h r = z ⟨x,h⟩ by
      obtain ⟨r,hr⟩ := sol
      refine ⟨r,fun x h => ?_⟩
      rw [hr]
      dsimp only [z]
      rw [mul_assoc,Ring.inverse_mul_cancel _ (unit j x h.2),mul_one]
    apply realizeFunctions z
    rintro ⟨x,hx⟩
    obtain ⟨V,k,l,hv,r,hr⟩ := spreadScalar L (t j) (t i) x hx.2 hx.1 (generates j x hx.2)
    refine ⟨V,le_inf l k,hv,r,fun y h => ?_⟩
    have H : f i y = atO V y h r * f j y := by
      rw [← eq i y (l h),← eq j y (k h),← gcut L l y h,← gcut L k y h]
      change cutM L l (t i) = r • cutM L k (t j) at hr
      rw [hr,gsmul,map_smul,smul_eq_mul]
    dsimp only [z]
    rw [H,mul_assoc,Ring.mul_inverse_cancel _ (unit j y (k h)),mul_one]
  let D : Net X := ⟨Option X,U,none,fun x => ⟨some x,F.mem x⟩,f,unit,change⟩
  exact ⟨D,rfl,⟨pointIso L D b t eq⟩⟩

theorem old :
    ∃ D : Net Y.G.Y, Y.G.u.opensRange ≤ D.U D.o ∧
      Nonempty (Y.C.ext ≅ D.L) ∧ Nonempty (Y.bundle ≅ (D.back Y.G.j).L) := by
  obtain ⟨D,h,⟨a⟩⟩ := anchor Y.C.ext Y.C.transport.F Y.C.whole.V Y.C.whole.t Y.C.whole.gen
  exact ⟨D,(samePlane Y).trans h.le,⟨a⟩,
    ⟨Y.C.ident.symm ≪≫ (Scheme.Modules.pullback Y.G.j).mapIso a ≪≫ D.pullIso Y.G.j⟩⟩

variable (Y : Stage f) {I : Y.G.X.IdealSheafData} (M : Joint Y.G I)
attribute [local instance] Joint.domain Joint.total Joint.project Joint.openZ Joint.openQ Joint.proper

attribute [local instance] Fibre.affineGeneric Fibre.flatGeneric

abbrev exc := (I.map Y.G.j).comap M.p

theorem excEq : (exc Y M).comap M.j = I.comap M.a := by
  rw [exc,← Scheme.IdealSheafData.comap_comp,M.square.w,
    Scheme.IdealSheafData.comap_comp,Fibre.recover]

theorem plus (off : ∀ w, Y.G.base.ι w ∉ I.support) :
    ∃ (E : Net M.T) (w : ∀ z : M.S, O z), M.v.opensRange ≤ E.U E.o ∧
      R27Model68.Twist.Positive (I.comap M.a) (E.back M.j) w := by
  have unit : (exc Y M).comap M.v = ⊤ := by
    rw [exc,← Scheme.IdealSheafData.comap_comp,← M.whole.w,Category.id_comp]
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap,Scheme.IdealSheafData.support_map]
    have dis : Y.G.j '' (I.support : Set Y.G.X) ⊆ (Set.range Y.G.u)ᶜ := by
      rintro _ ⟨x,hx,rfl⟩ h
      obtain ⟨q,rfl⟩ := Y.G.base.inside x h
      exact off q hx
    have cl := closure_minimal dis Y.G.u.isOpenEmbedding.isOpen_range.isClosed_compl
    exact bot_unique (fun y hy => (cl hy ⟨y,rfl⟩).elim)
  let J := exc Y M
  let A := (⟨⊤,isAffineOpen_top _⟩ : (sp (OpenPlane Y.G.B)).affineOpens)
  have hf : Global.frame J (Global.image M.v A) := by
    rw [← Global.imageFrame,show J.comap M.v = ⊤ from unit]
    exact ⟨1,one_mem _,Ideal.span_singleton_one.symm⟩
  obtain ⟨o,ho⟩ := affineFrame J _ hf
  have sep : IsSeparated ((M.p ≫ Y.G.p) ≫ terminal.from _) := inferInstance
  rw [show (M.p ≫ Y.G.p) ≫ terminal.from _ = terminal.from M.T from Subsingleton.elim _ _] at sep
  have eff : IsEffectiveCartier J := M.integral.cartier
  let E := (excPlus J eff o).val
  obtain ⟨k,origin,hu,hr⟩ := exceptionalChange J eff o
  have plane : M.v.opensRange ≤ E.U E.o := by
    rw [origin,hu,ho]
    change M.v.opensRange ≤ M.v ''ᵁ ⊤
    rw [Scheme.Hom.image_top_eq_opensRange]
  choose i hi using covered J eff
  let s := fun z => E.f (k (i z)) z * atO _ z (hi z) (i z).r
  have pos : R27Model68.Twist.Positive J E s := by
    intro j
    obtain ⟨l,rfl⟩ := k.surjective j
    have a : E.U (k l) ≤ l.U := (hu l).le
    refine ⟨res a l.r,fun z h => ?_⟩
    have hz : z ∈ E.U (k (i z)) ⊓ E.U (k l) := ⟨(hu (i z)).symm ▸ hi z,h⟩
    rw [at_res]
    refine ⟨?_,l.nz z (a h),?_⟩
    · dsimp only [s]
      rw [E.tr_spec _ _ z hz,mul_right_comm,hr (i z) l z (hi z) (a h) hz,mul_comm]
    rw [idealAt_affine J z l.V (a h),l.eqn,Ideal.map_span,Set.image_singleton]
  refine ⟨E,fun z => (M.j.stalkMap z).hom (s (M.j z)),plane,fun l => ?_⟩
  obtain ⟨r,h⟩ := pos l
  refine ⟨(M.j.app _).hom r,fun z hz => ?_⟩
  obtain ⟨eq,_,cut⟩ := h (M.j z) hz
  have gc := M.j.germ_stalkMap_apply (E.U l) z hz r
  have ideal : idealAt (I.comap M.a) z =
      Ideal.span {atO _ z hz ((M.j.app _).hom r)} := by
    rw [← excEq Y M,Successor63.pull_eq,cut,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun a => Ideal.span {a}) gc
  refine ⟨?_,?_,ideal⟩
  · dsimp only
    erw [eq,map_mul]
    exact congrArg (fun a => (E.back M.j).f l z * a) gc
  obtain ⟨a,na,ha⟩ := Division.generator _ M.generic.cartier z
  intro zero
  rw [zero,Ideal.span_singleton_eq_bot.mpr rfl,ha] at ideal
  exact nonZeroDivisors.ne_zero na (Ideal.span_singleton_eq_bot.mp ideal)
end Integral


namespace Integral
open Seat58 Seat59 R27Line65
attribute [local instance] Joint.domain Joint.proper Joint.openQ Joint.openZ Joint.project
variable (Y : Seat59.Fixed f) {I : Y.G.X.IdealSheafData} (M : Joint Y.G I)

/-- Generic comparison and all integral twists with a single choice of nets. -/
def System (D : Net Y.G.Y) (E : Net M.T) (w : ∀ z : M.S, O z) : Prop :=
  Nonempty (Y.C.ext ≅ D.L) ∧ Y.G.u.opensRange ≤ D.U D.o ∧ M.v.opensRange ≤ E.U E.o ∧
  R27Model68.Twist.Comparison Y M (D.back Y.G.j) (E.back M.j) w ∧
  ∀ n, M.Present ((((D.back Y.G.j).back M.a).prod ((E.back M.j).pow n)).L)

theorem system (off : ∀ w, Y.G.base.ι w ∉ I.support) :
    ∃ (D : Net Y.G.Y) (E : Net M.T) (w : ∀ z : M.S, O z), System Y M D E w := by
  obtain ⟨D,full,ext,⟨u⟩⟩ := old Y
  obtain ⟨E,w,pl,pos⟩ := plus (initial Y) M off
  refine ⟨D,E,w,ext,full,pl,⟨⟨u⟩,pos,R27Model68.Twist.generator pos,?_⟩,?_⟩
  · rintro e _ N ⟨v⟩ j
    obtain ⟨b,c,t⟩ := R27Model68.Twist.twistMap M.a _ pos u (2-e) v
    obtain ⟨l,B,H,g⟩ := Pull.powers M.a t Y.isLine (isoLine _ v) j
    have : IsOpenImmersion (M.w ≫ M.a) := by rw [M.plane]; exact Y.G.base.openPlane
    have hd : DenseRange (M.w ≫ M.a) := by rw [M.plane]; exact Y.G.base.dense
    exact ⟨B,H,Pull.injection M.a Y.G.π (M.a ≫ Y.G.π) M.w hd l g
      (fun z => pow_ne_zero _ (pow_ne_zero _ (R27Model68.Twist.generator pos z).1))⟩
  intro n
  refine ⟨(D.back M.p).prod (E.pow n),le_inf ?_ pl,?_⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := Scheme.Hom.mem_opensRange.mp hx
    apply full
    apply Scheme.Hom.mem_opensRange.mpr
    exact ⟨y,by rw [← Scheme.Hom.comp_apply,← M.whole.w,Category.id_comp]⟩
  rw [backTwist,backComp,backComp,M.square.w]
  exact ⟨Iso.refl _⟩
end Integral


/- The function-field tests of EndCharts64, Line65 and Step66 generalized
to smooth integral open-plane surfaces. No resolved pencil, auxiliary
free state, good-fibre exception set or choice of branch at infinity. -/
namespace Differential
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open Blowup60 R27Line65 TopologicalSpace
open R27Step66 (bil lowPair Symbol patchDet outsideDet normal_ne compareJac)
structure Site where
  X : Scheme.{0}
  π : X ⟶ sp ℚ
  smooth : Smooth π
  proper : IsProper π
  integral : AlgebraicGeometry.IsIntegral X
  ι : sp BinaryPolynomial ⟶ X
  op : IsOpenImmersion ι
attribute [local instance] Site.smooth Site.proper Site.integral Site.op
structure Arrow (x y : Site) where
  g : y.X ⟶ x.X
  plane : y.ι ≫ g = x.ι

section Read
variable (y : Site)
def fieldMap : Kxy ≃+* y.X.functionField := by
  let j : sp BinaryPolynomial ⟶ y.X := y.ι
  have hj : IsOpenImmersion j := y.op
  let U := j ''ᵁ ⊤
  have ne : Nonempty U := ⟨⟨j (⊥ : PrimeSpectrum BinaryPolynomial),_,trivial,rfl⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen y.X U
    ((isAffineOpen_top _).image_of_isOpenImmersion j)
  let e : BinaryPolynomial ≃+* Γ(y.X,U) := onPatch j
  exact IsFractionRing.ringEquivOfRingEquiv e

abbrev ξ := genericPoint y.X
abbrev planeU := (patch y.ι).val
theorem plane_ne : Nonempty (planeU y) :=
  ⟨⟨_,(⊥ : PrimeSpectrum BinaryPolynomial),trivial,rfl⟩⟩

theorem inside {U : y.X.Opens} (h : Nonempty U) : ξ y ∈ U := by
  obtain ⟨⟨x,hx⟩⟩ := h
  exact (genericPoint_specializes x).mem_open U.isOpen hx

abbrev rho := (fieldMap y).symm
def readRing (V : y.X.Opens) (h : Nonempty V) : Γ(y.X,V) →+* Kxy :=
  (rho y).toRingHom.comp (atO V (ξ y) (inside y h))

theorem readRing_inj (V : y.X.Opens) (h : Nonempty V) :
    Function.Injective (readRing y V h) :=
  (rho y).injective.comp (germ_injective_of_isIntegral _ _ _)

theorem planeRead (P : BinaryPolynomial) :
    readRing y (planeU y) (plane_ne y) (onPatch y.ι P) = inc P := by
  let j : sp BinaryPolynomial ⟶ y.X := y.ι
  have hj : IsOpenImmersion j := y.op
  let U := j ''ᵁ ⊤
  have ne : Nonempty U := plane_ne y
  have := functionField_isFractionRing_of_isAffineOpen y.X U
    ((isAffineOpen_top _).image_of_isOpenImmersion j)
  let e : BinaryPolynomial ≃+* Γ(y.X,U) := onPatch j
  apply (RingEquiv.symm_apply_eq (fieldMap y)).mpr
  exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := Kxy) (L := y.X.functionField) e P).symm


def atField (x : y.X) : O x →+* Kxy :=
  (rho y).toRingHom.comp (algebraMap (O x) y.X.functionField)

theorem atField_inj (x : y.X) : Function.Injective (atField y x) :=
  (rho y).injective.comp (IsFractionRing.injective _ _)

theorem atRead (x : y.X) (V : y.X.Opens) (hx : x ∈ V) (s : Γ(y.X,V)) :
    atField y x (atO V x hx s) = readRing y V ⟨⟨x,hx⟩⟩ s := by
  apply congrArg (rho y)
  exact y.X.presheaf.germ_stalkSpecializes_apply hx (genericPoint_specializes x) s

theorem denseLine (M : y.X.Modules) (line : IsLine M) {U : y.X.Opens} (h : ξ y ∈ U) {s t : Γ(M,U)}
    (eq : germ M s (ξ y) h = germ M t (ξ y) h) : s = t := by
  apply germ_ext M
  intro x hx
  obtain ⟨V,hv,⟨e⟩⟩ := line x
  let W := U ⊓ V
  let i : W ≤ U := inf_le_left
  let j : W ≤ V := inf_le_right
  have nw : Nonempty ↥W := ⟨⟨x,hx,hv⟩⟩
  have hw := inside y nw
  obtain ⟨a,ha⟩ := (Frames.bij M V e.symm j).surjective (cutM M i s)
  obtain ⟨b,hb⟩ := (Frames.bij M V e.symm j).surjective (cutM M i t)
  obtain ⟨c,hc⟩ := coord M e.symm (ξ y) (j hw)
  have E : germ M (Frames.times M V e.symm j a) (ξ y) hw =
      germ M (Frames.times M V e.symm j b) (ξ y) hw := by
    rw [ha,hb,gcut,gcut]; exact eq
  rw [Frames.at_times,Frames.at_times] at E
  have H := congrArg c E
  rw [map_smul,map_smul,hc,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at H
  have ab : a = b := germ_injective_of_isIntegral _ (ξ y) hw H
  have H' := ha.symm.trans ((congrArg (Frames.times M V e.symm j) ab).trans hb)
  rw [← gcut M i x (show x ∈ W from ⟨hx,hv⟩),H',gcut]


abbrev wt (C : Net y.X) (i : C.I) : Kxy := rho y (C.f i (ξ y))
end Read
section Change
variable {x y : Site} (m : Arrow x y)
theorem pointOver (p : sp BinaryPolynomial) : m.g (y.ι p) = x.ι p :=
  congrArg (fun j : sp BinaryPolynomial ⟶ x.X => j p) m.plane

theorem genericOver : m.g (ξ y) = ξ x := by
  obtain ⟨q,_,e⟩ := inside x (plane_ne x)
  have sp : m.g (ξ y) ⤳ m.g (y.ι q) := (genericPoint_specializes (show y.X from y.ι q)).map m.g.continuous
  change x.ι q = ξ x at e
  rw [pointOver m,e] at sp
  exact (sp.antisymm (genericPoint_specializes _)).eq

theorem readGeneric (w : x.X) (hw : w = ξ x) (r : O w →+* Kxy)
    (base : ∀ (h : w ∈ planeU x) (P : BinaryPolynomial),
      r (atO _ w h (onPatch x.ι P)) = inc P) :
    ∀ t : O w, r t = atField x w t := by
  subst w
  have eq : r.comp (fieldMap x).toRingHom = (RingHom.id Kxy) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors BinaryPolynomial)
    apply RingHom.ext
    intro P
    have h : fieldMap x (inc P) = atO _ _ (inside x (plane_ne x)) (onPatch x.ι P) :=
      (RingEquiv.eq_symm_apply (fieldMap x)).mp (planeRead x P).symm
    change r (fieldMap x (inc P)) = inc P
    rw [h,base]
  intro t
  obtain ⟨U,h,s,rfl⟩ := x.X.presheaf.exists_germ_eq (x := ξ x) t
  have l := DFunLike.congr_fun eq (readRing x U ⟨⟨ξ x,h⟩⟩ s)
  change r (fieldMap x ((fieldMap x).symm (atO _ _ h s))) = _ at l
  erw [RingEquiv.apply_symm_apply] at l
  exact l.trans (atRead x _ U h s).symm

theorem readPull (z : y.X) (u : O (m.g z)) :
    atField y z ((m.g.stalkMap z).hom u) = atField x (m.g z) u := by
  have h (t : y.X) (ht : t ∈ planeU y) (hg : m.g t = ξ x) :
      ∀ v, atField y t ((m.g.stalkMap t).hom v) = atField x (m.g t) v := by
    apply readGeneric _ hg ((atField y t).comp (m.g.stalkMap t).hom)
    intro k P
    obtain ⟨q,_,rfl⟩ := ht
    have l : y.ι q ∈ planeU y := ⟨q,trivial,rfl⟩
    have : IsOpenImmersion (show sp BinaryPolynomial ⟶ y.X from y.ι) := y.op
    have : IsOpenImmersion (show sp BinaryPolynomial ⟶ x.X from x.ι) := x.op
    exact (congrArg (atField y _) (underPlane (X := y.X) (Y := x.X) y.ι x.ι m.g m.plane q l k P)).trans
      ((atRead y _ _ _ _).trans (planeRead y P))
  obtain ⟨U,p,s,rfl⟩ := x.X.presheaf.exists_germ_eq (x := m.g z) u
  have q : ξ y ∈ m.g ⁻¹ᵁ U := inside y ⟨⟨z,p⟩⟩
  have r := h _ (inside y (plane_ne y)) (genericOver m) (atO U _ q s)
  exact (congrArg (atField y z) (m.g.germ_stalkMap_apply U z p s)).trans
    ((atRead y z _ p _).trans ((atRead y (ξ y) _ q _).symm.trans
    ((congrArg (atField y _) (m.g.germ_stalkMap_apply U (ξ y) q s).symm).trans
    (r.trans ((atRead x _ U q s).trans (atRead x _ U p s).symm)))))

theorem atGeneric (x : Site) (t : O (ξ x)) : atField x (ξ x) t = rho x t := by
  obtain ⟨U,h,s,rfl⟩ := x.X.presheaf.exists_germ_eq (x := ξ x) t
  exact atRead x _ U h s


theorem weightPull (P : Net x.X) (i : P.I) : wt y (P.back m.g) i = wt x P i := by
  unfold wt
  rw [← atGeneric]
  change atField y (ξ y) ((m.g.stalkMap _).hom (P.f i (m.g (ξ y)))) = _
  rw [readPull,genericOver,atGeneric]


end Change
section Forms
open R27Canonical64
variable (x : Site)
abbrev differentials := Forms.Ω x.π
abbrev K := Forms.det (differentials x)
theorem basis : Forms.Covered (differentials x) := Forms.covered x.π (fieldMap x)
theorem canonical : Canonical x.π (K x) :=
  ⟨Forms.determinant _ (basis x),2,differentials x,Forms.differential x.π,
    Forms.rank _ (basis x),Forms.exterior _⟩
end Forms
section Coordinates
variable (x : Site) {M N : x.X.Modules} (c : StalkCoordinates M)

abbrev readG (s : stalk M (ξ x)) := rho x (c (ξ x) s)

def image (z : x.X) (v : stalk M z) : Kxy :=
  readG x c (M.presheaf.stalkSpecializes (genericPoint_specializes z) v)

def vol (z : x.X) := image x c z ((c z).symm 1)

theorem onGerm (z : x.X) {U : x.X.Opens} (h : z ∈ U) (s : Γ(M,U)) :
    image x c z (germ M s z h) = readG x c (germ M s (ξ x) (inside x ⟨⟨z,h⟩⟩)) :=
  congrArg (readG x c) (M.presheaf.germ_stalkSpecializes_apply h (genericPoint_specializes z) s)

theorem imageMul (z : x.X) (u : O z) (v : stalk M z) :
    image x c z (u • v) = atField x z u * image x c z v := by
  obtain ⟨U,h,r,rfl⟩ := x.X.presheaf.exists_germ_eq (x := z) u
  obtain ⟨V,i,p,s,rfl⟩ := near M z h v
  change image x c z (atO U z h r • _) = atField x z (atO U z h r) * _
  rw [← at_res i z p,← gsmul,onGerm,onGerm,atRead,gsmul]
  unfold readG readRing
  rw [map_smul,smul_eq_mul,map_mul]
  rfl

theorem price (z : x.X) (v : stalk M z) :
    image x c z v = atField x z (c z v) * vol x c z := by
  unfold vol
  rw [← imageMul,← map_smul,smul_eq_mul,mul_one,LinearEquiv.symm_apply_apply]

theorem value (z : x.X) {U : x.X.Opens} (h : z ∈ U) (s : Γ(M,U)) :
    readG x c (germ M s (ξ x) (inside x ⟨⟨z,h⟩⟩)) =
      atField x z (c z (germ M s z h)) * vol x c z :=
  (onGerm x c z h s).symm.trans (price x c z _)

theorem vol_ne (line : IsLine M) (z : x.X) : vol x c z ≠ 0 := by
  obtain ⟨U,h,s,e⟩ := M.presheaf.exists_germ_eq (x := z) ((c z).symm 1)
  change germ M s z h = _ at e
  have one : c z (germ M s z h) = 1 := by rw [e,LinearEquiv.apply_symm_apply]
  have k := value x c z h s
  intro zero
  rw [zero,mul_zero] at k
  let p := inside x (show Nonempty U from ⟨⟨z,h⟩⟩)
  have van : germ M s (ξ x) p = germ M (0 : Γ(M,U)) (ξ x) p := by
    apply (c (ξ x)).injective
    apply (rho x).injective
    exact k.trans (by rw [show germ M (0 : Γ(M,U)) (ξ x) p = 0 from
      map_zero (M.presheaf.germ U (ξ x) p).hom,map_zero,map_zero])
  rw [denseLine x M line p van,show germ M (0 : Γ(M,U)) z h = 0 from
    map_zero (M.presheaf.germ U z h).hom,map_zero] at one
  exact zero_ne_one one

theorem volPair (d : StalkCoordinates N) (l : TensorLaws N) (z : x.X) :
    vol x (l.step c d) z = vol x c z * vol x d z := by
  obtain ⟨U,h,s,e⟩ := M.presheaf.exists_germ_eq (x := z) ((c z).symm 1)
  obtain ⟨V,i,p,t,k⟩ := near N z h ((d z).symm 1)
  change germ M s z h = _ at e
  let u := cutM M i s
  have one : c z (germ M u z p) = 1 := by unfold u; rw [gcut,e,LinearEquiv.apply_symm_apply]
  have two : d z (germ N t z p) = 1 := by rw [k,LinearEquiv.apply_symm_apply]
  have eq := value x (l.step c d) z p (pairSec M N u t)
  rw [l.pairFormula,one,two,mul_one,map_one,one_mul] at eq
  have b := value x c z p u
  have a := value x d z p t
  rw [one,map_one,one_mul] at b
  rw [two,map_one,one_mul] at a
  rw [← eq,← b,← a]
  unfold readG
  rw [l.pairFormula,map_mul]


end Coordinates

section Wedges
open R27Canonical64
variable (x : Site) {U V : x.X.Opens}
abbrev W (U : x.X.Opens) := bil ((Forms.elementary (differentials x)).app U)
abbrev derivX := (Forms.dP x.π).postcomp (Forms.unitMap (Forms.P x.π))
abbrev dx (U : x.X.Opens) : Γ(x.X,U) →+ Γ(differentials x,U) :=
  (derivX x).d (X := Opposite.op U)
abbrev form {U : x.X.Opens} (a b : Γ(x.X,U)) :=
  W x U (dx x U a) (dx x U b)

theorem alternating (s : Γ(differentials x,U)) : W x U s s = 0 :=
  ((Forms.elementary (differentials x)).app U).map_eq_zero_of_eq ![s,s] (i := 0) (j := 1) rfl
    (by decide)

theorem product (a b : Γ(x.X,U)) :
    dx x U (a*b) = a • dx x U b + b • dx x U a :=
  (derivX x).d_mul (X := Opposite.op U) a b

theorem formRes (i : V ≤ U) (a b : Γ(x.X,U)) :
    cutM (K x) i (form x a b) = form x (res i a) (res i b) := by
  refine ((Forms.elementary (differentials x)).natural (homOfLE i) ![dx x U a,dx x U b]).trans ?_
  apply congrArg ((Forms.elementary (differentials x)).app V)
  funext j
  have eq (t : Γ(x.X,U)) : cutM (differentials x) i (dx x U t) = dx x V (res i t) :=
    ((derivX x).d_map (homOfLE i).op t).symm
  fin_cases j
  · exact eq a
  exact eq b

variable (c : StalkCoordinates (K x))

theorem simultaneous (z : x.X) (a b d : O z) :
    ∃ (U : x.X.Opens) (h : z ∈ U) (r s t : Γ(x.X,U)),
      atO U z h r = a ∧ atO U z h s = b ∧ atO U z h t = d := by
  obtain ⟨U,p,r,rfl⟩ := x.X.presheaf.exists_germ_eq (x := z) a
  obtain ⟨V,q,s,rfl⟩ := x.X.presheaf.exists_germ_eq (x := z) b
  obtain ⟨T,k,t,rfl⟩ := x.X.presheaf.exists_germ_eq (x := z) d
  exact ⟨U ⊓ V ⊓ T,⟨⟨p,q⟩,k⟩,res (inf_le_left.trans inf_le_left) r,
    res (inf_le_left.trans inf_le_right) s,res inf_le_right t,at_res _ _ _ _,at_res _ _ _ _,at_res _ _ _ _⟩

abbrev rf (U : x.X.Opens) (h : ξ x ∈ U) := readRing x U ⟨⟨_,h⟩⟩

theorem triple (a b d : Kxy) :
    ∃ (U : x.X.Opens) (h : ξ x ∈ U) (r s t : Γ(x.X,U)),
      rf x U h r = a ∧ rf x U h s = b ∧ rf x U h t = d := by
  obtain ⟨U,p,r,s,t,hr,hs,ht⟩ := simultaneous x (ξ x) (fieldMap x a) (fieldMap x b) (fieldMap x d)
  exact ⟨U,p,r,s,t,(congrArg (rho x) hr).trans ((fieldMap x).symm_apply_apply _),
    (congrArg (rho x) hs).trans ((fieldMap x).symm_apply_apply _),
    (congrArg (rho x) ht).trans ((fieldMap x).symm_apply_apply _)⟩

theorem pairing (a b : Kxy) :
    ∃ j : Kxy, ∀ (U : x.X.Opens) (h : ξ x ∈ U) (r s : Γ(x.X,U)),
      rf x U h r = a → rf x U h s = b → j = readG x c (germ (K x) (form x r s) (ξ x) h) := by
  obtain ⟨V,k,t,u,_,rfl,rfl,_⟩ := triple x a b 0
  refine ⟨readG x c (germ (K x) (form x t u) (ξ x) k),fun U h r s hr hs => ?_⟩
  let i : U ⊓ V ≤ U := inf_le_left
  let l : U ⊓ V ≤ V := inf_le_right
  have w : ξ x ∈ U ⊓ V := ⟨h,k⟩
  have same (d : Γ(x.X,U)) (e : Γ(x.X,V)) (eq : rf x U h d = rf x V k e) :
      res i d = res l e := by
    apply readRing_inj x _ ⟨⟨_,w⟩⟩
    change rho x (atO _ _ w _) = rho x (atO _ _ w _)
    rw [at_res,at_res]; exact eq
  rw [← gcut (K x) l (ξ x) w,← gcut (K x) i (ξ x) w (form x r s),formRes,formRes,
    same r t hr,same s u hs]

def jac (a b : Kxy) := (pairing x c a b).choose

theorem jacSec (h : ξ x ∈ U) (r s : Γ(x.X,U)) :
    jac x c (rf x U h r) (rf x U h s) = readG x c (germ (K x) (form x r s) (ξ x) h) :=
  (pairing x c _ _).choose_spec U h r s rfl rfl

theorem jacVal (z : x.X) (h : z ∈ U) (r s : Γ(x.X,U)) :
    jac x c (atField x z (atO U z h r)) (atField x z (atO U z h s)) =
      atField x z (c z (germ (K x) (form x r s) z h)) * vol x c z := by
  rw [atRead,atRead]
  exact (jacSec x c (inside x ⟨⟨z,h⟩⟩) r s).trans (value x c z h _)

theorem jacAdd (a b d : Kxy) : jac x c (a+b) d = jac x c a d + jac x c b d := by
  obtain ⟨U,h,r,s,t,rfl,rfl,rfl⟩ := triple x a b d
  rw [← map_add,jacSec,jacSec,jacSec]
  have eq : form x (r+s) t = form x r t + form x s t := by
    unfold form; rw [map_add,map_add,LinearMap.add_apply]
  rw [eq,show germ (K x) (form x r t + form x s t) (ξ x) h = _ from
    map_add ((K x).presheaf.germ U (ξ x) h).hom _ _]
  unfold readG
  rw [map_add,map_add]

theorem jacMul (a b d : Kxy) : jac x c (a*b) d = a * jac x c b d + b * jac x c a d := by
  obtain ⟨U,h,r,s,t,rfl,rfl,rfl⟩ := triple x a b d
  rw [← map_mul,jacSec,jacSec,jacSec]
  have eq : form x (r*s) t = r • form x s t + s • form x r t := by
    unfold form; rw [product,map_add,LinearMap.add_apply,map_smul,map_smul,
      LinearMap.smul_apply,LinearMap.smul_apply]
  rw [eq,show germ (K x) (r • form x s t + s • form x r t) (ξ x) h =
      germ (K x) (r • form x s t) (ξ x) h + germ (K x) (s • form x r t) (ξ x) h from
    map_add ((K x).presheaf.germ U (ξ x) h).hom _ _,gsmul,gsmul]
  unfold readG
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
  rfl

theorem jacAlt (a : Kxy) : jac x c a a = 0 := by
  obtain ⟨U,h,r,_,_,rfl,_⟩ := triple x a 0 0
  rw [jacSec,form,alternating,show germ (K x) (0 : Γ(K x,U)) (ξ x) h = 0 from
    map_zero ((K x).presheaf.germ U (ξ x) h).hom]
  unfold readG
  rw [map_zero,map_zero]

end Wedges

section Generation
open R27Canonical64 IsLocalRing


variable (x : Site) (c : StalkCoordinates (K x)) (z : x.X)

theorem wedgeUnit :
    ∃ (U : x.X.Opens) (h : z ∈ U) (r s : Γ(differentials x,U)),
      IsUnit (c z (germ (K x) (W x U r s) z h)) := by
  obtain ⟨U,h,a,ha⟩ := basis x z
  obtain ⟨V,i,p,s,hs⟩ := near (K x) z h ((c z).symm 1)
  obtain ⟨T,j,k,w,hw⟩ := Forms.locallyLift (Forms.wedgePre (differentials x)) s z p
  obtain ⟨b,_⟩ := ha T (j.trans i)
  obtain ⟨u,hu⟩ := (Forms.topWedge b).surjective w
  have eq : u • W x T (b 0) (b 1) = cutM (K x) j s := by
    have hb : ![b 0,b 1] = ⇑b := by funext l; fin_cases l <;> rfl
    change u • Forms.includeW (differentials x) T (Forms.wedge _ T ![b 0,b 1]) = _
    rw [hb,← map_smul]
    exact (congrArg (Forms.includeW (differentials x) T) hu).trans hw
  have h1 : c z (germ (K x) (u • W x T (b 0) (b 1)) z k) = 1 := by
    rw [eq,gcut,hs,LinearEquiv.apply_symm_apply]
  rw [gsmul,map_smul,smul_eq_mul] at h1
  exact ⟨T,k,b 0,b 1,isUnit_of_mul_isUnit_right (h1.symm ▸ isUnit_one)⟩

theorem diffUnit :
    ∃ (U : x.X.Opens) (h : z ∈ U) (r s : Γ(x.X,U)),
      IsUnit (c z (germ (K x) (form x r s) z h)) := by
  obtain ⟨U,h,r,s,hg⟩ := wedgeUnit x c z
  let P := Forms.P x.π
  obtain ⟨V,i,p,u,hu⟩ := Forms.locallyLift P r z h
  obtain ⟨T,j,k,v,hv⟩ := Forms.locallyLift P (cutM (differentials x) i s) z p
  let l := j.trans i
  have e : Forms.embed P T (Forms.res P j u) = cutM (differentials x) l r := by
    rw [← Forms.embedRes,hu]
    exact Forms.resRes (differentials x).val j i r
  have e' : Forms.embed P T v = cutM (differentials x) l s :=
    hv.trans (Forms.resRes (differentials x).val j i s)
  have we : cutM (K x) l (W x U r s) =
      W x T (Forms.embed P T (Forms.res P j u)) (Forms.embed P T v) := by
    rw [e,e']
    refine ((Forms.elementary (differentials x)).natural (homOfLE l) ![r,s]).trans ?_
    apply congrArg ((Forms.elementary (differentials x)).app T)
    funext n; fin_cases n <;> rfl
  rw [← gcut (K x) l z k,we] at hg
  by_contra! bad
  let _ := Forms.alg x.π T
  let L := fun t : Γ(K x,T) => c z (germ (K x) t z k)
  have ad (r s) : L (r+s) = L r + L s :=
    (congrArg (c z) (map_add ((K x).presheaf.germ T z k).hom r s)).trans (map_add _ _ _)
  have mu (a : Γ(x.X,T)) (r) : L (a • r) = atO T z k a * L r :=
    (congrArg (c z) (gsmul _ _ _ a r)).trans (map_smul _ _ _)
  exact (lowPair (atO T z k) (KaehlerDifferential.D ℚ Γ(x.X,T))
    (KaehlerDifferential.span_range_derivation _ _) (Forms.embed P T) (W x T) L ad mu
    (bad T k) (Forms.res P j u) v) hg

end Generation

section Symbols
open IsLocalRing R27Canonical64

def bracket (x : Site) (c : StalkCoordinates (K x)) : Symbol Kxy where
  j := jac x c
  add := jacAdd x c
  mul := jacMul x c
  alt := jacAlt x c
  skew a b := by
    obtain ⟨U,h,r,s,_,rfl,rfl,_⟩ := triple x a b 0
    have e := alternating x (dx x U r + dx x U s)
    rw [map_add (W x U),LinearMap.add_apply,map_add,map_add,alternating,alternating,zero_add,add_zero] at e
    have k : form x r s = -form x s r := eq_neg_of_add_eq_zero_left e
    rw [jacSec,jacSec,k,show germ (K x) (-form x s r) (ξ x) h = -germ (K x) (form x s r) (ξ x) h
      from map_neg ((K x).presheaf.germ U (ξ x) h).hom _]
    unfold readG
    rw [map_neg,map_neg]

theorem lattice (x : Site) (c : StalkCoordinates (K x)) (z : x.X) :
    Nonempty (R27Step66.Lattice (atField x z) (bracket x c) (vol x c z)) := by
  let i := atField x z
  let J := bracket x c
  let v := vol x c z
  have nz := vol_ne x c (canonical x).1 z
  have calcJ (a b : O z) : ∃ t, J.j (i a) (i b) = i t * v := by
    obtain ⟨U,p,r,s,_,rfl,rfl,_⟩ := simultaneous x z a b 0
    exact ⟨_,jacVal x c z p r s⟩
  choose j hj using calcJ
  have cancel (a b : O z) (eq : i a * v = i b * v) : a = b :=
    atField_inj x z (mul_right_cancel₀ nz eq)
  refine ⟨nz,⟨j,?_,?_,?_,?_⟩,hj,?_⟩
  · intro a b d
    apply cancel
    rw [← hj,map_add,J.add,hj,hj,map_add,add_mul]
  · intro a b d
    apply cancel
    rw [← hj,map_mul,J.mul,hj,hj,map_add,map_mul,map_mul]
    ring
  · intro a
    apply cancel
    rw [← hj,J.alt,map_zero,zero_mul]
  · intro a b
    apply cancel
    rw [← hj,J.skew,hj,map_neg,neg_mul]
  obtain ⟨U,h,r,s,hu⟩ := diffUnit x c z
  let a := atO U z h r
  let b := atO U z h s
  have eq : j a b = c z (germ (K x) (form x r s) z h) :=
    cancel _ _ ((hj a b).symm.trans (jacVal x c z h r s))
  exact ⟨a,b,show IsUnit (j a b) by rw [eq]; exact hu⟩

end Symbols

section Extension
variable (y : Site) {M N : y.X.Modules}
  (c : StalkCoordinates M) (d : StalkCoordinates N)

theorem imageInj (h : IsLine M) (z : y.X) : Function.Injective (image y c z) := by
  intro v w eq
  rw [price,price] at eq
  exact (c z).injective (atField_inj y z (mul_right_cancel₀ (vol_ne y c h z) eq))

/-- A single generic scalar and integral maps of stalks give regular
sections, by comparison on every specialization, including all base points. -/
theorem extendScale (h : IsLine N) (b : Kxy) (g : ∀ z, stalk M z ≃ₗ[O z] stalk N z)
    (eq : ∀ z v, image y d z (g z v) = b * image y c z v)
    (U : y.X.Opens) (s : Γ(M,U)) : ∃ t : Γ(N,U), ∀ z (p : z ∈ U),
      germ N t z p = g z (germ M s z p) := by
  apply realizeByGerms N (fun z : ↥U => g z.val (germ M s z.val z.property))
  rintro ⟨z,hz⟩
  obtain ⟨V,i,k,t,e⟩ := near N z hz (g z (germ M s z hz))
  have q := eq z (germ M s z hz)
  rw [← e,onGerm,onGerm] at q
  refine ⟨V,i,k,t,fun w p => imageInj y d h w ?_⟩
  rw [eq,onGerm,onGerm]
  exact q

theorem scaleIso (hm : IsLine M) (hn : IsLine N) (b : Kxy) (nb : b ≠ 0)
    (eq : ∀ z, ∃ u : O z, IsUnit u ∧ atField y z u * vol y d z = b * vol y c z) :
    ∃ Θ : N ≅ M, ∀ U (p : ξ y ∈ U) (s : Γ(M,U)),
      readG y d (germ N (Θ.inv.app U s) (ξ y) p) = b * readG y c (germ M s (ξ y) p) := by
  choose u hu he using eq
  let g := fun z => ((c z).trans (LinearEquiv.smulOfUnit (M := O z) (hu z).unit)).trans (d z).symm
  have rule (z) (v) : image y d z (g z v) = b * image y c z v := by
    have l : d z (g z v) = u z * c z v := (d z).apply_symm_apply _
    rw [price,price,l,map_mul,mul_right_comm,he,mul_right_comm,mul_assoc]
  have back (z) (v) : image y c z ((g z).symm v) = b⁻¹ * image y d z v := by
    rw [← (g z).apply_symm_apply v,LinearEquiv.symm_apply_apply,rule,inv_mul_cancel_left₀ nb]
  choose F H using extendScale y c d hn b g rule
  choose G J using extendScale y d c hm b⁻¹ (fun z => (g z).symm) back
  let A (U : y.X.Opens) : Γ(M,U) ≃ₗ[Γ(y.X,U)] Γ(N,U) :=
    { toFun := F U, invFun := G U
      left_inv := by
        intro s; apply germ_ext M; intro x h
        rw [J,H,LinearEquiv.symm_apply_apply]
      right_inv := by
        intro t; apply germ_ext N; intro x h
        rw [H,J,LinearEquiv.apply_symm_apply]
      map_add' := by
        intro s t; apply germ_ext N; intro x h
        rw [H]
        exact (congrArg (g x) (map_add (M.presheaf.germ U x h).hom s t)).trans
          ((map_add (g x) _ _).trans ((congrArg₂ (· + ·) (H U s x h).symm (H U t x h).symm).trans
            (map_add (N.presheaf.germ U x h).hom _ _).symm))
      map_smul' := by
        intro a t; apply germ_ext N; intro x h
        change germ N (F U (a • t)) x h = germ N (a • F U t) x h
        rw [H,gsmul,gsmul,map_smul,H] }
  refine ⟨(liftSheafIso M (PresheafOfModules.isoMk (fun U => (A U.unop).toModuleIso) ?_)).symm,?_⟩
  · intro U V i
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
    apply germ_ext N; intro x h
    change germ N (F V.unop (cutM M i.unop.le t)) x h =
      germ N (cutM N i.unop.le (F U.unop t)) x h
    erw [H,gcut M i.unop.le x h t,gcut N i.unop.le x h,H]
  intro U p s
  have h := rule (ξ y) (germ M s (ξ y) p)
  rw [← H,onGerm,onGerm] at h
  exact h
end Extension

end Differential

namespace Differential
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open Blowup60 R27Line65 TopologicalSpace IsLocalRing Successor63
open R27Step66 (patchDet outsideDet normal_ne compareJac)
attribute [local instance] Site.smooth Site.proper Site.integral Site.op Joint.domain Joint.proper Joint.openQ

abbrev before (Y : Stage f) : Site :=
  ⟨Y.G.X,Y.G.π,Y.G.smooth,Y.G.proper,Y.G.integral,Y.G.base.ι,Y.G.base.openPlane⟩

abbrev after (Y : Stage f) {I : Y.G.X.IdealSheafData}
    (M : Joint Y.G I) (sm : Smooth (M.a ≫ Y.G.π)) : Site :=
  ⟨M.S,M.a ≫ Y.G.π,sm,inferInstance,M.domain,M.w,M.openQ⟩

variable (Y : Stage f) (p : Y.G.X) (M : Joint Y.G (vanishing {p}))
  (sm : Smooth (M.a ≫ Y.G.π))

/-- A comparison of actual canonical lattices with one common normalization
for the entire orbit, including the complement of the exceptional fibre. -/
theorem determinant (closed : IsClosed ({p} : Set Y.G.X)) (out : p ∉ Set.range Y.G.base.ι)
    (c : StalkCoordinates (K (before Y))) (d : StalkCoordinates (K (after Y M sm))) :
    ∃ t : Kxy, t ≠ 0 ∧
    ∀ (z : M.S) (e : O z), e ∈ (O z)⁰ →
      idealAt ((vanishing {p}).comap M.a) z = Ideal.span {e} →
      ∃ w : O z, IsUnit w ∧ vol (before Y) c (M.a z) =
        atField (after Y M sm) z (e*w) * (t * vol (after Y M sm) d z) := by
  let x := before Y
  let y := after Y M sm
  let m : Arrow x y := ⟨M.a,M.plane⟩
  have := LocallyOfFiniteType.isLocallyNoetherian Y.G.π
  obtain ⟨L⟩ := lattice x c (ξ x)
  obtain ⟨R⟩ := lattice y d (ξ y)
  let X := bracket x c
  let Z := bracket y d
  let t := X.j (inc (MvPolynomial.X 0)) (inc (MvPolynomial.X 1)) /
    Z.j (inc (MvPolynomial.X 0)) (inc (MvPolynomial.X 1))
  have cmp := compareJac X Z t (div_mul_cancel₀ _ (normal_ne R)).symm
  refine ⟨t,div_ne_zero (normal_ne L) (normal_ne R),?_⟩
  intro z e re he
  obtain ⟨a⟩ := lattice x c (M.a z)
  obtain ⟨b⟩ := lattice y d z
  let r := (M.a.stalkMap z).hom
  rw [pull_eq] at he
  by_cases hz : M.a z = p
  swap
  · have top := Closed.away Y p closed _ hz
    rw [top,Ideal.map_top] at he
    obtain ⟨j,hj,_⟩ := retract M.generic z (RingHom.id _) r (RingHom.comp_id _) (by
      refine ⟨1,one_mem _,?_⟩
      rw [top,Ideal.map_top,Ideal.span_singleton_one])
    exact outsideDet r (fun c => ⟨j c,DFunLike.congr_fun hj c⟩) a b (readPull m z)
      (atField_inj y z) cmp (Ideal.span_singleton_eq_top.mp he.symm)
  have cen : idealAt (vanishing {p}) (M.a z) = maximalIdeal (O (M.a z)) := by
    rw [hz]; exact Division.atClosed _ closed
  have dim := Closed.atClosed Y (M.a z) (hz.symm ▸ closed)
  obtain ⟨u,v,gen,_⟩ := Closed.whole Y (M.a z) (hz.symm ▸ closed) (hz.symm ▸ out)
  obtain ⟨alg,fin⟩ := Closed.finite Y (M.a z) (hz.symm ▸ closed)
  let η := RingEquiv.refl (Y.G.X.residueField (M.a z))
  have lift : Closed.Lift r := by
    intro D _ _ i s _ h h'
    exact retract M.generic z i s h (by rw [cen]; exact h')
  rw [cen] at he
  have g := he
  rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton] at g
  rcases choose_chart u v r re g with div|div
  · exact patchDet η r a b (readPull m z) cmp dim lift re he gen div
  exact patchDet η r a b (readPull m z) cmp dim lift re he (gen.trans Ideal.span_pair_comm) div

section Lines
variable (x : Site) (I : x.X.IdealSheafData)
abbrev boundaryLine := DivLine.L I
abbrev logPair := tensor (K x) (boundaryLine x I)

theorem boundarySpec (nc : HasSimpleNormalCrossings I) : LineOf I (boundaryLine x I) := by
  have := LocallyOfFiniteType.isLocallyNoetherian x.π
  have sep : IsSeparated (x.π ≫ terminal.from (sp ℚ)) := inferInstance
  rw [show x.π ≫ terminal.from _ = terminal.from x.X from Subsingleton.elim _ _] at sep
  exact DivLine.lineOf _ nc

theorem chosen (nc : HasSimpleNormalCrossings I) :
    Nonempty (logCanonicalBundle x.π I ≅ logPair x I) :=
  selectedIso (ξ x) (selected (canonical x) (boundarySpec x I nc)) (canonical x) (boundarySpec x I nc)

structure Data where
  c : StalkCoordinates (K x)
  d : StalkCoordinates (boundaryLine x I)
  s : Γ(boundaryLine x I,⊤)
  spec : ∀ z, let a := d z (germ _ s z trivial)
              idealAt I z = Ideal.span {a} ∧ a ∈ (O z)⁰
  laws : TensorLaws (boundaryLine x I)

theorem data (nc : HasSimpleNormalCrossings I) : Nonempty (Data x I) := by
  obtain ⟨F,_⟩ := Frames.localFrames _ (canonical x).1
  obtain ⟨l,s,hs⟩ := boundarySpec x I nc
  choose d hd using hs
  exact ⟨F.basis,d,s,hd,Classical.choice (lawsOfLine _ l)⟩
end Lines

namespace Data
variable {x : Site} {I : x.X.IdealSheafData} (A : Data x I)
abbrev cut (z : x.X) := A.d z (germ _ A.s z trivial)
abbrev total : StalkCoordinates (logPair x I) := A.laws.step A.c A.d
abbrev base := readG x A.d (germ _ A.s (ξ x) trivial)
theorem base_ne : A.base ≠ 0 :=
  (map_ne_zero_iff _ (rho x).injective).mpr (nonZeroDivisors.ne_zero (A.spec _).2)
theorem sectionAt (z : x.X) : atField x z (A.cut z) * vol x A.d z = A.base :=
  (value x A.d z (U := ⊤) trivial A.s).symm
end Data
end Differential


namespace Differential
open Seat58 Seat59 Origin62 R27Terminal63 Blowup60 R27Line65
attribute [local instance] Site.smooth Site.proper Site.integral Site.op Joint.domain Joint.proper Joint.openQ

theorem arithmetic {R : Type} [CommRing R] (i : R →+* Kxy) (n : ℕ) (d e g u w : R)
    (hu : IsUnit u) (hw : IsUnit w) (a b t k l p q : Kxy) (na : a ≠ 0) (nt : t ≠ 0)
    (old : i d * p = a) (new : i g * q = b) (det : k = i (e*w) * (t*l))
    (bal : d * e^n = e*g*u) :
    ∃ v : R, IsUnit v ∧ i e ^ n * (i v * (l*q)) = b / (a*t) * (k*p) := by
  obtain ⟨v,hv⟩ := (show u ∣ w from hu.dvd)
  have unit := isUnit_of_mul_isUnit_right (hv ▸ hw : IsUnit (u*v))
  refine ⟨v,unit,?_⟩
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (mul_ne_zero na nt)).mpr
  have h := congrArg i bal
  rw [map_mul,map_pow,map_mul,map_mul] at h
  rw [← old,← new,det,hv,map_mul,map_mul]
  linear_combination i v * l * q * p * t * h

variable (Y : Stage f) (p : Y.G.X) (M : Joint Y.G (vanishing {p}))
  (sm : Smooth (M.a ≫ Y.G.π))

theorem discrepancy (closed : IsClosed ({p} : Set Y.G.X)) (out : p ∉ Set.range Y.G.base.ι)
    (A : Data (before Y) (Closed.levelD Y)) (B : Data (after Y M sm) (M.boundary f Y.r))
    (b : ℕ) (balance : Closed.Balance Y p M b) :
    ∃ r : Kxy, r ≠ 0 ∧ ∀ (z : M.S) (e : O z), e ∈ (O z)⁰ →
      idealAt ((vanishing {p}).comap M.a) z = Ideal.span {e} →
      ∃ v : O z, IsUnit v ∧ atField (after Y M sm) z e ^ (2-b) *
        (atField (after Y M sm) z v * vol (after Y M sm) B.total z) =
          r * vol (before Y) A.total (M.a z) := by
  obtain ⟨t,nt,det⟩ := determinant Y p M sm closed out A.c B.c
  refine ⟨B.base/(A.base*t),div_ne_zero B.base_ne (mul_ne_zero A.base_ne nt),?_⟩
  intro z e re he
  obtain ⟨w,uw,hw⟩ := det z e re he
  let g := B.cut z
  let d := (M.a.stalkMap z).hom (A.cut (M.a z))
  have hd : idealAt ((Closed.levelD Y).comap M.a) z = Ideal.span {d} := by
    rw [Successor63.pull_eq,(A.spec _).1,Ideal.map_span,Set.image_singleton]
  have hg : idealAt (M.boundary f Y.r) z = Ideal.span {g} := (B.spec z).1
  have eq : Ideal.span {e*g} = Ideal.span {d * e^(2-b)} := by
    rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_pow,← hd,← he,← hg]
    exact (balance z).2.symm
  obtain ⟨u,hu,bu⟩ := Division.generators (mul_mem re (B.spec z).2) eq
  let m : Arrow (before Y) (after Y M sm) := ⟨M.a,M.plane⟩
  have h : atField (after Y M sm) z d = atField (before Y) (M.a z) (A.cut (M.a z)) :=
    readPull m _ _
  unfold Data.total
  simp only [volPair]
  refine arithmetic _ _ d e g u w hu uw _ _ _ _ _ _ _ A.base_ne nt ?_ (B.sectionAt z) hw bu
  rw [h]
  exact A.sectionAt _

section Weights
variable (x : Site) {L : x.X.Modules} (c : StalkCoordinates L) (D : Net x.X)
theorem isoWeight (a : L ≅ D.L) :
    ∃ r : Kxy, r ≠ 0 ∧ ∀ (i : D.I) (z : x.X), z ∈ D.U i →
      ∃ u : O z, IsUnit u ∧ atField x z u * vol x c z = wt x D i * r := by
  obtain ⟨u,hu,eq⟩ := Division.frames (matching D a c (ξ x)).choose (c (ξ x))
  refine ⟨rho x u,(hu.map _).ne_zero,fun i z h => ?_⟩
  let s := a.inv.app _ (D.base i)
  refine ⟨_,(coordUnit c s z h).mp (splitGen D a i z h),?_⟩
  rw [← value]
  unfold readG
  rw [eq,(matching D a c (ξ x)).choose_spec i,map_mul,mul_comm]

theorem positiveWeight {J : x.X.IdealSheafData} {w : ∀ z : x.X, O z}
    (h : R27Model68.Twist.Positive J D w) (i : D.I) (z : x.X) (p : z ∈ D.U i) :
    atField x z (w z) * wt x D i = atField x z (D.f i z) * rho x (w (ξ x)) := by
  obtain ⟨s,hs⟩ := h i
  have q := inside x (show Nonempty (D.U i) from ⟨⟨z,p⟩⟩)
  rw [(hs z p).1,(hs (ξ x) q).1,map_mul,map_mul,atRead]
  unfold wt readRing
  change _ * rho x (atO _ _ q s) * _ = _
  ring
end Weights
end Differential


namespace Differential
open Seat58 Seat59 Origin62 R27Terminal63 Blowup60 R27Line65
attribute [local instance] Site.smooth Site.proper Site.integral Site.op Joint.domain Joint.proper Joint.openQ

theorem normalize {R : Type} [CommRing R] (i : R →+* Kxy)
    (n : ℕ) (e o a t j : R) (ho : IsUnit o) (ha : IsUnit a) (ht : IsUnit t) (hj : IsUnit j)
    (k l m A b c P Q : Kxy) (nc : c ≠ 0)
    (old : i a * k = P*A) (move : i e ^ n * (i t*l) = b*k)
    (pos : i e * Q = i o * c) (net : i j * m = P * Q ^ n) :
    ∃ u : R, IsUnit u ∧ i u * l = (b*A/c^n) * m := by
  obtain ⟨u,hu⟩ := (show j ∣ a*t*o^n from hj.dvd)
  have un := isUnit_of_mul_isUnit_right (hu ▸ (ha.mul ht).mul (ho.pow n) : IsUnit (j*u))
  refine ⟨u,un,?_⟩
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (pow_ne_zero _ nc)).mpr
  apply (hj.map i).mul_right_inj.mp
  calc
    _ = i (a*t*o^n) * l * c^n := by rw [hu,map_mul]; ring
    _ = i a * (i e ^ n * (i t*l)) * Q^n := by
      rw [map_mul,map_mul,map_pow,show i a*i t*i o^n*l*c^n = i a*i t*l*(i o*c)^n by
        rw [mul_pow]; ring,← pos,mul_pow]; ring
    _ = _ := by rw [move]; linear_combination b * Q^n * old - b*A * net

section Transport
variable {x y : Site} (m : Arrow x y) {L : x.X.Modules} {N : y.X.Modules}
  (c : StalkCoordinates L) (d : StalkCoordinates N) (D : Net x.X)
  {J : y.X.IdealSheafData} {E : Net y.X} {w : ∀ z : y.X, O z}

/-- Glue using one generically defined scalar. The separate stalk units
are used in both directions by scaleIso. -/
theorem transport (a : L ≅ D.L) (line : IsLine N) (pos : R27Model68.Twist.Positive J E w)
    (n : ℕ) (b : Kxy) (nb : b ≠ 0)
    (move : ∀ z, ∃ v : O z, IsUnit v ∧ atField y z (w z) ^ n *
      (atField y z v * vol y d z) = b * vol x c (m.g z)) :
    Nonempty (N ≅ ((D.back m.g).prod (E.pow n)).L) := by
  obtain ⟨A,na,old⟩ := isoWeight x c D a
  let F := (D.back m.g).prod (E.pow n)
  obtain ⟨t,ht⟩ := R27Step66.netCoordinates F
  let r := rho y (w (ξ y))
  have nr : r ≠ 0 := (map_ne_zero_iff _ (rho y).injective).mpr
    (R27Model68.Twist.generator pos _).1
  suffices goal : ∀ z, ∃ u : O z, IsUnit u ∧ atField y z u * vol y d z = (b*A/r^n) * vol y t z by
    obtain ⟨iso,_⟩ := scaleIso y t d F.line line _ (div_ne_zero (mul_ne_zero nb na)
      (pow_ne_zero _ nr)) goal
    exact ⟨iso⟩
  intro z
  obtain ⟨i,hi⟩ := D.cover (m.g z)
  obtain ⟨j,hj⟩ := E.cover z
  have hz : z ∈ F.U (i,j) := ⟨hi,hj⟩
  let u := F.f (i,j) z
  have net : atField y z u * vol y t z = wt x D i * wt y E j ^ n := by
    have hv := value y t z hz (F.base (i,j))
    unfold readG at hv
    erw [ht,ht] at hv
    refine hv.symm.trans ?_
    rw [← weightPull m]
    change rho y ((D.back m.g).f i (ξ y) * E.f j (ξ y) ^ n) = _
    rw [map_mul,map_pow]
  obtain ⟨v,hv,ev⟩ := move z
  obtain ⟨a,ha,ea⟩ := old i _ hi
  refine normalize _ n _ _ _ v u (E.unit j z hj) (ha.map (m.g.stalkMap z).hom)
    hv (F.unit _ z hz) _ _ _ A _ _ _ _ nr ?_ ev (positiveWeight y E pos j z hj) net
  rw [readPull]
  exact ea
end Transport

variable (Y : Stage f) (p : Y.G.X) (M : Joint Y.G (vanishing {p}))
  (sm : Smooth (M.a ≫ Y.G.π))

include sm in
/-- The selected log bundle itself, with the sign determined by the
whole-divisor balance. This also handles a strict level branch at p. -/
theorem identify (closed : IsClosed ({p} : Set Y.G.X)) (out : p ∉ Set.range Y.G.base.ι)
    (nc : HasSimpleNormalCrossings (M.boundary f Y.r))
    (b : ℕ) (bal : Closed.Balance Y p M b) (D : Net Y.G.X) (E : Net M.S)
    (w : ∀ z : M.S, O z) (u : Y.bundle ≅ D.L)
    (pos : R27Model68.Twist.Positive ((vanishing {p}).comap M.a) E w) :
    Nonempty (logCanonicalBundle (M.a ≫ Y.G.π) (M.boundary f Y.r) ≅ ((D.back M.a).prod (E.pow (2-b))).L) := by
  let x := before Y
  let y := after Y M sm
  let m : Arrow x y := ⟨M.a,M.plane⟩
  obtain ⟨a⟩ := chosen x (Closed.levelD Y) Y.crossing
  obtain ⟨d⟩ := chosen y (M.boundary f Y.r) nc
  obtain ⟨A⟩ := data x (Closed.levelD Y) Y.crossing
  obtain ⟨B⟩ := data y (M.boundary f Y.r) nc
  obtain ⟨r,nr,h⟩ := discrepancy Y p M sm closed out A B b bal
  have line := R27Canonical64.tensorLine (canonical y).1 (boundarySpec y (M.boundary f Y.r) nc).1
  have move (z : M.S) := h z (w z)
    (mem_nonZeroDivisors_iff_ne_zero.mpr (R27Model68.Twist.generator pos z).1)
    (R27Model68.Twist.generator pos z).2
  obtain ⟨v⟩ := transport m A.total B.total D (a.symm ≪≫ u) line pos (2-b) r nr move
  exact ⟨d ≪≫ v⟩
end Differential


section Assembly
open Seat58 Seat59 Origin62 Blowup60 R27Tail65
attribute [local instance] Joint.domain Joint.proper Joint.openQ Joint.openZ
variable (Y : Seat59.Fixed f) {I : Y.G.X.IdealSheafData} (M : Joint Y.G I)

/-- A single tuple, before any bigness proof on the refinement or any box. -/
structure Plan where
  sm : Smooth (M.a ≫ Y.G.π)
  nc : HasNormalCrossings (M.boundary f Y.r)
  pres : M.Present (Joint.log Y M)
  rank : Ranks Y (Joint.surfaceBase Y M sm nc pres)
  P : M.Package (Joint.log Y M)

namespace Plan
variable {Y M}
abbrev base (A : Plan Y M) := Joint.surfaceBase Y M A.sm A.nc A.pres
def Local (A : Plan Y M) (T : Tests) : Prop :=
  ∀ B : Big A.base.π (Joint.log Y M),
    Germs (Y := Y) (Seat59.comparison ⟨A.base,B⟩ A.P.W A.P.atlas A.P.metric) M.a T
theorem big (A : Plan Y M) (h : Y.big) : Big A.base.π (Joint.log Y M) :=
  keepBig ((rankCriterion Y A.base).mpr A.rank) h
theorem supply (A : Plan Y M) (T : Tests) (loc : A.Local T) : Supply Y T :=
  ⟨A.base,M.a,rfl,M.plane,rfl,A.rank,A.P.m,A.P.b,A.P.W,A.P.atlas,A.P.metric,loc⟩
end Plan

theorem assemblePlan (one : Y.G.B = 1) (pol : ∃ H : Net M.S, Polar H)
    (sm : Smooth (M.a ≫ Y.G.π)) (nc : HasNormalCrossings (M.boundary f Y.r))
    {D : Net Y.G.Y} {E : Net M.T} {w : ∀ z : M.S, O z} (sys : Integral.System Y M D E w)
    (b : ℕ) (hb : b = 1 ∨ b = 2)
    (eq : Nonempty (Joint.log Y M ≅ (((D.back Y.G.j).back M.a).prod ((E.back M.j).pow (2-b))).L)) :
    Nonempty (Plan Y M) := by
  obtain ⟨N,hn,⟨v⟩⟩ := sys.2.2.2.2 (2-b)
  have pres : M.Present (Joint.log Y M) := ⟨N,hn,⟨Classical.choice eq ≪≫ v⟩⟩
  have fin := Degree.onJoint Y M sm nc pres
  have ext := R27Model68.Twist.graphExtends Y M sm nc pres fin sys.2.2.2.1 b hb eq
  exact ⟨sm,nc,pres,(rankCriterion _ _).mp ext,Classical.choice (M.package one pol _ pres)⟩

/-- Arithmetic and metric data, the actual log isomorphism, and all ranks
are obtained before asking for real local equations on this model. -/
theorem orbitPlan (one : Y.G.B = 1) (total : AlgebraicGeometry.IsIntegral Y.G.Y)
    (polar : ∃ H : Net Y.G.X, Polar H)
    (p : Y.G.X) (closed : IsClosed ({p} : Set Y.G.X)) (out : p ∉ Set.range Y.G.base.ι) :
    ∃ (M : Joint Y.G (vanishing {p})) (A : Plan Y M),
      HasSimpleNormalCrossings (M.boundary f Y.r) ∧
      (∃ (b : ℕ) (D : Net Y.G.Y) (E : Net M.T) (w : ∀ z : M.S, O z),
        (b = 1 ∨ b = 2) ∧ Closed.Balance (initial Y) p M b ∧ Integral.System Y M D E w ∧
        Nonempty (Joint.log Y M ≅ (((D.back Y.G.j).back M.a).prod ((E.back M.j).pow (2-b))).L)) ∧
      (Y.big → Big A.base.π (Joint.log Y M)) ∧ ∀ T, A.Local T → Supply Y T := by
  obtain ⟨M,sm,nc,_,b,hb,bal⟩ := Closed.step (initial Y) total p closed out
  obtain ⟨D,E,w,sys⟩ := Integral.system Y M (by
    intro z
    change Y.G.base.ι z ∉ ((vanishing {p}).support : Set Y.G.X)
    rw [Closed.support (initial Y) p closed]
    exact fun h => out ⟨z,h⟩)
  have cp := sys.2.2.2.1
  have eq := Differential.identify (initial Y) p M sm closed out nc b bal _ _ w (Classical.choice cp.1) cp.2.1
  obtain ⟨A⟩ := assemblePlan Y M one (M.polar polar) sm (Seat59.normal nc) sys b hb eq
  exact ⟨M,A,nc,⟨b,D,E,w,hb,bal,sys,eq⟩,A.big,A.supply⟩
end Assembly


namespace Family
open R27Pencil59
variable {K : IntermediateField ℚ ℂ}
abbrev Aut (K : IntermediateField ℚ ℂ) := K ≃ₐ[ℚ] K
def terms (L : Finset (R27Lists67.Poly K)) : Finset (R27Lists67.Poly K) :=
  L.powerset.image (fun J => ∏ Q ∈ J, Q)

theorem stable (L : Finset (R27Lists67.Poly K))
    (closed : ∀ Q ∈ L, ∀ σ : Aut K, act σ Q ∈ L)
    (Q : R27Lists67.Poly K) (h : Q ∈ terms L) (σ : Aut K) : act σ Q ∈ terms L := by
  obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp h
  have sub := Finset.mem_powerset.mp hJ
  refine Finset.mem_image.mpr ⟨J.image (act σ),Finset.mem_powerset.mpr ?_,?_⟩
  · intro z hz
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
    exact closed r (sub hr) σ
  have inj : Function.Injective (act σ) := MvPolynomial.map_injective _ σ.injective
  rw [map_prod,Finset.prod_image inj.injOn]

theorem isolate (S : Submodule K (R27Lists67.Poly K)) (F : Aut K → R27Lists67.Poly K)
    (s : Finset (Aut K)) (one : 1 ∈ s)
    (tr : ∀ a : K, ∑ σ ∈ s, σ a • F σ ∈ S) : F 1 ∈ S := by
  induction s using Finset.strongInductionOn generalizing F with
  | _ s ih =>
    by_cases eq : s = {1}
    · simpa [eq] using tr 1
    obtain ⟨τ,hτ,ne⟩ : ∃ τ ∈ s, τ ≠ 1 := by
      by_contra! h
      exact eq (Finset.eq_singleton_iff_unique_mem.mpr ⟨one,h⟩)
    obtain ⟨x,hx⟩ : ∃ x : K, x ≠ τ x := by
      by_contra! h
      exact ne (AlgEquiv.ext fun x => (h x).symm)
    let G : Aut K → R27Lists67.Poly K := fun σ => (σ x - τ x) • F σ
    have ev : ∀ a : K, ∑ σ ∈ s.erase τ, σ a • G σ ∈ S := by
      intro a
      rw [Finset.sum_erase_eq_sub hτ,show G τ = 0 by simp [G],smul_zero,sub_zero]
      have q := S.sub_mem (tr (a*x)) (S.smul_mem (τ x) (tr a))
      rw [Finset.smul_sum,← Finset.sum_sub_distrib] at q
      convert q using 1
      apply Finset.sum_congr rfl
      intro σ _
      simp only [G,map_mul,smul_smul,← sub_smul,mul_sub,mul_comm (σ a) (τ x)]
    have h := ih (s.erase τ) (Finset.erase_ssubset hτ) G
      (Finset.mem_erase.mpr ⟨Ne.symm ne,one⟩) ev
    have k := S.smul_mem (x - τ x)⁻¹ h
    change (x - τ x)⁻¹ • (x - τ x) • F 1 ∈ S at k
    rwa [inv_smul_smul₀ (sub_ne_zero.mpr hx)] at k
end Family


namespace Family
open R27Pencil59
variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] [Normal ℚ K]

theorem descend (L : Finset (R27Lists67.Poly K))
    (closed : ∀ Q ∈ L, ∀ σ : Aut K, act σ Q ∈ L) :
    ∃ B : Finset BinaryPolynomial, 1 ∈ B ∧
      Submodule.span K (rational K '' (B : Set BinaryPolynomial)) =
        Submodule.span K (terms L : Set (R27Lists67.Poly K)) := by
  have : IsGalois ℚ K := ⟨⟩
  let S := Submodule.span K (terms L : Set (R27Lists67.Poly K))
  let U : Set BinaryPolynomial := {Q | rational K Q ∈ S}
  let W := Submodule.span K (rational K '' U)
  let _ := Fintype.ofFinite (Aut K)
  have span (P : R27Lists67.Poly K) (hP : P ∈ terms L) : P ∈ W := by
    let F := fun σ : Aut K => act σ P
    have e : F 1 = P := by
      change MvPolynomial.map (RingHom.id K) P = P
      ext; simp [MvPolynomial.coeff_map]
    rw [← e]
    apply isolate W F Finset.univ (Finset.mem_univ _)
    intro a
    let v := ∑ σ : Aut K, σ a • F σ
    have hv : v ∈ S := by
      apply Submodule.sum_mem
      intro σ _
      exact S.smul_mem _ (Submodule.subset_span (stable L closed P hP σ))
    have fixed (τ : Aut K) : act τ v = v := by
      unfold v
      rw [map_sum]
      refine Finset.sum_bijective (fun σ => τ * σ) (Group.mulLeft_bijective τ)
        (fun _ => by simp) (fun σ _ => ?_)
      simp only [MvPolynomial.smul_eq_C_mul,map_mul,F,act,MvPolynomial.map_C,MvPolynomial.map_map]
      rfl
    obtain ⟨Q,hQ⟩ := fixedPolynomial v fixed
    exact Submodule.subset_span (show v ∈ rational K '' U from ⟨Q,show extend K Q ∈ S by rw [hQ]; exact hv,hQ⟩)
  choose T sub mem using fun P : ↥(terms L) =>
    Submodule.mem_span_finite_of_mem_span (span P.val P.property)
  let H := Finset.univ.biUnion T
  have incl (Q) (h : Q ∈ H) : Q ∈ rational K '' U := by
    obtain ⟨P,_,hP⟩ := Finset.mem_biUnion.mp h
    exact sub P hP
  choose R hR eq using fun Q : ↥H => incl _ Q.property
  let B := insert (1 : BinaryPolynomial) (Finset.univ.image R)
  refine ⟨B,Finset.mem_insert_self _ _,le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)⟩
  · rintro _ ⟨P,hP,rfl⟩
    rcases Finset.mem_insert.mp hP with rfl|h
    · apply Submodule.subset_span
      exact Finset.mem_image.mpr ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _),by
        simp [rational]⟩
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
    exact hR q
  intro Q hQ
  refine Submodule.span_mono ?_ (mem ⟨Q,hQ⟩)
  intro a ha
  let q : ↥H := ⟨a,Finset.mem_biUnion.mpr ⟨⟨Q,hQ⟩,Finset.mem_univ _,ha⟩⟩
  exact ⟨R q,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩),eq q⟩
end Family

namespace Family
open R27Pencil59
variable {K : IntermediateField ℚ ℂ}

/-- A simultaneous homogeneous coordinate system, at one local ring. -/
def Primitive {R F : Type} [CommRing R] [Field F] (i : R →+* F) (v : R27Lists67.Poly K →+* F)
    (d : R) (U : Set (R27Lists67.Poly K)) : Prop :=
  (∀ Q ∈ U, ∃ a : R, i a = i d * v Q) ∧ ∃ Q ∈ U, ∃ a : R, IsUnit a ∧ i a = i d * v Q

variable {R F : Type} [CommRing R] [Field F] (i : R →+* F) (v : R27Lists67.Poly K →+* F)
  (d : R)

theorem ratios (inj : Function.Injective i) (nd : d ≠ 0)
    (L : Finset (R27Lists67.Poly K)) (pr : Primitive i v d (terms L)) :
    ∀ Q ∈ L, ∃ a b : R, (IsUnit a ∨ IsUnit b) ∧ b ∣ d ∧ b ≠ 0 ∧ v Q * i b = i a := by
  have : Nontrivial R := ⟨d,0,nd⟩
  obtain ⟨h,T,hT,u,hu,eu⟩ := pr
  obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hT
  have sub := Finset.mem_powerset.mp hJ
  have val (s : Finset (R27Lists67.Poly K)) (hs : s ⊆ L) :=
    h _ (Finset.mem_image.mpr ⟨s,Finset.mem_powerset.mpr hs,rfl⟩)
  intro Q hQ
  by_cases q : Q ∈ J
  · obtain ⟨b,eb⟩ := val (J.erase Q) ((Finset.erase_subset _ _).trans sub)
    have eq : v Q * i b = i u := by
      rw [eb,eu,← Finset.mul_prod_erase J (fun x => x) q]
      simp only [map_mul]
      ring
    obtain ⟨a,ea⟩ := val {Q} (Finset.singleton_subset_iff.mpr hQ)
    simp only [Finset.prod_singleton] at ea
    have join : d * u = b * a := inj (by rw [map_mul,map_mul,ea,← eq]; ring)
    obtain ⟨r,hr⟩ := (show u ∣ 1 from hu.dvd)
    have dvd : b ∣ d := ⟨a*r,by rw [← mul_assoc,← join,mul_assoc,← hr,mul_one]⟩
    exact ⟨u,b,.inl hu,dvd,ne_zero_of_dvd_ne_zero nd dvd,eq⟩
  obtain ⟨a,ea⟩ := val (insert Q J) (Finset.insert_subset hQ sub)
  refine ⟨a,u,.inr hu,hu.dvd,hu.ne_zero,?_⟩
  rw [ea,eu,Finset.prod_insert q,map_mul]
  ring

variable [IsLocalRing R]
theorem changeSpan (inj : Function.Injective i) (k : K →+* R)
    (compat : ∀ a, v (MvPolynomial.C a) = i (k a))
    {U V : Set (R27Lists67.Poly K)} (sp : Submodule.span K U = Submodule.span K V)
    (pr : Primitive i v d U) : Primitive i v d V := by
  have ext (W : Set (R27Lists67.Poly K)) (J : Ideal R)
      (h : ∀ Q ∈ W, ∃ a ∈ J, i a = i d * v Q) :
      ∀ Q ∈ Submodule.span K W, ∃ a ∈ J, i a = i d * v Q := by
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx => exact h _ hx
    | zero => exact ⟨0,J.zero_mem,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha,e⟩ := hx
      obtain ⟨b,hb,g⟩ := hy
      exact ⟨a+b,J.add_mem ha hb,by rw [map_add,e,g,map_add,mul_add]⟩
    | smul c x _ hx =>
      obtain ⟨a,ha,e⟩ := hx
      exact ⟨k c * a,J.mul_mem_left _ ha,by
        rw [MvPolynomial.smul_eq_C_mul,map_mul,map_mul,compat,e]; ring⟩
  have h (Q) (hQ : Q ∈ V) : ∃ a : R, i a = i d * v Q := by
    obtain ⟨a,_,e⟩ := ext U ⊤ (fun P hp => (pr.1 _ hp).imp (fun _ e => ⟨trivial,e⟩))
      Q (sp.symm ▸ Submodule.subset_span hQ)
    exact ⟨a,e⟩
  refine ⟨h,?_⟩
  by_contra! bad
  obtain ⟨P,hP,a,ha,e⟩ := pr.2
  have small (Q) (hQ : Q ∈ V) : ∃ r ∈ IsLocalRing.maximalIdeal R, i r = i d * v Q := by
    obtain ⟨r,er⟩ := h _ hQ
    exact ⟨r,fun u => bad Q hQ r u er,er⟩
  obtain ⟨b,hb,eb⟩ := ext V _ small P (sp ▸ Submodule.subset_span hP)
  exact hb ((inj (e.trans eb.symm)) ▸ ha)
end Family

namespace Graph
open Seat58 Origin62 Blowup60 R27Initial66
attribute [local instance] Joint.domain Joint.proper Joint.openQ

def weighted (n : ℕ) (Q : BinaryPolynomial) : model.X.IdealSheafData :=
  centreIdeal Q * (show model.X.IdealSheafData from Wall)^(n-Q.totalDegree)
def centre (B : Finset BinaryPolynomial) : model.X.IdealSheafData :=
  ⨆ Q : ↥B, weighted (B.sup MvPolynomial.totalDegree) Q

theorem away (B : Finset BinaryPolynomial) (one : 1 ∈ B) (w : sp BinaryPolynomial) :
    model.base.ι w ∉ (centre B).support := by
  have le : weighted (B.sup MvPolynomial.totalDegree) 1 ≤ centre B :=
    le_iSup (fun Q : ↥B => weighted (B.sup MvPolynomial.totalDegree) Q) ⟨1,one⟩
  intro h
  have k := Scheme.IdealSheafData.support_antitone le h
  rw [weighted,Scheme.IdealSheafData.support_mul] at k
  rcases k with k|k
  · exact centreAway 1 w k
  generalize B.sup MvPolynomial.totalDegree - (1 : BinaryPolynomial).totalDegree = n at k
  by_cases hn : n = 0
  · rw [hn,pow_zero,show (1 : Origin62.model.X.IdealSheafData) = ⊤ from rfl,
      (Scheme.IdealSheafData.support_eq_bot_iff _).mpr rfl] at k
    exact k.elim
  rw [Scheme.IdealSheafData.support_pow _ _ hn] at k
  change model.base.ι w ∈ ((vanishing (X := model.X) (Set.range (Successor63.entry model))ᶜ).support : Set model.X) at k
  rw [Successor63.boundary_support] at k
  exact k ⟨w,rfl⟩

theorem stalkSup {S : Scheme.{0}} {ι : Type} (J : ι → S.IdealSheafData) (z : S) :
    idealAt (⨆ i, J i) z = ⨆ i, idealAt (J i) z := by
  obtain ⟨U,h,hz,_⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : S.Opens) from trivial)
  simp only [idealAt_affine _ _ ⟨U,h⟩ hz,Scheme.IdealSheafData.ideal_iSup,iSup_apply,Ideal.map_iSup]

theorem stalkPow {S : Scheme.{0}} (J : S.IdealSheafData) (n : ℕ) (z : S) :
    idealAt (J^n) z = (idealAt J z)^n := by
  obtain ⟨U,h,hz,_⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : S.Opens) from trivial)
  erw [idealAt_affine _ _ ⟨U,h⟩ hz,Scheme.IdealSheafData.ideal_pow,Pi.pow_apply,Ideal.map_pow,
    idealAt_affine J _ ⟨U,h⟩ hz]

abbrev num (P : BinaryPolynomial) (i : Fin 3) :=
  onPatch (std (R := ℚ) i).embed ((std i).d (homogeneous P))

theorem pencil (P : BinaryPolynomial) (i : Fin 3) (x : R27Initial66.Q) (h : x ∈ patchOf i) :
    idealAt (centreIdeal P) x = Ideal.span {atO _ x h (num P i), (atO _ x h (den i))^P.totalDegree} := by
  by_cases e : 0 < P.totalDegree
  · have hc : centreIdeal P = (projective61 P e).1.Z := by
      unfold centreIdeal; exact dite_eq_left e
    erw [hc,Successor.allFrames (projective61 P e).1 x
      (Origin62.Twist.readAt P.totalDegree (std i) x (inChart i h))]
    let a := Origin62.Twist.readAt P.totalDegree (std i) x (inChart i h)
    change Ideal.span (Set.range (vals P x a)) = _
    have ha : vals P x a 0 = atO _ x h (num P i) := readAtPatch i x h (homogeneous_degree P)
    have hb : vals P x a 1 = atO _ x h (den i)^P.totalDegree :=
      (orderedSecond P i x h).trans (map_pow _ _ _)
    congr 1
    ext t
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp [ha,hb]
    rintro (rfl|hs)
    · exact ⟨0,ha⟩
    exact ⟨1,hb.trans hs.symm⟩
  erw [centreIdeal,dite_eq_right e,Nat.eq_zero_of_not_pos e,pow_zero,Ideal.span_insert,
    Ideal.span_singleton_one,sup_top_eq]
  exact offSupport _ _ (by rw [(Scheme.IdealSheafData.support_eq_bot_iff _).mpr rfl];exact id)
end Graph


namespace Graph
open Seat58 Origin62 Blowup60 R27Initial66
attribute [local instance] Joint.domain Joint.proper Joint.openQ
abbrev base : Differential.Site :=
  ⟨Q,pi0,model.smooth,model.proper,model.integral,(std 2).embed,inferInstance⟩

set_option maxHeartbeats 600000

theorem cleared (P : BinaryPolynomial) (i : Fin 3) (x : R27Initial66.Q) (h : x ∈ patchOf i) :
    Differential.atField base x (atO _ x h (num P i)) =
    Seat58.inc P * Differential.atField base x (atO _ x h (den i)) ^ P.totalDegree := by
  let z := Differential.ξ base
  have hz : z ∈ patchOf i := genericChart i
  have hv : z ∈ V := genericChart 2
  have pl : Differential.readRing base V ⟨⟨z,hv⟩⟩ (onPatch (std 2).embed P) = Seat58.inc P := by
    exact Differential.planeRead base P
  rw [Differential.atRead,Differential.atRead,← pl]
  change Differential.rho base (atO _ z hz (num P i)) =
    Differential.rho base (atO _ z hv (onPatch (std 2).embed P)) *
      Differential.rho base (atO _ z hz (den i)) ^ P.totalDegree
  rw [← map_pow,← map_mul]
  apply congrArg (Differential.rho base)
  apply Origin62.Twist.inj z
  apply ((Origin62.Twist.unit (std i) z (inChart i hz)).pow P.totalDegree).mul_left_inj.mp
  have a (j : Fin 3) (q : z ∈ patchOf j) :
      Origin62.Twist.inc z (atO _ z q (num P j)) *
        Origin62.Twist.poly z (MvPolynomial.X j) ^ P.totalDegree =
        Origin62.Twist.poly z (homogeneous P) := by
    unfold num
    rw [← readAtPatch j z q (homogeneous_degree P),Origin62.Twist.read_global]
    exact Origin62.Twist.ratio_val (std j) (homogeneous_degree P) z (inChart j q)
  have e := a 2 hv
  unfold num at e
  rw [show (std (R := ℚ) 2).d (homogeneous P) = P from Origin62.planeRead P] at e
  change _ * Origin62.Twist.poly z (MvPolynomial.X i) ^ _ =
    _ * Origin62.Twist.poly z (MvPolynomial.X i) ^ _
  rw [a i hz,map_mul,map_pow,mul_assoc,← mul_pow]
  rw [show Origin62.Twist.inc z (atO _ z hz (den i)) * Origin62.Twist.poly z (MvPolynomial.X i) = Origin62.Twist.poly z (MvPolynomial.X 2) from coordinateValue i 2 z hz]
  exact e.symm

theorem nz (i : Fin 3) (x : R27Initial66.Q) (h : x ∈ patchOf i) :
    atO _ x h (den i) ≠ 0 := by
  have : AlgebraicGeometry.IsIntegral Q := model.integral
  apply (map_ne_zero_iff _ (germ_injective_of_isIntegral _ x h)).mpr
  unfold den
  apply (map_ne_zero_iff _ (onPatch (std i).embed).injective).mpr
  have hz : (std (R := ℚ) i).d (MvPolynomial.X 2) = 1 ∨
      (std (R := ℚ) i).d (MvPolynomial.X 2) = MvPolynomial.X 1 := by
    fin_cases i
    · exact .inr ((std (R := ℚ) 0).var 1)
    · exact .inr ((std (R := ℚ) 1).var 1)
    exact .inl (std (R := ℚ) 2).unit
  rcases hz with hz|hz
  · rw [hz]; exact one_ne_zero
  rw [hz]; exact MvPolynomial.X_ne_zero _

theorem scale {R : Type} [CommRing R] {m n : ℕ} (le : m ≤ n) (t a : R) :
    Ideal.span {a,t^m} * (Ideal.span {t})^(n-m) = Ideal.span {a*t^(n-m),t^n} := by
  rw [Ideal.span_insert,Ideal.span_singleton_pow,Ideal.sup_mul,
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,
    ← pow_add,Nat.add_sub_of_le le,Ideal.span_insert]

theorem scaleRead {R F : Type} [CommRing R] [Field F] (r : R →+* F) {m n : ℕ}
    (le : m ≤ n) (t a : R) (u : F) (ha : r a = u * r t ^ m) :
    r (a * t^(n-m)) = r (t^n) * u := by
  rw [map_mul,ha,map_pow,map_pow,mul_assoc,← pow_add,Nat.add_sub_of_le le,mul_comm]

theorem tuple (B : Finset BinaryPolynomial) (x : model.X) :
    ∃ (a : ↥B → O x) (d : O x), d ≠ 0 ∧
      (∃ a : O x, idealAt (show model.X.IdealSheafData from Wall) x = Ideal.span {a} ∧ d = a ^ B.sup MvPolynomial.totalDegree) ∧
      idealAt (centre B) x = ⨆ Q, Ideal.span {a Q,d} ∧
      ∀ Q, Differential.atField base x (a Q) = Differential.atField base x d * Seat58.inc Q.val := by
  obtain ⟨i,h⟩ : ∃ i : Fin 3, x ∈ patchOf i := by
    obtain ⟨i,y,rfl⟩ := (coordCover ℚ).exists_eq x
    exact ⟨i,y,trivial,rfl⟩
  let n := B.sup MvPolynomial.totalDegree
  let t := atO _ x h (den i)
  let a := fun Q : ↥B => atO _ x h (num Q.val i) * t^(n-Q.val.totalDegree)
  refine ⟨a,t^n,pow_ne_zero _ (nz i x h),⟨t,R27Initial66.reduced i x h,rfl⟩,?_,?_⟩
  · rw [centre,stalkSup]
    apply iSup_congr
    intro Q
    have le : Q.val.totalDegree ≤ n := Finset.le_sup Q.property
    rw [weighted,stalkProd,stalkPow]
    have hp : idealAt (centreIdeal Q.val) x =
        Ideal.span {atO _ x h (num Q.val i),t^Q.val.totalDegree} := pencil Q.val i x h
    have hr : idealAt (show model.X.IdealSheafData from Wall) x = Ideal.span {t} :=
      R27Initial66.reduced i x h
    exact (congrArg₂ (· * ·) hp (congrArg (· ^ (n-Q.val.totalDegree)) hr)).trans (scale le _ _)
  intro Q
  have le : Q.val.totalDegree ≤ n := Finset.le_sup Q.property
  exact scaleRead (Differential.atField base x) le _ _ _ (cleared Q.val i x h)
end Graph

namespace Graph
open Seat58 Origin62 Blowup60 R27Terminal63 IsLocalRing
attribute [local instance] Joint.domain Joint.proper Joint.openQ

theorem divide {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {ι : Type}
    (i : ι) (a : ι → R) (d e : R) (ne : e ≠ 0)
    (h : (⨆ j, Ideal.span {a j,d}) = Ideal.span {e}) :
    ∃ (c : ι → R) (b : R), d = e*b ∧ (∀ j, a j = e*c j) ∧
      (IsUnit b ∨ ∃ j, IsUnit (c j)) := by
  have le (j) : Ideal.span {a j,d} ≤ Ideal.span {e} :=
    (le_iSup (fun j => Ideal.span {a j,d}) j).trans h.le
  have div (j) : e ∣ a j :=
    Ideal.mem_span_singleton.mp (le j (Ideal.subset_span (by simp)))
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (le i (Ideal.subset_span
    (show d ∈ ({a i,d} : Set R) by simp)))
  choose c hc using div
  refine ⟨c,b,hb,hc,?_⟩
  by_contra! none
  have small : Ideal.span {e} ≤ Ideal.span {e} * maximalIdeal R := by
    conv_lhs => rw [← h]
    apply iSup_le
    intro j
    apply Ideal.span_le.mpr
    rintro u (rfl|rfl)
    · exact Ideal.mem_span_singleton_mul.mpr ⟨c j,none.2 j,(hc j).symm⟩
    exact Ideal.mem_span_singleton_mul.mpr ⟨b,none.1,hb.symm⟩
  obtain ⟨u,hu,eq⟩ := Ideal.mem_span_singleton_mul.mp (small (Ideal.subset_span (Set.mem_singleton e)))
  exact hu (isUnit_iff_exists_inv.mpr ⟨1,by rw [mul_one]; exact mul_left_cancel₀ ne (by rw [mul_one];exact eq)⟩)

def Clears {S : Scheme.{0}} (p : S ⟶ Origin62.model.X) (z : S) (d : O z) (n : ℕ) : Prop :=
  ∃ t : O (p z), idealAt (show model.X.IdealSheafData from R27Initial66.Wall) (p z) =
    Ideal.span {t} ∧ d ∣ ((p.stalkMap z).hom t)^n

theorem primitive {K : IntermediateField ℚ ℂ} (B : Finset BinaryPolynomial) (one : 1 ∈ B)
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S] (p : S ⟶ model.X) (z : S)
    (principal : ∃ e : O z, e ≠ 0 ∧ idealAt ((centre B).comap p) z = Ideal.span {e}) :
    ∃ d : O z, Clears p z d (B.sup MvPolynomial.totalDegree) ∧ ∀ {R F : Type} [CommRing R] [Field F]
      (φ : O z →+* R) (i : R →+* F) (v : R27Lists67.Poly K →+* F) (l : Kxy →+* F),
      (∀ t, i (φ ((p.stalkMap z).hom t)) = l (Differential.atField base (p z) t)) →
      (∀ P, v (rational K P) = l (Seat58.inc P)) →
      φ d ≠ 0 ∧ Family.Primitive i v (φ d) (rational K '' (B : Set BinaryPolynomial)) := by
  obtain ⟨e,ne,he⟩ := principal
  obtain ⟨a,t,nt,⟨x,hx,tx⟩,eq,read⟩ := tuple B (p z)
  let r := (p.stalkMap z).hom
  rw [Successor63.pull_eq,eq,Ideal.map_iSup] at he
  simp only [Ideal.map_span,Set.image_insert_eq,Set.image_singleton] at he
  obtain ⟨c,d,hd,hc,unit⟩ := divide (⟨1,one⟩ : ↥B) (r ∘ a) (r t) e ne he
  refine ⟨d,⟨x,hx,e,?_⟩,?_⟩
  · rw [← map_pow,← tx,hd,mul_comm]
  intro R F _ _ φ i v l comp rat
  have h0 : i (φ e) * i (φ d) ≠ 0 := by
    rw [← map_mul,← map_mul,← hd,comp]
    exact (map_ne_zero_iff _ l.injective).mpr
      ((map_ne_zero_iff _ (Differential.atField_inj base _)).mpr nt)
  have test (Q : ↥B) : i (φ (c Q)) = i (φ d) * v (rational K Q.val) := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul h0)
    rw [← mul_assoc,← map_mul,← map_mul,← map_mul,← map_mul,← hc,← hd,
      Function.comp_apply,comp,comp,read,map_mul,rat]
  refine ⟨fun hd' => h0 (by rw [hd',map_zero,mul_zero]),?_,?_⟩
  · rintro _ ⟨Q,hQ,rfl⟩
    exact ⟨_,test ⟨Q,hQ⟩⟩
  rcases unit with h|⟨Q,hQ⟩
  · exact ⟨_,⟨1,one,rfl⟩,φ d,h.map φ,by simp [rational]⟩
  exact ⟨_,⟨_,Q.property,rfl⟩,_,hQ.map φ,test Q⟩

/-- Principal spreading as in DivLine.cartier, with a separate stalk proof. -/
theorem cartier {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S] [IsLocallyNoetherian S] (I : S.IdealSheafData)
    (cr : ∀ z : S, ∃ d : O z, d ≠ 0 ∧ idealAt I z = Ideal.span {d}) : IsEffectiveCartier I := by
  intro x
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : S.Opens) from trivial)
  let U : S.affineOpens := ⟨V,hV⟩
  let t : V := ⟨x,hx⟩
  let q := hV.primeIdealOf t
  have noeth : IsNoetherianRing Γ(S,V) := IsLocallyNoetherian.component_noetherian U
  let alg : Algebra Γ(S,V) (O x) := (S.presheaf.germ V x hx).hom.toAlgebra
  have loc : IsLocalization.AtPrime (O x) q.asIdeal := hV.isLocalization_stalk t
  obtain ⟨d,nd,e⟩ := cr x
  rw [idealAt_affine I x U hx] at e
  obtain ⟨a,ha,na,w,hw,clear⟩ := DivLine.principalNear (I.ideal U) q.asIdeal (O x) d nd e
  have unit : IsUnit ((S.presheaf.germ V x hx).hom w) :=
    IsLocalization.map_units (O x) (⟨w,hw⟩ : q.asIdeal.primeCompl)
  let W := S.affineBasicOpen (U := U) w
  have hx' : x ∈ W.val := (S.mem_basicOpen w x hx).mpr unit
  let r := (S.presheaf.map (homOfLE (S.affineBasicOpen_le (V := U) w)).op).hom
  have ne : Nonempty W.val := ⟨⟨x,hx'⟩⟩
  refine ⟨W,hx',r a,mem_nonZeroDivisors_iff_ne_zero.mpr ?_,?_⟩
  · intro h
    apply na
    apply germ_injective_of_isIntegral _ x hx
    have he : (S.presheaf.germ W.val x hx').hom (r a) = (S.presheaf.germ V x hx).hom a :=
      S.presheaf.germ_res_apply _ x hx' a
    rw [← he,h,map_zero,map_zero]
  let alg' : Algebra Γ(S,V) Γ(S,W.val) := r.toAlgebra
  have loc' : IsLocalization.Away w Γ(S,W.val) := hV.isLocalization_basicOpen w
  have u : IsUnit (r w) := IsLocalization.Away.algebraMap_isUnit w (S := Γ(S,W.val))
  rw [← I.map_ideal (show W ≤ U from S.affineBasicOpen_le w)]
  change Ideal.map r (I.ideal U) = Ideal.span {r a}
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem r ha))
  intro z hz
  apply Ideal.mem_span_singleton.mpr
  have div := map_dvd r (clear z hz)
  rw [map_mul] at div
  exact (u.dvd_mul_left).mp div

end Graph
namespace Graph
open Seat58 Origin62 Blowup60 R27Terminal63 R27Tail65
attribute [local instance] Joint.domain Joint.proper Joint.openQ

variable {G : Seat59.IntegralPlane} {I J : G.X.IdealSheafData}

theorem split (M : Joint G (I * J)) :
    IsEffectiveCartier (I.comap M.a) ∧ IsEffectiveCartier (J.comap M.a) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (M.a ≫ G.π)
  have s (z : M.S) : (∃ a : O z, a ≠ 0 ∧ idealAt (I.comap M.a) z = Ideal.span {a}) ∧
      (∃ a : O z, a ≠ 0 ∧ idealAt (J.comap M.a) z = Ideal.span {a}) := by
    obtain ⟨e,re,h⟩ := Division.generator _ M.generic.cartier z
    rw [Successor63.pull_eq,stalkProd,Ideal.map_mul] at h
    rw [Successor63.pull_eq,Successor63.pull_eq]
    exact splitProd _ _ (nonZeroDivisors.ne_zero re) h
  exact ⟨cartier _ (fun z => (s z).1),cartier _ (fun z => (s z).2)⟩

theorem refines (off : ∀ z, G.base.ι z ∉ I.support) (M : Joint G I) (N : Joint G (I * J)) :
    ∃ g : N.S ⟶ M.S, g ≫ M.a = N.a ∧ N.w ≫ g = M.w := by
  obtain ⟨g,h,_⟩ := M.generic.universal N.a (.inr (split N).1)
  refine ⟨g,h,?_⟩
  have one : I.comap (M.w ≫ M.a) = ⊤ := by
    rw [M.plane]
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    erw [Scheme.IdealSheafData.support_comap]
    exact bot_unique fun z hz => (off z hz).elim
  apply (M.generic.universal (M.w ≫ M.a) (.inl one)).unique
  · rw [Category.assoc,h,N.plane,M.plane]
  rfl
end Graph
namespace Graph
open Seat58 Origin62 Blowup60 R27Terminal63 R27Tail65 R27Pencil59
attribute [local instance] Joint.domain Joint.proper Joint.openQ

/-- All coefficients and all three readings are retained, even at repeated indices. -/
structure Descent (T : Tests) where
  K : IntermediateField ℚ ℂ
  finite : FiniteDimensional ℚ K
  normal : Normal ℚ K
  P : Fin 3 → R27Lists67.Poly K
  L : Finset (R27Lists67.Poly K)
  B : Finset BinaryPolynomial
  read : ∀ i x, evaluate K x (P i) = (T i x : ℂ)
  mem : ∀ i, P i ∈ L
  orbit : ∀ Q, Q ∈ L ↔ ∃ (σ : Family.Aut K) (i : Fin 3), act σ (P i) = Q
  stable : ∀ Q ∈ L, ∀ σ : Family.Aut K, act σ Q ∈ L
  one : 1 ∈ B
  span : Submodule.span K (rational K '' (B : Set BinaryPolynomial)) =
    Submodule.span K (Family.terms L : Set (R27Lists67.Poly K))

theorem descend {T : Tests} (h : OrbitList T) : Nonempty (Descent T) := by
  obtain ⟨K,fin,nor,P,L,e,m,a,s⟩ := h
  obtain ⟨B,u,k⟩ := Family.descend L s
  exact ⟨K,fin,nor,P,L,B,e,m,a,s,u,k⟩

variable {T : Tests} {S : Scheme.{0}}
def Resolved (A : Descent T) (p : S ⟶ model.X) : Prop :=
  ∀ z : S, ∃ d : O z, Clears p z d (A.B.sup MvPolynomial.totalDegree) ∧ ∀ {R F : Type} [CommRing R] [IsLocalRing R] [Field F]
      (φ : O z →+* R) (i : R →+* F) (v : R27Lists67.Poly A.K →+* F)
      (l : Kxy →+* F) (k : A.K →+* R),
      Function.Injective i →
      (∀ t, i (φ ((p.stalkMap z).hom t)) = l (Differential.atField base (p z) t)) →
      (∀ P, v (rational A.K P) = l (Seat58.inc P)) →
      (∀ a, v (MvPolynomial.C a) = i (k a)) →
      φ d ≠ 0 ∧ ∀ Q ∈ A.L, ∃ a b : R, (IsUnit a ∨ IsUnit b) ∧ b ∣ φ d ∧ b ≠ 0 ∧ v Q * i b = i a

theorem resolve [AlgebraicGeometry.IsIntegral S] (A : Descent T) (p : S ⟶ model.X)
    (eff : IsEffectiveCartier ((centre A.B).comap p)) : Resolved A p := by
  intro z
  obtain ⟨e,ne,he⟩ := Division.generator _ eff z
  obtain ⟨d,clear,hd⟩ := primitive (K := A.K) A.B A.one p z ⟨_,nonZeroDivisors.ne_zero ne,he⟩
  refine ⟨d,clear,?_⟩
  intro R F _ _ _ φ i v l k inj comp rat sc
  obtain ⟨nd,pr⟩ := hd φ i v l comp rat
  exact ⟨nd,Family.ratios i v _ inj nd A.L (Family.changeSpan i v _ inj k sc A.span pr)⟩

variable (Y : Seat59.Fixed f) (ρ : Y.G.X ⟶ model.X)
theorem axesOff (pl : Y.G.base.ι ≫ ρ = model.base.ι) (A B : BinaryPolynomial) :
    ∀ w, Y.G.base.ι w ∉ ((baseNet A B f).comap ρ).support := by
  intro w
  rw [baseNet,Scheme.IdealSheafData.support_comap,Scheme.IdealSheafData.support_mul,
    Scheme.IdealSheafData.support_mul]
  change ¬ ((ρ (Y.G.base.ι w) ∈ (centreIdeal A).support ∨
    ρ (Y.G.base.ι w) ∈ (centreIdeal B).support) ∨ ρ (Y.G.base.ι w) ∈ (centreIdeal f).support)
  erw [← Scheme.Hom.comp_apply,pl]
  exact not_or.mpr ⟨not_or.mpr ⟨centreAway A w,centreAway B w⟩,centreAway f w⟩

abbrev combined (A B : BinaryPolynomial) (C : Descent T) :=
  ((baseNet A B f).comap ρ) * ((centre C.B).comap ρ)

theorem family (total : AlgebraicGeometry.IsIntegral Y.G.Y)
    (polar : ∃ H : Net Y.G.X, Polar H)
    (pl : Y.G.base.ι ≫ ρ = model.base.ι) (A B : BinaryPolynomial)
    (M : Joint Y.G ((baseNet A B f).comap ρ)) (h : OrbitList T) :
    ∃ (C : Descent T) (N : Joint Y.G (combined Y ρ A B C)) (g : N.S ⟶ M.S),
      g ≫ M.a = N.a ∧ N.w ≫ g = M.w ∧ Resolved C (N.a ≫ ρ) ∧
      (∃ H : Net N.S, Polar H) ∧
      N.boundary f Y.r = ((Closed.levelD (initial Y)).comap N.a).radical ∧
      ∃ (D : Net Y.G.Y) (E : Net N.T) (w : ∀ z : N.S, O z), Integral.System Y N D E w := by
  obtain ⟨C⟩ := descend h
  have off (w) : Y.G.base.ι w ∉ (combined Y ρ A B C).support := by
    rw [combined,Scheme.IdealSheafData.support_mul]
    refine not_or.mpr ⟨axesOff Y ρ pl A B w,?_⟩
    rw [Scheme.IdealSheafData.support_comap]
    change ρ (Y.G.base.ι w) ∉ (centre C.B).support
    erw [← Scheme.Hom.comp_apply,pl]
    exact away C.B C.one w
  obtain ⟨N⟩ := joint Y.G total _ off
  obtain ⟨g,ga,gw⟩ := refines (axesOff Y ρ pl A B) M N
  refine ⟨C,N,g,ga,gw,resolve C _ ?_,N.polar polar,Closed.pullBoundary (initial Y) N,Integral.system Y N off⟩
  rw [Scheme.IdealSheafData.comap_comp]
  exact (split N).2
end Graph


namespace Graph
open Seat58 Origin62 R27Tail65

/-- Pull the one tuple to a local extension holding all coefficients.
Project individual *real* fractions back along a split module inclusion. -/
theorem recover {A R F : Type} [CommRing A] [IsDomain A] [CommRing R] [Field F]
    (j : A →+* R) (i : R →+* F) (inj : Function.Injective i)
    (re : R → A) (one : re 1 = 1) (lin : ∀ x a, re (x*j a) = re x*a)
    (d : A) (u : F) (present : ∃ a b : A, i (j b) ≠ 0 ∧ u * i (j b) = i (j a))
    (pr : ∃ a b : R, (IsUnit a ∨ IsUnit b) ∧ b ∣ j d ∧ b ≠ 0 ∧ u * i b = i a) :
    ∃ a b : A, (IsUnit a ∨ IsUnit b) ∧ b ∣ d ∧ u * i (j b) = i (j a) := by
  obtain ⟨a,b,nb,eq⟩ := present
  obtain ⟨p,q,unit,dvd,nq,r⟩ := pr
  have ret (a) : re (j a) = a := by simpa [one] using lin 1 a
  rcases unit with hp|hq
  · obtain ⟨w,hw⟩ := hp.exists_right_inv
    have inv : u * i (q*w) = 1 := by rw [map_mul,← mul_assoc,r,← map_mul,hw,map_one]
    have same : q*w*j a = j b := inj (by
      rw [map_mul,← eq,mul_left_comm,← mul_assoc,inv,one_mul])
    have em := congrArg re same
    rw [lin,ret] at em
    have hu : i (j a) ≠ 0 := by rw [← eq]; exact mul_ne_zero (left_ne_zero_of_mul
      (show u * i (q*w) ≠ 0 by rw [inv]; exact one_ne_zero)) nb
    have e : i (j (re (q*w))) = i (q*w) := by
      apply mul_right_cancel₀ hu
      rw [← map_mul,← map_mul,em,← map_mul,same]
    obtain ⟨t,ht⟩ := dvd
    have dd : j d = (p*t)*j (re (q*w)) := by
      rw [inj e,ht,show p*t*(q*w) = q*t*(p*w) by ring,hw,mul_one]
    have h := congrArg re dd
    rw [ret,lin,mul_comm] at h
    exact ⟨1,_,.inl isUnit_one,⟨_,h⟩,by rw [e,inv,map_one,map_one]⟩
  obtain ⟨w,hw⟩ := hq.exists_right_inv
  have g : i (p*w) = u := by rw [map_mul,← r,mul_assoc,← map_mul,hw,map_one,mul_one]
  have same : p*w*j b = j a := inj (by rw [map_mul,g,eq])
  have h := congrArg re same
  rw [lin,ret] at h
  refine ⟨re (p*w),1,.inr isUnit_one,one_dvd _,?_⟩
  rw [map_one,map_one,mul_one]
  apply mul_right_cancel₀ nb
  rw [eq,← map_mul,← map_mul,h]
end Graph



namespace Travel
open Seat58 Seat59 Origin62 Blowup60 R27Tail65
attribute [local instance] Joint.domain Joint.proper Joint.openQ Joint.openZ Joint.total Joint.project
variable (X : Stage f)

theorem line : IsLine X.bundle :=
  R27Canonical64.logIsLine (Seat59.selected (Differential.canonical (Differential.before X))
    (Differential.boundarySpec (Differential.before X) (Closed.levelD X) X.crossing))

def area : Area58.Base f where
  r := X.r
  genuine := X.genuine
  X := X.G.X
  π := X.G.π
  smooth := X.G.smooth
  proper := X.G.proper
  integral := X.G.integral
  ι := X.G.base.ι
  compat := X.G.base.baseEq
  dense := X.G.base.dense
  Δ := Closed.levelD X
  nc := Seat59.normal X.crossing
  line := line X
  M := X.G.base.M
  B := X.G.B
  positive := X.G.pos
  A := OpenPlane X.G.B
  localizes := inferInstance
  chart := ⟨X.G.base.u,X.G.base.op,genericPlane X.G.pos,IsLocalization.Away.lift_eq _ (rationalUnit X.G.pos),
    X.G.base.square,X.G.base.inside,fun q => (Seat59.traceIff _ _ _ q).mp⟩

structure Tuple where
  m : Model X.G.π X.bundle
  b : StalkCoordinates X.bundle
  W : Seat59.Whole m X.G.base.ι
  atlas : Seat58.Atlas m b
  metric : Hermitian X.G.π b

structure Step where
  p : X.G.X
  closed : IsClosed ({p} : Set X.G.X)
  out : p ∉ Set.range X.G.base.ι
  M : Joint X.G (vanishing {p})

namespace Step
variable {X} (s : Step X)
abbrev nextG : IntegralPlane :=
  ⟨s.M.S,s.M.a ≫ X.G.π,Closed.smooth X s.p s.closed s.M,inferInstance,s.M.domain,
    s.M.T,s.M.p ≫ X.G.p,inferInstance,s.M.j,s.M.family,X.G.B,X.G.pos,s.M.v,s.M.openZ⟩

theorem plane : s.nextG.base.ι = s.M.w := by
  apply s.M.family.hom_ext
  · exact s.nextG.base.square.symm.trans s.M.compare
  exact s.nextG.base.baseEq.trans s.M.structural.symm

theorem boundary : Seat59.divisor s.nextG.base f X.r = s.M.boundary f X.r := by
  unfold Seat59.divisor Joint.boundary
  apply congrArg Scheme.IdealSheafData.vanishingIdeal
  apply SetLike.coe_injective
  exact congrArg (fun i : sp BinaryPolynomial ⟶ s.M.S =>
    (i '' (PrimeSpectrum.basicOpen (f-X.r) : Set (PrimeSpectrum BinaryPolynomial)))ᶜ) s.plane

def nextStage : Stage f :=
  ⟨s.nextG,X.r,X.genuine,s.M.dim,s.boundary.symm ▸
    (Closed.comparison X s.p s.closed s.out s.M).1⟩

theorem lifted : s.nextStage.bundle =
    logCanonicalBundle (s.M.a ≫ X.G.π) (s.M.boundary f X.r) :=
  congrArg (logCanonicalBundle (s.M.a ≫ X.G.π)) s.boundary

theorem packet (one : X.G.B = 1) (pol : ∃ H : Net X.G.X, Polar H)
    (D : Net s.nextStage.G.Y) (full : s.nextStage.G.u.opensRange ≤ D.U D.o)
    (eq : Nonempty (s.nextStage.bundle ≅ (D.back s.nextStage.G.j).L)) :
    Nonempty (Tuple s.nextStage) := by
  obtain ⟨P⟩ := s.M.package one (s.M.polar pol) s.nextStage.bundle ⟨D,full,eq⟩
  refine ⟨P.m,P.b,?_,P.atlas,P.metric⟩
  exact (show s.nextStage.G.base.ι = s.M.w from s.plane).symm ▸ P.W

theorem advance (D : Net X.G.Y) (full : X.G.u.opensRange ≤ D.U D.o)
    (e : X.bundle ≅ (D.back X.G.j).L) :
    (∃ F : Net s.nextStage.G.Y, s.nextStage.G.u.opensRange ≤ F.U F.o ∧
      Nonempty (s.nextStage.bundle ≅ (F.back s.nextStage.G.j).L)) ∧
    ∀ j : ℕ, letI := globals X.G.π (tensorPow X.bundle j)
      letI := globals s.nextStage.G.π (tensorPow s.nextStage.bundle j)
      ∃ J : Γ(tensorPow X.bundle j,⊤) →ₗ[ℚ] Γ(tensorPow s.nextStage.bundle j,⊤),
        Function.Injective J := by
  let M := s.M
  obtain ⟨nc,b,_,bal⟩ := Closed.comparison X s.p s.closed s.out M
  obtain ⟨E,w,pl,pos⟩ := Integral.plus X M (by
    intro z
    change X.G.base.ι z ∉ ((vanishing {s.p}).support : Set X.G.X)
    rw [Closed.support X s.p s.closed]
    exact fun h => s.out ⟨z,h⟩)
  obtain ⟨v⟩ := Differential.identify X s.p M (Closed.smooth X s.p s.closed M)
    s.closed s.out nc b bal _ _ w e pos
  let a := eqToIso s.lifted ≪≫ v
  constructor
  · refine ⟨(D.back M.p).prod (E.pow (2-b)),le_inf ?_ pl,?_⟩
    · intro x hx
      obtain ⟨y,rfl⟩ := Scheme.Hom.mem_opensRange.mp hx
      apply full
      apply Scheme.Hom.mem_opensRange.mpr
      exact ⟨y,by change X.G.u y = (M.v ≫ M.p) y; rw [← M.whole.w,Category.id_comp]⟩
    have eq : ((D.back M.p).prod (E.pow (2-b))).back M.j =
        ((D.back X.G.j).back M.a).prod ((E.back M.j).pow (2-b)) := by
      rw [Integral.backTwist,Integral.backComp,Integral.backComp,M.square.w]
    exact ⟨a ≪≫ eqToIso (congrArg Net.L eq.symm)⟩
  intro j
  obtain ⟨_,_,t⟩ := R27Model68.Twist.twistMap M.a _ pos e (2-b) a
  obtain ⟨l,_,_,g⟩ := Pull.powers M.a t (line X) (line s.nextStage) j
  have : IsOpenImmersion (M.w ≫ M.a) := by rw [M.plane]; exact X.G.base.openPlane
  have hd : DenseRange (M.w ≫ M.a) := by rw [M.plane]; exact X.G.base.dense
  obtain ⟨J,inj,_⟩ := Pull.injection M.a X.G.π (M.a ≫ X.G.π) M.w hd l g
    (fun z => pow_ne_zero _ (pow_ne_zero _ (R27Model68.Twist.generator pos z).1))
  exact ⟨J,inj⟩
end Step

variable (Y : Seat59.Fixed f)
inductive Path : ∀ (Z : Stage f), (Z.G.X ⟶ Y.G.X) → Prop where
  | start : Path (initial Y) (𝟙 Y.G.X)
  | more {X : Stage f} {a : X.G.X ⟶ Y.G.X} : Path X a → (s : Step X) →
      Path s.nextStage (s.M.a ≫ a)

def Ready (Z : Stage f) (a : Z.G.X ⟶ Y.G.X) : Prop :=
  Z.G.B = 1 ∧ AlgebraicGeometry.IsIntegral Z.G.Y ∧ (∃ H : Net Z.G.X, Polar H) ∧
  Z.r = Y.r ∧ Z.G.base.ι ≫ a = Y.G.base.ι ∧ a ≫ Y.G.π = Z.G.π ∧
  (∃ D : Net Z.G.Y, Z.G.u.opensRange ≤ D.U D.o ∧ Nonempty (Z.bundle ≅ (D.back Z.G.j).L)) ∧
  Ranks Y (area Z) ∧ Nonempty (Tuple Z)

theorem carry (one : Y.G.B = 1) (total : AlgebraicGeometry.IsIntegral Y.G.Y)
    (pol : ∃ H : Net Y.G.X, Polar H) {Z : Stage f} {a : Z.G.X ⟶ Y.G.X}
    (path : Path Y Z a) : Ready Y Z a := by
  induction path with
  | start =>
    obtain ⟨D,h,_,u⟩ := Integral.old Y
    exact ⟨one,total,pol,rfl,Category.comp_id _,Category.id_comp _,⟨D,h,u⟩,ownRanks Y,
      ⟨Y.model,Y.C.frames.basis,Y.C.whole,Y.C.transport.atlas,Y.C.metric.metric⟩⟩
  | @more X a _ s ih =>
    obtain ⟨o,_,p,r,h,e,⟨D,hD,⟨u⟩⟩,rank,_⟩ := ih
    obtain ⟨⟨F,hF,v⟩,lift⟩ := s.advance D hD u
    refine ⟨o,s.M.total,s.M.polar p,r,?_,?_,⟨F,hF,v⟩,⟨s.M.dim.trans Y.C.dim.symm,?_⟩,
      s.packet o p F hF v⟩
    · change s.nextG.base.ι ≫ s.M.a ≫ a = _
      erw [s.plane,← Category.assoc,s.M.plane,h]
    · exact (Category.assoc s.M.a a Y.G.π).trans (congrArg (s.M.a ≫ ·) e)
    intro j
    obtain ⟨iso⟩ := v
    let j0 : sp BinaryPolynomial ⟶ s.nextStage.G.X := s.nextStage.G.base.ι
    have : IsOpenImmersion j0 := s.nextStage.G.base.openPlane
    have fin := Degree.finite s.nextStage.G.π j0 (F.back s.nextStage.G.j)
      (fun _ hx => by
        obtain ⟨z,_,rfl⟩ := hx
        exact hF (Scheme.Hom.mem_opensRange.mpr ⟨spMap (genericPlane s.nextStage.G.pos) z,
          congrArg (fun g : sp BinaryPolynomial ⟶ s.nextStage.G.Y => g z) s.nextStage.G.base.square⟩))
      iso j
    let _ := globals s.nextStage.G.π (tensorPow s.nextStage.bundle j)
    let _ := globals X.G.π (tensorPow X.bundle j)
    have : Module.Finite ℚ Γ(tensorPow s.nextStage.bundle j,⊤) := fin
    obtain ⟨J,inj⟩ := lift j
    have le : Module.finrank ℚ (Y.adj.W j) ≤ Module.finrank ℚ Γ(tensorPow X.bundle j,⊤) := (rank.2 j).2
    have val := LinearMap.finrank_le_finrank_of_injective inj
    have upper : Module.finrank ℚ (Y.adj.W j) ≤ Module.finrank ℚ Γ(tensorPow s.nextStage.bundle j,⊤) := le.trans val
    exact ⟨fin,upper⟩
end Travel


namespace Graph
open Seat58 R27Tail65
variable {T : Tests} {S : Scheme.{0}} {D : Descent T} {p : S ⟶ Origin62.model.X}
  {I : Axes} {w : XY}

/-- A local extension can contain non-real constants. Only the indexed
three fractions have to come from the underlying real fraction field.
No primitivity or rationality of the limiting slope is required. -/
structure Coordinates (h : Resolved D p) (z : S) (C : R27Lists67.Parameters I w) (g : XY → XY) where
  R : Type
  F : Type
  [ring : CommRing R]
  [localR : IsLocalRing R]
  [field : Field F]
  φ : O z →+* C.R
  j : C.R →+* R
  i : R →+* F
  v : R27Lists67.Poly D.K →+* F
  l : Kxy →+* F
  k : D.K →+* R
  inj : Function.Injective i
  comp : ∀ t, i (j (φ ((p.stalkMap z).hom t))) = l (Differential.atField base (p z) t)
  rat : ∀ P, v (rational D.K P) = l (Seat58.inc P)
  sc : ∀ a, v (MvPolynomial.C a) = i (k a)
  re : R → C.R
  one : re 1 = 1
  linear : ∀ x a, re (x*j a) = re x*a
  support : ∀ t : O (p z), idealAt (show Origin62.model.X.IdealSheafData from R27Initial66.Wall) (p z) = Ideal.span {t} →
    C.Supported (φ ((p.stalkMap z).hom t))
  real : ∀ m, ∃ a b : C.R, i (j b) ≠ 0 ∧ v (D.P m) * i (j b) = i (j a)
  eval : ∀ m (a b : C.R), v (D.P m) * i (j b) = i (j a) → C.Ratio (T m ∘ g) a b

attribute [local instance] Coordinates.ring Coordinates.localR Coordinates.field

theorem pencils {h : Resolved D p} {z : S} {C : R27Lists67.Parameters I w} {g : XY → XY}
    (a : Coordinates h z C g) : ∀ m, C.Pencil (T m ∘ g) := by
  let _ : CommRing a.R := a.ring
  let _ : IsLocalRing a.R := a.localR
  let _ : Field a.F := a.field
  obtain ⟨t,ht,dvd⟩ := (h z).choose_spec.1
  obtain ⟨r,s,hb⟩ := a.support t ht
  have dd := map_dvd a.φ dvd
  rw [map_pow] at dd
  let n := D.B.sup MvPolynomial.totalDegree
  have sup : C.Supported (a.φ (h z).choose) := by
    refine ⟨r*n,s*n,dd.trans ?_⟩
    rw [pow_mul,pow_mul,← mul_pow]
    exact pow_dvd_pow_of_dvd hb n
  have pull := (h z).choose_spec.2 (R := a.R) (F := a.F)
  obtain ⟨_,ratios⟩ := pull (a.j.comp a.φ) a.i a.v a.l a.k a.inj a.comp a.rat a.sc
  intro m
  obtain ⟨u,b,q,d,e⟩ := recover a.j a.i a.inj a.re a.one a.linear (a.φ (h z).choose) _ (a.real m)
    (ratios _ (D.mem m))
  obtain ⟨r,s,hb⟩ := sup
  exact ⟨u,b,q,⟨r,s,d.trans hb⟩,a.eval _ _ _ e⟩

variable {s : Surface f}
def Local (h : Resolved D p) (g : s.X ⟶ S) (F : LogFrame s) (P : Piece s)
    (v : InfinitePlace ground) (q : P.R →+* ℂ) : Prop :=
  ∃ (I : Axes) (w : XY) (C : R27Lists67.Parameters I w) (r : XY → XY)
    (u : (P.R →+* ℂ) → XY) (a b : List (ℂ × P.R)),
    C.Route r ∧ Nonempty (Coordinates h (supp ((spMap q ≫ P.i) ≫ g)) C r) ∧
    u q = w ∧ Scalar.read b q ≠ 0 ∧
    ∀ᶠ y in 𝓝 q, ContinuousAt u y ∧ (RealPoint y → u y = w → y = q) ∧
      ∀ z, Over P v y z → I.ok (u y) ∧ r (u y) = Area58.start.p z ∧
      ((level f z - s.r : ℝ) : ℂ) * v.embedding (F.a z) * Scalar.read b y =
        (volume I (fun t => (fderiv ℝ r t).det) (u y) : ℂ) * Scalar.read a y * frameValue F P y

theorem toGerm {h : Resolved D p} {g : s.X ⟶ S} {F : LogFrame s} {P : Piece s}
    {v : InfinitePlace ground} {q : P.R →+* ℂ} (a : Local h g F P v q) :
    GermAt F T P v q := by
  obtain ⟨I,w,C,r,u,l,b,route,⟨data⟩,rest⟩ := a
  exact ⟨I,w,C,r,u,l,b,route,pencils data,rest⟩
end Graph


namespace Selected
open Seat58 Origin62 R27Tail65 R27Canonical64 R27Terminal63 R27Pencil59 R27Classification58
open R27Fibre60 R27Marked61 R27Smooth62 Seat54

variable (Y : Seat59.Fixed f)
def Start : Prop := AlgebraicGeometry.IsIntegral Y.G.Y ∧ (∃ H : Net Y.G.X, Polar H)
theorem startAt (tails : Tails) : OnChoice tails (@Start) := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf
  obtain ⟨_,H,_⟩ := EndCharts64.build (y := z.y) hd z.valid
  have pol := polarization H
  unfold Y
  split <;> exact ⟨z.y.total,pol⟩

structure Input (A B : BinaryPolynomial) (T : Tests) where
  ρ : Y.G.X ⟶ Origin62.model.X
  plane : Y.G.base.ι ≫ ρ = Origin62.model.base.ι
  axes : Joint Y.G ((baseNet A B f).comap ρ)
  C : Graph.Descent T
  N : Joint Y.G (Graph.combined Y ρ A B C)
  g : N.S ⟶ axes.S
  above : g ≫ axes.a = N.a
  openMap : N.w ≫ g = axes.w
  resolved : Graph.Resolved C (N.a ≫ ρ)
  pol : ∃ H : Net N.S, Polar H
  whole : N.boundary f Y.r = ((Closed.levelD (initial Y)).comap N.a).radical
  system : ∃ (D : Net Y.G.Y) (E : Net N.T) (w : ∀ z : N.S, O z), Integral.System Y N D E w

theorem inputs (s : Start Y) (h : SimultaneousAt Y) (A B : BinaryPolynomial) :
    ∃ (ρ : Y.G.X ⟶ Origin62.model.X) (M : Joint Y.G ((baseNet A B f).comap ρ)),
      ∀ T, OrbitList T → ∃ U : Input Y A B T, U.ρ = ρ ∧ HEq U.axes M := by
  obtain ⟨_,ρ,_,pl,_,make⟩ := h
  obtain ⟨M,_⟩ := make A B
  refine ⟨ρ,M,fun T list => ?_⟩
  obtain ⟨C,N,g,e,w,r,p,b,t⟩ := Graph.family Y ρ s.1 s.2 pl A B M list
  exact ⟨⟨ρ,pl,M,C,N,g,e,w,r,p,b,t⟩,rfl,HEq.rfl⟩

variable {Y} {A B : BinaryPolynomial} {T : Tests} {X : Stage f} {a : X.G.X ⟶ Y.G.X}
def tuple (ready : Travel.Ready Y X a) : Travel.Tuple X :=
  Classical.choice ready.2.2.2.2.2.2.2.2

def Samples (U : Input Y A B T) (r : Travel.Ready Y X a) (g : X.G.X ⟶ U.N.S) : Prop :=
  let P := tuple r
  ∀ B : Big X.G.π X.bundle, let s : Surface f := ⟨Travel.area X,B⟩
    let F := Seat59.comparison s P.W P.atlas P.metric
    ∀ (L : Boxes s) (v : InfinitePlace ground) (i : L.I) (q : (L.P i).R →+* ℂ),
      q ∈ (L.P i).K → supp ((spMap q ≫ (L.P i).i) ≫ a) ∉ Affine.U Y.G.base.ι →
      (∀ z₀, ∃ᶠ y in 𝓝 q, ∃ z, Over (L.P i) v y z ∧ z ≠ z₀) →
      Graph.Local U.resolved g F (L.P i) v q

def Remaining (one : Y.G.B = 1) (s : Start Y) (U : Input Y A B T) : Prop :=
  ∃ (X : Stage f) (a : X.G.X ⟶ Y.G.X) (path : Travel.Path Y X a) (g : X.G.X ⟶ U.N.S),
    g ≫ U.N.a = a ∧ X.G.base.ι ≫ g = U.N.w ∧ Samples U (Travel.carry Y one s.1 s.2 path) g

theorem supply {one : Y.G.B = 1} {s : Start Y} {U : Input Y A B T}
    (h : Remaining one s U) : Supply Y T := by
  obtain ⟨X,a,path,g,_,_,samples⟩ := h
  have r := Travel.carry Y one s.1 s.2 path
  let P := tuple r
  obtain ⟨_,_,_,eq,plane,base,_,rank,_⟩ := r
  refine ⟨Travel.area X,a,eq,plane,base,rank,P.m,P.b,P.W,P.atlas,P.metric,?_⟩
  intro big L v i q hq out recu
  exact Graph.toGerm (samples big L v i q hq out recu)

variable (Y)
def Work : Prop :=
  ∀ (s : Start Y) (h : SimultaneousAt Y) (_ : Y.big) (G : Lattice), Area58.reach G →
  ∀ (A B : BinaryPolynomial) (k : ℝ), |k| = 1 →
    elementary (fun x => (plain A x,plain B x)) k →
    (∀ z, (plain A (Area58.start.p z),plain B (Area58.start.p z)) = G.p z) →
    let make := (inputs Y s h A B).choose_spec.choose_spec
    (∀ o : OrbitList (axesList f A B), Remaining h.1 s (make _ o).choose) ∧
      ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' →
        Coefficients D → ∀ o : OrbitList (productList f A B D), Remaining h.1 s (make _ o).choose

theorem both (s : Start Y) (h : SimultaneousAt Y) (w : Work Y) : Each Y := by
  intro big G reach A B k hk el same
  obtain ⟨axes,product⟩ := w s h big G reach A B k hk el same
  constructor
  · intro o
    exact supply (axes o)
  intro D ht hr hc hd co o
  exact supply (product D ht hr hc hd co o)

theorem via (tails : Tails) (w : OnChoice tails (@Work)) :
    OnChoice tails (fun Y => SimultaneousAt Y → Each Y) := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf h
  exact both Y (startAt tails cap f hf ns ng np nb nm cl gi cmp sm sf) h
    (w cap f hf ns ng np nb nm cl gi cmp sm sf)

theorem direct (tails : Tails) (w : OnChoice tails (@Work)) : OnChoice tails (@Each) := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf
  exact via tails w cap f hf ns ng np nb nm cl gi cmp sm sf
    (selectedGraph tails cap f hf ns ng np nb nm cl gi cmp sm sf)
end Selected


namespace Travel
open Seat58 Seat59 Origin62 Blowup60 R27Tail65
variable (Y : Seat59.Fixed f) {X : Stage f} {a : X.G.X ⟶ Y.G.X}

/-- Any finite history can be extended at any closed off-plane point.
No termination premise is used here. -/
theorem extend (one : Y.G.B = 1) (s : Selected.Start Y) (path : Path Y X a)
    (p : X.G.X) (cl : IsClosed ({p} : Set X.G.X)) (out : p ∉ Set.range X.G.base.ι) :
    ∃ t : Step X, t.p = p ∧ Path Y t.nextStage (t.M.a ≫ a) ∧
      Ready Y t.nextStage (t.M.a ≫ a) ∧
      ∃ b, (b = 1 ∨ b = 2) ∧ Closed.Balance X t.p t.M b := by
  have ready := carry Y one s.1 s.2 path
  obtain ⟨M,_,_,_,b,h,e⟩ := Closed.step X ready.2.1 p cl out
  let t : Step X := ⟨p,cl,out,M⟩
  exact ⟨t,rfl,path.more t,carry Y one s.1 s.2 (path.more t),b,h,e⟩

theorem preserved (one : Y.G.B = 1) (s : Selected.Start Y) (path : Path Y X a) (big : Y.big) :
    Big X.G.π X.bundle ∧ ∃ P : Tuple X, ∀ B : Big X.G.π X.bundle,
      let F := Seat59.comparison ⟨area X,B⟩ P.W P.atlas P.metric
      F.Q = 1 ∧ ∀ z w e, Seat57.Frame P.m P.b ((show Surface f from ⟨area X,B⟩).pt z) w e →
        algebraMap ground (Kv w) (F.a z / e) ∈ Ov w ∧
        algebraMap ground (Kv w) (e / F.a z) ∈ Ov w := by
  have r := carry Y one s.1 s.2 path
  let P := Selected.tuple r
  have rank := r.2.2.2.2.2.2.2.1
  exact ⟨keepBig ((rankCriterion Y (area X)).mpr rank) big,P,
    fun B => integralFrame ⟨area X,B⟩ P.m P.b P.W P.atlas P.metric⟩
end Travel

namespace Selected
open Origin62 R27Tail65 R27Canonical64
def Available (Y : Seat59.Fixed f) : Prop :=
  Y.G.B = 1 ∧ Start Y ∧
  (∀ A B, ∃ (ρ : Y.G.X ⟶ Origin62.model.X) (M : Joint Y.G ((baseNet A B f).comap ρ)),
    ∀ T, OrbitList T → ∃ U : Input Y A B T, U.ρ = ρ ∧ HEq U.axes M) ∧
  (∀ (X : Stage f) (a : X.G.X ⟶ Y.G.X), Travel.Path Y X a → Travel.Ready Y X a)

theorem available (tails : Tails) : OnChoice tails (@Available) := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf
  have h := selectedGraph tails cap f hf ns ng np nb nm cl gi cmp sm sf
  have s := startAt tails cap f hf ns ng np nb nm cl gi cmp sm sf
  exact ⟨h.1,s,inputs Y s h,fun _ _ path => Travel.carry Y h.1 s.1 s.2 path⟩
end Selected

end R27Refine69
end
